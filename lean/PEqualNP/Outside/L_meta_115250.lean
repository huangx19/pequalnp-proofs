import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115250
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def lane : List Nat → Nat
  | [] => 0
  | s::l => Nat.add (2^s) (Nat.mul (2^256) (lane l))
abbrev PK := List (Nat × Nat) × Nat
def kOf (p : PK) : Nat × Nat × Nat := (lane (p.1.map Prod.fst),lane (p.1.map Prod.snd),p.2)
def pk (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bif u then Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1))
  else Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.land (Nat.mul v K.1) (Nat.mul v K.2.1)))
def pkr (u : Bool) (K : Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (pk u K v) (pkr u K l)
def pkKill (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) : Bool :=
  !(Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r)
def pkOK (T : Nat) (p : PK) : Bool :=
  p.1.all (fun q => Nat.ble q.1 128 && Nat.ble q.2 128) &&
  Nat.beq (Nat.land p.2 (Nat.land (Nat.mul full (kOf p).2.1) (Nat.xor (Nat.mul T (kOf p).1) (Nat.land (Nat.mul T (kOf p).1) (Nat.mul T (kOf p).2.1))))) p.2
theorem mul_pow_bit (v s x : Nat) : (Nat.mul v (2^s)).testBit x = (decide (s ≤ x) && v.testBit (x-s)) := by
  change (v * 2^s).testBit x = _
  rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
theorem lane_bit (l : List Nat) (hl : ∀ s ∈ l, s ≤ 128) (v : Nat) (hv : v < 2^128) (i x : Nat) (hx : x < 256) :
    (Nat.mul v (lane l)).testBit (256*i+x) = (match l[i]? with | some s => (Nat.mul v (2^s)).testBit x | none => false) := by
  induction l generalizing i with
  | nil =>
    change (v * 0).testBit _ = _
    simp
  | cons s l ih =>
    have e : Nat.mul v (lane (s::l)) = 2^256 * (Nat.mul v (lane l)) + Nat.mul v (2^s) := by
      change v * (2^s + 2^256 * lane l) = 2^256 * (v * lane l) + v * 2^s
      ring
    have lt : Nat.mul v (2^s) < 2^256 := by
      change v * 2^s < 2^256
      have h1 : 2^s ≤ 2^128 := Nat.pow_le_pow_right (by omega) (hl s (by simp))
      calc v * 2^s ≤ v * 2^128 := Nat.mul_le_mul_left _ h1
        _ < 2^128 * 2^128 := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 128)
        _ = 2^256 := by rw [← pow_add]
    rw [e,Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      simp
    | succ i =>
      rw [if_neg (by omega),show 256 * (i+1) + x - 256 = 256 * i + x by omega,
        ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)),List.getElem?_cons_succ]
theorem full_bit (x : Nat) : full.testBit x = decide (x < 128) := by
  rw [show full = 2^128 - 1 from rfl,Nat.testBit_two_pow_sub_one]
theorem pk_pair {T : Nat} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true) (j : Nat) (hj : p.2.testBit j = true) :
    ∃ q : Nat × Nat, sepOK T q = true ∧ ∀ (u : Bool) (v : Nat), v < 2^128 → (pk u (kOf p) v).testBit j = !(same u q v) := by
  simp only [pkOK,Bool.and_eq_true] at hT
  obtain ⟨hall,hm⟩ := hT
  have hm := Nat.eq_of_beq_eq_true hm
  have hle : ∀ q ∈ p.1, q.1 ≤ 128 ∧ q.2 ≤ 128 := by
    intro q hq
    have := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1,Nat.le_of_ble_eq_true this.2⟩
  have h1 : ∀ s ∈ p.1.map Prod.fst, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).1
  have h2 : ∀ s ∈ p.1.map Prod.snd, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).2
  have hb := hj
  rw [← hm,tb_land,tb_land,tb_xor,tb_land,Bool.and_eq_true,Bool.and_eq_true] at hb
  obtain ⟨_,hf,ht⟩ := hb
  have ej : j = 256 * (j/256) + j%256 := by omega
  have hx : j % 256 < 256 := Nat.mod_lt _ (by omega)
  generalize j / 256 = i at ej
  generalize j % 256 = x at ej hx
  subst ej
  have fl : full < 2^128 := by rw [show full = 2^128 - 1 from rfl]; omega
  change (Nat.mul full (lane (p.1.map Prod.snd))).testBit (256*i+x) = true at hf
  change ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) ^^ ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) &&
    (Nat.mul T (lane (p.1.map Prod.snd))).testBit (256*i+x))) = true at ht
  rw [lane_bit _ h2 _ fl _ _ hx,List.getElem?_map] at hf
  rw [lane_bit _ h1 _ ltT _ _ hx,lane_bit _ h2 _ ltT _ _ hx,List.getElem?_map,List.getElem?_map] at ht
  cases hq : p.1[i]? with
  | none =>
    rw [hq] at hf
    exact Bool.noConfusion hf
  | some q =>
    rw [hq] at hf ht
    simp only [Option.map_some,mul_pow_bit,full_bit,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨g1,g2⟩ := hf
    simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and] at ht
    have g3 : q.1 ≤ x := by
      by_contra hn
      simp [hn] at ht
    simp only [g3,decide_true,Bool.true_and] at ht
    have t1 : T.testBit (x-q.1) = true := by
      cases h : T.testBit (x-q.1)
      · rw [h] at ht; simp at ht
      · rfl
    have t2 : T.testBit (x-q.2) = false := by
      cases h : T.testBit (x-q.2)
      · rfl
      · rw [t1,h] at ht; simp at ht
    have x1 : x - q.1 < 128 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ltT (Nat.pow_le_pow_right (n:=2) (by omega) (Nat.le_of_not_lt hge)))
      rw [this] at t1
      exact Bool.noConfusion t1
    refine ⟨(x-q.1,x-q.2),?_,?_⟩
    · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
      exact ⟨⟨⟨x1,g2⟩,t1⟩,t2⟩
    · intro u v hv
      have eR : (Nat.mul v (lane (p.1.map Prod.fst))).testBit (256*i+x) = v.testBit (x-q.1) := by
        rw [lane_bit _ h1 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g3,decide_true,Bool.true_and]
      have eS : (Nat.mul v (lane (p.1.map Prod.snd))).testBit (256*i+x) = v.testBit (x-q.2) := by
        rw [lane_bit _ h2 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and]
      cases u
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.land (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd)))))).testBit _ = _
        rw [tb_land,tb_xor,tb_land,eR,eS,hj]
        simp only [same,cond_false]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd))))).testBit _ = _
        rw [tb_land,tb_xor,eR,eS,hj]
        simp only [same,cond_true]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
theorem pkr_bit (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) (j : Nat) (h : (pkr u K l).testBit j = false) :
    ∀ v ∈ l, (pk u K v).testBit j = false := by
  induction l with
  | nil => intro v hv; cases hv
  | cons w l ih =>
    change (Nat.lor (pk u K w) (pkr u K l)).testBit j = false at h
    rw [tb_lor,Bool.or_eq_false_iff] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv
theorem pk_sound {u T k rest a b o ka kb} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true)
    (hr : ∀ v ∈ rest, v < 2^128) (ha : a < 2^128) (hb : b < 2^128) (hz : nb o a b < 2^128)
    (h : pkKill u (kOf p) (Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest))) a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  generalize hR : Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest)) = r at h
  simp only [pkKill,Bool.not_eq_true'] at h
  have ex : ∃ j, r.testBit j = true ∧ (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))).testBit j = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land r (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))) = r := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : r.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨j,hj,hc⟩ := ex
  rw [← hR,tb_xor,tb_land] at hj
  have m1 : p.2.testBit j = true := by
    cases h1 : p.2.testBit j
    · rw [h1] at hj; simp at hj
    · rfl
  have m2 : (pkr u (kOf p) rest).testBit j = false := by
    cases h2 : (pkr u (kOf p) rest).testBit j
    · rfl
    · rw [m1,h2] at hj; simp at hj
  obtain ⟨q,hq,hp⟩ := pk_pair ltT hT j m1
  have sm : ∀ v, v < 2^128 → (pk u (kOf p) v).testBit j = false → same u q v = true := by
    intro v hv hf
    rw [hp u v hv] at hf
    simpa using hf
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound hq
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨sm _ hz c2,?_⟩,?_⟩,List.all_eq_true.mpr fun v hv => sm v (hr v hv) (pkr_bit u _ rest j m2 v hv)⟩
  · cases ka
    · exact Or.inl rfl
    · exact Or.inr (sm _ ha c3)
  · cases kb
    · exact Or.inl rfl
    · exact Or.inr (sm _ hb c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × PK
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : PK := t.2.2.2
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x (Nat.mul ih 1000003)) l
def srch (key : Nat) (kd : List Nat) : List (Nat × List (List Nat)) → Bool
  | [] => false
  | q::l => bif Nat.ble key q.1 then q.2.any (beqL kd) else srch key kd l
theorem srch_ok {key : Nat} {kd : List Nat} {l : List (Nat × List (List Nat))} (h : srch key kd l = true) :
    ∃ q ∈ l, kd ∈ q.2 := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons q l ih =>
    unfold srch at h
    cases hb : Nat.ble key q.1
    · rw [hb,cond_false] at h
      obtain ⟨r,hr,hk⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,hk⟩
    · rw [hb,cond_true] at h
      obtain ⟨s,hs,e⟩ := List.any_eq_true.mp h
      refine ⟨q,by simp,?_⟩
      rw [beqL_ok e]
      exact hs
def mkNK : Nat → List (List Nat) → List (Nat × List (List Nat))
  | 0,_ => []
  | _+1,[] => []
  | f+1,x::l => (keyOf (((x::l).take 24).getLastD []),(x::l).take 24) :: mkNK f ((x::l).drop 24)
theorem mkNK_mem {f : Nat} {l : List (List Nat)} {q : Nat × List (List Nat)} {s : List Nat} (hq : q ∈ mkNK f l) (hs : s ∈ q.2) : s ∈ l := by
  induction f generalizing l with
  | zero => cases hq
  | succ f ih =>
    cases l with
    | nil => cases hq
    | cons x l =>
      unfold mkNK at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_of_mem_take hs
      · exact List.mem_of_mem_drop (ih hq)
def hintOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 65 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 66 then (match t.seps[i-65]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 75 then (match t.kws[i-66]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else srch (keyOf (kidN rest a b z ka kb)) (kidN rest a b z ka kb) next
def cut2 (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB u q.1.1 q.1.2.2.2 ka a && keepB u q.1.1 q.1.2.2.2 kb b &&
  (bif av u q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av u q.1.1 q.1.2.2.2 a && av u q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))
def sep2 (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b)
def fH (u : Bool) (t : Tabs) (rest : List Nat) : List Nat → (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool
  | [],c => c [] [] []
  | i::l,c => bif Nat.blt i 65 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 66 then (match t.seps[i-65]? with
      | some q => bif rest.all (same u q) then fH u t rest l fun x y z => c x (q::y) z else fH u t rest l c
      | none => fH u t rest l c)
    else fH u t rest l fun x y z => c x y (i::z)
theorem fH_ok {u : Bool} {t : Tabs} {rest : List Nat} {l : List Nat} {c} (h : fH u t rest l c = true) :
    ∃ x y z, c x y z = true ∧ (∀ q ∈ x, q.1 ∈ t.cuts ∧ rest.all (av u q.1.1 q.1.2.2.2) = true ∧ q.2 = sumc q.1.1 rest) ∧
      (∀ q ∈ y, q ∈ t.seps ∧ rest.all (same u q) = true) := by
  induction l generalizing c with
  | nil => exact ⟨[],[],[],h,by simp,by simp⟩
  | cons i l ih =>
    unfold fH at h
    cases h1 : Nat.blt i 65
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 66
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-65]? with
        | none => rw [hg] at h; exact ih h
        | some q =>
          rw [hg] at h
          cases hr : rest.all (same u q)
          · simp only [hr,cond_false] at h; exact ih h
          · simp only [hr,cond_true] at h
            obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
            refine ⟨x,q::y,z,g1,g2,?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨List.mem_of_getElem? hg,hr⟩
            · exact g3 r hr'
    · rw [h1,cond_true] at h
      cases hg : t.cuts[i]? with
      | none => rw [hg] at h; exact ih h
      | some q =>
        rw [hg] at h
        cases hr : rest.all (av u q.1 q.2.2.2)
        · simp only [hr,cond_false] at h; exact ih h
        · simp only [hr,cond_true,frc_eq] at h
          obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
          refine ⟨(q,sumc q.1 rest)::x,y,z,g1,?_,g3⟩
          intro r hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨List.mem_of_getElem? hg,hr,rfl⟩
          · exact g2 r hr'
def kidOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  pkKill u K r a b z kk.1 kk.2 || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest =>
  frc (Nat.xor (kOf t.perms).2.2 (Nat.land (kOf t.perms).2.2 (pkr u (kOf t.perms) rest))) fun r => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest (kOf t.perms) r x y h a b z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ pkOK T t.perms = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : pkOK T t.perms = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ q ∈ next, ∀ s ∈ q.2, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hx0

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (((hk | hk) | hk) | hk) | hk
    rotate_left
    · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
      have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
      have l3 : nb o p.1 p.2.1 < 2^128 := by
        have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
        unfold nb
        cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
          first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
      exact pk_sound b.lt ht.p (fun v hv => lt v ((pm v).mpr (Or.inr (Or.inr hv)))) l1 l2 l3 hk
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2⟩ := hcy q hq
      refine sep_sound (List.all_eq_true.mp ht.s q g1) ?_
      simp only [sepEval,Bool.and_eq_true]
      simp only [sep2,Bool.and_eq_true] at ha
      exact ⟨ha,g2⟩
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2,g3⟩ := hcx q hq
      refine cut_sound (ht.c q.1 g1) (opk ho4) nk ?_
      unfold cut2 at ha
      unfold cutEval
      rw [g2,Bool.true_and,←g3]
      exact ha
    rotate_left
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 65
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 66
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 75
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-66]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-65]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

def bo (a b : Bool) : Bool := Bool.rec b true a
def bn (a b : Bool) : Bool := Bool.rec false b a
def bi {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
theorem bo_eq (a b : Bool) : bo a b = (a || b) := by cases a <;> rfl
theorem bn_eq (a b : Bool) : bn a b = (a && b) := by cases a <;> rfl
theorem bi_eq {α : Type} (c : Bool) (a b : α) : bi c a b = bif c then a else b := by cases c <;> rfl
def anyF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => Bool.rec ih true (p x)) l
def allF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => Bool.rec false ih (p x)) l
theorem anyF_eq {α : Type} (p : α → Bool) (l : List α) : anyF p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (anyF p l) true (p x) : Bool) = _
    rw [ih,List.any_cons]
    cases p x <;> rfl
theorem allF_eq {α : Type} (p : α → Bool) (l : List α) : allF p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec false (allF p l) (p x) : Bool) = _
    rw [ih,List.all_cons]
    cases p x <;> rfl
def tb (v p : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight v p)) 1
theorem tb_eq (v p : Nat) : tb v p = v.testBit p := by
  change Nat.beq (1 &&& (v >>> p)) 1 = (1 &&& (v >>> p) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v >>> p) with h | h <;> rw [h] <;> rfl
def sameF (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bi u (Bool.rec (Bool.rec true false (tb v p.2)) (tb v p.2) (tb v p.1)) (Bool.rec true (tb v p.2) (tb v p.1))
theorem sameF_eq : sameF = same := by
  funext u p v
  simp only [sameF,same,tb_eq,bi_eq]
  cases u <;> cases v.testBit p.1 <;> cases v.testBit p.2 <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => bo (Nat.beq m 0) (bo (Nat.beq m d)
    (anyF (fun x => bo (Nat.beq x m) (bn u (Nat.beq x (Nat.xor d m)))) P))
theorem avF_eq : avF = av := by
  funext u d P v
  simp only [avF,av,frc_eq,bo_eq,bn_eq,anyF_eq,Bool.or_assoc]
def cnF (d v : Nat) : Nat := frc (Nat.land v d) fun m => bi (bo (Nat.beq m 0) (Nat.beq m d)) 1 0
theorem cnF_eq : cnF = cn := by
  funext d v
  simp only [cnF,cn,frc_eq,bo_eq,bi_eq]
def sumcF (d : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.add (cnF d v) ih) l
theorem sumcF_eq : sumcF = sumc := by
  funext d l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.add (cnF d v) (sumcF d l) = Nat.add (cn d v) (sumc d l)
    rw [ih,cnF_eq]
def pkF (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bi u (Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1)))
    (frc (Nat.mul v K.1) fun m => Nat.land K.2.2 (Nat.xor m (Nat.land m (Nat.mul v K.2.1))))
theorem pkF_eq : pkF = pk := by
  funext u K v
  simp only [pkF,pk,bi_eq,frc_eq]
def pkrF (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (pkF u K v) ih) l
theorem pkrF_eq : pkrF = pkr := by
  funext u K l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (pkF u K v) (pkrF u K l) = Nat.lor (pk u K v) (pkr u K l)
    rw [ih,pkF_eq]
def pkKillF (r pa pb pz : Nat) (ka kb : Bool) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land r (Nat.lor pz (Nat.lor (bi ka pa 0) (bi kb pb 0)))) r)
theorem pkKillF_eq (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) :
    pkKillF r (pk u K a) (pk u K b) (pk u K z) ka kb = pkKill u K r a b z ka kb := by
  simp only [pkKillF,pkKill,bi_eq]
  cases Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r <;> rfl
def cut2F (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  bn (bi ka (avF u q.1.1 q.1.2.2.2 a) true) (bn (bi kb (avF u q.1.1 q.1.2.2.2 b) true)
  (bi (avF u q.1.1 q.1.2.2.2 z)
    (Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))
    (bn (avF u q.1.1 q.1.2.2.2 a) (bn (avF u q.1.1 q.1.2.2.2 b)
    (Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))))))
theorem cut2F_eq : cut2F = cut2 := by
  funext u k a b z ka kb q
  simp only [cut2F,cut2,keepB,keepC,bn_eq,bi_eq,avF_eq,cnF_eq,Bool.and_assoc]
def sep2F (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  bn (sameF u p z) (bn (bi ka (sameF u p a) true) (bi kb (sameF u p b) true))
theorem sep2F_eq : sep2F = sep2 := by
  funext u a b z ka kb p
  simp only [sep2F,sep2,bn_eq,bi_eq,sameF_eq]
  cases ka <;> cases kb <;> simp [Bool.and_assoc]
def atF {α β : Type} (l : List α) (n : β) (s : α → β) : Nat → β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => n) (fun x _ ih i => Bool.rec (ih (Nat.pred i)) (s x) (Nat.beq i 0)) l
theorem atF_eq {α β : Type} (l : List α) (n : β) (s : α → β) (i : Nat) :
    atF l n s i = match l[i]? with | some c => s c | none => n := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (atF l n s (Nat.pred i)) (s x) (Nat.beq i 0) : β) = _
    cases i with
    | zero => rfl
    | succ i =>
      change atF l n s i = _
      rw [ih,List.getElem?_cons_succ]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 65)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 66)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 65))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 65)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 66)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 65))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 65 = i - 65 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-65]? <;> rfl
def withKey (l : List Nat) : Nat × List Nat := (keyOf l,l)
theorem key_any (kd : List Nat) (next : List (List Nat)) :
    (next.map withKey).any (fun q => Nat.beq q.1 (keyOf kd) && beqL kd q.2) = next.any (beqL kd) := by
  induction next with
  | nil => rfl
  | cons l next ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    congr 1
    change (Nat.beq (keyOf l) (keyOf kd) && beqL kd l) = beqL kd l
    cases h : beqL kd l
    · simp
    · rw [beqL_ok h,Nat.beq_refl]
      rfl
abbrev NKF := List (Nat × List (Nat × List Nat))
def toF (next : List (Nat × List (List Nat))) : NKF := next.map fun q => (q.1,q.2.map withKey)
def srchF (key : Nat) (kd : List Nat) (l : NKF) : Bool :=
  List.rec false (fun q _ ih => bi (Nat.ble key q.1) (anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) q.2) ih) l
theorem srchF_eq (kd : List Nat) (next : List (Nat × List (List Nat))) : srchF (keyOf kd) kd (toF next) = srch (keyOf kd) kd next := by
  induction next with
  | nil => rfl
  | cons q next ih =>
    change bi (Nat.ble (keyOf kd) q.1) (anyF (fun q => bn (Nat.beq q.1 (keyOf kd)) (beqL kd q.2)) (q.2.map withKey)) (srchF (keyOf kd) kd (toF next)) = _
    simp only [bi_eq,anyF_eq,bn_eq,key_any,ih]
    rfl
def hintF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 75) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 75
  · have g : ¬ i < 75 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 65 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 66 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,srchF_eq]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (rl : Nat) (r pa pb pz : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (pkKillF r pa pb pz kk.1 kk.2) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (K : Nat × Nat × Nat) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl =>
  frc (Nat.xor K.2.2 (Nat.land K.2.2 (pkrF u K rest))) fun r => frc (pkF u K a) fun pa => frc (pkF u K b) fun pb => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (frc (pkF u K z) fun pz => allF (kidF u k nk t rest rl r pa pb pz x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (toF next) t rest rest.length r (pk u K a) (pk u K b) (pk u K z) x y hints a b z = kidOK u k next t rest K r x y hints a b z := by
  funext kk
  have e : hintF u k (toF next) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,pkKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (toF next) t (kOf t.perms) s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,pkF_eq,pkrF_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN1 {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN1 ls fun r => k ((q,l)::r)
theorem fN1_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN1 l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN1,fL_eq,frc_eq,ih,List.map_cons,withKey]
def fN {α : Type} : List (Nat × List (List Nat)) → (NKF → α) → α
  | [],k => k []
  | q::l,k => frc q.1 fun b => fN1 q.2 fun s => fN l fun r => k ((b,s)::r)
theorem fN_eq {α : Type} (l : List (Nat × List (List Nat))) (k : NKF → α) : fN l k = k (toF l) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    simp only [fN,fN1_eq,frc_eq,ih]
    rfl
def stF (u : Bool) (T : Nat) (t : Tabs) (K : Nat × Nat × Nat) (k : Nat) (nk : NKF) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t K s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => frc (kOf t.perms).1 fun kr => frc (kOf t.perms).2.1 fun ks => frc t.perms.2 fun km =>
    allF (stF u T (c,t.2) (kr,ks,km) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (toF next) t (kOf t.perms) s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t (kOf t.perms) k (toF next) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,frc_eq,allF_eq] at h
  change D.all (stF u T t (kOf t.perms) k (toF next)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (mkNK 900 (D'.map Prod.fst)) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro r hr s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mkNK_mem hr hs)
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def oA (a b : Nat) : Nat := Nat.land a b
def oO (a b : Nat) : Nat := Nat.lor a b
def oD (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
abbrev lv (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (E D : List StD) (i : Nat) : Prop :=
  levelOK u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true
theorem lF {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {E D : List StD} {i : Nat}
    (h : levelF u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true) : lv u T t k E D i := levelF_ok h
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def c0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def b0:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def a0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def d0:=oA b0 c0
def e0:=oO b0 c0
def e3:=oD b0 c0
def d7:=oD c0 b0
def d1:=oA c6 c0
def e7:=oO c6 c0
def e4:=oD c6 c0
def d8:=oD c0 c6
def d2:=oA c6 b0
def e9:=oO c6 b0
def g5:=oD c6 b0
def g4:=oD b0 c6
def c9:=oA c5 c0
def e8:=oO c5 c0
def d9:=oD c5 c0
def e5:=oD c0 c5
def d3:=oA c5 b0
def f2:=oO c5 b0
def g7:=oD c5 b0
def g6:=oD b0 c5
def d4:=oA c5 c6
def e6:=oO c5 c6
def d6:=oD c5 c6
def d5:=oD c6 c5
def f3:=oA a0 c0
def f4:=oO a0 c0
def g9:=oD a0 c0
def g8:=oD c0 a0
def f5:=oA a0 b0
def f6:=oO a0 b0
def h8:=oD a0 b0
def h7:=oD b0 a0
def f7:=oA a0 c6
def f8:=oO a0 c6
def i0:=oD a0 c6
def h9:=oD c6 a0
def f9:=oA a0 c5
def g0:=oO a0 c5
def i4:=oD a0 c5
def i3:=oD c5 a0
def s6:=oA c8 c0
def w7:=oA d0 c6
def x3:=oO d0 c6
def P6:=oD d0 c6
def B3:=oD c6 d0
def w8:=oA d0 c5
def x4:=oO d0 c5
def P7:=oD d0 c5
def B4:=oD c5 d0
def P8:=oA d0 a0
def s7:=oO d0 a0
def E1:=oD d0 a0
def P9:=oD a0 d0
def w5:=oO d0 c7
def w3:=oA e0 c6
def x5:=oO e0 c6
def B5:=oD e0 c6
def Q0:=oD c6 e0
def w2:=oA e0 c5
def x6:=oO e0 c5
def B6:=oD e0 c5
def Q1:=oD c5 e0
def y2:=oA e0 a0
def Q2:=oO e0 a0
def Q3:=oD e0 a0
def E2:=oD a0 e0
def B2:=oA e0 c8
def s2:=oD e0 d0
def R0:=oA e3 c6
def l5:=oO e3 c6
def R1:=oD e3 c6
def l6:=oD c6 e3
def R2:=oA e3 c5
def l7:=oO e3 c5
def R3:=oD e3 c5
def l8:=oD c5 e3
def R4:=oA e3 a0
def E5:=oO e3 a0
def R5:=oD e3 a0
def E6:=oD a0 e3
def Q4:=oA d7 c6
def i7:=oO d7 c6
def Q5:=oD d7 c6
def k9:=oD c6 d7
def Q6:=oA d7 c5
def l0:=oO d7 c5
def Q7:=oD d7 c5
def l4:=oD c5 d7
def Q8:=oA d7 a0
def E3:=oO d7 a0
def Q9:=oD d7 a0
def E4:=oD a0 d7
def E7:=oO d1 b0
def B7:=oD b0 d1
def w9:=oA d1 c5
def x7:=oO d1 c5
def R6:=oD d1 c5
def y3:=oD c5 d1
def R7:=oA d1 a0
def y4:=oO d1 a0
def E8:=oD d1 a0
def R8:=oD a0 d1
def w0:=oO d1 c7
def G8:=oO d1 d0
def a0p:=oD e0 d1
def q3:=oO d1 d7
def x8:=oA e7 b0
def B8:=oD e7 b0
def y5:=oA e7 c5
def x9:=oO e7 c5
def y6:=oD e7 c5
def R9:=oD c5 e7
def y7:=oA e7 a0
def S0:=oO e7 a0
def S1:=oD e7 a0
def E9:=oD a0 e7
def a83:=oA e7 c8
def a0j:=oD e7 d0
def G6:=oA e7 e0
def q6:=oD e7 e3
def s3:=oD e7 d1
def m6:=oO e4 b0
def m7:=oD b0 e4
def S6:=oA e4 c5
def m8:=oO e4 c5
def S7:=oD e4 c5
def m9:=oD c5 e4
def S8:=oA e4 a0
def F2:=oO e4 a0
def S9:=oD e4 a0
def F3:=oD a0 e4
def q2:=oD e0 e4
def z6:=oO e4 e3
def i8:=oO d8 b0
def l9:=oD b0 d8
def S2:=oA d8 c5
def m0:=oO d8 c5
def S3:=oD d8 c5
def m5:=oD c5 d8
def S4:=oA d8 a0
def F0:=oO d8 a0
def S5:=oD d8 a0
def F1:=oD a0 d8
def q7:=oO d8 d0
def z3:=oO d8 d7
def w4:=oA d2 c5
def U4:=oO d2 c5
def U5:=oD d2 c5
def z4:=oD c5 d2
def U6:=oA d2 a0
def z5:=oO d2 a0
def G7:=oD d2 a0
def U7:=oD a0 d2
def a0s:=oD e0 d2
def a1B:=oD e7 d2
def U8:=oA e9 c5
def y1:=oO e9 c5
def z8:=oD e9 c5
def U9:=oD c5 e9
def z9:=oA e9 a0
def V0:=oO e9 a0
def V1:=oD e9 a0
def G9:=oD a0 e9
def a0m:=oD e9 d0
def a1w:=oD e9 d1
def B0:=oD e9 d2
def V6:=oA g5 c5
def q8:=oO g5 c5
def V7:=oD g5 c5
def q9:=oD c5 g5
def V8:=oA g5 a0
def H2:=oO g5 a0
def V9:=oD g5 a0
def H3:=oD a0 g5
def V2:=oA g4 c5
def q4:=oO g4 c5
def V3:=oD g4 c5
def q5:=oD c5 g4
def V4:=oA g4 a0
def H0:=oO g4 a0
def V5:=oD g4 a0
def H1:=oD a0 g4
def B9:=oO c9 b0
def C0:=oD b0 c9
def x2:=oO c9 c6
def y8:=oD c6 c9
def T0:=oA c9 a0
def y9:=oO c9 a0
def F4:=oD c9 a0
def T1:=oD a0 c9
def w1:=oO c9 c7
def H6:=oO c9 d0
def a0q:=oD e0 c9
def r5:=oO c9 d7
def C3:=oO c9 d1
def a1z:=oD e7 c9
def p3:=oO c9 d8
def y0:=oA e8 b0
def C1:=oD e8 b0
def z0:=oA e8 c6
def z1:=oD e8 c6
def z2:=oA e8 a0
def T2:=oO e8 a0
def T3:=oD e8 a0
def F5:=oD a0 e8
def a84:=oA e8 c8
def a0k:=oD e8 d0
def H4:=oA e8 e0
def r8:=oD e8 e3
def a1u:=oD e8 d1
def Y1:=oA e8 e7
def p6:=oD e8 e4
def s4:=oD e8 c9
def n7:=oO d9 b0
def n8:=oD b0 d9
def n9:=oO d9 c6
def o0:=oD c6 d9
def T6:=oA d9 a0
def F8:=oO d9 a0
def T7:=oD d9 a0
def F9:=oD a0 d9
def r0:=oD e0 d9
def A3:=oO d9 e3
def p0:=oD e7 d9
def A8:=oO d9 e4
def n0:=oO e5 b0
def n4:=oD b0 e5
def n5:=oO e5 c6
def n6:=oD c6 e5
def T4:=oA e5 a0
def F6:=oO e5 a0
def T5:=oD e5 a0
def F7:=oD a0 e5
def r9:=oO e5 d0
def A0:=oO e5 d7
def p7:=oO e5 d1
def A6:=oO e5 d8
def W0:=oO d3 c6
def A1:=oD c6 d3
def W2:=oA d3 a0
def A2:=oO d3 a0
def H5:=oD d3 a0
def W3:=oD a0 d3
def a0t:=oD e0 d3
def I5:=oO d3 d2
def N0:=oD e9 d3
def p5:=oO d3 g4
def a2p:=oD e8 d3
def W4:=oA f2 c6
def A4:=oD f2 c6
def A5:=oA f2 a0
def W5:=oO f2 a0
def W6:=oD f2 a0
def H7:=oD a0 f2
def a0n:=oD f2 d0
def M7:=oD f2 d2
def Y2:=oA f2 e9
def p8:=oD f2 g5
def a2l:=oD f2 c9
def B1:=oD f2 d3
def s0:=oO g7 c6
def s1:=oD c6 g7
def W9:=oA g7 a0
def I0:=oO g7 a0
def X0:=oD g7 a0
def I1:=oD a0 g7
def p4:=oD e9 g7
def C4:=oO g7 g5
def r6:=oO g6 c6
def r7:=oD c6 g6
def W7:=oA g6 a0
def H8:=oO g6 a0
def W8:=oD g6 a0
def H9:=oD a0 g6
def p9:=oO g6 d2
def C2:=oO g6 g4
def Y3:=oA d4 a0
def A7:=oO d4 a0
def I4:=oD d4 a0
def Y4:=oD a0 d4
def a1D:=oD e7 d4
def N1:=oD e9 d4
def a2r:=oD e8 d4
def O1:=oD f2 d4
def A9:=oA e6 a0
def Y5:=oO e6 a0
def Y6:=oD e6 a0
def I6:=oD a0 e6
def a1x:=oD e6 d1
def M8:=oD e6 d2
def a2m:=oD e6 c9
def N9:=oD e6 d3
def s5:=oD e6 d4
def Y9:=oA d6 a0
def I9:=oO d6 a0
def Z0:=oD d6 a0
def J0:=oD a0 d6
def Y7:=oA d5 a0
def I7:=oO d5 a0
def Y8:=oD d5 a0
def I8:=oD a0 d5
def i9:=oO f3 b0
def s8:=oD b0 f3
def o5:=oO f3 c6
def s9:=oD c6 f3
def j0:=oO f3 c5
def t0:=oD c5 f3
def j5:=oO f3 d0
def a0r:=oO f3 e3
def I2:=oO f3 d7
def k0:=oO f3 d1
def a1A:=oO f3 e4
def J1:=oO f3 d8
def k6:=oO f3 c9
def a2o:=oO f3 d9
def J5:=oO f3 e5
def j1:=oA f4 b0
def t7:=oD f4 b0
def o6:=oA f4 c6
def t8:=oD f4 c6
def j2:=oA f4 c5
def t9:=oD f4 c5
def j3:=oA f4 e0
def I3:=oD f4 e3
def a0l:=oD f4 d7
def j7:=oA f4 e7
def J3:=oD f4 e4
def a1v:=oD f4 d8
def k3:=oA f4 e8
def J7:=oD f4 d9
def a2k:=oD f4 e5
def q0:=oD f4 f3
def G3:=oO g9 b0
def U1:=oD b0 g9
def G4:=oO g9 c6
def U2:=oD c6 g9
def G5:=oO g9 c5
def U3:=oD c5 g9
def X1:=oD e0 g9
def u5:=oO g9 e3
def Z1:=oD e7 g9
def v1:=oO g9 e4
def Z9:=oD e8 g9
def v7:=oO g9 d9
def T8:=oO g8 b0
def G0:=oD b0 g8
def T9:=oO g8 c6
def G1:=oD c6 g8
def U0:=oO g8 c5
def G2:=oD c5 g8
def X6:=oO g8 d0
def u2:=oO g8 d7
def Z5:=oO g8 d1
def u8:=oO g8 d8
def a03:=oO g8 c9
def v4:=oO g8 e5
def j4:=oO f5 c6
def u3:=oD c6 f5
def o8:=oO f5 c5
def u4:=oD c5 f5
def a0u:=oO f5 d7
def k1:=oO f5 d2
def a3r:=oO f5 g5
def Z3:=oO f5 g4
def k7:=oO f5 d3
def a4b:=oO f5 g7
def a01:=oO f5 g6
def j6:=oA f6 c6
def u6:=oD f6 c6
def o9:=oA f6 c5
def u7:=oD f6 c5
def a0o:=oD f6 e3
def j8:=oA f6 e9
def Z6:=oD f6 g5
def a3o:=oD f6 g4
def k4:=oA f6 f2
def a04:=oD f6 g7
def a48:=oD f6 g6
def q1:=oD f6 f5
def X7:=oO h8 c6
def X8:=oD c6 h8
def X9:=oO h8 c5
def Y0:=oD c5 h8
def Z2:=oD e9 h8
def v2:=oO h8 g5
def a00:=oD f2 h8
def v8:=oO h8 g7
def X2:=oO h7 c6
def X3:=oD c6 h7
def X4:=oO h7 c5
def X5:=oD c5 h7
def Z7:=oO h7 d2
def u9:=oO h7 g4
def a05:=oO h7 d3
def v5:=oO h7 g6
def j9:=oO f7 c5
def v0:=oD c5 f7
def a1E:=oO f7 d8
def a3s:=oO f7 g4
def k8:=oO f7 d4
def a5a:=oO f7 d6
def J6:=oO f7 d5
def k2:=oA f8 c5
def v3:=oD f8 c5
def a1y:=oD f8 e4
def a3p:=oD f8 g5
def k5:=oA f8 e6
def J8:=oD f8 d6
def a56:=oD f8 d5
def i5:=oD f8 f7
def J4:=oO i0 c5
def Z8:=oD c5 i0
def a02:=oD e6 i0
def v9:=oO i0 d6
def Z4:=oO h9 c5
def J2:=oD c5 h9
def a06:=oO h9 d4
def v6:=oO h9 d5
def a2t:=oO f9 e5
def a4d:=oO f9 g6
def a5b:=oO f9 d5
def a2n:=oD g0 d9
def a49:=oD g0 g7
def a57:=oD g0 d6
def i6:=oD g0 f9
def w6:=oO s6 b0
def a8d:=oO s6 d2
def a8e:=oO s6 d3
def a85:=oO w7 a0
def a86:=oO w7 c7
def a6k:=oD e0 w7
def a6l:=oD e7 w7
def M4:=oO w7 e5
def K8:=oO w7 g6
def K0:=oO w7 d5
def M5:=oO w7 f3
def K9:=oO w7 f5
def K1:=oO w7 f7
def a0a:=oD x3 d6
def a0d:=oA x3 f8
def a07:=oO P6 c5
def a08:=oD c5 P6
def a0c:=oD e6 P6
def a0h:=oO P6 i0
def a09:=oO B3 c5
def J9:=oD c5 B3
def a6m:=oD e0 B3
def a0b:=oO B3 d4
def a0e:=oO B3 h9
def a87:=oO w8 a0
def a88:=oO w8 c7
def a6n:=oD e0 w8
def N6:=oO w8 d8
def L6:=oO w8 g4
def a6o:=oD e8 w8
def N7:=oO w8 f3
def L7:=oO w8 f5
def K2:=oO w8 f9
def a0f:=oA x4 g0
def a0i:=oO P7 i4
def a6p:=oD e0 B4
def a0g:=oO B4 i3
def a89:=oO s7 c7
def a6q:=oA s7 e0
def a6r:=oD e0 E1
def a4F:=oO E1 d8
def a2V:=oO E1 g4
def a4J:=oO E1 e5
def a2Z:=oO E1 g6
def a8g:=oO w5 d1
def a8i:=oO w5 c9
def a8h:=oA w3 e8
def a0A:=oO w3 d5
def a0D:=oO w3 f7
def a6s:=oD x5 d0
def a6v:=oD x5 d1
def N2:=oD x5 d9
def L2:=oD x5 g7
def K4:=oD x5 d6
def N3:=oA x5 f4
def L3:=oA x5 f6
def K5:=oA x5 f8
def C5:=oD x5 P6
def K3:=oO B5 c5
def a0v:=oD c5 B5
def a0z:=oD e6 B5
def a0E:=oO B5 i0
def a0w:=oO Q0 c5
def a0x:=oD c5 Q0
def a0y:=oO Q0 d4
def a0B:=oO Q0 h9
def C7:=oO Q0 w7
def a8f:=oA w2 e7
def a0F:=oO w2 f9
def a6t:=oD x6 d0
def O2:=oD x6 e4
def M0:=oD x6 g5
def a6w:=oD x6 c9
def O3:=oA x6 f4
def M1:=oA x6 f6
def K6:=oA x6 g0
def C6:=oD x6 P7
def a0G:=oO B6 i4
def a0C:=oO Q1 i3
def C8:=oO Q1 w8
def a6u:=oO E2 d0
def a4R:=oO E2 e4
def a37:=oO E2 g5
def a4V:=oO E2 d9
def a3b:=oO E2 g7
def a0X:=oO R0 c5
def a0Y:=oD c5 R0
def a3h:=oD e8 R0
def a3m:=oO R0 g9
def a7r:=oD x5 R0
def a6A:=oD l5 d7
def O0:=oO l5 d9
def a6J:=oD l5 g7
def a2c:=oO l5 g6
def a18:=oA l5 e6
def a1a:=oD l5 d6
def a4N:=oD f4 l5
def a2Q:=oO l5 f5
def a6K:=oA l5 f6
def a1c:=oA l5 f8
def a1g:=oD l5 i0
def D1:=oD l5 B3
def a0Z:=oO R1 c5
def a17:=oD c5 R1
def a1F:=oO R1 d3
def a1I:=oO R1 h7
def a6x:=oO l6 d7
def a4a:=oD l6 d9
def a6L:=oO l6 e5
def L5:=oD l6 g6
def a1b:=oO l6 d4
def a19:=oO l6 d5
def a6M:=oO l6 f3
def a4M:=oA l6 f4
def a2R:=oD l6 f5
def a1h:=oO l6 f7
def a1d:=oO l6 h9
def a41:=oD e7 R2
def a46:=oO R2 g9
def a7D:=oD x6 R2
def a6G:=oD l7 d7
def M9:=oO l7 e4
def a6N:=oD l7 g5
def a1k:=oO l7 g4
def a4P:=oD f4 l7
def a2S:=oO l7 f5
def a6O:=oA l7 f6
def a1e:=oA l7 g0
def a1i:=oD l7 i4
def D5:=oD l7 B4
def a2s:=oO R3 d2
def a2u:=oO R3 h7
def a6D:=oO l8 d7
def a3q:=oD l8 e4
def a6P:=oO l8 d8
def K7:=oD l8 g4
def a6Q:=oO l8 f3
def a4O:=oA l8 f4
def a2T:=oD l8 f5
def a1j:=oO l8 f9
def a1f:=oO l8 i3
def a36:=oO R4 d2
def a3a:=oO R4 d3
def a7k:=oO R4 E1
def a7K:=oD E5 y2
def a4E:=oD e7 R5
def a4I:=oD e8 R5
def a0H:=oO Q4 c5
def a0I:=oD c5 Q4
def a1n:=oD f2 Q4
def a1s:=oO Q4 h8
def C9:=oD x5 Q4
def a6y:=oD i7 d9
def a40:=oO i7 e5
def L9:=oO i7 g7
def a0L:=oA i7 e6
def a0N:=oD i7 d6
def a4A:=oO i7 f3
def a6z:=oA i7 f4
def a33:=oD f6 i7
def a0P:=oA i7 f8
def a0T:=oD i7 i0
def a7t:=oD i7 B3
def a0J:=oO Q5 c5
def a0K:=oD c5 Q5
def a3t:=oO Q5 c9
def a3w:=oO Q5 g8
def N5:=oD k9 e5
def a2q:=oD k9 g7
def a6B:=oO k9 g6
def a0O:=oO k9 d4
def a0M:=oO k9 d5
def a4B:=oD k9 f3
def a6C:=oO k9 f5
def a32:=oA k9 f6
def a0U:=oO k9 f7
def a0Q:=oO k9 h9
def a2d:=oD e9 Q6
def a2i:=oO Q6 h8
def D3:=oD x6 Q6
def a6E:=oD l0 e4
def a3e:=oO l0 d8
def L1:=oO l0 g5
def a4C:=oO l0 f3
def a6F:=oA l0 f4
def a35:=oD f6 l0
def a0R:=oA l0 g0
def a0V:=oD l0 i4
def a7F:=oD l0 B4
def a4c:=oO Q7 d1
def a4e:=oO Q7 g8
def M3:=oD l4 d8
def a1C:=oD l4 g5
def a6H:=oO l4 g4
def a4D:=oD l4 f3
def a6I:=oO l4 f5
def a34:=oA l4 f6
def a0W:=oO l4 f9
def a0S:=oO l4 i3
def a4Q:=oO Q8 d1
def a4U:=oO Q8 c9
def a7J:=oO Q8 E1
def a7l:=oD E3 y2
def a2U:=oD e9 Q9
def a2Y:=oD f2 Q9
def a1l:=oD E7 g7
def a1o:=oA E7 f6
def a1m:=oO B7 d3
def a1p:=oO B7 h7
def a8a:=oO w9 c7
def O6:=oO w9 d7
def a6R:=oD e7 w9
def a6S:=oD e8 w9
def a6T:=oD e6 w9
def O7:=oO w9 f3
def L8:=oO w9 f7
def L0:=oO w9 f9
def a1q:=oA x7 g0
def a1t:=oO R6 i4
def a6U:=oD e7 y3
def a1r:=oO y3 i3
def a6V:=oA y4 e7
def a5D:=oO E8 d7
def a6W:=oD e7 E8
def a5H:=oO E8 e5
def a31:=oO E8 d5
def P5:=oO w0 c9
def a3v:=oO G8 e5
def a3y:=oO G8 f3
def a3F:=oO q3 c9
def a3D:=oO q3 e5
def a3L:=oO q3 f3
def a3H:=oO q3 g8
def a1H:=oO x8 g6
def a1K:=oO x8 f5
def a1G:=oD f2 B8
def a1L:=oO B8 h8
def a1M:=oO y5 f9
def P0:=oD x9 e3
def a6X:=oD x9 d1
def a6Z:=oD x9 c9
def a70:=oD x9 d4
def P1:=oA x9 f4
def M2:=oA x9 f8
def L4:=oA x9 g0
def D0:=oD x9 R6
def a1N:=oO y6 i4
def a1J:=oO R9 i3
def D2:=oO R9 w9
def a5P:=oO E9 e3
def a6Y:=oO E9 d1
def a5T:=oO E9 d9
def a3d:=oO E9 d6
def a8b:=oO a83 b0
def a3f:=oD G6 d9
def a3i:=oA G6 f4
def a3O:=oA q6 e8
def a3Q:=oD q6 d9
def a3S:=oA q6 f4
def a3W:=oD q6 g9
def O9:=oO m6 d9
def a20:=oA m6 f2
def a22:=oD m6 g7
def a5L:=oD f4 m6
def a24:=oA m6 f6
def a28:=oD m6 h8
def a58:=oD m7 d9
def a78:=oO m7 e5
def a23:=oO m7 d3
def a21:=oO m7 g6
def a79:=oO m7 f3
def a5K:=oA m7 f4
def a29:=oO m7 f5
def a25:=oO m7 h7
def a4Z:=oD e0 S6
def a54:=oO S6 g9
def D7:=oD x9 S6
def a75:=oD m8 d8
def a7a:=oD m8 g4
def a5N:=oD f4 m8
def a2W:=oO m8 f7
def a7b:=oA m8 f8
def a26:=oA m8 g0
def a2a:=oD m8 i4
def D6:=oD m8 y3
def a2v:=oO S7 h9
def a73:=oO m9 d8
def a7c:=oO m9 f3
def a5M:=oA m9 f4
def a2X:=oD m9 f7
def a2b:=oO m9 f9
def a27:=oO m9 i3
def a3c:=oO S8 d4
def a7R:=oD F2 y7
def a5C:=oD e0 S9
def a5G:=oD e8 S9
def a3C:=oA q2 e8
def a3E:=oD q2 d9
def a3G:=oA q2 f4
def a3K:=oD q2 g9
def a3u:=oD e8 z6
def a3z:=oO z6 g9
def a71:=oD i8 d9
def a4Y:=oO i8 e5
def a1O:=oA i8 f2
def a1Q:=oD i8 g7
def a5y:=oO i8 f3
def a72:=oA i8 f4
def a1S:=oA i8 f6
def a1W:=oD i8 h8
def O5:=oD l9 e5
def a1R:=oO l9 d3
def a1P:=oO l9 g6
def a5z:=oD l9 f3
def a1X:=oO l9 f5
def a1T:=oO l9 h7
def a2j:=oO S2 i0
def D4:=oD x9 S2
def a5A:=oO m0 f3
def a74:=oA m0 f4
def a39:=oD f8 m0
def a1U:=oA m0 g0
def a1Y:=oD m0 i4
def D9:=oD m0 y3
def a59:=oO S3 d0
def a5c:=oO S3 g8
def a76:=oO m5 g5
def a5B:=oD m5 f3
def a77:=oO m5 f7
def a38:=oA m5 f8
def a1Z:=oO m5 f9
def a1V:=oO m5 i3
def a5O:=oO S4 d0
def a5S:=oO S4 c9
def a7Q:=oO S4 E8
def a30:=oD e6 S5
def a3R:=oO q7 c9
def a3P:=oO q7 e5
def a3X:=oO q7 f3
def a3T:=oO q7 g8
def a3g:=oO z3 c9
def a3j:=oO z3 g8
def a7o:=oD e6 w4
def O8:=oO w4 f5
def N8:=oO w4 f7
def M6:=oO w4 f9
def a3k:=oA U4 g0
def a3n:=oO U5 i4
def a7p:=oD e9 z4
def a3l:=oO z4 i3
def a7q:=oA z5 e9
def a5J:=oO G7 g6
def a4L:=oO G7 d5
def a3A:=oO U8 f9
def a7v:=oD y1 d4
def P2:=oA y1 f6
def O4:=oA y1 f8
def N4:=oA y1 g0
def a82:=oD y1 w4
def a7s:=oD y1 U5
def a3B:=oO z8 i4
def a3x:=oO U9 i3
def a7u:=oO U9 w4
def a5V:=oO G9 g7
def a4X:=oO G9 d6
def a55:=oO V6 h8
def D8:=oD y1 V6
def a7y:=oD q8 g4
def a5R:=oD f6 q8
def a4G:=oO q8 f7
def a7A:=oA q8 f8
def a3U:=oA q8 g0
def a3Y:=oD q8 i4
def a7G:=oD q8 z4
def a4f:=oO V7 h9
def a7w:=oO q9 g4
def a7B:=oO q9 f5
def a5Q:=oA q9 f6
def a4H:=oD q9 f7
def a3Z:=oO q9 f9
def a3V:=oO q9 i3
def a4W:=oO V8 d4
def a7L:=oO V8 G7
def a7T:=oD H2 z9
def a5I:=oD f2 V9
def a47:=oO V2 i0
def a7E:=oD y1 V2
def a5E:=oO q4 f5
def a7x:=oA q4 f6
def a4T:=oD f8 q4
def a3I:=oA q4 g0
def a3M:=oD q4 i4
def E0:=oD q4 z4
def a5d:=oO V3 h7
def a5F:=oD q5 f5
def a7z:=oO q5 f7
def a4S:=oA q5 f8
def a3N:=oO q5 f9
def a3J:=oO q5 i3
def a5U:=oO V4 d3
def a7S:=oO V4 G7
def a7M:=oD H0 z9
def a4K:=oD e6 V5
def a2e:=oA B9 f6
def a2f:=oO C0 h7
def a2g:=oA x2 f8
def a2h:=oO y8 h9
def a7d:=oA y9 e8
def a61:=oO F4 d7
def a65:=oO F4 d8
def a7e:=oD e8 F4
def a4g:=oO H6 f3
def a4p:=oO r5 f3
def a4l:=oO r5 g8
def a5e:=oO C3 f3
def a5n:=oO p3 f3
def a5j:=oO p3 g8
def a2w:=oO y0 f5
def a2x:=oO C1 h8
def a2y:=oO z0 f7
def a2z:=oO z1 i0
def a6d:=oO F5 e3
def a6h:=oO F5 e4
def a7f:=oO F5 c9
def a8c:=oO a84 b0
def a42:=oA H4 f4
def a4s:=oA r8 f4
def a4w:=oD r8 g9
def a50:=oA Y1 f4
def a5q:=oA p6 f4
def a5u:=oD p6 g9
def a69:=oD f4 n7
def a2I:=oA n7 f6
def a2M:=oD n7 h8
def a7i:=oO n8 f3
def a68:=oA n8 f4
def a2N:=oO n8 f5
def a2J:=oO n8 h7
def a6b:=oD f4 n9
def a2K:=oA n9 f8
def a2O:=oD n9 i0
def a7j:=oO o0 f3
def a6a:=oA o0 f4
def a2P:=oO o0 f7
def a2L:=oO o0 h9
def a7m:=oO T6 F4
def a7X:=oD F8 z2
def a60:=oD e0 T7
def a64:=oD e7 T7
def a4k:=oA r0 f4
def a4o:=oD r0 g9
def a4h:=oO A3 g9
def a5i:=oA p0 f4
def a5m:=oD p0 g9
def a5f:=oO A8 g9
def a5W:=oO n0 f3
def a7g:=oA n0 f4
def a2A:=oA n0 f6
def a2E:=oD n0 h8
def a5X:=oD n4 f3
def a2F:=oO n4 f5
def a2B:=oO n4 h7
def a5Y:=oO n5 f3
def a7h:=oA n5 f4
def a2C:=oA n5 f8
def a2G:=oD n5 i0
def a5Z:=oD n6 f3
def a2H:=oO n6 f7
def a2D:=oO n6 h9
def a6c:=oO T4 d0
def a6g:=oO T4 d1
def a7W:=oO T4 F4
def a7n:=oD F6 z2
def a4x:=oO r9 f3
def a4t:=oO r9 g8
def a43:=oO A0 g8
def a5v:=oO p7 f3
def a5r:=oO p7 g8
def a51:=oO A6 g8
def a44:=oA W0 f8
def a45:=oO A1 h9
def a7C:=oA A2 f2
def a67:=oO H5 g4
def a5g:=oO I5 f5
def a5p:=oO p5 f5
def a5l:=oO p5 h7
def a4i:=oO W4 f7
def a4j:=oO A4 i0
def a6j:=oO H7 g5
def a52:=oA Y2 f6
def a5s:=oA p8 f6
def a5w:=oD p8 h8
def a6f:=oD f6 s0
def a4u:=oA s0 f8
def a4y:=oD s0 i0
def a7I:=oO s1 f5
def a6e:=oA s1 f6
def a4z:=oO s1 f7
def a4v:=oO s1 h9
def a7Z:=oD I0 A5
def a66:=oD e9 X0
def a5k:=oA p4 f6
def a5o:=oD p4 h8
def a5h:=oO C4 h8
def a62:=oO r6 f5
def a7H:=oA r6 f6
def a4m:=oA r6 f8
def a4q:=oD r6 i0
def a63:=oD r7 f5
def a4r:=oO r7 f7
def a4n:=oO r7 h9
def a6i:=oO W7 d2
def a7Y:=oO W7 H5
def a5x:=oO p9 f5
def a5t:=oO p9 h7
def a53:=oO C2 h7
def a7N:=oA A7 e6
def a7O:=oD e6 I4
def a7P:=oO I6 d4
def a7U:=oO Y9 I4
def a81:=oD I9 A9
def a80:=oO Y7 I4
def a7V:=oD I7 A9
def P3:=oA w6 c6
def P4:=oA w6 c5
def b0_T : Nat := 0xfffe8000fffe8000fffe8000fffe8000
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,1,17)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,13),(0,11),(0,7),(0,10),(0,6)],0x5e8000005e8000005e8000005e80000000000000000000000000000000000005fe800005fe800005fe800005fe80000000000000000000000000000000000000be800000be800000be800000be8000000000000000000000000000000000000bfe80000bfe80000bfe80000bfe8000000000000000000000000000000000002ffe80002ffe80002ffe80002ffe8000000000000000000000000000000000007ffe00007ffe00007ffe00007ffe000000000000000000000000000000000000017e8000017e8000017e8000017e8000000000000000000000000000000000000016800000168000001680000016800000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028000))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [75]
def b0_P : List Nat := []
noncomputable def b0_D7 : List StD := ([
([c0,b0,c6,c5,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D6 : List StD := ([
([g8,c0,b0,c6,c5,a0],0x1000000000000000),
([h7,c0,b0,c6,c5,a0],0x1000000000000000),
([h9,c0,b0,c6,c5,a0],0x1000000000000000),
([i3,c0,b0,c6,c5,a0],0x1000000000000000),
([e5,c0,b0,c6,c5,a0],0x1000000000000000),
([g6,c0,b0,c6,c5,a0],0x1000000000000000),
([d5,c0,b0,c6,c5,a0],0x1000000000000000),
([i4,c0,b0,c6,c5,a0],0x1000000000000000),
([d8,c0,b0,c6,c5,a0],0x1000000000000000),
([g4,c0,b0,c6,c5,a0],0x1000000000000000),
([d6,c0,b0,c6,c5,a0],0x1000000000000000),
([i0,c0,b0,c6,c5,a0],0x1000000000000000),
([d7,c0,b0,c6,c5,a0],0x1000000000000000),
([g5,c0,b0,c6,c5,a0],0x1000000000000000),
([g7,c0,b0,c6,c5,a0],0x1000000000000000),
([h8,c0,b0,c6,c5,a0],0x1000000000000000),
([e3,c0,b0,c6,c5,a0],0x1000000000000000),
([e4,c0,b0,c6,c5,a0],0x1000000000000000),
([d9,c0,b0,c6,c5,a0],0x1000000000000000),
([g9,c0,b0,c6,c5,a0],0x1000000000000000),
([d0,c0,b0,c6,c5,a0],0x1000000000000000),
([d1,c0,b0,c6,c5,a0],0x1000000000000000),
([c9,c0,b0,c6,c5,a0],0x1000000000000000),
([f3,c0,b0,c6,c5,a0],0x1000000000000000),
([c0,d2,b0,c6,c5,a0],0x1000000000000000),
([c0,d3,b0,c6,c5,a0],0x1000000000000000),
([c0,f5,b0,c6,c5,a0],0x1000000000000000),
([c0,b0,e0,c6,c5,a0],0x1000000000000000),
([c0,b0,d4,c6,c5,a0],0x1000000000000000),
([c0,b0,f7,c6,c5,a0],0x1000000000000000),
([c0,b0,c6,e7,c5,a0],0x1000000000000000),
([c0,b0,c6,e9,c5,a0],0x1000000000000000),
([c0,b0,c6,f9,c5,a0],0x1000000000000000),
([c0,b0,c6,c5,e8,a0],0x1000000000000000),
([c0,b0,c6,c5,f2,a0],0x1000000000000000),
([c0,b0,c6,c5,e6,a0],0x1000000000000000),
([c0,b0,c6,c5,a0,f4],0x1000000000000000),
([c0,b0,c6,c5,a0,f6],0x1000000000000000),
([c0,b0,c6,c5,a0,f8],0x1000000000000000),
([c0,b0,c6,c5,a0,g0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([i3,i4,c0,b0,c6],0x10000000000),
([h9,i0,c0,b0,c5],0x10000000000),
([h7,h8,c0,c6,c5],0x10000000000),
([g8,g9,b0,c6,c5],0x10000000000),
([d5,d6,c0,b0,a0],0x10000000000),
([e5,d9,b0,c6,a0],0x10000000000),
([t9,c0,b0,c6,a0],0x10000000000),
([u7,c0,b0,c6,a0],0x10000000000),
([v3,c0,b0,c6,a0],0x10000000000),
([v0,c0,b0,c6,a0],0x10000000000),
([u4,c0,b0,c6,a0],0x10000000000),
([t0,c0,b0,c6,a0],0x10000000000),
([c0,m9,b0,c6,a0],0x10000000000),
([c0,l8,b0,c6,a0],0x10000000000),
([c0,b0,q9,c6,a0],0x10000000000),
([c0,b0,l4,c6,a0],0x10000000000),
([c0,b0,c6,q5,a0],0x10000000000),
([c0,b0,c6,m5,a0],0x10000000000),
([c0,b0,c6,j2,a0],0x10000000000),
([c0,b0,c6,o9,a0],0x10000000000),
([c0,b0,c6,k2,a0],0x10000000000),
([d8,e4,b0,c5,a0],0x10000000000),
([v6,c0,b0,c5,a0],0x10000000000),
([t8,c0,b0,c5,a0],0x10000000000),
([u6,c0,b0,c5,a0],0x10000000000),
([v9,c0,b0,c5,a0],0x10000000000),
([u3,c0,b0,c5,a0],0x10000000000),
([s9,c0,b0,c5,a0],0x10000000000),
([o0,c0,b0,c5,a0],0x10000000000),
([c0,l6,b0,c5,a0],0x10000000000),
([c0,s1,b0,c5,a0],0x10000000000),
([c0,b0,k9,c5,a0],0x10000000000),
([c0,b0,r7,c5,a0],0x10000000000),
([c0,b0,n6,c5,a0],0x10000000000),
([c0,b0,o6,c5,a0],0x10000000000),
([c0,b0,j6,c5,a0],0x10000000000),
([d7,e3,c6,c5,a0],0x10000000000),
([v5,c0,c6,c5,a0],0x10000000000),
([u9,c0,c6,c5,a0],0x10000000000),
([t7,c0,c6,c5,a0],0x10000000000),
([v2,c0,c6,c5,a0],0x10000000000),
([v8,c0,c6,c5,a0],0x10000000000),
([s8,c0,c6,c5,a0],0x10000000000),
([n8,c0,c6,c5,a0],0x10000000000),
([m7,c0,c6,c5,a0],0x10000000000),
([c0,b0,k8,c5,a0],0x10000000000),
([c0,p9,c6,c5,a0],0x10000000000),
([c0,l9,c6,c5,a0],0x10000000000),
([c0,p5,c6,c5,a0],0x10000000000),
([c0,n4,c6,c5,a0],0x10000000000),
([c0,j1,c6,c5,a0],0x10000000000),
([c0,k1,c6,c5,a0],0x10000000000),
([v4,b0,c6,c5,a0],0x10000000000),
([u8,b0,c6,c5,a0],0x10000000000),
([u2,b0,c6,c5,a0],0x10000000000),
([u5,b0,c6,c5,a0],0x10000000000),
([v1,b0,c6,c5,a0],0x10000000000),
([v7,b0,c6,c5,a0],0x10000000000),
([r9,b0,c6,c5,a0],0x10000000000),
([q7,b0,c6,c5,a0],0x10000000000),
([c0,k7,c6,c5,a0],0x10000000000),
([p7,b0,c6,c5,a0],0x10000000000),
([q3,b0,c6,c5,a0],0x10000000000),
([p3,b0,c6,c5,a0],0x10000000000),
([r5,b0,c6,c5,a0],0x10000000000),
([j5,b0,c6,c5,a0],0x10000000000),
([k0,b0,c6,c5,a0],0x10000000000),
([k6,b0,c6,c5,a0],0x10000000000),
([r0,b0,c6,c5,a0],0x10000000000),
([p0,b0,c6,c5,a0],0x10000000000),
([q2,b0,c6,c5,a0],0x10000000000),
([p6,b0,c6,c5,a0],0x10000000000),
([q6,b0,c6,c5,a0],0x10000000000),
([r8,b0,c6,c5,a0],0x10000000000),
([c0,n0,c6,c5,a0],0x10000000000),
([c0,p4,c6,c5,a0],0x10000000000),
([c0,i8,c6,c5,a0],0x10000000000),
([c0,p8,c6,c5,a0],0x10000000000),
([c0,m6,c6,c5,a0],0x10000000000),
([c0,n7,c6,c5,a0],0x10000000000),
([b0,j3,c6,c5,a0],0x10000000000),
([c0,i9,c6,c5,a0],0x10000000000),
([d0,e0,c6,c5,a0],0x10000000000),
([c0,b0,n5,c5,a0],0x10000000000),
([c0,b0,r6,c5,a0],0x10000000000),
([c0,b0,i7,c5,a0],0x10000000000),
([c0,b0,s0,c5,a0],0x10000000000),
([c0,b0,l5,c5,a0],0x10000000000),
([c0,b0,n9,c5,a0],0x10000000000),
([b0,c6,j7,c5,a0],0x10000000000),
([c0,b0,o5,c5,a0],0x10000000000),
([d1,b0,e7,c5,a0],0x10000000000),
([c0,c6,j8,c5,a0],0x10000000000),
([c0,b0,j4,c5,a0],0x10000000000),
([c0,d2,e9,c5,a0],0x10000000000),
([c0,b0,c6,m0,a0],0x10000000000),
([c0,b0,c6,q4,a0],0x10000000000),
([c0,b0,c6,l0,a0],0x10000000000),
([c0,b0,c6,q8,a0],0x10000000000),
([c0,b0,c6,l7,a0],0x10000000000),
([c0,b0,c6,m8,a0],0x10000000000),
([b0,c6,c5,k3,a0],0x10000000000),
([c0,b0,c6,j0,a0],0x10000000000),
([c9,b0,c6,e8,a0],0x10000000000),
([c0,c6,c5,k4,a0],0x10000000000),
([c0,b0,c6,o8,a0],0x10000000000),
([c0,d3,c6,f2,a0],0x10000000000),
([c0,b0,c5,k5,a0],0x10000000000),
([c0,b0,c6,j9,a0],0x10000000000),
([c0,b0,d4,e6,a0],0x10000000000),
([f3,b0,c6,c5,f4],0x10000000000),
([c0,f5,c6,c5,f6],0x10000000000),
([c0,b0,f7,c5,f8],0x10000000000),
([c0,b0,c6,f9,g0],0x10000000000),
([i3,i4,c0,b0,c6,c5],0x1000000000000000),
([h9,i0,c0,b0,c6,c5],0x1000000000000000),
([h7,h8,c0,b0,c6,c5],0x1000000000000000),
([g8,g9,c0,b0,c6,c5],0x1000000000000000),
([g9,f3,c0,b0,c6,c5],0x1000000000000000),
([h8,c0,f5,b0,c6,c5],0x1000000000000000),
([i0,c0,b0,f7,c6,c5],0x1000000000000000),
([i4,c0,b0,c6,f9,c5],0x1000000000000000),
([i3,i4,c0,b0,c6,a0],0x1000000000000000),
([e5,i4,c0,b0,c6,a0],0x1000000000000000),
([g6,i4,c0,b0,c6,a0],0x1000000000000000),
([d5,i4,c0,b0,c6,a0],0x1000000000000000),
([i3,d6,c0,b0,c6,a0],0x1000000000000000),
([e5,d6,c0,b0,c6,a0],0x1000000000000000),
([g6,d6,c0,b0,c6,a0],0x1000000000000000),
([d5,d6,c0,b0,c6,a0],0x1000000000000000),
([i3,g7,c0,b0,c6,a0],0x1000000000000000),
([e5,g7,c0,b0,c6,a0],0x1000000000000000),
([g6,g7,c0,b0,c6,a0],0x1000000000000000),
([d5,g7,c0,b0,c6,a0],0x1000000000000000),
([i3,d9,c0,b0,c6,a0],0x1000000000000000),
([e5,d9,c0,b0,c6,a0],0x1000000000000000),
([g6,d9,c0,b0,c6,a0],0x1000000000000000),
([d5,d9,c0,b0,c6,a0],0x1000000000000000),
([i4,c9,c0,b0,c6,a0],0x1000000000000000),
([d6,c9,c0,b0,c6,a0],0x1000000000000000),
([g7,c9,c0,b0,c6,a0],0x1000000000000000),
([d9,c9,c0,b0,c6,a0],0x1000000000000000),
([t0,f3,c0,b0,c6,a0],0x1000000000000000),
([e4,c0,m9,b0,c6,a0],0x1000000000000000),
([e3,c0,l8,b0,c6,a0],0x1000000000000000),
([i4,c0,d3,b0,c6,a0],0x1000000000000000),
([d6,c0,d3,b0,c6,a0],0x1000000000000000),
([g7,c0,d3,b0,c6,a0],0x1000000000000000),
([d9,c0,d3,b0,c6,a0],0x1000000000000000),
([u4,c0,f5,b0,c6,a0],0x1000000000000000),
([g5,c0,b0,q9,c6,a0],0x1000000000000000),
([d7,c0,b0,l4,c6,a0],0x1000000000000000),
([i4,c0,b0,d4,c6,a0],0x1000000000000000),
([d6,c0,b0,d4,c6,a0],0x1000000000000000),
([g7,c0,b0,d4,c6,a0],0x1000000000000000),
([d9,c0,b0,d4,c6,a0],0x1000000000000000),
([v0,c0,b0,f7,c6,a0],0x1000000000000000),
([g4,c0,b0,c6,q5,a0],0x1000000000000000),
([d8,c0,b0,c6,m5,a0],0x1000000000000000),
([i3,c0,b0,c6,f9,a0],0x1000000000000000),
([e5,c0,b0,c6,f9,a0],0x1000000000000000),
([g6,c0,b0,c6,f9,a0],0x1000000000000000),
([d5,c0,b0,c6,f9,a0],0x1000000000000000),
([c9,c0,b0,c6,f9,a0],0x1000000000000000),
([c0,d3,b0,c6,f9,a0],0x1000000000000000),
([c0,b0,d4,c6,f9,a0],0x1000000000000000),
([h9,d5,c0,b0,c5,a0],0x1000000000000000),
([d5,d8,c0,b0,c5,a0],0x1000000000000000),
([d5,g4,c0,b0,c5,a0],0x1000000000000000),
([d5,d6,c0,b0,c5,a0],0x1000000000000000),
([h9,i0,c0,b0,c5,a0],0x1000000000000000),
([d8,i0,c0,b0,c5,a0],0x1000000000000000),
([g4,i0,c0,b0,c5,a0],0x1000000000000000),
([d6,i0,c0,b0,c5,a0],0x1000000000000000),
([h9,g5,c0,b0,c5,a0],0x1000000000000000),
([d8,g5,c0,b0,c5,a0],0x1000000000000000),
([g4,g5,c0,b0,c5,a0],0x1000000000000000),
([d6,g5,c0,b0,c5,a0],0x1000000000000000),
([h9,e4,c0,b0,c5,a0],0x1000000000000000),
([d8,e4,c0,b0,c5,a0],0x1000000000000000),
([g4,e4,c0,b0,c5,a0],0x1000000000000000),
([d6,e4,c0,b0,c5,a0],0x1000000000000000),
([d5,d1,c0,b0,c5,a0],0x1000000000000000),
([i0,d1,c0,b0,c5,a0],0x1000000000000000),
([g5,d1,c0,b0,c5,a0],0x1000000000000000),
([e4,d1,c0,b0,c5,a0],0x1000000000000000),
([d9,o0,c0,b0,c5,a0],0x1000000000000000),
([s9,f3,c0,b0,c5,a0],0x1000000000000000),
([e3,c0,l6,b0,c5,a0],0x1000000000000000),
([d5,c0,d2,b0,c5,a0],0x1000000000000000),
([i0,c0,d2,b0,c5,a0],0x1000000000000000),
([g5,c0,d2,b0,c5,a0],0x1000000000000000),
([e4,c0,d2,b0,c5,a0],0x1000000000000000),
([g7,c0,s1,b0,c5,a0],0x1000000000000000),
([u3,c0,f5,b0,c5,a0],0x1000000000000000),
([d7,c0,b0,k9,c5,a0],0x1000000000000000),
([d5,c0,b0,d4,c5,a0],0x1000000000000000),
([i0,c0,b0,d4,c5,a0],0x1000000000000000),
([g5,c0,b0,d4,c5,a0],0x1000000000000000),
([e4,c0,b0,d4,c5,a0],0x1000000000000000),
([g6,c0,b0,r7,c5,a0],0x1000000000000000),
([e5,c0,b0,n6,c5,a0],0x1000000000000000),
([h9,c0,b0,f7,c5,a0],0x1000000000000000),
([d8,c0,b0,f7,c5,a0],0x1000000000000000),
([g4,c0,b0,f7,c5,a0],0x1000000000000000),
([d6,c0,b0,f7,c5,a0],0x1000000000000000),
([d1,c0,b0,f7,c5,a0],0x1000000000000000),
([c0,d2,b0,f7,c5,a0],0x1000000000000000),
([c0,b0,d4,f7,c5,a0],0x1000000000000000),
([h7,g6,c0,c6,c5,a0],0x1000000000000000),
([h7,g4,c0,c6,c5,a0],0x1000000000000000),
([g6,d7,c0,c6,c5,a0],0x1000000000000000),
([g4,d7,c0,c6,c5,a0],0x1000000000000000),
([g6,g5,c0,c6,c5,a0],0x1000000000000000),
([g4,g5,c0,c6,c5,a0],0x1000000000000000),
([g6,g7,c0,c6,c5,a0],0x1000000000000000),
([g4,g7,c0,c6,c5,a0],0x1000000000000000),
([h7,h8,c0,c6,c5,a0],0x1000000000000000),
([d7,h8,c0,c6,c5,a0],0x1000000000000000),
([g5,h8,c0,c6,c5,a0],0x1000000000000000),
([g7,h8,c0,c6,c5,a0],0x1000000000000000),
([h7,e3,c0,c6,c5,a0],0x1000000000000000),
([d7,e3,c0,c6,c5,a0],0x1000000000000000),
([g5,e3,c0,c6,c5,a0],0x1000000000000000),
([g7,e3,c0,c6,c5,a0],0x1000000000000000),
([g6,d0,c0,c6,c5,a0],0x1000000000000000),
([g4,d0,c0,c6,c5,a0],0x1000000000000000),
([h8,d0,c0,c6,c5,a0],0x1000000000000000),
([e3,d0,c0,c6,c5,a0],0x1000000000000000),
([d9,n8,c0,c6,c5,a0],0x1000000000000000),
([e4,m7,c0,c6,c5,a0],0x1000000000000000),
([s8,f3,c0,c6,c5,a0],0x1000000000000000),
([g6,c0,d2,c6,c5,a0],0x1000000000000000),
([g4,c0,d2,c6,c5,a0],0x1000000000000000),
([h8,c0,d2,c6,c5,a0],0x1000000000000000),
([e3,c0,d2,c6,c5,a0],0x1000000000000000),
([d6,c0,p9,c6,c5,a0],0x1000000000000000),
([d8,c0,l9,c6,c5,a0],0x1000000000000000),
([g6,c0,d3,c6,c5,a0],0x1000000000000000),
([g4,c0,d3,c6,c5,a0],0x1000000000000000),
([h8,c0,d3,c6,c5,a0],0x1000000000000000),
([e3,c0,d3,c6,c5,a0],0x1000000000000000),
([d5,c0,p5,c6,c5,a0],0x1000000000000000),
([e5,c0,n4,c6,c5,a0],0x1000000000000000),
([h7,c0,f5,c6,c5,a0],0x1000000000000000),
([d7,c0,f5,c6,c5,a0],0x1000000000000000),
([g5,c0,f5,c6,c5,a0],0x1000000000000000),
([g7,c0,f5,c6,c5,a0],0x1000000000000000),
([d0,c0,f5,c6,c5,a0],0x1000000000000000),
([c0,d2,f5,c6,c5,a0],0x1000000000000000),
([c0,d3,f5,c6,c5,a0],0x1000000000000000),
([g8,e5,b0,c6,c5,a0],0x1000000000000000),
([g8,d8,b0,c6,c5,a0],0x1000000000000000),
([g8,d7,b0,c6,c5,a0],0x1000000000000000),
([e5,e3,b0,c6,c5,a0],0x1000000000000000),
([d8,e3,b0,c6,c5,a0],0x1000000000000000),
([d7,e3,b0,c6,c5,a0],0x1000000000000000),
([e5,e4,b0,c6,c5,a0],0x1000000000000000),
([d8,e4,b0,c6,c5,a0],0x1000000000000000),
([d7,e4,b0,c6,c5,a0],0x1000000000000000),
([e5,d9,b0,c6,c5,a0],0x1000000000000000),
([d8,d9,b0,c6,c5,a0],0x1000000000000000),
([d7,d9,b0,c6,c5,a0],0x1000000000000000),
([g8,g9,b0,c6,c5,a0],0x1000000000000000),
([e3,g9,b0,c6,c5,a0],0x1000000000000000),
([e4,g9,b0,c6,c5,a0],0x1000000000000000),
([d9,g9,b0,c6,c5,a0],0x1000000000000000),
([e5,d0,b0,c6,c5,a0],0x1000000000000000),
([d8,d0,b0,c6,c5,a0],0x1000000000000000),
([d7,d0,b0,c6,c5,a0],0x1000000000000000),
([g9,d0,b0,c6,c5,a0],0x1000000000000000),
([g7,r9,b0,c6,c5,a0],0x1000000000000000),
([g5,q7,b0,c6,c5,a0],0x1000000000000000),
([e5,d1,b0,c6,c5,a0],0x1000000000000000),
([d8,d1,b0,c6,c5,a0],0x1000000000000000),
([d7,d1,b0,c6,c5,a0],0x1000000000000000),
([g9,d1,b0,c6,c5,a0],0x1000000000000000),
([d6,p7,b0,c6,c5,a0],0x1000000000000000),
([g4,q3,b0,c6,c5,a0],0x1000000000000000),
([e5,c9,b0,c6,c5,a0],0x1000000000000000),
([d8,c9,b0,c6,c5,a0],0x1000000000000000),
([d7,c9,b0,c6,c5,a0],0x1000000000000000),
([g9,c9,b0,c6,c5,a0],0x1000000000000000),
([d5,p3,b0,c6,c5,a0],0x1000000000000000),
([g6,r5,b0,c6,c5,a0],0x1000000000000000),
([g8,f3,b0,c6,c5,a0],0x1000000000000000),
([e3,f3,b0,c6,c5,a0],0x1000000000000000),
([e4,f3,b0,c6,c5,a0],0x1000000000000000),
([d9,f3,b0,c6,c5,a0],0x1000000000000000),
([d0,f3,b0,c6,c5,a0],0x1000000000000000),
([d1,f3,b0,c6,c5,a0],0x1000000000000000),
([c9,f3,b0,c6,c5,a0],0x1000000000000000),
([T5,c0,b0,c6,c5,a0],0x1000000000000000),
([W8,c0,b0,c6,c5,a0],0x1000000000000000),
([Y8,c0,b0,c6,c5,a0],0x1000000000000000),
([S5,c0,b0,c6,c5,a0],0x1000000000000000),
([V5,c0,b0,c6,c5,a0],0x1000000000000000),
([Z0,c0,b0,c6,c5,a0],0x1000000000000000),
([Q9,c0,b0,c6,c5,a0],0x1000000000000000),
([V9,c0,b0,c6,c5,a0],0x1000000000000000),
([X0,c0,b0,c6,c5,a0],0x1000000000000000),
([R5,c0,b0,c6,c5,a0],0x1000000000000000),
([S9,c0,b0,c6,c5,a0],0x1000000000000000),
([T7,c0,b0,c6,c5,a0],0x1000000000000000),
([E1,c0,b0,c6,c5,a0],0x1000000000000000),
([E8,c0,b0,c6,c5,a0],0x1000000000000000),
([F4,c0,b0,c6,c5,a0],0x1000000000000000),
([g8,c0,b0,c6,c5,a0],0x1000000000000000),
([G7,c0,b0,c6,c5,a0],0x1000000000000000),
([H5,c0,b0,c6,c5,a0],0x1000000000000000),
([h7,c0,b0,c6,c5,a0],0x1000000000000000),
([Q3,c0,b0,c6,c5,a0],0x1000000000000000),
([I4,c0,b0,c6,c5,a0],0x1000000000000000),
([h9,c0,b0,c6,c5,a0],0x1000000000000000),
([S1,c0,b0,c6,c5,a0],0x1000000000000000),
([V1,c0,b0,c6,c5,a0],0x1000000000000000),
([i3,c0,b0,c6,c5,a0],0x1000000000000000),
([T3,c0,b0,c6,c5,a0],0x1000000000000000),
([W6,c0,b0,c6,c5,a0],0x1000000000000000),
([Y6,c0,b0,c6,c5,a0],0x1000000000000000),
([S3,c0,b0,c6,c5,a0],0x1000000000000000),
([V3,c0,b0,c6,c5,a0],0x1000000000000000),
([I6,c0,b0,c6,c5,a0],0x1000000000000000),
([Q7,c0,b0,c6,c5,a0],0x1000000000000000),
([V7,c0,b0,c6,c5,a0],0x1000000000000000),
([H7,c0,b0,c6,c5,a0],0x1000000000000000),
([R3,c0,b0,c6,c5,a0],0x1000000000000000),
([S7,c0,b0,c6,c5,a0],0x1000000000000000),
([F5,c0,b0,c6,c5,a0],0x1000000000000000),
([P7,c0,b0,c6,c5,a0],0x1000000000000000),
([R6,c0,b0,c6,c5,a0],0x1000000000000000),
([T4,c0,b0,c6,c5,a0],0x1000000000000000),
([e5,c0,b0,c6,c5,a0],0x1000000000000000),
([v4,c0,b0,c6,c5,a0],0x1000000000000000),
([U5,c0,b0,c6,c5,a0],0x1000000000000000),
([W7,c0,b0,c6,c5,a0],0x1000000000000000),
([g6,c0,b0,c6,c5,a0],0x1000000000000000),
([v5,c0,b0,c6,c5,a0],0x1000000000000000),
([B6,c0,b0,c6,c5,a0],0x1000000000000000),
([Y7,c0,b0,c6,c5,a0],0x1000000000000000),
([d5,c0,b0,c6,c5,a0],0x1000000000000000),
([v6,c0,b0,c6,c5,a0],0x1000000000000000),
([y6,c0,b0,c6,c5,a0],0x1000000000000000),
([z8,c0,b0,c6,c5,a0],0x1000000000000000),
([i4,c0,b0,c6,c5,a0],0x1000000000000000),
([t9,c0,b0,c6,c5,a0],0x1000000000000000),
([u7,c0,b0,c6,c5,a0],0x1000000000000000),
([v3,c0,b0,c6,c5,a0],0x1000000000000000),
([Q5,c0,b0,c6,c5,a0],0x1000000000000000),
([U9,c0,b0,c6,c5,a0],0x1000000000000000),
([G9,c0,b0,c6,c5,a0],0x1000000000000000),
([R1,c0,b0,c6,c5,a0],0x1000000000000000),
([R9,c0,b0,c6,c5,a0],0x1000000000000000),
([E9,c0,b0,c6,c5,a0],0x1000000000000000),
([P6,c0,b0,c6,c5,a0],0x1000000000000000),
([S2,c0,b0,c6,c5,a0],0x1000000000000000),
([S4,c0,b0,c6,c5,a0],0x1000000000000000),
([d8,c0,b0,c6,c5,a0],0x1000000000000000),
([u8,c0,b0,c6,c5,a0],0x1000000000000000),
([A6,c0,b0,c6,c5,a0],0x1000000000000000),
([V2,c0,b0,c6,c5,a0],0x1000000000000000),
([V4,c0,b0,c6,c5,a0],0x1000000000000000),
([g4,c0,b0,c6,c5,a0],0x1000000000000000),
([u9,c0,b0,c6,c5,a0],0x1000000000000000),
([C2,c0,b0,c6,c5,a0],0x1000000000000000),
([B5,c0,b0,c6,c5,a0],0x1000000000000000),
([Y9,c0,b0,c6,c5,a0],0x1000000000000000),
([d6,c0,b0,c6,c5,a0],0x1000000000000000),
([v0,c0,b0,c6,c5,a0],0x1000000000000000),
([z1,c0,b0,c6,c5,a0],0x1000000000000000),
([A4,c0,b0,c6,c5,a0],0x1000000000000000),
([i0,c0,b0,c6,c5,a0],0x1000000000000000),
([t8,c0,b0,c6,c5,a0],0x1000000000000000),
([u6,c0,b0,c6,c5,a0],0x1000000000000000),
([v9,c0,b0,c6,c5,a0],0x1000000000000000),
([Y4,c0,b0,c6,c5,a0],0x1000000000000000),
([Q0,c0,b0,c6,c5,a0],0x1000000000000000),
([Q1,c0,b0,c6,c5,a0],0x1000000000000000),
([E2,c0,b0,c6,c5,a0],0x1000000000000000),
([Q4,c0,b0,c6,c5,a0],0x1000000000000000),
([Q6,c0,b0,c6,c5,a0],0x1000000000000000),
([Q8,c0,b0,c6,c5,a0],0x1000000000000000),
([d7,c0,b0,c6,c5,a0],0x1000000000000000),
([u2,c0,b0,c6,c5,a0],0x1000000000000000),
([A0,c0,b0,c6,c5,a0],0x1000000000000000),
([z3,c0,b0,c6,c5,a0],0x1000000000000000),
([V6,c0,b0,c6,c5,a0],0x1000000000000000),
([V8,c0,b0,c6,c5,a0],0x1000000000000000),
([g5,c0,b0,c6,c5,a0],0x1000000000000000),
([u3,c0,b0,c6,c5,a0],0x1000000000000000),
([A1,c0,b0,c6,c5,a0],0x1000000000000000),
([B8,c0,b0,c6,c5,a0],0x1000000000000000),
([W9,c0,b0,c6,c5,a0],0x1000000000000000),
([g7,c0,b0,c6,c5,a0],0x1000000000000000),
([u4,c0,b0,c6,c5,a0],0x1000000000000000),
([C1,c0,b0,c6,c5,a0],0x1000000000000000),
([C4,c0,b0,c6,c5,a0],0x1000000000000000),
([h8,c0,b0,c6,c5,a0],0x1000000000000000),
([t7,c0,b0,c6,c5,a0],0x1000000000000000),
([v2,c0,b0,c6,c5,a0],0x1000000000000000),
([v8,c0,b0,c6,c5,a0],0x1000000000000000),
([W3,c0,b0,c6,c5,a0],0x1000000000000000),
([z4,c0,b0,c6,c5,a0],0x1000000000000000),
([U7,c0,b0,c6,c5,a0],0x1000000000000000),
([R0,c0,b0,c6,c5,a0],0x1000000000000000),
([R2,c0,b0,c6,c5,a0],0x1000000000000000),
([R4,c0,b0,c6,c5,a0],0x1000000000000000),
([e3,c0,b0,c6,c5,a0],0x1000000000000000),
([s8,c0,b0,c6,c5,a0],0x1000000000000000),
([C0,c0,b0,c6,c5,a0],0x1000000000000000),
([B7,c0,b0,c6,c5,a0],0x1000000000000000),
([S6,c0,b0,c6,c5,a0],0x1000000000000000),
([S8,c0,b0,c6,c5,a0],0x1000000000000000),
([e4,c0,b0,c6,c5,a0],0x1000000000000000),
([s9,c0,b0,c6,c5,a0],0x1000000000000000),
([y8,c0,b0,c6,c5,a0],0x1000000000000000),
([z6,c0,b0,c6,c5,a0],0x1000000000000000),
([T6,c0,b0,c6,c5,a0],0x1000000000000000),
([d9,c0,b0,c6,c5,a0],0x1000000000000000),
([t0,c0,b0,c6,c5,a0],0x1000000000000000),
([A3,c0,b0,c6,c5,a0],0x1000000000000000),
([A8,c0,b0,c6,c5,a0],0x1000000000000000),
([g9,c0,b0,c6,c5,a0],0x1000000000000000),
([u5,c0,b0,c6,c5,a0],0x1000000000000000),
([v1,c0,b0,c6,c5,a0],0x1000000000000000),
([v7,c0,b0,c6,c5,a0],0x1000000000000000),
([T1,c0,b0,c6,c5,a0],0x1000000000000000),
([y3,c0,b0,c6,c5,a0],0x1000000000000000),
([R8,c0,b0,c6,c5,a0],0x1000000000000000),
([B3,c0,b0,c6,c5,a0],0x1000000000000000),
([B4,c0,b0,c6,c5,a0],0x1000000000000000),
([P9,c0,b0,c6,c5,a0],0x1000000000000000),
([w7,c0,b0,c6,c5,a0],0x1000000000000000),
([w8,c0,b0,c6,c5,a0],0x1000000000000000),
([P8,c0,b0,c6,c5,a0],0x1000000000000000),
([d0,c0,b0,c6,c5,a0],0x1000000000000000),
([X6,c0,b0,c6,c5,a0],0x1000000000000000),
([U1,c0,b0,c6,c5,a0],0x1000000000000000),
([r9,c0,b0,c6,c5,a0],0x1000000000000000),
([n8,c0,b0,c6,c5,a0],0x1000000000000000),
([q7,c0,b0,c6,c5,a0],0x1000000000000000),
([m7,c0,b0,c6,c5,a0],0x1000000000000000),
([w9,c0,b0,c6,c5,a0],0x1000000000000000),
([R7,c0,b0,c6,c5,a0],0x1000000000000000),
([d1,c0,b0,c6,c5,a0],0x1000000000000000),
([Z5,c0,b0,c6,c5,a0],0x1000000000000000),
([U2,c0,b0,c6,c5,a0],0x1000000000000000),
([p7,c0,b0,c6,c5,a0],0x1000000000000000),
([o0,c0,b0,c6,c5,a0],0x1000000000000000),
([q3,c0,b0,c6,c5,a0],0x1000000000000000),
([G8,c0,b0,c6,c5,a0],0x1000000000000000),
([T0,c0,b0,c6,c5,a0],0x1000000000000000),
([c9,c0,b0,c6,c5,a0],0x1000000000000000),
([a03,c0,b0,c6,c5,a0],0x1000000000000000),
([U3,c0,b0,c6,c5,a0],0x1000000000000000),
([p3,c0,b0,c6,c5,a0],0x1000000000000000),
([r5,c0,b0,c6,c5,a0],0x1000000000000000),
([H6,c0,b0,c6,c5,a0],0x1000000000000000),
([C3,c0,b0,c6,c5,a0],0x1000000000000000),
([f3,c0,b0,c6,c5,a0],0x1000000000000000),
([J5,c0,b0,c6,c5,a0],0x1000000000000000),
([J1,c0,b0,c6,c5,a0],0x1000000000000000),
([I2,c0,b0,c6,c5,a0],0x1000000000000000),
([j5,c0,b0,c6,c5,a0],0x1000000000000000),
([k0,c0,b0,c6,c5,a0],0x1000000000000000),
([k6,c0,b0,c6,c5,a0],0x1000000000000000),
([c0,X1,b0,c6,c5,a0],0x1000000000000000),
([c0,Z1,b0,c6,c5,a0],0x1000000000000000),
([c0,Z9,b0,c6,c5,a0],0x1000000000000000),
([g6,r0,b0,c6,c5,a0],0x1000000000000000),
([c0,r0,b0,c6,c5,a0],0x1000000000000000),
([d5,p0,b0,c6,c5,a0],0x1000000000000000),
([c0,p0,b0,c6,c5,a0],0x1000000000000000),
([c0,F9,b0,c6,c5,a0],0x1000000000000000),
([c0,J7,b0,c6,c5,a0],0x1000000000000000),
([g4,q2,b0,c6,c5,a0],0x1000000000000000),
([c0,q2,b0,c6,c5,a0],0x1000000000000000),
([c0,m9,b0,c6,c5,a0],0x1000000000000000),
([d6,p6,b0,c6,c5,a0],0x1000000000000000),
([c0,p6,b0,c6,c5,a0],0x1000000000000000),
([c0,F3,b0,c6,c5,a0],0x1000000000000000),
([c0,J3,b0,c6,c5,a0],0x1000000000000000),
([c0,l6,b0,c6,c5,a0],0x1000000000000000),
([g5,q6,b0,c6,c5,a0],0x1000000000000000),
([c0,q6,b0,c6,c5,a0],0x1000000000000000),
([c0,l8,b0,c6,c5,a0],0x1000000000000000),
([g7,r8,b0,c6,c5,a0],0x1000000000000000),
([c0,r8,b0,c6,c5,a0],0x1000000000000000),
([c0,E6,b0,c6,c5,a0],0x1000000000000000),
([c0,I3,b0,c6,c5,a0],0x1000000000000000),
([c0,w4,b0,c6,c5,a0],0x1000000000000000),
([c0,U6,b0,c6,c5,a0],0x1000000000000000),
([c0,d2,b0,c6,c5,a0],0x1000000000000000),
([c0,Z7,b0,c6,c5,a0],0x1000000000000000),
([c0,X8,b0,c6,c5,a0],0x1000000000000000),
([c0,p9,b0,c6,c5,a0],0x1000000000000000),
([c0,s1,b0,c6,c5,a0],0x1000000000000000),
([c0,l9,b0,c6,c5,a0],0x1000000000000000),
([c0,x8,b0,c6,c5,a0],0x1000000000000000),
([c0,W2,b0,c6,c5,a0],0x1000000000000000),
([c0,d3,b0,c6,c5,a0],0x1000000000000000),
([c0,a05,b0,c6,c5,a0],0x1000000000000000),
([c0,Y0,b0,c6,c5,a0],0x1000000000000000),
([c0,p5,b0,c6,c5,a0],0x1000000000000000),
([c0,n4,b0,c6,c5,a0],0x1000000000000000),
([c0,y0,b0,c6,c5,a0],0x1000000000000000),
([c0,I5,b0,c6,c5,a0],0x1000000000000000),
([u2,f5,b0,c6,c5,a0],0x1000000000000000),
([c0,f5,b0,c6,c5,a0],0x1000000000000000),
([c0,a01,b0,c6,c5,a0],0x1000000000000000),
([c0,Z3,b0,c6,c5,a0],0x1000000000000000),
([c0,G0,b0,c6,c5,a0],0x1000000000000000),
([c0,j1,b0,c6,c5,a0],0x1000000000000000),
([c0,k1,b0,c6,c5,a0],0x1000000000000000),
([c0,k7,b0,c6,c5,a0],0x1000000000000000),
([c0,b0,T8,c6,c5,a0],0x1000000000000000),
([c0,b0,Z2,c6,c5,a0],0x1000000000000000),
([c0,b0,a00,c6,c5,a0],0x1000000000000000),
([e5,c0,n0,c6,c5,a0],0x1000000000000000),
([c0,b0,n0,c6,c5,a0],0x1000000000000000),
([d5,c0,p4,c6,c5,a0],0x1000000000000000),
([c0,b0,p4,c6,c5,a0],0x1000000000000000),
([c0,b0,I1,c6,c5,a0],0x1000000000000000),
([c0,b0,a04,c6,c5,a0],0x1000000000000000),
([d8,c0,i8,c6,c5,a0],0x1000000000000000),
([c0,b0,i8,c6,c5,a0],0x1000000000000000),
([c0,b0,q9,c6,c5,a0],0x1000000000000000),
([d6,c0,p8,c6,c5,a0],0x1000000000000000),
([c0,b0,p8,c6,c5,a0],0x1000000000000000),
([c0,b0,H3,c6,c5,a0],0x1000000000000000),
([c0,b0,Z6,c6,c5,a0],0x1000000000000000),
([c0,b0,k9,c6,c5,a0],0x1000000000000000),
([e4,c0,m6,c6,c5,a0],0x1000000000000000),
([c0,b0,m6,c6,c5,a0],0x1000000000000000),
([c0,b0,l4,c6,c5,a0],0x1000000000000000),
([d9,c0,n7,c6,c5,a0],0x1000000000000000),
([c0,b0,n7,c6,c5,a0],0x1000000000000000),
([c0,b0,E4,c6,c5,a0],0x1000000000000000),
([c0,b0,G3,c6,c5,a0],0x1000000000000000),
([c0,b0,w3,c6,c5,a0],0x1000000000000000),
([c0,b0,G6,c6,c5,a0],0x1000000000000000),
([c0,b0,E7,c6,c5,a0],0x1000000000000000),
([c0,b0,w2,c6,c5,a0],0x1000000000000000),
([c0,b0,H4,c6,c5,a0],0x1000000000000000),
([c0,b0,B9,c6,c5,a0],0x1000000000000000),
([c0,b0,y2,c6,c5,a0],0x1000000000000000),
([c0,b0,j3,c6,c5,a0],0x1000000000000000),
([f5,b0,j3,c6,c5,a0],0x1000000000000000),
([f3,c0,i9,c6,c5,a0],0x1000000000000000),
([c0,b0,i9,c6,c5,a0],0x1000000000000000),
([h7,c0,e0,c6,c5,a0],0x1000000000000000),
([d7,c0,e0,c6,c5,a0],0x1000000000000000),
([g5,c0,e0,c6,c5,a0],0x1000000000000000),
([g7,c0,e0,c6,c5,a0],0x1000000000000000),
([d0,c0,e0,c6,c5,a0],0x1000000000000000),
([c0,d2,e0,c6,c5,a0],0x1000000000000000),
([c0,d3,e0,c6,c5,a0],0x1000000000000000),
([g8,b0,e0,c6,c5,a0],0x1000000000000000),
([e3,b0,e0,c6,c5,a0],0x1000000000000000),
([e4,b0,e0,c6,c5,a0],0x1000000000000000),
([d9,b0,e0,c6,c5,a0],0x1000000000000000),
([d0,b0,e0,c6,c5,a0],0x1000000000000000),
([d1,b0,e0,c6,c5,a0],0x1000000000000000),
([c9,b0,e0,c6,c5,a0],0x1000000000000000),
([c0,b0,e0,c6,c5,a0],0x1000000000000000),
([c0,b0,Y3,c6,c5,a0],0x1000000000000000),
([c0,b0,d4,c6,c5,a0],0x1000000000000000),
([c0,b0,a06,c6,c5,a0],0x1000000000000000),
([c0,b0,Z8,c6,c5,a0],0x1000000000000000),
([c0,b0,r7,c6,c5,a0],0x1000000000000000),
([c0,b0,n6,c6,c5,a0],0x1000000000000000),
([c0,b0,z0,c6,c5,a0],0x1000000000000000),
([c0,b0,W4,c6,c5,a0],0x1000000000000000),
([u9,c0,f7,c6,c5,a0],0x1000000000000000),
([u8,b0,f7,c6,c5,a0],0x1000000000000000),
([c0,b0,f7,c6,c5,a0],0x1000000000000000),
([c0,b0,J6,c6,c5,a0],0x1000000000000000),
([c0,b0,X3,c6,c5,a0],0x1000000000000000),
([c0,b0,G1,c6,c5,a0],0x1000000000000000),
([c0,b0,o6,c6,c5,a0],0x1000000000000000),
([c0,b0,j6,c6,c5,a0],0x1000000000000000),
([c0,b0,k8,c6,c5,a0],0x1000000000000000),
([c0,b0,c6,T9,c5,a0],0x1000000000000000),
([c0,b0,c6,X2,c5,a0],0x1000000000000000),
([c0,b0,c6,a02,c5,a0],0x1000000000000000),
([e5,c0,b0,n5,c5,a0],0x1000000000000000),
([c0,b0,c6,n5,c5,a0],0x1000000000000000),
([g6,c0,b0,r6,c5,a0],0x1000000000000000),
([c0,b0,c6,r6,c5,a0],0x1000000000000000),
([c0,b0,c6,J0,c5,a0],0x1000000000000000),
([c0,b0,c6,J8,c5,a0],0x1000000000000000),
([d7,c0,b0,i7,c5,a0],0x1000000000000000),
([c0,b0,c6,i7,c5,a0],0x1000000000000000),
([c0,b0,c6,q5,c5,a0],0x1000000000000000),
([g7,c0,b0,s0,c5,a0],0x1000000000000000),
([c0,b0,c6,s0,c5,a0],0x1000000000000000),
([c0,b0,c6,H1,c5,a0],0x1000000000000000),
([c0,b0,c6,X7,c5,a0],0x1000000000000000),
([e3,c0,b0,l5,c5,a0],0x1000000000000000),
([c0,b0,c6,l5,c5,a0],0x1000000000000000),
([c0,b0,c6,m5,c5,a0],0x1000000000000000),
([d9,c0,b0,n9,c5,a0],0x1000000000000000),
([c0,b0,c6,n9,c5,a0],0x1000000000000000),
([c0,b0,c6,F1,c5,a0],0x1000000000000000),
([c0,b0,c6,G4,c5,a0],0x1000000000000000),
([c0,b0,c6,x3,c5,a0],0x1000000000000000),
([c0,b0,c6,y5,c5,a0],0x1000000000000000),
([c0,b0,c6,Y1,c5,a0],0x1000000000000000),
([c0,b0,c6,x2,c5,a0],0x1000000000000000),
([c0,b0,c6,y7,c5,a0],0x1000000000000000),
([c0,b0,c6,j7,c5,a0],0x1000000000000000),
([b0,f7,c6,j7,c5,a0],0x1000000000000000),
([f3,c0,b0,o5,c5,a0],0x1000000000000000),
([c0,b0,c6,o5,c5,a0],0x1000000000000000),
([h9,c0,b0,e7,c5,a0],0x1000000000000000),
([d8,c0,b0,e7,c5,a0],0x1000000000000000),
([g4,c0,b0,e7,c5,a0],0x1000000000000000),
([d6,c0,b0,e7,c5,a0],0x1000000000000000),
([d1,c0,b0,e7,c5,a0],0x1000000000000000),
([c0,d2,b0,e7,c5,a0],0x1000000000000000),
([c0,b0,d4,e7,c5,a0],0x1000000000000000),
([g8,b0,c6,e7,c5,a0],0x1000000000000000),
([e3,b0,c6,e7,c5,a0],0x1000000000000000),
([e4,b0,c6,e7,c5,a0],0x1000000000000000),
([d9,b0,c6,e7,c5,a0],0x1000000000000000),
([d0,b0,c6,e7,c5,a0],0x1000000000000000),
([d1,b0,c6,e7,c5,a0],0x1000000000000000),
([c9,b0,c6,e7,c5,a0],0x1000000000000000),
([c0,b0,c6,e7,c5,a0],0x1000000000000000),
([c0,b0,c6,U8,c5,a0],0x1000000000000000),
([c0,b0,c6,Y2,c5,a0],0x1000000000000000),
([c0,b0,c6,W0,c5,a0],0x1000000000000000),
([c0,b0,c6,z9,c5,a0],0x1000000000000000),
([c0,b0,c6,j8,c5,a0],0x1000000000000000),
([c0,f7,c6,j8,c5,a0],0x1000000000000000),
([c0,f5,b0,j4,c5,a0],0x1000000000000000),
([c0,b0,c6,j4,c5,a0],0x1000000000000000),
([h9,c0,b0,e9,c5,a0],0x1000000000000000),
([d8,c0,b0,e9,c5,a0],0x1000000000000000),
([g4,c0,b0,e9,c5,a0],0x1000000000000000),
([d6,c0,b0,e9,c5,a0],0x1000000000000000),
([d1,c0,b0,e9,c5,a0],0x1000000000000000),
([c0,d2,b0,e9,c5,a0],0x1000000000000000),
([c0,b0,d4,e9,c5,a0],0x1000000000000000),
([h7,c0,c6,e9,c5,a0],0x1000000000000000),
([d7,c0,c6,e9,c5,a0],0x1000000000000000),
([g5,c0,c6,e9,c5,a0],0x1000000000000000),
([g7,c0,c6,e9,c5,a0],0x1000000000000000),
([d0,c0,c6,e9,c5,a0],0x1000000000000000),
([c0,d2,c6,e9,c5,a0],0x1000000000000000),
([c0,d3,c6,e9,c5,a0],0x1000000000000000),
([c0,b0,c6,e9,c5,a0],0x1000000000000000),
([c0,b0,c6,x5,c5,a0],0x1000000000000000),
([v6,c0,b0,f9,c5,a0],0x1000000000000000),
([v5,c0,c6,f9,c5,a0],0x1000000000000000),
([v4,b0,c6,f9,c5,a0],0x1000000000000000),
([c0,b0,c6,f9,c5,a0],0x1000000000000000),
([c0,b0,c6,J2,c5,a0],0x1000000000000000),
([c0,b0,c6,X5,c5,a0],0x1000000000000000),
([c0,b0,c6,G2,c5,a0],0x1000000000000000),
([c0,b0,c6,j2,c5,a0],0x1000000000000000),
([c0,b0,c6,o9,c5,a0],0x1000000000000000),
([c0,b0,c6,k2,c5,a0],0x1000000000000000),
([c0,b0,c6,c5,U0,a0],0x1000000000000000),
([c0,b0,c6,c5,X4,a0],0x1000000000000000),
([c0,b0,c6,c5,Z4,a0],0x1000000000000000),
([d8,c0,b0,c6,m0,a0],0x1000000000000000),
([c0,b0,c6,c5,m0,a0],0x1000000000000000),
([g4,c0,b0,c6,q4,a0],0x1000000000000000),
([c0,b0,c6,c5,q4,a0],0x1000000000000000),
([c0,b0,c6,c5,I8,a0],0x1000000000000000),
([c0,b0,c6,c5,J4,a0],0x1000000000000000),
([d7,c0,b0,c6,l0,a0],0x1000000000000000),
([c0,b0,c6,c5,l0,a0],0x1000000000000000),
([g5,c0,b0,c6,q8,a0],0x1000000000000000),
([c0,b0,c6,c5,q8,a0],0x1000000000000000),
([c0,b0,c6,c5,H9,a0],0x1000000000000000),
([c0,b0,c6,c5,X9,a0],0x1000000000000000),
([e3,c0,b0,c6,l7,a0],0x1000000000000000),
([c0,b0,c6,c5,l7,a0],0x1000000000000000),
([e4,c0,b0,c6,m8,a0],0x1000000000000000),
([c0,b0,c6,c5,m8,a0],0x1000000000000000),
([c0,b0,c6,c5,F7,a0],0x1000000000000000),
([c0,b0,c6,c5,G5,a0],0x1000000000000000),
([c0,b0,c6,c5,x4,a0],0x1000000000000000),
([c0,b0,c6,c5,x7,a0],0x1000000000000000),
([c0,b0,c6,c5,z2,a0],0x1000000000000000),
([c0,b0,c6,c5,k3,a0],0x1000000000000000),
([b0,c6,f9,c5,k3,a0],0x1000000000000000),
([f3,c0,b0,c6,j0,a0],0x1000000000000000),
([i3,c0,b0,c6,e8,a0],0x1000000000000000),
([e5,c0,b0,c6,e8,a0],0x1000000000000000),
([g6,c0,b0,c6,e8,a0],0x1000000000000000),
([d5,c0,b0,c6,e8,a0],0x1000000000000000),
([c9,c0,b0,c6,e8,a0],0x1000000000000000),
([c0,d3,b0,c6,e8,a0],0x1000000000000000),
([c0,b0,d4,c6,e8,a0],0x1000000000000000),
([c0,b0,c6,c5,j0,a0],0x1000000000000000),
([g8,b0,c6,c5,e8,a0],0x1000000000000000),
([e3,b0,c6,c5,e8,a0],0x1000000000000000),
([e4,b0,c6,c5,e8,a0],0x1000000000000000),
([d9,b0,c6,c5,e8,a0],0x1000000000000000),
([d0,b0,c6,c5,e8,a0],0x1000000000000000),
([d1,b0,c6,c5,e8,a0],0x1000000000000000),
([c9,b0,c6,c5,e8,a0],0x1000000000000000),
([c0,b0,c6,c5,e8,a0],0x1000000000000000),
([c0,b0,c6,c5,U4,a0],0x1000000000000000),
([c0,b0,c6,c5,A5,a0],0x1000000000000000),
([c0,b0,c6,c5,k4,a0],0x1000000000000000),
([c0,c6,f9,c5,k4,a0],0x1000000000000000),
([c0,f5,b0,c6,o8,a0],0x1000000000000000),
([i3,c0,b0,c6,f2,a0],0x1000000000000000),
([e5,c0,b0,c6,f2,a0],0x1000000000000000),
([g6,c0,b0,c6,f2,a0],0x1000000000000000),
([d5,c0,b0,c6,f2,a0],0x1000000000000000),
([c9,c0,b0,c6,f2,a0],0x1000000000000000),
([c0,d3,b0,c6,f2,a0],0x1000000000000000),
([c0,b0,d4,c6,f2,a0],0x1000000000000000),
([c0,b0,c6,c5,o8,a0],0x1000000000000000),
([h7,c0,c6,c5,f2,a0],0x1000000000000000),
([d7,c0,c6,c5,f2,a0],0x1000000000000000),
([g5,c0,c6,c5,f2,a0],0x1000000000000000),
([g7,c0,c6,c5,f2,a0],0x1000000000000000),
([d0,c0,c6,c5,f2,a0],0x1000000000000000),
([c0,d2,c6,c5,f2,a0],0x1000000000000000),
([c0,d3,c6,c5,f2,a0],0x1000000000000000),
([c0,b0,c6,c5,f2,a0],0x1000000000000000),
([c0,b0,c6,c5,x6,a0],0x1000000000000000),
([c0,b0,c6,c5,A9,a0],0x1000000000000000),
([c0,b0,c6,c5,k5,a0],0x1000000000000000),
([c0,b0,f9,c5,k5,a0],0x1000000000000000),
([c0,b0,f7,c6,j9,a0],0x1000000000000000),
([c0,b0,c6,c5,j9,a0],0x1000000000000000),
([i3,c0,b0,c6,e6,a0],0x1000000000000000),
([e5,c0,b0,c6,e6,a0],0x1000000000000000),
([g6,c0,b0,c6,e6,a0],0x1000000000000000),
([d5,c0,b0,c6,e6,a0],0x1000000000000000),
([c9,c0,b0,c6,e6,a0],0x1000000000000000),
([c0,d3,b0,c6,e6,a0],0x1000000000000000),
([c0,b0,d4,c6,e6,a0],0x1000000000000000),
([h9,c0,b0,c5,e6,a0],0x1000000000000000),
([d8,c0,b0,c5,e6,a0],0x1000000000000000),
([g4,c0,b0,c5,e6,a0],0x1000000000000000),
([d6,c0,b0,c5,e6,a0],0x1000000000000000),
([d1,c0,b0,c5,e6,a0],0x1000000000000000),
([c0,d2,b0,c5,e6,a0],0x1000000000000000),
([c0,b0,d4,c5,e6,a0],0x1000000000000000),
([c0,b0,c6,c5,e6,a0],0x1000000000000000),
([c0,b0,c6,c5,x9,a0],0x1000000000000000),
([c0,b0,c6,c5,y1,a0],0x1000000000000000),
([c0,b0,c6,c5,a0,F6],0x1000000000000000),
([c0,b0,c6,c5,a0,H8],0x1000000000000000),
([c0,b0,c6,c5,a0,I7],0x1000000000000000),
([c0,b0,c6,c5,a0,F0],0x1000000000000000),
([c0,b0,c6,c5,a0,H0],0x1000000000000000),
([c0,b0,c6,c5,a0,I9],0x1000000000000000),
([c0,b0,c6,c5,a0,E3],0x1000000000000000),
([c0,b0,c6,c5,a0,H2],0x1000000000000000),
([c0,b0,c6,c5,a0,I0],0x1000000000000000),
([c0,b0,c6,c5,a0,E5],0x1000000000000000),
([c0,b0,c6,c5,a0,F2],0x1000000000000000),
([c0,b0,c6,c5,a0,F8],0x1000000000000000),
([c0,b0,c6,c5,a0,s7],0x1000000000000000),
([c0,b0,c6,c5,a0,y4],0x1000000000000000),
([c0,b0,c6,c5,a0,y9],0x1000000000000000),
([g8,c0,b0,c6,c5,f4],0x1000000000000000),
([f3,c0,b0,c6,c5,f4],0x1000000000000000),
([t9,c0,b0,c6,a0,f4],0x1000000000000000),
([c0,b0,c6,j2,a0,f4],0x1000000000000000),
([t8,c0,b0,c5,a0,f4],0x1000000000000000),
([c0,b0,o6,c5,a0,f4],0x1000000000000000),
([t7,c0,c6,c5,a0,f4],0x1000000000000000),
([c0,j1,c6,c5,a0,f4],0x1000000000000000),
([e5,b0,c6,c5,a0,f4],0x1000000000000000),
([d8,b0,c6,c5,a0,f4],0x1000000000000000),
([d7,b0,c6,c5,a0,f4],0x1000000000000000),
([g9,b0,c6,c5,a0,f4],0x1000000000000000),
([f3,b0,c6,c5,a0,f4],0x1000000000000000),
([c0,b0,c6,c5,a0,f4],0x1000000000000000),
([b0,e0,c6,c5,a0,f4],0x1000000000000000),
([b0,c6,e7,c5,a0,f4],0x1000000000000000),
([b0,c6,c5,e8,a0,f4],0x1000000000000000),
([c0,b0,c6,c5,a0,z5],0x1000000000000000),
([c0,b0,c6,c5,a0,A2],0x1000000000000000),
([h7,c0,b0,c6,c5,f6],0x1000000000000000),
([c0,f5,b0,c6,c5,f6],0x1000000000000000),
([u7,c0,b0,c6,a0,f6],0x1000000000000000),
([c0,b0,c6,o9,a0,f6],0x1000000000000000),
([u6,c0,b0,c5,a0,f6],0x1000000000000000),
([c0,b0,j6,c5,a0,f6],0x1000000000000000),
([g6,c0,c6,c5,a0,f6],0x1000000000000000),
([g4,c0,c6,c5,a0,f6],0x1000000000000000),
([h8,c0,c6,c5,a0,f6],0x1000000000000000),
([e3,c0,c6,c5,a0,f6],0x1000000000000000),
([c0,f5,c6,c5,a0,f6],0x1000000000000000),
([u5,b0,c6,c5,a0,f6],0x1000000000000000),
([j5,b0,c6,c5,a0,f6],0x1000000000000000),
([c0,b0,c6,c5,a0,f6],0x1000000000000000),
([c0,e0,c6,c5,a0,f6],0x1000000000000000),
([c0,c6,e9,c5,a0,f6],0x1000000000000000),
([c0,c6,c5,f2,a0,f6],0x1000000000000000),
([c0,b0,c6,c5,a0,Q2],0x1000000000000000),
([c0,b0,c6,c5,a0,A7],0x1000000000000000),
([h9,c0,b0,c6,c5,f8],0x1000000000000000),
([c0,b0,f7,c6,c5,f8],0x1000000000000000),
([v3,c0,b0,c6,a0,f8],0x1000000000000000),
([c0,b0,c6,k2,a0,f8],0x1000000000000000),
([d5,c0,b0,c5,a0,f8],0x1000000000000000),
([i0,c0,b0,c5,a0,f8],0x1000000000000000),
([g5,c0,b0,c5,a0,f8],0x1000000000000000),
([e4,c0,b0,c5,a0,f8],0x1000000000000000),
([c0,b0,f7,c5,a0,f8],0x1000000000000000),
([v2,c0,c6,c5,a0,f8],0x1000000000000000),
([c0,k1,c6,c5,a0,f8],0x1000000000000000),
([v1,b0,c6,c5,a0,f8],0x1000000000000000),
([k0,b0,c6,c5,a0,f8],0x1000000000000000),
([c0,b0,c6,c5,a0,f8],0x1000000000000000),
([c0,b0,e7,c5,a0,f8],0x1000000000000000),
([c0,b0,e9,c5,a0,f8],0x1000000000000000),
([c0,b0,c5,e6,a0,f8],0x1000000000000000),
([c0,b0,c6,c5,a0,S0],0x1000000000000000),
([c0,b0,c6,c5,a0,V0],0x1000000000000000),
([i3,c0,b0,c6,c5,g0],0x1000000000000000),
([c0,b0,c6,f9,c5,g0],0x1000000000000000),
([i4,c0,b0,c6,a0,g0],0x1000000000000000),
([d6,c0,b0,c6,a0,g0],0x1000000000000000),
([g7,c0,b0,c6,a0,g0],0x1000000000000000),
([d9,c0,b0,c6,a0,g0],0x1000000000000000),
([c0,b0,c6,f9,a0,g0],0x1000000000000000),
([v9,c0,b0,c5,a0,g0],0x1000000000000000),
([v8,c0,c6,c5,a0,g0],0x1000000000000000),
([c0,b0,k8,c5,a0,g0],0x1000000000000000),
([v7,b0,c6,c5,a0,g0],0x1000000000000000),
([c0,k7,c6,c5,a0,g0],0x1000000000000000),
([k6,b0,c6,c5,a0,g0],0x1000000000000000),
([c0,b0,c6,c5,a0,g0],0x1000000000000000),
([c0,b0,c6,e8,a0,g0],0x1000000000000000),
([c0,b0,c6,f2,a0,g0],0x1000000000000000),
([c0,b0,c6,e6,a0,g0],0x1000000000000000),
([c0,b0,c6,c5,a0,T2],0x1000000000000000),
([c0,b0,c6,c5,a0,W5],0x1000000000000000),
([c0,b0,c6,c5,a0,Y5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([i6,c0,b0,c6],0x1000000),
([i5,c0,b0,c5],0x1000000),
([q1,c0,c6,c5],0x1000000),
([q0,b0,c6,c5],0x1000000),
([s5,c0,b0,a0],0x1000000),
([s4,b0,c6,a0],0x1000000),
([s3,b0,c5,a0],0x1000000),
([s2,c6,c5,a0],0x1000000),
([i3,i4,c0,b0,c6],0x10000000000),
([i3,i6,c0,b0,c6],0x10000000000),
([i4,i6,c0,b0,c6],0x10000000000),
([i3,c0,F9,b0,c6],0x10000000000),
([i3,c0,b0,I1,c6],0x10000000000),
([i3,c0,b0,c6,J0],0x10000000000),
([i6,c0,b0,c6,f9],0x10000000000),
([h9,i0,c0,b0,c5],0x10000000000),
([h9,i5,c0,b0,c5],0x10000000000),
([i0,i5,c0,b0,c5],0x10000000000),
([h9,c0,F3,b0,c5],0x10000000000),
([h9,c0,b0,H3,c5],0x10000000000),
([i5,c0,b0,f7,c5],0x10000000000),
([h7,h8,c0,c6,c5],0x10000000000),
([h7,q1,c0,c6,c5],0x10000000000),
([h8,q1,c0,c6,c5],0x10000000000),
([h7,c0,E6,c6,c5],0x10000000000),
([q1,c0,f5,c6,c5],0x10000000000),
([g8,g9,b0,c6,c5],0x10000000000),
([g8,q0,b0,c6,c5],0x10000000000),
([g9,q0,b0,c6,c5],0x10000000000),
([q0,f3,b0,c6,c5],0x10000000000),
([i6,c0,b0,c6,c5],0x10000000000),
([i5,c0,b0,c6,c5],0x10000000000),
([q1,c0,b0,c6,c5],0x10000000000),
([q0,c0,b0,c6,c5],0x10000000000),
([g8,b0,E4,c6,c5],0x10000000000),
([h7,c0,c6,H1,c5],0x10000000000),
([g8,b0,c6,F1,c5],0x10000000000),
([h9,c0,b0,c5,I8],0x10000000000),
([h7,c0,c6,c5,H9],0x10000000000),
([g8,b0,c6,c5,F7],0x10000000000),
([g6,d6,g5,c0,a0],0x10000000000),
([d5,g4,g7,c0,a0],0x10000000000),
([d5,d6,c0,p9,a0],0x10000000000),
([d5,d6,c0,p5,a0],0x10000000000),
([d5,d6,p7,b0,a0],0x10000000000),
([e5,d9,o0,b0,a0],0x10000000000),
([d5,d6,p3,b0,a0],0x10000000000),
([d5,d6,c0,b0,a0],0x10000000000),
([y6,d6,c0,b0,a0],0x10000000000),
([z8,d6,c0,b0,a0],0x10000000000),
([d5,z1,c0,b0,a0],0x10000000000),
([d5,A4,c0,b0,a0],0x10000000000),
([t9,t8,c0,b0,a0],0x10000000000),
([u7,u6,c0,b0,a0],0x10000000000),
([d5,s5,c0,b0,a0],0x10000000000),
([d6,s5,c0,b0,a0],0x10000000000),
([d6,A1,c0,b0,a0],0x10000000000),
([u3,u4,c0,b0,a0],0x10000000000),
([d5,z4,c0,b0,a0],0x10000000000),
([d6,y8,c0,b0,a0],0x10000000000),
([s9,t0,c0,b0,a0],0x10000000000),
([d5,y3,c0,b0,a0],0x10000000000),
([d5,d6,p0,b0,a0],0x10000000000),
([d8,e4,m9,b0,a0],0x10000000000),
([d5,d6,p6,b0,a0],0x10000000000),
([c0,l6,l8,b0,a0],0x10000000000),
([d5,d6,c0,p4,a0],0x10000000000),
([d5,d6,c0,p8,a0],0x10000000000),
([c0,b0,k9,l4,a0],0x10000000000),
([I6,c0,b0,d4,a0],0x10000000000),
([s5,c0,b0,d4,a0],0x10000000000),
([C4,c0,b0,d4,a0],0x10000000000),
([A8,c0,b0,d4,a0],0x10000000000),
([i4,c0,b0,r7,a0],0x10000000000),
([d6,c0,b0,r7,a0],0x10000000000),
([g7,c0,b0,r7,a0],0x10000000000),
([d9,c0,b0,r7,a0],0x10000000000),
([e5,d9,b0,n6,a0],0x10000000000),
([i4,c0,b0,n6,a0],0x10000000000),
([d6,c0,b0,n6,a0],0x10000000000),
([g7,c0,b0,n6,a0],0x10000000000),
([d9,c0,b0,n6,a0],0x10000000000),
([d6,c0,b0,J6,a0],0x10000000000),
([t9,c0,b0,o6,a0],0x10000000000),
([u7,c0,b0,j6,a0],0x10000000000),
([e5,d9,n8,c6,a0],0x10000000000),
([u9,v0,c0,c6,a0],0x10000000000),
([t9,t7,c0,c6,a0],0x10000000000),
([v3,v2,c0,c6,a0],0x10000000000),
([s8,t0,c0,c6,a0],0x10000000000),
([m7,c0,m9,c6,a0],0x10000000000),
([d7,e3,l8,c6,a0],0x10000000000),
([i4,c0,b0,k8,a0],0x10000000000),
([d6,c0,b0,k8,a0],0x10000000000),
([g7,c0,b0,k8,a0],0x10000000000),
([d9,c0,b0,k8,a0],0x10000000000),
([H7,c0,d3,c6,a0],0x10000000000),
([A4,c0,d3,c6,a0],0x10000000000),
([B1,c0,d3,c6,a0],0x10000000000),
([A3,c0,d3,c6,a0],0x10000000000),
([i4,c0,p5,c6,a0],0x10000000000),
([d6,c0,p5,c6,a0],0x10000000000),
([g7,c0,p5,c6,a0],0x10000000000),
([d9,c0,p5,c6,a0],0x10000000000),
([e5,d9,n4,c6,a0],0x10000000000),
([i4,c0,n4,c6,a0],0x10000000000),
([d6,c0,n4,c6,a0],0x10000000000),
([g7,c0,n4,c6,a0],0x10000000000),
([d9,c0,n4,c6,a0],0x10000000000),
([t9,c0,j1,c6,a0],0x10000000000),
([v3,c0,k1,c6,a0],0x10000000000),
([u8,v0,b0,c6,a0],0x10000000000),
([u2,u4,b0,c6,a0],0x10000000000),
([e5,d9,b0,c6,a0],0x10000000000),
([B6,d9,b0,c6,a0],0x10000000000),
([y6,d9,b0,c6,a0],0x10000000000),
([A6,d9,b0,c6,a0],0x10000000000),
([A0,d9,b0,c6,a0],0x10000000000),
([e5,A3,b0,c6,a0],0x10000000000),
([e5,A8,b0,c6,a0],0x10000000000),
([u7,u5,b0,c6,a0],0x10000000000),
([v3,v1,b0,c6,a0],0x10000000000),
([e5,s4,b0,c6,a0],0x10000000000),
([d9,s4,b0,c6,a0],0x10000000000),
([e5,y3,b0,c6,a0],0x10000000000),
([e5,B4,b0,c6,a0],0x10000000000),
([i4,c0,k7,c6,a0],0x10000000000),
([d6,c0,k7,c6,a0],0x10000000000),
([g7,c0,k7,c6,a0],0x10000000000),
([d9,c0,k7,c6,a0],0x10000000000),
([F5,c9,b0,c6,a0],0x10000000000),
([z1,c9,b0,c6,a0],0x10000000000),
([C1,c9,b0,c6,a0],0x10000000000),
([s4,c9,b0,c6,a0],0x10000000000),
([i4,p3,b0,c6,a0],0x10000000000),
([d6,p3,b0,c6,a0],0x10000000000),
([g7,p3,b0,c6,a0],0x10000000000),
([d9,p3,b0,c6,a0],0x10000000000),
([i4,r5,b0,c6,a0],0x10000000000),
([d6,r5,b0,c6,a0],0x10000000000),
([g7,r5,b0,c6,a0],0x10000000000),
([d9,r5,b0,c6,a0],0x10000000000),
([d9,J5,b0,c6,a0],0x10000000000),
([u7,j5,b0,c6,a0],0x10000000000),
([v3,k0,b0,c6,a0],0x10000000000),
([i4,k6,b0,c6,a0],0x10000000000),
([a5N,c0,b0,c6,a0],0x10000000000),
([a4P,c0,b0,c6,a0],0x10000000000),
([a5R,c0,b0,c6,a0],0x10000000000),
([a35,c0,b0,c6,a0],0x10000000000),
([a4T,c0,b0,c6,a0],0x10000000000),
([a39,c0,b0,c6,a0],0x10000000000),
([a0i,c0,b0,c6,a0],0x10000000000),
([a1t,c0,b0,c6,a0],0x10000000000),
([t9,c0,b0,c6,a0],0x10000000000),
([a3n,c0,b0,c6,a0],0x10000000000),
([u7,c0,b0,c6,a0],0x10000000000),
([a0G,c0,b0,c6,a0],0x10000000000),
([v3,c0,b0,c6,a0],0x10000000000),
([a1N,c0,b0,c6,a0],0x10000000000),
([a3B,c0,b0,c6,a0],0x10000000000),
([i6,c0,b0,c6,a0],0x10000000000),
([a3x,c0,b0,c6,a0],0x10000000000),
([d6,k6,b0,c6,a0],0x10000000000),
([a1J,c0,b0,c6,a0],0x10000000000),
([a2X,c0,b0,c6,a0],0x10000000000),
([a4H,c0,b0,c6,a0],0x10000000000),
([v0,c0,b0,c6,a0],0x10000000000),
([a2r,c0,b0,c6,a0],0x10000000000),
([O1,c0,b0,c6,a0],0x10000000000),
([s5,c0,b0,c6,a0],0x10000000000),
([a0C,c0,b0,c6,a0],0x10000000000),
([g7,k6,b0,c6,a0],0x10000000000),
([a2T,c0,b0,c6,a0],0x10000000000),
([a5F,c0,b0,c6,a0],0x10000000000),
([u4,c0,b0,c6,a0],0x10000000000),
([a2p,c0,b0,c6,a0],0x10000000000),
([B1,c0,b0,c6,a0],0x10000000000),
([N9,c0,b0,c6,a0],0x10000000000),
([a3l,c0,b0,c6,a0],0x10000000000),
([d9,k6,b0,c6,a0],0x10000000000),
([a4D,c0,b0,c6,a0],0x10000000000),
([a5B,c0,b0,c6,a0],0x10000000000),
([t0,c0,b0,c6,a0],0x10000000000),
([s4,c0,b0,c6,a0],0x10000000000),
([a2l,c0,b0,c6,a0],0x10000000000),
([a2m,c0,b0,c6,a0],0x10000000000),
([a1r,c0,b0,c6,a0],0x10000000000),
([a0g,c0,b0,c6,a0],0x10000000000),
([J9,c0,b0,c6,a0],0x10000000000),
([e5,J7,b0,c6,a0],0x10000000000),
([c0,a2n,b0,c6,a0],0x10000000000),
([c0,a3q,b0,c6,a0],0x10000000000),
([e5,m9,b0,c6,a0],0x10000000000),
([d8,m9,b0,c6,a0],0x10000000000),
([d7,m9,b0,c6,a0],0x10000000000),
([g9,m9,b0,c6,a0],0x10000000000),
([c0,a5M,b0,c6,a0],0x10000000000),
([f3,m9,b0,c6,a0],0x10000000000),
([c0,m9,b0,c6,a0],0x10000000000),
([c0,a27,b0,c6,a0],0x10000000000),
([i3,p6,b0,c6,a0],0x10000000000),
([e5,p6,b0,c6,a0],0x10000000000),
([g6,p6,b0,c6,a0],0x10000000000),
([d5,p6,b0,c6,a0],0x10000000000),
([c9,p6,b0,c6,a0],0x10000000000),
([m9,p6,b0,c6,a0],0x10000000000),
([c0,K7,b0,c6,a0],0x10000000000),
([c0,a4O,b0,c6,a0],0x10000000000),
([e5,l8,b0,c6,a0],0x10000000000),
([d8,l8,b0,c6,a0],0x10000000000),
([d7,l8,b0,c6,a0],0x10000000000),
([g9,l8,b0,c6,a0],0x10000000000),
([f3,l8,b0,c6,a0],0x10000000000),
([c0,l8,b0,c6,a0],0x10000000000),
([c0,a1f,b0,c6,a0],0x10000000000),
([i3,r8,b0,c6,a0],0x10000000000),
([e5,r8,b0,c6,a0],0x10000000000),
([g6,r8,b0,c6,a0],0x10000000000),
([d5,r8,b0,c6,a0],0x10000000000),
([c9,r8,b0,c6,a0],0x10000000000),
([l8,r8,b0,c6,a0],0x10000000000),
([c0,a0Y,b0,c6,a0],0x10000000000),
([p6,d3,b0,c6,a0],0x10000000000),
([r8,d3,b0,c6,a0],0x10000000000),
([e5,d9,n0,c6,a0],0x10000000000),
([c0,b0,a49,c6,a0],0x10000000000),
([c0,b0,a1C,c6,a0],0x10000000000),
([c0,b0,a5Q,c6,a0],0x10000000000),
([g6,c0,q9,c6,a0],0x10000000000),
([g4,c0,q9,c6,a0],0x10000000000),
([h8,c0,q9,c6,a0],0x10000000000),
([e3,c0,q9,c6,a0],0x10000000000),
([c0,f5,q9,c6,a0],0x10000000000),
([q7,b0,q9,c6,a0],0x10000000000),
([c0,b0,q9,c6,a0],0x10000000000),
([q6,b0,q9,c6,a0],0x10000000000),
([c0,b0,a3V,c6,a0],0x10000000000),
([i3,c0,p8,c6,a0],0x10000000000),
([e5,c0,p8,c6,a0],0x10000000000),
([g6,c0,p8,c6,a0],0x10000000000),
([d5,c0,p8,c6,a0],0x10000000000),
([c9,c0,p8,c6,a0],0x10000000000),
([c0,d3,p8,c6,a0],0x10000000000),
([c0,q9,p8,c6,a0],0x10000000000),
([c0,b0,M3,c6,a0],0x10000000000),
([c0,m9,m6,c6,a0],0x10000000000),
([c0,b0,a34,c6,a0],0x10000000000),
([d7,e3,l4,c6,a0],0x10000000000),
([g6,c0,l4,c6,a0],0x10000000000),
([g4,c0,l4,c6,a0],0x10000000000),
([h8,c0,l4,c6,a0],0x10000000000),
([e3,c0,l4,c6,a0],0x10000000000),
([c0,f5,l4,c6,a0],0x10000000000),
([c0,b0,l4,c6,a0],0x10000000000),
([c0,b0,a0S,c6,a0],0x10000000000),
([e5,d9,n7,c6,a0],0x10000000000),
([i3,c0,n7,c6,a0],0x10000000000),
([e5,c0,n7,c6,a0],0x10000000000),
([g6,c0,n7,c6,a0],0x10000000000),
([d5,c0,n7,c6,a0],0x10000000000),
([c9,c0,n7,c6,a0],0x10000000000),
([c0,d3,n7,c6,a0],0x10000000000),
([c0,l4,n7,c6,a0],0x10000000000),
([c0,b0,a0I,c6,a0],0x10000000000),
([u4,b0,j3,c6,a0],0x10000000000),
([t0,c0,i9,c6,a0],0x10000000000),
([g7,c9,e0,c6,a0],0x10000000000),
([d9,d3,e0,c6,a0],0x10000000000),
([m9,b0,e0,c6,a0],0x10000000000),
([l8,b0,e0,c6,a0],0x10000000000),
([c0,q9,e0,c6,a0],0x10000000000),
([c0,l4,e0,c6,a0],0x10000000000),
([c0,b0,a0x,c6,a0],0x10000000000),
([p6,b0,d4,c6,a0],0x10000000000),
([r8,b0,d4,c6,a0],0x10000000000),
([c0,p8,d4,c6,a0],0x10000000000),
([c0,n7,d4,c6,a0],0x10000000000),
([e5,d9,b0,n5,a0],0x10000000000),
([d5,c0,b0,J8,a0],0x10000000000),
([c0,b0,c6,a57,a0],0x10000000000),
([c0,b0,c6,a0v,a0],0x10000000000),
([c0,b0,l4,i7,a0],0x10000000000),
([c0,b0,c6,a4S,a0],0x10000000000),
([d5,c0,b0,q5,a0],0x10000000000),
([i0,c0,b0,q5,a0],0x10000000000),
([g5,c0,b0,q5,a0],0x10000000000),
([e4,c0,b0,q5,a0],0x10000000000),
([c0,b0,f7,q5,a0],0x10000000000),
([q3,b0,c6,q5,a0],0x10000000000),
([c0,b0,c6,q5,a0],0x10000000000),
([q2,b0,c6,q5,a0],0x10000000000),
([c0,b0,c6,a3J,a0],0x10000000000),
([i3,c0,b0,s0,a0],0x10000000000),
([e5,c0,b0,s0,a0],0x10000000000),
([g6,c0,b0,s0,a0],0x10000000000),
([d5,c0,b0,s0,a0],0x10000000000),
([c9,c0,b0,s0,a0],0x10000000000),
([c0,d3,b0,s0,a0],0x10000000000),
([c0,b0,d4,s0,a0],0x10000000000),
([c0,b0,q5,s0,a0],0x10000000000),
([c0,l8,b0,l5,a0],0x10000000000),
([c0,b0,c6,a38,a0],0x10000000000),
([d8,e4,b0,m5,a0],0x10000000000),
([d5,c0,b0,m5,a0],0x10000000000),
([i0,c0,b0,m5,a0],0x10000000000),
([g5,c0,b0,m5,a0],0x10000000000),
([e4,c0,b0,m5,a0],0x10000000000),
([c0,b0,f7,m5,a0],0x10000000000),
([c0,l9,c6,m5,a0],0x10000000000),
([c0,b0,c6,m5,a0],0x10000000000),
([c0,i8,c6,m5,a0],0x10000000000),
([c0,b0,c6,a1V,a0],0x10000000000),
([e5,d9,b0,n9,a0],0x10000000000),
([i3,c0,b0,n9,a0],0x10000000000),
([e5,c0,b0,n9,a0],0x10000000000),
([g6,c0,b0,n9,a0],0x10000000000),
([d5,c0,b0,n9,a0],0x10000000000),
([c9,c0,b0,n9,a0],0x10000000000),
([c0,d3,b0,n9,a0],0x10000000000),
([c0,b0,d4,n9,a0],0x10000000000),
([c0,b0,m5,n9,a0],0x10000000000),
([c0,b0,c6,a08,a0],0x10000000000),
([v0,b0,c6,j7,a0],0x10000000000),
([t0,c0,b0,o5,a0],0x10000000000),
([d6,c9,b0,e7,a0],0x10000000000),
([d9,b0,d4,e7,a0],0x10000000000),
([m9,b0,c6,e7,a0],0x10000000000),
([l8,b0,c6,e7,a0],0x10000000000),
([c0,b0,q5,e7,a0],0x10000000000),
([c0,b0,m5,e7,a0],0x10000000000),
([c0,b0,c6,a17,a0],0x10000000000),
([i4,c0,b0,c6,F6],0x10000000000),
([v0,c0,c6,j8,a0],0x10000000000),
([u4,c0,b0,j4,a0],0x10000000000),
([d6,c0,d3,e9,a0],0x10000000000),
([g7,c0,d4,e9,a0],0x10000000000),
([c0,q9,c6,e9,a0],0x10000000000),
([c0,l4,c6,e9,a0],0x10000000000),
([c0,b0,q5,e9,a0],0x10000000000),
([c0,b0,m5,e9,a0],0x10000000000),
([c0,b0,c6,a0K,a0],0x10000000000),
([i4,c0,b0,c6,H8],0x10000000000),
([c0,b0,r7,f9,a0],0x10000000000),
([c0,b0,n6,f9,a0],0x10000000000),
([c0,b0,k8,f9,a0],0x10000000000),
([c0,p5,c6,f9,a0],0x10000000000),
([c0,n4,c6,f9,a0],0x10000000000),
([c0,k7,c6,f9,a0],0x10000000000),
([p3,b0,c6,f9,a0],0x10000000000),
([r5,b0,c6,f9,a0],0x10000000000),
([k6,b0,c6,f9,a0],0x10000000000),
([d5,c0,b0,J2,a0],0x10000000000),
([e5,b0,c6,G2,a0],0x10000000000),
([c0,b0,c6,K2,a0],0x10000000000),
([c0,b0,c6,L0,a0],0x10000000000),
([t8,c0,b0,j2,a0],0x10000000000),
([c0,b0,o6,j2,a0],0x10000000000),
([t7,c0,c6,j2,a0],0x10000000000),
([c0,j1,c6,j2,a0],0x10000000000),
([e5,b0,c6,j2,a0],0x10000000000),
([d8,b0,c6,j2,a0],0x10000000000),
([d7,b0,c6,j2,a0],0x10000000000),
([g9,b0,c6,j2,a0],0x10000000000),
([f3,b0,c6,j2,a0],0x10000000000),
([c0,b0,c6,j2,a0],0x10000000000),
([b0,e0,c6,j2,a0],0x10000000000),
([b0,c6,e7,j2,a0],0x10000000000),
([c0,b0,c6,a2b,a0],0x10000000000),
([c0,b0,c6,a1j,a0],0x10000000000),
([c0,b0,c6,M6,a0],0x10000000000),
([u6,c0,b0,o9,a0],0x10000000000),
([c0,b0,j6,o9,a0],0x10000000000),
([g6,c0,c6,o9,a0],0x10000000000),
([g4,c0,c6,o9,a0],0x10000000000),
([h8,c0,c6,o9,a0],0x10000000000),
([e3,c0,c6,o9,a0],0x10000000000),
([c0,f5,c6,o9,a0],0x10000000000),
([u5,b0,c6,o9,a0],0x10000000000),
([j5,b0,c6,o9,a0],0x10000000000),
([c0,b0,c6,o9,a0],0x10000000000),
([c0,e0,c6,o9,a0],0x10000000000),
([c0,c6,e9,o9,a0],0x10000000000),
([c0,b0,c6,a3Z,a0],0x10000000000),
([c0,b0,c6,a0W,a0],0x10000000000),
([d5,c0,b0,k2,a0],0x10000000000),
([i0,c0,b0,k2,a0],0x10000000000),
([g5,c0,b0,k2,a0],0x10000000000),
([e4,c0,b0,k2,a0],0x10000000000),
([c0,b0,c6,a0F,a0],0x10000000000),
([c0,b0,f7,k2,a0],0x10000000000),
([v2,c0,c6,k2,a0],0x10000000000),
([c0,k1,c6,k2,a0],0x10000000000),
([v1,b0,c6,k2,a0],0x10000000000),
([k0,b0,c6,k2,a0],0x10000000000),
([c0,b0,c6,k2,a0],0x10000000000),
([c0,b0,e7,k2,a0],0x10000000000),
([c0,b0,e9,k2,a0],0x10000000000),
([c0,b0,c6,a3N,a0],0x10000000000),
([c0,b0,c6,a1Z,a0],0x10000000000),
([d8,e4,m7,c5,a0],0x10000000000),
([c0,b0,c6,a1M,a0],0x10000000000),
([v5,v6,c0,c5,a0],0x10000000000),
([t8,t7,c0,c5,a0],0x10000000000),
([v9,v8,c0,c5,a0],0x10000000000),
([s8,s9,c0,c5,a0],0x10000000000),
([n8,o0,c0,c5,a0],0x10000000000),
([d7,e3,l6,c5,a0],0x10000000000),
([z8,c0,d2,c5,a0],0x10000000000),
([G9,c0,d2,c5,a0],0x10000000000),
([B0,c0,d2,c5,a0],0x10000000000),
([z6,c0,d2,c5,a0],0x10000000000),
([d5,c0,p9,c5,a0],0x10000000000),
([i0,c0,p9,c5,a0],0x10000000000),
([g5,c0,p9,c5,a0],0x10000000000),
([e4,c0,p9,c5,a0],0x10000000000),
([g6,c0,s1,c5,a0],0x10000000000),
([g4,c0,s1,c5,a0],0x10000000000),
([h8,c0,s1,c5,a0],0x10000000000),
([e3,c0,s1,c5,a0],0x10000000000),
([c0,b0,c6,a3A,a0],0x10000000000),
([d8,e4,l9,c5,a0],0x10000000000),
([d5,c0,l9,c5,a0],0x10000000000),
([i0,c0,l9,c5,a0],0x10000000000),
([g5,c0,l9,c5,a0],0x10000000000),
([e4,c0,l9,c5,a0],0x10000000000),
([c0,s1,f5,c5,a0],0x10000000000),
([t8,c0,j1,c5,a0],0x10000000000),
([d5,c0,k1,c5,a0],0x10000000000),
([i0,c0,k1,c5,a0],0x10000000000),
([g5,c0,k1,c5,a0],0x10000000000),
([e4,c0,k1,c5,a0],0x10000000000),
([v4,v6,b0,c5,a0],0x10000000000),
([u2,u3,b0,c5,a0],0x10000000000),
([d8,e4,b0,c5,a0],0x10000000000),
([A6,e4,b0,c5,a0],0x10000000000),
([B5,e4,b0,c5,a0],0x10000000000),
([z1,e4,b0,c5,a0],0x10000000000),
([z3,e4,b0,c5,a0],0x10000000000),
([d8,y8,b0,c5,a0],0x10000000000),
([d8,z6,b0,c5,a0],0x10000000000),
([d8,A8,b0,c5,a0],0x10000000000),
([u6,u5,b0,c5,a0],0x10000000000),
([v9,v7,b0,c5,a0],0x10000000000),
([d8,s3,b0,c5,a0],0x10000000000),
([e4,s3,b0,c5,a0],0x10000000000),
([d8,B3,b0,c5,a0],0x10000000000),
([v9,c0,k7,c5,a0],0x10000000000),
([y6,d1,b0,c5,a0],0x10000000000),
([E9,d1,b0,c5,a0],0x10000000000),
([B8,d1,b0,c5,a0],0x10000000000),
([s3,d1,b0,c5,a0],0x10000000000),
([d5,p7,b0,c5,a0],0x10000000000),
([i0,p7,b0,c5,a0],0x10000000000),
([g5,p7,b0,c5,a0],0x10000000000),
([e4,p7,b0,c5,a0],0x10000000000),
([e5,o0,b0,c5,a0],0x10000000000),
([d8,o0,b0,c5,a0],0x10000000000),
([d7,o0,b0,c5,a0],0x10000000000),
([g9,o0,b0,c5,a0],0x10000000000),
([d5,q3,b0,c5,a0],0x10000000000),
([i0,q3,b0,c5,a0],0x10000000000),
([g5,q3,b0,c5,a0],0x10000000000),
([e4,q3,b0,c5,a0],0x10000000000),
([o0,f3,b0,c5,a0],0x10000000000),
([e4,J1,b0,c5,a0],0x10000000000),
([u6,j5,b0,c5,a0],0x10000000000),
([d5,k0,b0,c5,a0],0x10000000000),
([i0,k0,b0,c5,a0],0x10000000000),
([g5,k0,b0,c5,a0],0x10000000000),
([e4,k0,b0,c5,a0],0x10000000000),
([a4f,c0,b0,c5,a0],0x10000000000),
([a2v,c0,b0,c5,a0],0x10000000000),
([a31,c0,b0,c5,a0],0x10000000000),
([a4L,c0,b0,c5,a0],0x10000000000),
([v6,c0,b0,c5,a0],0x10000000000),
([v9,k6,b0,c5,a0],0x10000000000),
([a6b,c0,b0,c5,a0],0x10000000000),
([a1D,c0,b0,c5,a0],0x10000000000),
([a4N,c0,b0,c5,a0],0x10000000000),
([a6f,c0,b0,c5,a0],0x10000000000),
([N1,c0,b0,c5,a0],0x10000000000),
([a33,c0,b0,c5,a0],0x10000000000),
([a4X,c0,b0,c5,a0],0x10000000000),
([a3d,c0,b0,c5,a0],0x10000000000),
([a0h,c0,b0,c5,a0],0x10000000000),
([a2j,c0,b0,c5,a0],0x10000000000),
([t8,c0,b0,c5,a0],0x10000000000),
([a47,c0,b0,c5,a0],0x10000000000),
([u6,c0,b0,c5,a0],0x10000000000),
([a0E,c0,b0,c5,a0],0x10000000000),
([v9,c0,b0,c5,a0],0x10000000000),
([a2z,c0,b0,c5,a0],0x10000000000),
([a4j,c0,b0,c5,a0],0x10000000000),
([i5,c0,b0,c5,a0],0x10000000000),
([s5,c0,b0,c5,a0],0x10000000000),
([a0B,c0,b0,c5,a0],0x10000000000),
([a2R,c0,b0,c5,a0],0x10000000000),
([a63,c0,b0,c5,a0],0x10000000000),
([u3,c0,b0,c5,a0],0x10000000000),
([a45,c0,b0,c5,a0],0x10000000000),
([a1B,c0,b0,c5,a0],0x10000000000),
([B0,c0,b0,c5,a0],0x10000000000),
([M8,c0,b0,c5,a0],0x10000000000),
([a4B,c0,b0,c5,a0],0x10000000000),
([a5Z,c0,b0,c5,a0],0x10000000000),
([s9,c0,b0,c5,a0],0x10000000000),
([a2h,c0,b0,c5,a0],0x10000000000),
([s3,c0,b0,c5,a0],0x10000000000),
([a1w,c0,b0,c5,a0],0x10000000000),
([a1x,c0,b0,c5,a0],0x10000000000),
([a0e,c0,b0,c5,a0],0x10000000000),
([K0,c0,b0,c5,a0],0x10000000000),
([a4a,c0,b0,c5,a0],0x10000000000),
([a6a,c0,b0,c5,a0],0x10000000000),
([o0,c0,b0,c5,a0],0x10000000000),
([a2L,c0,b0,c5,a0],0x10000000000),
([h9,p0,b0,c5,a0],0x10000000000),
([d8,p0,b0,c5,a0],0x10000000000),
([g4,p0,b0,c5,a0],0x10000000000),
([d6,p0,b0,c5,a0],0x10000000000),
([d1,p0,b0,c5,a0],0x10000000000),
([o0,p0,b0,c5,a0],0x10000000000),
([d8,J3,b0,c5,a0],0x10000000000),
([c0,a1y,b0,c5,a0],0x10000000000),
([c0,L5,b0,c5,a0],0x10000000000),
([c0,a4M,b0,c5,a0],0x10000000000),
([e5,l6,b0,c5,a0],0x10000000000),
([d8,l6,b0,c5,a0],0x10000000000),
([d7,l6,b0,c5,a0],0x10000000000),
([g9,l6,b0,c5,a0],0x10000000000),
([f3,l6,b0,c5,a0],0x10000000000),
([c0,l6,b0,c5,a0],0x10000000000),
([c0,a1d,b0,c5,a0],0x10000000000),
([c0,a19,b0,c5,a0],0x10000000000),
([h9,q6,b0,c5,a0],0x10000000000),
([d8,q6,b0,c5,a0],0x10000000000),
([g4,q6,b0,c5,a0],0x10000000000),
([d6,q6,b0,c5,a0],0x10000000000),
([d1,q6,b0,c5,a0],0x10000000000),
([l6,q6,b0,c5,a0],0x10000000000),
([p0,d2,b0,c5,a0],0x10000000000),
([q6,d2,b0,c5,a0],0x10000000000),
([c0,a2q,b0,c5,a0],0x10000000000),
([r9,s1,b0,c5,a0],0x10000000000),
([c0,a6e,b0,c5,a0],0x10000000000),
([c0,s1,b0,c5,a0],0x10000000000),
([r8,s1,b0,c5,a0],0x10000000000),
([c0,a4v,b0,c5,a0],0x10000000000),
([h9,c0,p4,c5,a0],0x10000000000),
([d8,c0,p4,c5,a0],0x10000000000),
([g4,c0,p4,c5,a0],0x10000000000),
([d6,c0,p4,c5,a0],0x10000000000),
([d1,c0,p4,c5,a0],0x10000000000),
([c0,d2,p4,c5,a0],0x10000000000),
([c0,s1,p4,c5,a0],0x10000000000),
([d8,e4,i8,c5,a0],0x10000000000),
([c0,b0,a3p,c5,a0],0x10000000000),
([c0,b0,N5,c5,a0],0x10000000000),
([c0,b0,a32,c5,a0],0x10000000000),
([d7,e3,k9,c5,a0],0x10000000000),
([g6,c0,k9,c5,a0],0x10000000000),
([g4,c0,k9,c5,a0],0x10000000000),
([h8,c0,k9,c5,a0],0x10000000000),
([e3,c0,k9,c5,a0],0x10000000000),
([c0,f5,k9,c5,a0],0x10000000000),
([c0,b0,k9,c5,a0],0x10000000000),
([c0,b0,a0Q,c5,a0],0x10000000000),
([c0,b0,a0M,c5,a0],0x10000000000),
([d8,e4,m6,c5,a0],0x10000000000),
([h9,c0,m6,c5,a0],0x10000000000),
([d8,c0,m6,c5,a0],0x10000000000),
([g4,c0,m6,c5,a0],0x10000000000),
([d6,c0,m6,c5,a0],0x10000000000),
([d1,c0,m6,c5,a0],0x10000000000),
([c0,d2,m6,c5,a0],0x10000000000),
([c0,k9,m6,c5,a0],0x10000000000),
([o0,c0,n7,c5,a0],0x10000000000),
([c0,b0,a0A,c5,a0],0x10000000000),
([u3,b0,j3,c5,a0],0x10000000000),
([s9,c0,i9,c5,a0],0x10000000000),
([g5,d1,e0,c5,a0],0x10000000000),
([e4,d2,e0,c5,a0],0x10000000000),
([c0,s1,e0,c5,a0],0x10000000000),
([o0,b0,e0,c5,a0],0x10000000000),
([l6,b0,e0,c5,a0],0x10000000000),
([c0,k9,e0,c5,a0],0x10000000000),
([p0,b0,d4,c5,a0],0x10000000000),
([q6,b0,d4,c5,a0],0x10000000000),
([c0,p4,d4,c5,a0],0x10000000000),
([c0,m6,d4,c5,a0],0x10000000000),
([c0,b0,a0y,c5,a0],0x10000000000),
([c0,b0,a4W,c5,a0],0x10000000000),
([r5,b0,r7,c5,a0],0x10000000000),
([c0,b0,r7,c5,a0],0x10000000000),
([r0,b0,r7,c5,a0],0x10000000000),
([c0,b0,a4n,c5,a0],0x10000000000),
([c0,b0,a3c,c5,a0],0x10000000000),
([c0,n4,n6,c5,a0],0x10000000000),
([c0,b0,n6,c5,a0],0x10000000000),
([c0,n0,n6,c5,a0],0x10000000000),
([c0,b0,a2D,c5,a0],0x10000000000),
([c0,b0,a0b,c5,a0],0x10000000000),
([c0,b0,a1b,c5,a0],0x10000000000),
([c0,b0,a0O,c5,a0],0x10000000000),
([c0,p9,f7,c5,a0],0x10000000000),
([c0,l9,f7,c5,a0],0x10000000000),
([c0,k1,f7,c5,a0],0x10000000000),
([p7,b0,f7,c5,a0],0x10000000000),
([q3,b0,f7,c5,a0],0x10000000000),
([k0,b0,f7,c5,a0],0x10000000000),
([d8,b0,G1,c5,a0],0x10000000000),
([c0,b0,K1,c5,a0],0x10000000000),
([t7,c0,o6,c5,a0],0x10000000000),
([c0,b0,L8,c5,a0],0x10000000000),
([c0,j1,o6,c5,a0],0x10000000000),
([e5,b0,o6,c5,a0],0x10000000000),
([d8,b0,o6,c5,a0],0x10000000000),
([d7,b0,o6,c5,a0],0x10000000000),
([g9,b0,o6,c5,a0],0x10000000000),
([f3,b0,o6,c5,a0],0x10000000000),
([c0,b0,o6,c5,a0],0x10000000000),
([c0,b0,a2P,c5,a0],0x10000000000),
([b0,e0,o6,c5,a0],0x10000000000),
([c0,b0,a1h,c5,a0],0x10000000000),
([g6,c0,j6,c5,a0],0x10000000000),
([g4,c0,j6,c5,a0],0x10000000000),
([h8,c0,j6,c5,a0],0x10000000000),
([e3,c0,j6,c5,a0],0x10000000000),
([c0,b0,N8,c5,a0],0x10000000000),
([c0,f5,j6,c5,a0],0x10000000000),
([u5,b0,j6,c5,a0],0x10000000000),
([j5,b0,j6,c5,a0],0x10000000000),
([c0,b0,j6,c5,a0],0x10000000000),
([c0,b0,a4z,c5,a0],0x10000000000),
([c0,e0,j6,c5,a0],0x10000000000),
([c0,b0,a0U,c5,a0],0x10000000000),
([c0,b0,a0D,c5,a0],0x10000000000),
([v4,v5,c6,c5,a0],0x10000000000),
([u8,u9,c6,c5,a0],0x10000000000),
([d7,e3,c6,c5,a0],0x10000000000),
([A0,e3,c6,c5,a0],0x10000000000),
([z3,e3,c6,c5,a0],0x10000000000),
([B8,e3,c6,c5,a0],0x10000000000),
([C1,e3,c6,c5,a0],0x10000000000),
([d7,C0,c6,c5,a0],0x10000000000),
([d7,B7,c6,c5,a0],0x10000000000),
([d7,z6,c6,c5,a0],0x10000000000),
([d7,A3,c6,c5,a0],0x10000000000),
([v2,v1,c6,c5,a0],0x10000000000),
([v8,v7,c6,c5,a0],0x10000000000),
([d7,s2,c6,c5,a0],0x10000000000),
([e3,s2,c6,c5,a0],0x10000000000),
([B6,d0,c6,c5,a0],0x10000000000),
([B5,d0,c6,c5,a0],0x10000000000),
([E2,d0,c6,c5,a0],0x10000000000),
([s2,d0,c6,c5,a0],0x10000000000),
([g6,r9,c6,c5,a0],0x10000000000),
([g4,r9,c6,c5,a0],0x10000000000),
([h8,r9,c6,c5,a0],0x10000000000),
([e3,r9,c6,c5,a0],0x10000000000),
([e5,n8,c6,c5,a0],0x10000000000),
([d8,n8,c6,c5,a0],0x10000000000),
([d7,n8,c6,c5,a0],0x10000000000),
([g9,n8,c6,c5,a0],0x10000000000),
([g6,q7,c6,c5,a0],0x10000000000),
([g4,q7,c6,c5,a0],0x10000000000),
([h8,q7,c6,c5,a0],0x10000000000),
([e3,q7,c6,c5,a0],0x10000000000),
([e5,m7,c6,c5,a0],0x10000000000),
([d8,m7,c6,c5,a0],0x10000000000),
([d7,m7,c6,c5,a0],0x10000000000),
([g9,m7,c6,c5,a0],0x10000000000),
([v8,c0,k8,c5,a0],0x10000000000),
([n8,f3,c6,c5,a0],0x10000000000),
([m7,f3,c6,c5,a0],0x10000000000),
([e3,I2,c6,c5,a0],0x10000000000),
([g6,j5,c6,c5,a0],0x10000000000),
([g4,j5,c6,c5,a0],0x10000000000),
([h8,j5,c6,c5,a0],0x10000000000),
([e3,j5,c6,c5,a0],0x10000000000),
([v2,k0,c6,c5,a0],0x10000000000),
([a5d,c0,c6,c5,a0],0x10000000000),
([a2u,c0,c6,c5,a0],0x10000000000),
([a2Z,c0,c6,c5,a0],0x10000000000),
([a5J,c0,c6,c5,a0],0x10000000000),
([v5,c0,c6,c5,a0],0x10000000000),
([a1I,c0,c6,c5,a0],0x10000000000),
([a2V,c0,c6,c5,a0],0x10000000000),
([a67,c0,c6,c5,a0],0x10000000000),
([u9,c0,c6,c5,a0],0x10000000000),
([a53,c0,c6,c5,a0],0x10000000000),
([a69,c0,c6,c5,a0],0x10000000000),
([a0t,c0,c6,c5,a0],0x10000000000),
([a5L,c0,c6,c5,a0],0x10000000000),
([v8,k6,c6,c5,a0],0x10000000000),
([a0s,c0,c6,c5,a0],0x10000000000),
([a6j,c0,c6,c5,a0],0x10000000000),
([N0,c0,c6,c5,a0],0x10000000000),
([a37,c0,c6,c5,a0],0x10000000000),
([a5V,c0,c6,c5,a0],0x10000000000),
([a3b,c0,c6,c5,a0],0x10000000000),
([a1s,c0,c6,c5,a0],0x10000000000),
([a2i,c0,c6,c5,a0],0x10000000000),
([t7,c0,c6,c5,a0],0x10000000000),
([a55,c0,c6,c5,a0],0x10000000000),
([v2,c0,c6,c5,a0],0x10000000000),
([a1L,c0,c6,c5,a0],0x10000000000),
([v8,c0,c6,c5,a0],0x10000000000),
([a2x,c0,c6,c5,a0],0x10000000000),
([a5h,c0,c6,c5,a0],0x10000000000),
([q1,c0,c6,c5,a0],0x10000000000),
([B1,c0,c6,c5,a0],0x10000000000),
([B0,c0,c6,c5,a0],0x10000000000),
([M7,c0,c6,c5,a0],0x10000000000),
([a5z,c0,c6,c5,a0],0x10000000000),
([a5X,c0,c6,c5,a0],0x10000000000),
([s8,c0,c6,c5,a0],0x10000000000),
([a2f,c0,c6,c5,a0],0x10000000000),
([a1p,c0,c6,c5,a0],0x10000000000),
([s2,c0,c6,c5,a0],0x10000000000),
([a0m,c0,c6,c5,a0],0x10000000000),
([a0n,c0,c6,c5,a0],0x10000000000),
([K8,c0,c6,c5,a0],0x10000000000),
([a58,c0,c6,c5,a0],0x10000000000),
([a68,c0,c6,c5,a0],0x10000000000),
([n8,c0,c6,c5,a0],0x10000000000),
([a2J,c0,c6,c5,a0],0x10000000000),
([L6,c0,c6,c5,a0],0x10000000000),
([a5K,c0,c6,c5,a0],0x10000000000),
([m7,c0,c6,c5,a0],0x10000000000),
([a25,c0,c6,c5,a0],0x10000000000),
([a21,c0,c6,c5,a0],0x10000000000),
([h7,r0,c6,c5,a0],0x10000000000),
([d7,r0,c6,c5,a0],0x10000000000),
([g5,r0,c6,c5,a0],0x10000000000),
([g7,r0,c6,c5,a0],0x10000000000),
([d0,r0,c6,c5,a0],0x10000000000),
([n8,r0,c6,c5,a0],0x10000000000),
([h7,q2,c6,c5,a0],0x10000000000),
([d7,q2,c6,c5,a0],0x10000000000),
([g5,q2,c6,c5,a0],0x10000000000),
([g7,q2,c6,c5,a0],0x10000000000),
([d0,q2,c6,c5,a0],0x10000000000),
([m7,q2,c6,c5,a0],0x10000000000),
([c0,a0o,c6,c5,a0],0x10000000000),
([d7,I3,c6,c5,a0],0x10000000000),
([v7,b0,k8,c5,a0],0x10000000000),
([c0,k7,k8,c5,a0],0x10000000000),
([k6,b0,k8,c5,a0],0x10000000000),
([c0,b0,k8,c5,a0],0x10000000000),
([r0,d2,c6,c5,a0],0x10000000000),
([q2,d2,c6,c5,a0],0x10000000000),
([c0,a2s,c6,c5,a0],0x10000000000),
([p7,p9,c6,c5,a0],0x10000000000),
([c0,a6i,c6,c5,a0],0x10000000000),
([c0,p9,c6,c5,a0],0x10000000000),
([p6,p9,c6,c5,a0],0x10000000000),
([c0,a5t,c6,c5,a0],0x10000000000),
([c0,b0,a4r,c5,a0],0x10000000000),
([c0,b0,a2H,c5,a0],0x10000000000),
([c0,O5,c6,c5,a0],0x10000000000),
([c0,a36,c6,c5,a0],0x10000000000),
([c0,l9,c6,c5,a0],0x10000000000),
([c0,a1T,c6,c5,a0],0x10000000000),
([c0,a1P,c6,c5,a0],0x10000000000),
([c0,b0,a2y,c5,a0],0x10000000000),
([c0,a1H,c6,c5,a0],0x10000000000),
([c0,b0,a4i,c5,a0],0x10000000000),
([r0,d3,c6,c5,a0],0x10000000000),
([q2,d3,c6,c5,a0],0x10000000000),
([c0,a1F,c6,c5,a0],0x10000000000),
([c0,a5U,c6,c5,a0],0x10000000000),
([p3,p5,c6,c5,a0],0x10000000000),
([c0,p5,c6,c5,a0],0x10000000000),
([p0,p5,c6,c5,a0],0x10000000000),
([c0,a5l,c6,c5,a0],0x10000000000),
([c0,a3a,c6,c5,a0],0x10000000000),
([c0,n4,c6,c5,a0],0x10000000000),
([c0,a2B,c6,c5,a0],0x10000000000),
([c0,a1m,c6,c5,a0],0x10000000000),
([c0,a23,c6,c5,a0],0x10000000000),
([c0,a1R,c6,c5,a0],0x10000000000),
([r9,f5,c6,c5,a0],0x10000000000),
([q7,f5,c6,c5,a0],0x10000000000),
([j5,f5,c6,c5,a0],0x10000000000),
([d7,G0,c6,c5,a0],0x10000000000),
([e5,j1,c6,c5,a0],0x10000000000),
([d8,j1,c6,c5,a0],0x10000000000),
([d7,j1,c6,c5,a0],0x10000000000),
([c0,K9,c6,c5,a0],0x10000000000),
([g9,j1,c6,c5,a0],0x10000000000),
([c0,L7,c6,c5,a0],0x10000000000),
([f3,j1,c6,c5,a0],0x10000000000),
([c0,j1,c6,c5,a0],0x10000000000),
([c0,a2N,c6,c5,a0],0x10000000000),
([c0,a29,c6,c5,a0],0x10000000000),
([v1,k1,c6,c5,a0],0x10000000000),
([c0,O8,c6,c5,a0],0x10000000000),
([k0,k1,c6,c5,a0],0x10000000000),
([c0,k1,c6,c5,a0],0x10000000000),
([c0,a5x,c6,c5,a0],0x10000000000),
([a5c,b0,c6,c5,a0],0x10000000000),
([a4e,b0,c6,c5,a0],0x10000000000),
([a4J,b0,c6,c5,a0],0x10000000000),
([a5H,b0,c6,c5,a0],0x10000000000),
([v4,b0,c6,c5,a0],0x10000000000),
([a3w,b0,c6,c5,a0],0x10000000000),
([a4F,b0,c6,c5,a0],0x10000000000),
([a65,b0,c6,c5,a0],0x10000000000),
([u8,b0,c6,c5,a0],0x10000000000),
([a51,b0,c6,c5,a0],0x10000000000),
([a5D,b0,c6,c5,a0],0x10000000000),
([a61,b0,c6,c5,a0],0x10000000000),
([u2,b0,c6,c5,a0],0x10000000000),
([a43,b0,c6,c5,a0],0x10000000000),
([a3j,b0,c6,c5,a0],0x10000000000),
([c0,a1X,c6,c5,a0],0x10000000000),
([a6d,b0,c6,c5,a0],0x10000000000),
([a0q,b0,c6,c5,a0],0x10000000000),
([a5P,b0,c6,c5,a0],0x10000000000),
([v7,k7,c6,c5,a0],0x10000000000),
([a0p,b0,c6,c5,a0],0x10000000000),
([a6h,b0,c6,c5,a0],0x10000000000),
([a1z,b0,c6,c5,a0],0x10000000000),
([a4R,b0,c6,c5,a0],0x10000000000),
([a5T,b0,c6,c5,a0],0x10000000000),
([a4V,b0,c6,c5,a0],0x10000000000),
([a3m,b0,c6,c5,a0],0x10000000000),
([a46,b0,c6,c5,a0],0x10000000000),
([u5,b0,c6,c5,a0],0x10000000000),
([a54,b0,c6,c5,a0],0x10000000000),
([v1,b0,c6,c5,a0],0x10000000000),
([a3z,b0,c6,c5,a0],0x10000000000),
([v7,b0,c6,c5,a0],0x10000000000),
([a4h,b0,c6,c5,a0],0x10000000000),
([a5f,b0,c6,c5,a0],0x10000000000),
([q0,b0,c6,c5,a0],0x10000000000),
([s4,b0,c6,c5,a0],0x10000000000),
([s3,b0,c6,c5,a0],0x10000000000),
([a1u,b0,c6,c5,a0],0x10000000000),
([s2,b0,c6,c5,a0],0x10000000000),
([c0,a1K,c6,c5,a0],0x10000000000),
([a0j,b0,c6,c5,a0],0x10000000000),
([a0k,b0,c6,c5,a0],0x10000000000),
([M4,b0,c6,c5,a0],0x10000000000),
([a59,b0,c6,c5,a0],0x10000000000),
([a6c,b0,c6,c5,a0],0x10000000000),
([r9,b0,c6,c5,a0],0x10000000000),
([a4t,b0,c6,c5,a0],0x10000000000),
([N6,b0,c6,c5,a0],0x10000000000),
([a5O,b0,c6,c5,a0],0x10000000000),
([q7,b0,c6,c5,a0],0x10000000000),
([a3T,b0,c6,c5,a0],0x10000000000),
([a3P,b0,c6,c5,a0],0x10000000000),
([k6,k7,c6,c5,a0],0x10000000000),
([c0,k7,c6,c5,a0],0x10000000000),
([c0,a5p,c6,c5,a0],0x10000000000),
([a4c,b0,c6,c5,a0],0x10000000000),
([a6g,b0,c6,c5,a0],0x10000000000),
([p7,b0,c6,c5,a0],0x10000000000),
([a5r,b0,c6,c5,a0],0x10000000000),
([O6,b0,c6,c5,a0],0x10000000000),
([c0,a2F,c6,c5,a0],0x10000000000),
([a4Q,b0,c6,c5,a0],0x10000000000),
([q3,b0,c6,c5,a0],0x10000000000),
([a3H,b0,c6,c5,a0],0x10000000000),
([a3D,b0,c6,c5,a0],0x10000000000),
([c0,a2w,c6,c5,a0],0x10000000000),
([a3v,b0,c6,c5,a0],0x10000000000),
([c0,a5g,c6,c5,a0],0x10000000000),
([a3t,b0,c6,c5,a0],0x10000000000),
([a5S,b0,c6,c5,a0],0x10000000000),
([p3,b0,c6,c5,a0],0x10000000000),
([a5j,b0,c6,c5,a0],0x10000000000),
([a4U,b0,c6,c5,a0],0x10000000000),
([r5,b0,c6,c5,a0],0x10000000000),
([a4l,b0,c6,c5,a0],0x10000000000),
([a3g,b0,c6,c5,a0],0x10000000000),
([a3R,b0,c6,c5,a0],0x10000000000),
([a3F,b0,c6,c5,a0],0x10000000000),
([M5,b0,c6,c5,a0],0x10000000000),
([N7,b0,c6,c5,a0],0x10000000000),
([j5,b0,c6,c5,a0],0x10000000000),
([a4x,b0,c6,c5,a0],0x10000000000),
([a3X,b0,c6,c5,a0],0x10000000000),
([O7,b0,c6,c5,a0],0x10000000000),
([k0,b0,c6,c5,a0],0x10000000000),
([a5v,b0,c6,c5,a0],0x10000000000),
([a3L,b0,c6,c5,a0],0x10000000000),
([a3y,b0,c6,c5,a0],0x10000000000),
([k6,b0,c6,c5,a0],0x10000000000),
([a5n,b0,c6,c5,a0],0x10000000000),
([a4p,b0,c6,c5,a0],0x10000000000),
([a4g,b0,c6,c5,a0],0x10000000000),
([a5e,b0,c6,c5,a0],0x10000000000),
([c0,b0,c6,c5,a0],0x10000000000),
([a4o,b0,c6,c5,a0],0x10000000000),
([a5m,b0,c6,c5,a0],0x10000000000),
([a3K,b0,c6,c5,a0],0x10000000000),
([a5u,b0,c6,c5,a0],0x10000000000),
([a3W,b0,c6,c5,a0],0x10000000000),
([a4w,b0,c6,c5,a0],0x10000000000),
([a3E,b0,c6,c5,a0],0x10000000000),
([a3Q,b0,c6,c5,a0],0x10000000000),
([a3f,b0,c6,c5,a0],0x10000000000),
([a4k,b0,c6,c5,a0],0x10000000000),
([r0,b0,c6,c5,a0],0x10000000000),
([a5i,b0,c6,c5,a0],0x10000000000),
([p0,b0,c6,c5,a0],0x10000000000),
([N2,b0,c6,c5,a0],0x10000000000),
([a3u,b0,c6,c5,a0],0x10000000000),
([c0,a2E,c6,c5,a0],0x10000000000),
([c0,a5o,c6,c5,a0],0x10000000000),
([a3C,b0,c6,c5,a0],0x10000000000),
([a3G,b0,c6,c5,a0],0x10000000000),
([q2,b0,c6,c5,a0],0x10000000000),
([a4Z,b0,c6,c5,a0],0x10000000000),
([a5q,b0,c6,c5,a0],0x10000000000),
([p6,b0,c6,c5,a0],0x10000000000),
([O2,b0,c6,c5,a0],0x10000000000),
([a3O,b0,c6,c5,a0],0x10000000000),
([a3S,b0,c6,c5,a0],0x10000000000),
([q6,b0,c6,c5,a0],0x10000000000),
([a41,b0,c6,c5,a0],0x10000000000),
([a4s,b0,c6,c5,a0],0x10000000000),
([r8,b0,c6,c5,a0],0x10000000000),
([P0,b0,c6,c5,a0],0x10000000000),
([a3h,b0,c6,c5,a0],0x10000000000),
([c0,a1W,c6,c5,a0],0x10000000000),
([c0,a5w,c6,c5,a0],0x10000000000),
([c0,a28,c6,c5,a0],0x10000000000),
([c0,a2M,c6,c5,a0],0x10000000000),
([c0,a1Q,c6,c5,a0],0x10000000000),
([c0,a22,c6,c5,a0],0x10000000000),
([c0,a1l,c6,c5,a0],0x10000000000),
([g8,n0,c6,c5,a0],0x10000000000),
([e3,n0,c6,c5,a0],0x10000000000),
([e4,n0,c6,c5,a0],0x10000000000),
([d9,n0,c6,c5,a0],0x10000000000),
([d0,n0,c6,c5,a0],0x10000000000),
([r9,n0,c6,c5,a0],0x10000000000),
([d1,n0,c6,c5,a0],0x10000000000),
([c0,a2A,c6,c5,a0],0x10000000000),
([c9,n0,c6,c5,a0],0x10000000000),
([c0,n0,c6,c5,a0],0x10000000000),
([c0,a5k,c6,c5,a0],0x10000000000),
([p3,p4,c6,c5,a0],0x10000000000),
([c0,p4,c6,c5,a0],0x10000000000),
([p0,p4,c6,c5,a0],0x10000000000),
([c0,L2,c6,c5,a0],0x10000000000),
([c0,b0,a2G,c5,a0],0x10000000000),
([c0,b0,a4q,c5,a0],0x10000000000),
([c0,a1G,c6,c5,a0],0x10000000000),
([c0,a1O,c6,c5,a0],0x10000000000),
([g8,i8,c6,c5,a0],0x10000000000),
([e3,i8,c6,c5,a0],0x10000000000),
([e4,i8,c6,c5,a0],0x10000000000),
([d9,i8,c6,c5,a0],0x10000000000),
([d0,i8,c6,c5,a0],0x10000000000),
([q7,i8,c6,c5,a0],0x10000000000),
([c0,a1S,c6,c5,a0],0x10000000000),
([d1,i8,c6,c5,a0],0x10000000000),
([c9,i8,c6,c5,a0],0x10000000000),
([c0,i8,c6,c5,a0],0x10000000000),
([c0,a4Y,c6,c5,a0],0x10000000000),
([c0,a5s,c6,c5,a0],0x10000000000),
([p7,p8,c6,c5,a0],0x10000000000),
([c0,p8,c6,c5,a0],0x10000000000),
([p6,p8,c6,c5,a0],0x10000000000),
([c0,M0,c6,c5,a0],0x10000000000),
([c0,a20,c6,c5,a0],0x10000000000),
([c0,a24,c6,c5,a0],0x10000000000),
([c0,m6,c6,c5,a0],0x10000000000),
([c0,a2d,c6,c5,a0],0x10000000000),
([c0,a2I,c6,c5,a0],0x10000000000),
([c0,n7,c6,c5,a0],0x10000000000),
([c0,O9,c6,c5,a0],0x10000000000),
([b0,a0l,c6,c5,a0],0x10000000000),
([e3,G3,c6,c5,a0],0x10000000000),
([c0,a1n,c6,c5,a0],0x10000000000),
([b0,a3i,c6,c5,a0],0x10000000000),
([c0,b0,a0T,c5,a0],0x10000000000),
([c0,a1o,c6,c5,a0],0x10000000000),
([b0,a42,c6,c5,a0],0x10000000000),
([c0,a2e,c6,c5,a0],0x10000000000),
([d0,y2,c6,c5,a0],0x10000000000),
([c0,a0u,c6,c5,a0],0x10000000000),
([b0,a0r,c6,c5,a0],0x10000000000),
([h7,j3,c6,c5,a0],0x10000000000),
([d7,j3,c6,c5,a0],0x10000000000),
([g5,j3,c6,c5,a0],0x10000000000),
([g7,j3,c6,c5,a0],0x10000000000),
([d0,j3,c6,c5,a0],0x10000000000),
([d2,j3,c6,c5,a0],0x10000000000),
([d3,j3,c6,c5,a0],0x10000000000),
([j1,j3,c6,c5,a0],0x10000000000),
([b0,j3,c6,c5,a0],0x10000000000),
([b0,a60,c6,c5,a0],0x10000000000),
([b0,a5C,c6,c5,a0],0x10000000000),
([g8,i9,c6,c5,a0],0x10000000000),
([e3,i9,c6,c5,a0],0x10000000000),
([e4,i9,c6,c5,a0],0x10000000000),
([d9,i9,c6,c5,a0],0x10000000000),
([d0,i9,c6,c5,a0],0x10000000000),
([d1,i9,c6,c5,a0],0x10000000000),
([c9,i9,c6,c5,a0],0x10000000000),
([j5,i9,c6,c5,a0],0x10000000000),
([c0,i9,c6,c5,a0],0x10000000000),
([c0,a5W,c6,c5,a0],0x10000000000),
([c0,a5y,c6,c5,a0],0x10000000000),
([E1,e0,c6,c5,a0],0x10000000000),
([s2,e0,c6,c5,a0],0x10000000000),
([B3,e0,c6,c5,a0],0x10000000000),
([B4,e0,c6,c5,a0],0x10000000000),
([w7,e0,c6,c5,a0],0x10000000000),
([w8,e0,c6,c5,a0],0x10000000000),
([d0,e0,c6,c5,a0],0x10000000000),
([r9,e0,c6,c5,a0],0x10000000000),
([n8,e0,c6,c5,a0],0x10000000000),
([q7,e0,c6,c5,a0],0x10000000000),
([m7,e0,c6,c5,a0],0x10000000000),
([j5,e0,c6,c5,a0],0x10000000000),
([j1,e0,c6,c5,a0],0x10000000000),
([c0,b0,a4y,c5,a0],0x10000000000),
([c0,b0,a1g,c5,a0],0x10000000000),
([c0,b0,a2O,c5,a0],0x10000000000),
([c0,b0,a0N,c5,a0],0x10000000000),
([c0,b0,a1a,c5,a0],0x10000000000),
([c0,b0,a0a,c5,a0],0x10000000000),
([c0,b0,a2C,c5,a0],0x10000000000),
([c0,n4,n5,c5,a0],0x10000000000),
([g8,b0,n5,c5,a0],0x10000000000),
([e3,b0,n5,c5,a0],0x10000000000),
([e4,b0,n5,c5,a0],0x10000000000),
([d9,b0,n5,c5,a0],0x10000000000),
([d0,b0,n5,c5,a0],0x10000000000),
([d1,b0,n5,c5,a0],0x10000000000),
([p7,b0,n5,c5,a0],0x10000000000),
([c9,b0,n5,c5,a0],0x10000000000),
([c0,b0,n5,c5,a0],0x10000000000),
([c0,n0,n5,c5,a0],0x10000000000),
([h7,c0,r6,c5,a0],0x10000000000),
([d7,c0,r6,c5,a0],0x10000000000),
([g5,c0,r6,c5,a0],0x10000000000),
([g7,c0,r6,c5,a0],0x10000000000),
([d0,c0,r6,c5,a0],0x10000000000),
([c0,d2,r6,c5,a0],0x10000000000),
([c0,p9,r6,c5,a0],0x10000000000),
([c0,d3,r6,c5,a0],0x10000000000),
([c0,b0,a4m,c5,a0],0x10000000000),
([r5,b0,r6,c5,a0],0x10000000000),
([c0,b0,r6,c5,a0],0x10000000000),
([r0,b0,r6,c5,a0],0x10000000000),
([c0,b0,K4,c5,a0],0x10000000000),
([c0,b0,c6,a1Y,a0],0x10000000000),
([c0,b0,c6,a3M,a0],0x10000000000),
([c0,b0,a0z,c5,a0],0x10000000000),
([c0,b0,a0L,c5,a0],0x10000000000),
([d7,e3,i7,c5,a0],0x10000000000),
([c0,b0,a0P,c5,a0],0x10000000000),
([g8,b0,i7,c5,a0],0x10000000000),
([e3,b0,i7,c5,a0],0x10000000000),
([e4,b0,i7,c5,a0],0x10000000000),
([d9,b0,i7,c5,a0],0x10000000000),
([d0,b0,i7,c5,a0],0x10000000000),
([d1,b0,i7,c5,a0],0x10000000000),
([q3,b0,i7,c5,a0],0x10000000000),
([c9,b0,i7,c5,a0],0x10000000000),
([c0,b0,i7,c5,a0],0x10000000000),
([c0,b0,c6,a0V,a0],0x10000000000),
([c0,b0,a40,c5,a0],0x10000000000),
([c0,b0,c6,a3Y,a0],0x10000000000),
([c0,b0,a4u,c5,a0],0x10000000000),
([r9,b0,s0,c5,a0],0x10000000000),
([c0,b0,s0,c5,a0],0x10000000000),
([r8,b0,s0,c5,a0],0x10000000000),
([c0,b0,L9,c5,a0],0x10000000000),
([c0,c6,a3o,c5,a0],0x10000000000),
([c0,b0,a18,c5,a0],0x10000000000),
([d7,e3,l5,c5,a0],0x10000000000),
([c0,b0,a1c,c5,a0],0x10000000000),
([h7,c0,l5,c5,a0],0x10000000000),
([d7,c0,l5,c5,a0],0x10000000000),
([g5,c0,l5,c5,a0],0x10000000000),
([g7,c0,l5,c5,a0],0x10000000000),
([d0,c0,l5,c5,a0],0x10000000000),
([c0,d2,l5,c5,a0],0x10000000000),
([c0,l9,l5,c5,a0],0x10000000000),
([c0,d3,l5,c5,a0],0x10000000000),
([c0,b0,l5,c5,a0],0x10000000000),
([c0,b0,a2c,c5,a0],0x10000000000),
([c0,b0,c6,a1i,a0],0x10000000000),
([c0,b0,c6,a2a,a0],0x10000000000),
([c0,b0,a2K,c5,a0],0x10000000000),
([n8,c0,n9,c5,a0],0x10000000000),
([c0,b0,n9,c5,a0],0x10000000000),
([c0,n7,n9,c5,a0],0x10000000000),
([c0,b0,O0,c5,a0],0x10000000000),
([b0,c6,a1v,c5,a0],0x10000000000),
([e4,b0,G4,c5,a0],0x10000000000),
([c0,b0,a0c,c5,a0],0x10000000000),
([c0,b0,a0d,c5,a0],0x10000000000),
([b0,c6,a50,c5,a0],0x10000000000),
([c0,b0,a2g,c5,a0],0x10000000000),
([d1,b0,y7,c5,a0],0x10000000000),
([c0,b0,a1E,c5,a0],0x10000000000),
([b0,c6,a1A,c5,a0],0x10000000000),
([h9,b0,j7,c5,a0],0x10000000000),
([d8,b0,j7,c5,a0],0x10000000000),
([g4,b0,j7,c5,a0],0x10000000000),
([d6,b0,j7,c5,a0],0x10000000000),
([d1,b0,j7,c5,a0],0x10000000000),
([d2,b0,j7,c5,a0],0x10000000000),
([b0,d4,j7,c5,a0],0x10000000000),
([b0,o6,j7,c5,a0],0x10000000000),
([u9,c6,j7,c5,a0],0x10000000000),
([b0,c6,j7,c5,a0],0x10000000000),
([b0,c6,a64,c5,a0],0x10000000000),
([b0,c6,a4E,c5,a0],0x10000000000),
([s8,c0,o5,c5,a0],0x10000000000),
([g8,b0,o5,c5,a0],0x10000000000),
([e3,b0,o5,c5,a0],0x10000000000),
([e4,b0,o5,c5,a0],0x10000000000),
([d9,b0,o5,c5,a0],0x10000000000),
([d0,b0,o5,c5,a0],0x10000000000),
([d1,b0,o5,c5,a0],0x10000000000),
([c9,b0,o5,c5,a0],0x10000000000),
([k0,b0,o5,c5,a0],0x10000000000),
([c0,b0,o5,c5,a0],0x10000000000),
([c0,b0,a5Y,c5,a0],0x10000000000),
([c0,b0,a4A,c5,a0],0x10000000000),
([c0,i9,o5,c5,a0],0x10000000000),
([g4,d0,e7,c5,a0],0x10000000000),
([e3,d2,e7,c5,a0],0x10000000000),
([c0,p9,e7,c5,a0],0x10000000000),
([c0,l9,e7,c5,a0],0x10000000000),
([c0,k1,e7,c5,a0],0x10000000000),
([E8,b0,e7,c5,a0],0x10000000000),
([B7,b0,e7,c5,a0],0x10000000000),
([s3,b0,e7,c5,a0],0x10000000000),
([y3,b0,e7,c5,a0],0x10000000000),
([w7,b0,e7,c5,a0],0x10000000000),
([w9,b0,e7,c5,a0],0x10000000000),
([d1,b0,e7,c5,a0],0x10000000000),
([p7,b0,e7,c5,a0],0x10000000000),
([o0,b0,e7,c5,a0],0x10000000000),
([q3,b0,e7,c5,a0],0x10000000000),
([k0,b0,e7,c5,a0],0x10000000000),
([l6,b0,e7,c5,a0],0x10000000000),
([b0,o6,e7,c5,a0],0x10000000000),
([n8,c6,e7,c5,a0],0x10000000000),
([m7,c6,e7,c5,a0],0x10000000000),
([j1,c6,e7,c5,a0],0x10000000000),
([c0,c6,a52,c5,a0],0x10000000000),
([c0,b0,a44,c5,a0],0x10000000000),
([c0,d2,z9,c5,a0],0x10000000000),
([c0,b0,a3s,c5,a0],0x10000000000),
([c0,c6,a3r,c5,a0],0x10000000000),
([h9,c0,j8,c5,a0],0x10000000000),
([d8,c0,j8,c5,a0],0x10000000000),
([g4,c0,j8,c5,a0],0x10000000000),
([d6,c0,j8,c5,a0],0x10000000000),
([d1,c0,j8,c5,a0],0x10000000000),
([c0,d2,j8,c5,a0],0x10000000000),
([c0,d4,j8,c5,a0],0x10000000000),
([c0,j6,j8,c5,a0],0x10000000000),
([u8,c6,j8,c5,a0],0x10000000000),
([c0,c6,j8,c5,a0],0x10000000000),
([c0,c6,a66,c5,a0],0x10000000000),
([c6,j7,j8,c5,a0],0x10000000000),
([c0,c6,a2U,c5,a0],0x10000000000),
([h7,c0,j4,c5,a0],0x10000000000),
([d7,c0,j4,c5,a0],0x10000000000),
([g5,c0,j4,c5,a0],0x10000000000),
([g7,c0,j4,c5,a0],0x10000000000),
([d0,c0,j4,c5,a0],0x10000000000),
([c0,d2,j4,c5,a0],0x10000000000),
([c0,d3,j4,c5,a0],0x10000000000),
([c0,k1,j4,c5,a0],0x10000000000),
([u2,b0,j4,c5,a0],0x10000000000),
([c0,b0,j4,c5,a0],0x10000000000),
([c0,b0,a62,c5,a0],0x10000000000),
([b0,j3,j4,c5,a0],0x10000000000),
([c0,b0,a2Q,c5,a0],0x10000000000),
([d8,d0,e9,c5,a0],0x10000000000),
([d7,d1,e9,c5,a0],0x10000000000),
([G7,c0,e9,c5,a0],0x10000000000),
([z3,c0,e9,c5,a0],0x10000000000),
([B0,c0,e9,c5,a0],0x10000000000),
([z4,c0,e9,c5,a0],0x10000000000),
([w7,c0,e9,c5,a0],0x10000000000),
([c0,w4,e9,c5,a0],0x10000000000),
([c0,d2,e9,c5,a0],0x10000000000),
([c0,p9,e9,c5,a0],0x10000000000),
([c0,s1,e9,c5,a0],0x10000000000),
([c0,l9,e9,c5,a0],0x10000000000),
([c0,k1,e9,c5,a0],0x10000000000),
([p7,b0,e9,c5,a0],0x10000000000),
([q3,b0,e9,c5,a0],0x10000000000),
([k0,b0,e9,c5,a0],0x10000000000),
([c0,k9,e9,c5,a0],0x10000000000),
([c0,j6,e9,c5,a0],0x10000000000),
([r9,c6,e9,c5,a0],0x10000000000),
([q7,c6,e9,c5,a0],0x10000000000),
([j5,c6,e9,c5,a0],0x10000000000),
([b0,c6,N3,c5,a0],0x10000000000),
([c0,c6,L3,c5,a0],0x10000000000),
([c0,b0,K5,c5,a0],0x10000000000),
([c0,d2,x5,c5,a0],0x10000000000),
([d1,b0,x5,c5,a0],0x10000000000),
([d0,c6,x5,c5,a0],0x10000000000),
([c0,b0,c6,a0J,a0],0x10000000000),
([c0,b0,c6,a0Z,a0],0x10000000000),
([c0,b0,c6,a07,a0],0x10000000000),
([d8,e4,b0,m0,a0],0x10000000000),
([c0,b0,c6,a1U,a0],0x10000000000),
([c0,l9,c6,m0,a0],0x10000000000),
([g8,b0,c6,m0,a0],0x10000000000),
([e3,b0,c6,m0,a0],0x10000000000),
([e4,b0,c6,m0,a0],0x10000000000),
([d9,b0,c6,m0,a0],0x10000000000),
([d0,b0,c6,m0,a0],0x10000000000),
([d1,b0,c6,m0,a0],0x10000000000),
([c9,b0,c6,m0,a0],0x10000000000),
([p3,b0,c6,m0,a0],0x10000000000),
([c0,b0,c6,m0,a0],0x10000000000),
([c0,i8,c6,m0,a0],0x10000000000),
([c0,b0,c6,a3I,a0],0x10000000000),
([h7,c0,c6,q4,a0],0x10000000000),
([d7,c0,c6,q4,a0],0x10000000000),
([g5,c0,c6,q4,a0],0x10000000000),
([g7,c0,c6,q4,a0],0x10000000000),
([d0,c0,c6,q4,a0],0x10000000000),
([c0,d2,c6,q4,a0],0x10000000000),
([c0,d3,c6,q4,a0],0x10000000000),
([c0,p5,c6,q4,a0],0x10000000000),
([q3,b0,c6,q4,a0],0x10000000000),
([c0,b0,c6,q4,a0],0x10000000000),
([q2,b0,c6,q4,a0],0x10000000000),
([c0,b0,c6,K3,a0],0x10000000000),
([c0,b0,c5,a56,a0],0x10000000000),
([d6,c0,b0,J4,a0],0x10000000000),
([c0,b0,c6,a0w,a0],0x10000000000),
([c0,b0,c6,a0H,a0],0x10000000000),
([c0,b0,k9,l0,a0],0x10000000000),
([c0,b0,c6,a0R,a0],0x10000000000),
([d7,e3,c6,l0,a0],0x10000000000),
([g8,b0,c6,l0,a0],0x10000000000),
([e3,b0,c6,l0,a0],0x10000000000),
([e4,b0,c6,l0,a0],0x10000000000),
([d9,b0,c6,l0,a0],0x10000000000),
([d0,b0,c6,l0,a0],0x10000000000),
([d1,b0,c6,l0,a0],0x10000000000),
([c9,b0,c6,l0,a0],0x10000000000),
([r5,b0,c6,l0,a0],0x10000000000),
([c0,b0,c6,l0,a0],0x10000000000),
([c0,b0,i7,l0,a0],0x10000000000),
([c0,b0,c6,a3e,a0],0x10000000000),
([h9,c0,b0,q8,a0],0x10000000000),
([d8,c0,b0,q8,a0],0x10000000000),
([g4,c0,b0,q8,a0],0x10000000000),
([d6,c0,b0,q8,a0],0x10000000000),
([d1,c0,b0,q8,a0],0x10000000000),
([c0,d2,b0,q8,a0],0x10000000000),
([c0,b0,c6,a3U,a0],0x10000000000),
([c0,b0,d4,q8,a0],0x10000000000),
([c0,b0,r7,q8,a0],0x10000000000),
([q7,b0,c6,q8,a0],0x10000000000),
([c0,b0,c6,q8,a0],0x10000000000),
([q6,b0,c6,q8,a0],0x10000000000),
([c0,b0,c6,L1,a0],0x10000000000),
([c0,c6,c5,a48,a0],0x10000000000),
([i4,c0,b0,c6,I7],0x10000000000),
([c0,b0,c6,a0X,a0],0x10000000000),
([c0,l6,b0,l7,a0],0x10000000000),
([c0,b0,c6,a1e,a0],0x10000000000),
([d7,e3,c6,l7,a0],0x10000000000),
([h7,c0,c6,l7,a0],0x10000000000),
([d7,c0,c6,l7,a0],0x10000000000),
([g5,c0,c6,l7,a0],0x10000000000),
([g7,c0,c6,l7,a0],0x10000000000),
([d0,c0,c6,l7,a0],0x10000000000),
([c0,d2,c6,l7,a0],0x10000000000),
([c0,d3,c6,l7,a0],0x10000000000),
([c0,n4,c6,l7,a0],0x10000000000),
([c0,b0,c6,l7,a0],0x10000000000),
([c0,b0,l5,l7,a0],0x10000000000),
([c0,b0,c6,a1k,a0],0x10000000000),
([d8,e4,b0,m8,a0],0x10000000000),
([h9,c0,b0,m8,a0],0x10000000000),
([d8,c0,b0,m8,a0],0x10000000000),
([g4,c0,b0,m8,a0],0x10000000000),
([d6,c0,b0,m8,a0],0x10000000000),
([d1,c0,b0,m8,a0],0x10000000000),
([c0,d2,b0,m8,a0],0x10000000000),
([c0,b0,c6,a26,a0],0x10000000000),
([c0,b0,d4,m8,a0],0x10000000000),
([c0,b0,n6,m8,a0],0x10000000000),
([m7,c0,c6,m8,a0],0x10000000000),
([c0,b0,c6,m8,a0],0x10000000000),
([c0,m6,c6,m8,a0],0x10000000000),
([c0,b0,c6,M9,a0],0x10000000000),
([b0,c6,c5,a2k,a0],0x10000000000),
([d9,b0,c6,G5,a0],0x10000000000),
([c0,b0,c6,a09,a0],0x10000000000),
([c0,b0,c6,a0f,a0],0x10000000000),
([c0,b0,c6,a1q,a0],0x10000000000),
([c9,b0,c6,z2,a0],0x10000000000),
([c0,b0,c6,a2t,a0],0x10000000000),
([b0,c6,c5,a2o,a0],0x10000000000),
([i3,b0,c6,k3,a0],0x10000000000),
([e5,b0,c6,k3,a0],0x10000000000),
([g6,b0,c6,k3,a0],0x10000000000),
([d5,b0,c6,k3,a0],0x10000000000),
([c9,b0,c6,k3,a0],0x10000000000),
([d3,b0,c6,k3,a0],0x10000000000),
([b0,d4,c6,k3,a0],0x10000000000),
([b0,c6,j2,k3,a0],0x10000000000),
([v6,b0,c5,k3,a0],0x10000000000),
([v5,c6,c5,k3,a0],0x10000000000),
([b0,c6,c5,k3,a0],0x10000000000),
([b0,c6,c5,a5G,a0],0x10000000000),
([b0,c6,c5,a4I,a0],0x10000000000),
([s9,c0,b0,j0,a0],0x10000000000),
([d5,d1,b0,e8,a0],0x10000000000),
([s8,c0,c6,j0,a0],0x10000000000),
([g8,b0,c6,j0,a0],0x10000000000),
([e3,b0,c6,j0,a0],0x10000000000),
([e4,b0,c6,j0,a0],0x10000000000),
([d9,b0,c6,j0,a0],0x10000000000),
([d0,b0,c6,j0,a0],0x10000000000),
([d1,b0,c6,j0,a0],0x10000000000),
([c9,b0,c6,j0,a0],0x10000000000),
([k6,b0,c6,j0,a0],0x10000000000),
([c0,b0,c6,j0,a0],0x10000000000),
([c0,i9,c6,j0,a0],0x10000000000),
([c0,b0,c6,a5A,a0],0x10000000000),
([c0,b0,c6,a4C,a0],0x10000000000),
([e4,b0,d4,e8,a0],0x10000000000),
([c0,b0,r7,e8,a0],0x10000000000),
([c0,b0,n6,e8,a0],0x10000000000),
([c0,b0,o5,j0,a0],0x10000000000),
([g6,d0,c6,e8,a0],0x10000000000),
([c0,b0,k8,e8,a0],0x10000000000),
([e3,d3,c6,e8,a0],0x10000000000),
([c0,p5,c6,e8,a0],0x10000000000),
([c0,n4,c6,e8,a0],0x10000000000),
([F4,b0,c6,e8,a0],0x10000000000),
([C0,b0,c6,e8,a0],0x10000000000),
([y8,b0,c6,e8,a0],0x10000000000),
([s4,b0,c6,e8,a0],0x10000000000),
([w8,b0,c6,e8,a0],0x10000000000),
([c0,k7,c6,e8,a0],0x10000000000),
([w9,b0,c6,e8,a0],0x10000000000),
([c9,b0,c6,e8,a0],0x10000000000),
([p3,b0,c6,e8,a0],0x10000000000),
([r5,b0,c6,e8,a0],0x10000000000),
([k6,b0,c6,e8,a0],0x10000000000),
([m9,b0,c6,e8,a0],0x10000000000),
([l8,b0,c6,e8,a0],0x10000000000),
([b0,c6,j2,e8,a0],0x10000000000),
([o0,b0,c5,e8,a0],0x10000000000),
([l6,b0,c5,e8,a0],0x10000000000),
([b0,o6,c5,e8,a0],0x10000000000),
([n8,c6,c5,e8,a0],0x10000000000),
([m7,c6,c5,e8,a0],0x10000000000),
([j1,c6,c5,e8,a0],0x10000000000),
([c0,b0,c6,a3k,a0],0x10000000000),
([c0,d3,c6,A5,a0],0x10000000000),
([c0,b0,c6,a4d,a0],0x10000000000),
([c0,c6,c5,a4b,a0],0x10000000000),
([i3,c0,c6,k4,a0],0x10000000000),
([e5,c0,c6,k4,a0],0x10000000000),
([g6,c0,c6,k4,a0],0x10000000000),
([d5,c0,c6,k4,a0],0x10000000000),
([c9,c0,c6,k4,a0],0x10000000000),
([c0,d3,c6,k4,a0],0x10000000000),
([c0,d4,c6,k4,a0],0x10000000000),
([c0,c6,o9,k4,a0],0x10000000000),
([v6,c0,c5,k4,a0],0x10000000000),
([v4,c6,c5,k4,a0],0x10000000000),
([c0,c6,c5,k4,a0],0x10000000000),
([c6,c5,k3,k4,a0],0x10000000000),
([c0,c6,c5,a5I,a0],0x10000000000),
([c0,c6,c5,a2Y,a0],0x10000000000),
([u3,c0,b0,o8,a0],0x10000000000),
([d5,c0,d2,f2,a0],0x10000000000),
([h7,c0,c6,o8,a0],0x10000000000),
([d7,c0,c6,o8,a0],0x10000000000),
([g5,c0,c6,o8,a0],0x10000000000),
([g7,c0,c6,o8,a0],0x10000000000),
([d0,c0,c6,o8,a0],0x10000000000),
([c0,d2,c6,o8,a0],0x10000000000),
([c0,d3,c6,o8,a0],0x10000000000),
([u2,b0,c6,o8,a0],0x10000000000),
([c0,k7,c6,o8,a0],0x10000000000),
([c0,b0,c6,o8,a0],0x10000000000),
([b0,j3,c6,o8,a0],0x10000000000),
([c0,b0,c6,a5E,a0],0x10000000000),
([c0,b0,c6,a2S,a0],0x10000000000),
([g5,c0,d4,f2,a0],0x10000000000),
([c0,b0,r7,f2,a0],0x10000000000),
([c0,b0,n6,f2,a0],0x10000000000),
([c0,b0,j4,o8,a0],0x10000000000),
([e5,d0,c6,f2,a0],0x10000000000),
([d7,c9,c6,f2,a0],0x10000000000),
([H5,c0,c6,f2,a0],0x10000000000),
([A0,c0,c6,f2,a0],0x10000000000),
([A1,c0,c6,f2,a0],0x10000000000),
([B1,c0,c6,f2,a0],0x10000000000),
([w8,c0,c6,f2,a0],0x10000000000),
([c0,b0,k8,f2,a0],0x10000000000),
([c0,w4,c6,f2,a0],0x10000000000),
([c0,d3,c6,f2,a0],0x10000000000),
([c0,p5,c6,f2,a0],0x10000000000),
([c0,n4,c6,f2,a0],0x10000000000),
([c0,k7,c6,f2,a0],0x10000000000),
([p3,b0,c6,f2,a0],0x10000000000),
([r5,b0,c6,f2,a0],0x10000000000),
([k6,b0,c6,f2,a0],0x10000000000),
([c0,q9,c6,f2,a0],0x10000000000),
([c0,l4,c6,f2,a0],0x10000000000),
([c0,c6,o9,f2,a0],0x10000000000),
([c0,s1,c5,f2,a0],0x10000000000),
([c0,k9,c5,f2,a0],0x10000000000),
([c0,j6,c5,f2,a0],0x10000000000),
([r9,c6,c5,f2,a0],0x10000000000),
([q7,c6,c5,f2,a0],0x10000000000),
([j5,c6,c5,f2,a0],0x10000000000),
([b0,c6,c5,O3,a0],0x10000000000),
([c0,c6,c5,M1,a0],0x10000000000),
([c0,b0,c6,K6,a0],0x10000000000),
([c0,d3,c6,x6,a0],0x10000000000),
([c9,b0,c6,x6,a0],0x10000000000),
([d0,c6,c5,x6,a0],0x10000000000),
([c0,b0,d4,A9,a0],0x10000000000),
([c0,b0,c6,a5b,a0],0x10000000000),
([c0,b0,c5,a5a,a0],0x10000000000),
([i3,c0,b0,k5,a0],0x10000000000),
([e5,c0,b0,k5,a0],0x10000000000),
([g6,c0,b0,k5,a0],0x10000000000),
([d5,c0,b0,k5,a0],0x10000000000),
([c9,c0,b0,k5,a0],0x10000000000),
([c0,d3,b0,k5,a0],0x10000000000),
([c0,b0,d4,k5,a0],0x10000000000),
([c0,b0,k2,k5,a0],0x10000000000),
([v5,c0,c5,k5,a0],0x10000000000),
([v4,b0,c5,k5,a0],0x10000000000),
([c0,b0,c5,k5,a0],0x10000000000),
([b0,c5,k3,k5,a0],0x10000000000),
([c0,c5,k4,k5,a0],0x10000000000),
([c0,b0,c5,a4K,a0],0x10000000000),
([c0,b0,c5,a30,a0],0x10000000000),
([h9,c0,b0,j9,a0],0x10000000000),
([d8,c0,b0,j9,a0],0x10000000000),
([g4,c0,b0,j9,a0],0x10000000000),
([d6,c0,b0,j9,a0],0x10000000000),
([d1,c0,b0,j9,a0],0x10000000000),
([c0,d2,b0,j9,a0],0x10000000000),
([g6,c0,d2,e6,a0],0x10000000000),
([g4,c0,d3,e6,a0],0x10000000000),
([e5,d1,b0,e6,a0],0x10000000000),
([d8,c9,b0,e6,a0],0x10000000000),
([I4,c0,b0,e6,a0],0x10000000000),
([A6,c0,b0,e6,a0],0x10000000000),
([C2,c0,b0,e6,a0],0x10000000000),
([s5,c0,b0,e6,a0],0x10000000000),
([w9,c0,b0,e6,a0],0x10000000000),
([c0,w4,b0,e6,a0],0x10000000000),
([c0,b0,d4,j9,a0],0x10000000000),
([u9,c0,c6,j9,a0],0x10000000000),
([c0,b0,k8,j9,a0],0x10000000000),
([u8,b0,c6,j9,a0],0x10000000000),
([c0,b0,c6,j9,a0],0x10000000000),
([c0,b0,c6,a4G,a0],0x10000000000),
([c0,b0,c6,a2W,a0],0x10000000000),
([b0,c6,j7,j9,a0],0x10000000000),
([c0,c6,j8,j9,a0],0x10000000000),
([c0,b0,d4,e6,a0],0x10000000000),
([c0,b0,r7,e6,a0],0x10000000000),
([c0,b0,n6,e6,a0],0x10000000000),
([c0,b0,k8,e6,a0],0x10000000000),
([c0,p5,c6,e6,a0],0x10000000000),
([c0,n4,c6,e6,a0],0x10000000000),
([c0,k7,c6,e6,a0],0x10000000000),
([p3,b0,c6,e6,a0],0x10000000000),
([r5,b0,c6,e6,a0],0x10000000000),
([k6,b0,c6,e6,a0],0x10000000000),
([c0,b0,q5,e6,a0],0x10000000000),
([c0,b0,m5,e6,a0],0x10000000000),
([c0,b0,k2,e6,a0],0x10000000000),
([c0,p9,c5,e6,a0],0x10000000000),
([c0,l9,c5,e6,a0],0x10000000000),
([c0,k1,c5,e6,a0],0x10000000000),
([p7,b0,c5,e6,a0],0x10000000000),
([q3,b0,c5,e6,a0],0x10000000000),
([k0,b0,c5,e6,a0],0x10000000000),
([b0,c6,c5,P1,a0],0x10000000000),
([c0,b0,c5,M2,a0],0x10000000000),
([c0,b0,c6,L4,a0],0x10000000000),
([c0,b0,d4,x9,a0],0x10000000000),
([c9,b0,c6,x9,a0],0x10000000000),
([d1,b0,c5,x9,a0],0x10000000000),
([c0,c6,c5,P2,a0],0x10000000000),
([c0,b0,c5,O4,a0],0x10000000000),
([c0,b0,c6,N4,a0],0x10000000000),
([c0,b0,d4,y1,a0],0x10000000000),
([c0,d3,c6,y1,a0],0x10000000000),
([c0,d2,c5,y1,a0],0x10000000000),
([i0,c0,b0,c5,F0],0x10000000000),
([i0,c0,b0,c5,H0],0x10000000000),
([i0,c0,b0,c5,I9],0x10000000000),
([h8,c0,c6,c5,E3],0x10000000000),
([h8,c0,c6,c5,H2],0x10000000000),
([h8,c0,c6,c5,I0],0x10000000000),
([g9,b0,c6,c5,E5],0x10000000000),
([g9,b0,c6,c5,F2],0x10000000000),
([g9,b0,c6,c5,F8],0x10000000000),
([c0,f5,c6,c5,s7],0x10000000000),
([f3,b0,c6,c5,s7],0x10000000000),
([e0,c6,c5,a0,s7],0x10000000000),
([c0,b0,f7,c5,y4],0x10000000000),
([f3,b0,c6,c5,y4],0x10000000000),
([b0,e7,c5,a0,y4],0x10000000000),
([t9,f3,b0,c6,f4],0x10000000000),
([t0,f3,b0,c6,f4],0x10000000000),
([c0,b0,c6,f9,y9],0x10000000000),
([f3,b0,c6,c5,y9],0x10000000000),
([b0,c6,e8,a0,y9],0x10000000000),
([f3,b0,c6,j2,f4],0x10000000000),
([t8,f3,b0,c5,f4],0x10000000000),
([s9,f3,b0,c5,f4],0x10000000000),
([f3,b0,o6,c5,f4],0x10000000000),
([t7,f3,c6,c5,f4],0x10000000000),
([s8,f3,c6,c5,f4],0x10000000000),
([f3,j1,c6,c5,f4],0x10000000000),
([q0,b0,c6,c5,f4],0x10000000000),
([f3,b0,c6,c5,f4],0x10000000000),
([b0,y2,c6,c5,f4],0x10000000000),
([f3,i9,c6,c5,f4],0x10000000000),
([b0,c6,y7,c5,f4],0x10000000000),
([f3,b0,o5,c5,f4],0x10000000000),
([b0,c6,c5,z2,f4],0x10000000000),
([f3,b0,c6,j0,f4],0x10000000000),
([n0,c6,c5,a0,f4],0x10000000000),
([i8,c6,c5,a0,f4],0x10000000000),
([i9,c6,c5,a0,f4],0x10000000000),
([b0,n5,c5,a0,f4],0x10000000000),
([b0,i7,c5,a0,f4],0x10000000000),
([b0,o5,c5,a0,f4],0x10000000000),
([b0,c6,m0,a0,f4],0x10000000000),
([b0,c6,l0,a0,f4],0x10000000000),
([b0,c6,j0,a0,f4],0x10000000000),
([c0,b0,f7,c5,z5],0x10000000000),
([c0,f5,c6,c5,z5],0x10000000000),
([c0,e9,c5,a0,z5],0x10000000000),
([u7,c0,f5,c6,f6],0x10000000000),
([u4,c0,f5,c6,f6],0x10000000000),
([c0,b0,c6,f9,A2],0x10000000000),
([c0,f5,c6,c5,A2],0x10000000000),
([c0,c6,f2,a0,A2],0x10000000000),
([c0,f5,c6,o9,f6],0x10000000000),
([u6,c0,f5,c5,f6],0x10000000000),
([u3,c0,f5,c5,f6],0x10000000000),
([c0,f5,j6,c5,f6],0x10000000000),
([q1,c0,c6,c5,f6],0x10000000000),
([u2,f5,c6,c5,f6],0x10000000000),
([u5,f5,c6,c5,f6],0x10000000000),
([j5,f5,c6,c5,f6],0x10000000000),
([c0,f5,c6,c5,f6],0x10000000000),
([c0,y2,c6,c5,f6],0x10000000000),
([f5,j3,c6,c5,f6],0x10000000000),
([c0,c6,z9,c5,f6],0x10000000000),
([c0,f5,j4,c5,f6],0x10000000000),
([c0,c6,c5,A5,f6],0x10000000000),
([c0,f5,c6,o8,f6],0x10000000000),
([r0,c6,c5,a0,f6],0x10000000000),
([q2,c6,c5,a0,f6],0x10000000000),
([j3,c6,c5,a0,f6],0x10000000000),
([c0,r6,c5,a0,f6],0x10000000000),
([c0,l5,c5,a0,f6],0x10000000000),
([c0,j4,c5,a0,f6],0x10000000000),
([c0,c6,q4,a0,f6],0x10000000000),
([c0,c6,l7,a0,f6],0x10000000000),
([c0,c6,o8,a0,f6],0x10000000000),
([c0,b0,c6,f9,A7],0x10000000000),
([c0,b0,f7,c5,A7],0x10000000000),
([v3,c0,b0,f7,f8],0x10000000000),
([v0,c0,b0,f7,f8],0x10000000000),
([c0,b0,e6,a0,A7],0x10000000000),
([c0,b0,f7,k2,f8],0x10000000000),
([i5,c0,b0,c5,f8],0x10000000000),
([u9,c0,f7,c5,f8],0x10000000000),
([v2,c0,f7,c5,f8],0x10000000000),
([c0,k1,f7,c5,f8],0x10000000000),
([u8,b0,f7,c5,f8],0x10000000000),
([v1,b0,f7,c5,f8],0x10000000000),
([k0,b0,f7,c5,f8],0x10000000000),
([c0,b0,f7,c5,f8],0x10000000000),
([c0,b0,y7,c5,f8],0x10000000000),
([b0,f7,j7,c5,f8],0x10000000000),
([c0,b0,z9,c5,f8],0x10000000000),
([c0,f7,j8,c5,f8],0x10000000000),
([c0,b0,c5,A9,f8],0x10000000000),
([c0,b0,f7,j9,f8],0x10000000000),
([p0,b0,c5,a0,f8],0x10000000000),
([q6,b0,c5,a0,f8],0x10000000000),
([c0,p4,c5,a0,f8],0x10000000000),
([c0,m6,c5,a0,f8],0x10000000000),
([b0,j7,c5,a0,f8],0x10000000000),
([c0,j8,c5,a0,f8],0x10000000000),
([c0,b0,q8,a0,f8],0x10000000000),
([c0,b0,m8,a0,f8],0x10000000000),
([c0,b0,j9,a0,f8],0x10000000000),
([i6,c0,b0,c6,g0],0x10000000000),
([v6,c0,b0,f9,g0],0x10000000000),
([v9,c0,b0,f9,g0],0x10000000000),
([v5,c0,c6,f9,g0],0x10000000000),
([v8,c0,c6,f9,g0],0x10000000000),
([c0,b0,k8,f9,g0],0x10000000000),
([v4,b0,c6,f9,g0],0x10000000000),
([v7,b0,c6,f9,g0],0x10000000000),
([c0,k7,c6,f9,g0],0x10000000000),
([k6,b0,c6,f9,g0],0x10000000000),
([c0,b0,c6,f9,g0],0x10000000000),
([c0,b0,c6,z2,g0],0x10000000000),
([b0,c6,f9,k3,g0],0x10000000000),
([c0,b0,c6,A5,g0],0x10000000000),
([c0,c6,f9,k4,g0],0x10000000000),
([c0,b0,c6,A9,g0],0x10000000000),
([c0,b0,f9,k5,g0],0x10000000000),
([p6,b0,c6,a0,g0],0x10000000000),
([r8,b0,c6,a0,g0],0x10000000000),
([c0,p8,c6,a0,g0],0x10000000000),
([c0,n7,c6,a0,g0],0x10000000000),
([c0,b0,s0,a0,g0],0x10000000000),
([c0,b0,n9,a0,g0],0x10000000000),
([b0,c6,k3,a0,g0],0x10000000000),
([c0,c6,k4,a0,g0],0x10000000000),
([c0,b0,k5,a0,g0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([a81,i6,c0,b0],0x1000000),
([a80,i6,c0,b0],0x1000000),
([v6,i6,c0,b0],0x1000000),
([i6,v9,c0,b0],0x1000000),
([a7V,i5,c0,b0],0x1000000),
([v3,i5,c0,b0],0x1000000),
([a7U,i5,c0,b0],0x1000000),
([v0,i5,c0,b0],0x1000000),
([a7Z,i6,c0,c6],0x1000000),
([a7Y,i6,c0,c6],0x1000000),
([v5,i6,c0,c6],0x1000000),
([i6,v8,c0,c6],0x1000000),
([u7,q1,c0,c6],0x1000000),
([u4,q1,c0,c6],0x1000000),
([i6,c0,b0,k8],0x1000000),
([a7X,i6,b0,c6],0x1000000),
([a7W,i6,b0,c6],0x1000000),
([v4,i6,b0,c6],0x1000000),
([i6,v7,b0,c6],0x1000000),
([a7n,q0,b0,c6],0x1000000),
([t9,q0,b0,c6],0x1000000),
([a7m,q0,b0,c6],0x1000000),
([t0,q0,b0,c6],0x1000000),
([i6,c0,k7,c6],0x1000000),
([i6,k6,b0,c6],0x1000000),
([i6,c0,b0,c6],0x1000000),
([q0,b0,c6,j2],0x1000000),
([i5,c0,b0,k2],0x1000000),
([a7T,i5,c0,c5],0x1000000),
([a7S,i5,c0,c5],0x1000000),
([u9,i5,c0,c5],0x1000000),
([i5,v2,c0,c5],0x1000000),
([a7M,q1,c0,c5],0x1000000),
([u6,q1,c0,c5],0x1000000),
([a7L,q1,c0,c5],0x1000000),
([u3,q1,c0,c5],0x1000000),
([i5,c0,k1,c5],0x1000000),
([a7R,i5,b0,c5],0x1000000),
([a7Q,i5,b0,c5],0x1000000),
([u8,i5,b0,c5],0x1000000),
([i5,v1,b0,c5],0x1000000),
([t8,q0,b0,c5],0x1000000),
([s9,q0,b0,c5],0x1000000),
([i5,k0,b0,c5],0x1000000),
([i5,c0,b0,c5],0x1000000),
([q1,c0,j6,c5],0x1000000),
([a7K,q1,c6,c5],0x1000000),
([a7J,q1,c6,c5],0x1000000),
([u2,q1,c6,c5],0x1000000),
([q1,u5,c6,c5],0x1000000),
([a7l,q0,c6,c5],0x1000000),
([t7,q0,c6,c5],0x1000000),
([a7k,q0,c6,c5],0x1000000),
([s8,q0,c6,c5],0x1000000),
([q1,j5,c6,c5],0x1000000),
([q1,c0,c6,c5],0x1000000),
([q0,j1,c6,c5],0x1000000),
([q0,b0,c6,c5],0x1000000),
([q1,j3,c6,c5],0x1000000),
([q0,i9,c6,c5],0x1000000),
([i5,b0,j7,c5],0x1000000),
([i5,c0,j8,c5],0x1000000),
([q1,c0,j4,c5],0x1000000),
([i6,b0,c6,k3],0x1000000),
([q0,b0,c6,j0],0x1000000),
([i6,c0,c6,k4],0x1000000),
([i6,c0,b0,k5],0x1000000),
([i5,c0,b0,j9],0x1000000),
([O1,g5,c0,a0],0x1000000),
([A4,A1,c0,a0],0x1000000),
([d6,N0,c0,a0],0x1000000),
([N1,g7,c0,a0],0x1000000),
([C2,C4,c0,a0],0x1000000),
([g4,N9,c0,a0],0x1000000),
([z8,z4,c0,a0],0x1000000),
([d5,M7,c0,a0],0x1000000),
([g6,M8,c0,a0],0x1000000),
([s5,c0,E0,a0],0x1000000),
([s5,c0,p9,a0],0x1000000),
([d5,p6,p9,a0],0x1000000),
([s5,c0,p5,a0],0x1000000),
([d6,p0,p5,a0],0x1000000),
([s5,D9,b0,a0],0x1000000),
([s4,D6,b0,a0],0x1000000),
([s5,p7,b0,a0],0x1000000),
([s4,o0,b0,a0],0x1000000),
([s3,D2,b0,a0],0x1000000),
([s5,p3,b0,a0],0x1000000),
([s5,c0,b0,a0],0x1000000),
([a70,c0,b0,a0],0x1000000),
([a7v,c0,b0,a0],0x1000000),
([a7o,c0,b0,a0],0x1000000),
([a6T,c0,b0,a0],0x1000000),
([s5,p0,b0,a0],0x1000000),
([s3,m9,b0,a0],0x1000000),
([s5,p6,b0,a0],0x1000000),
([s5,D7,b0,a0],0x1000000),
([d6,p3,p4,a0],0x1000000),
([s5,c0,p4,a0],0x1000000),
([d5,p7,p8,a0],0x1000000),
([s5,c0,p8,a0],0x1000000),
([s5,c0,D8,a0],0x1000000),
([d8,m9,m6,a0],0x1000000),
([e5,o0,n7,a0],0x1000000),
([D7,b0,d4,a0],0x1000000),
([P0,b0,d4,a0],0x1000000),
([c0,D8,d4,a0],0x1000000),
([c0,O9,d4,a0],0x1000000),
([c0,b0,a7P,a0],0x1000000),
([p6,b0,r7,a0],0x1000000),
([r8,b0,r7,a0],0x1000000),
([c0,p8,r7,a0],0x1000000),
([c0,n7,r7,a0],0x1000000),
([s4,b0,n6,a0],0x1000000),
([p6,b0,n6,a0],0x1000000),
([r8,b0,n6,a0],0x1000000),
([d9,n0,n6,a0],0x1000000),
([c0,p8,n6,a0],0x1000000),
([c0,n7,n6,a0],0x1000000),
([s4,D5,c6,a0],0x1000000),
([s4,n8,c6,a0],0x1000000),
([s2,C8,c6,a0],0x1000000),
([s2,l8,c6,a0],0x1000000),
([p6,b0,k8,a0],0x1000000),
([r8,b0,k8,a0],0x1000000),
([c0,p8,k8,a0],0x1000000),
([O2,d3,c6,a0],0x1000000),
([a7D,d3,c6,a0],0x1000000),
([p6,p5,c6,a0],0x1000000),
([r8,p5,c6,a0],0x1000000),
([s4,n4,c6,a0],0x1000000),
([p6,n4,c6,a0],0x1000000),
([r8,n4,c6,a0],0x1000000),
([s4,b0,c6,a0],0x1000000),
([a6w,b0,c6,a0],0x1000000),
([a6Z,b0,c6,a0],0x1000000),
([a6S,b0,c6,a0],0x1000000),
([a6o,b0,c6,a0],0x1000000),
([p6,k7,c6,a0],0x1000000),
([a7f,b0,c6,a0],0x1000000),
([a73,b0,c6,a0],0x1000000),
([a6E,b0,c6,a0],0x1000000),
([r8,k7,c6,a0],0x1000000),
([a7c,b0,c6,a0],0x1000000),
([a6P,b0,c6,a0],0x1000000),
([a6D,b0,c6,a0],0x1000000),
([a6Q,b0,c6,a0],0x1000000),
([s4,n0,c6,a0],0x1000000),
([m9,n0,c6,a0],0x1000000),
([l8,n0,c6,a0],0x1000000),
([m9,i8,c6,a0],0x1000000),
([l8,i8,c6,a0],0x1000000),
([r0,q9,c6,a0],0x1000000),
([q2,q9,c6,a0],0x1000000),
([c0,a7w,c6,a0],0x1000000),
([c0,a6N,c6,a0],0x1000000),
([c0,n7,k8,a0],0x1000000),
([c0,a7B,c6,a0],0x1000000),
([p3,p8,c6,a0],0x1000000),
([r5,p8,c6,a0],0x1000000),
([k6,p8,c6,a0],0x1000000),
([c9,M0,c6,a0],0x1000000),
([s2,l4,c6,a0],0x1000000),
([r0,l4,c6,a0],0x1000000),
([q2,l4,c6,a0],0x1000000),
([c0,a6H,c6,a0],0x1000000),
([c0,a6G,c6,a0],0x1000000),
([s4,n7,c6,a0],0x1000000),
([c0,a6I,c6,a0],0x1000000),
([p3,n7,c6,a0],0x1000000),
([r5,n7,c6,a0],0x1000000),
([k6,n7,c6,a0],0x1000000),
([s4,D3,c6,a0],0x1000000),
([c9,D3,c6,a0],0x1000000),
([q9,j3,c6,a0],0x1000000),
([l4,j3,c6,a0],0x1000000),
([m9,i9,c6,a0],0x1000000),
([l8,i9,c6,a0],0x1000000),
([J9,e0,c6,a0],0x1000000),
([C8,e0,c6,a0],0x1000000),
([d9,n4,n5,a0],0x1000000),
([s4,b0,n5,a0],0x1000000),
([m9,b0,n5,a0],0x1000000),
([l8,b0,n5,a0],0x1000000),
([c0,q9,r6,a0],0x1000000),
([c0,l4,r6,a0],0x1000000),
([m9,b0,i7,a0],0x1000000),
([l8,b0,i7,a0],0x1000000),
([e3,l4,i7,a0],0x1000000),
([p0,b0,q5,a0],0x1000000),
([q6,b0,q5,a0],0x1000000),
([c0,p4,q5,a0],0x1000000),
([c0,m6,q5,a0],0x1000000),
([c0,b0,a7y,a0],0x1000000),
([c0,b0,a7a,a0],0x1000000),
([c0,b0,a7z,a0],0x1000000),
([c0,p5,s0,a0],0x1000000),
([c0,n4,s0,a0],0x1000000),
([c0,k7,s0,a0],0x1000000),
([p3,b0,s0,a0],0x1000000),
([r5,b0,s0,a0],0x1000000),
([k6,b0,s0,a0],0x1000000),
([c9,b0,L9,a0],0x1000000),
([c0,d3,a7E,a0],0x1000000),
([d7,l8,l5,a0],0x1000000),
([c0,q9,l5,a0],0x1000000),
([c0,l4,l5,a0],0x1000000),
([s3,b0,m5,a0],0x1000000),
([p0,b0,m5,a0],0x1000000),
([q6,b0,m5,a0],0x1000000),
([c0,p4,m5,a0],0x1000000),
([e4,i8,m5,a0],0x1000000),
([c0,m6,m5,a0],0x1000000),
([c0,b0,a76,a0],0x1000000),
([c0,b0,a75,a0],0x1000000),
([e5,n8,n9,a0],0x1000000),
([c0,b0,a77,a0],0x1000000),
([c0,p5,n9,a0],0x1000000),
([c0,n4,n9,a0],0x1000000),
([s4,b0,n9,a0],0x1000000),
([c0,k7,n9,a0],0x1000000),
([p3,b0,n9,a0],0x1000000),
([r5,b0,n9,a0],0x1000000),
([k6,b0,n9,a0],0x1000000),
([c0,d3,O0,a0],0x1000000),
([s4,b0,D4,a0],0x1000000),
([c9,b0,D4,a0],0x1000000),
([b0,q5,j7,a0],0x1000000),
([b0,m5,j7,a0],0x1000000),
([m9,b0,o5,a0],0x1000000),
([l8,b0,o5,a0],0x1000000),
([D2,b0,e7,a0],0x1000000),
([K7,b0,e7,a0],0x1000000),
([c0,q5,j8,a0],0x1000000),
([c0,m5,j8,a0],0x1000000),
([c0,q9,j4,a0],0x1000000),
([c0,l4,j4,a0],0x1000000),
([c0,a7u,e9,a0],0x1000000),
([c0,M3,e9,a0],0x1000000),
([e0,c6,K2,a0],0x1000000),
([b0,e7,L0,a0],0x1000000),
([n0,c6,j2,a0],0x1000000),
([i8,c6,j2,a0],0x1000000),
([i9,c6,j2,a0],0x1000000),
([b0,n5,j2,a0],0x1000000),
([b0,i7,j2,a0],0x1000000),
([b0,o5,j2,a0],0x1000000),
([c0,e9,M6,a0],0x1000000),
([r0,c6,o9,a0],0x1000000),
([q2,c6,o9,a0],0x1000000),
([j3,c6,o9,a0],0x1000000),
([c0,r6,o9,a0],0x1000000),
([c0,l5,o9,a0],0x1000000),
([c0,j4,o9,a0],0x1000000),
([p0,b0,k2,a0],0x1000000),
([q6,b0,k2,a0],0x1000000),
([c0,p4,k2,a0],0x1000000),
([c0,m6,k2,a0],0x1000000),
([b0,j7,k2,a0],0x1000000),
([c0,j8,k2,a0],0x1000000),
([s3,D1,c5,a0],0x1000000),
([s3,m7,c5,a0],0x1000000),
([s2,C7,c5,a0],0x1000000),
([s2,l6,c5,a0],0x1000000),
([N2,d2,c5,a0],0x1000000),
([a7r,d2,c5,a0],0x1000000),
([p0,p9,c5,a0],0x1000000),
([q6,p9,c5,a0],0x1000000),
([r0,s1,c5,a0],0x1000000),
([q2,s1,c5,a0],0x1000000),
([c0,a7p,c5,a0],0x1000000),
([s3,l9,c5,a0],0x1000000),
([p0,l9,c5,a0],0x1000000),
([q6,l9,c5,a0],0x1000000),
([c0,a6J,c5,a0],0x1000000),
([p0,k1,c5,a0],0x1000000),
([q6,k1,c5,a0],0x1000000),
([s3,b0,c5,a0],0x1000000),
([a6R,b0,c5,a0],0x1000000),
([a6v,b0,c5,a0],0x1000000),
([a6X,b0,c5,a0],0x1000000),
([a6l,b0,c5,a0],0x1000000),
([a6U,b0,c5,a0],0x1000000),
([a6y,b0,c5,a0],0x1000000),
([a6Y,b0,c5,a0],0x1000000),
([a7j,b0,c5,a0],0x1000000),
([a6L,b0,c5,a0],0x1000000),
([a6x,b0,c5,a0],0x1000000),
([a6M,b0,c5,a0],0x1000000),
([o0,n0,c5,a0],0x1000000),
([l6,n0,c5,a0],0x1000000),
([c0,a7I,c5,a0],0x1000000),
([p7,p4,c5,a0],0x1000000),
([q3,p4,c5,a0],0x1000000),
([k0,p4,c5,a0],0x1000000),
([d1,L2,c5,a0],0x1000000),
([s3,i8,c5,a0],0x1000000),
([o0,i8,c5,a0],0x1000000),
([l6,i8,c5,a0],0x1000000),
([s2,k9,c5,a0],0x1000000),
([r0,k9,c5,a0],0x1000000),
([q2,k9,c5,a0],0x1000000),
([c0,a6B,c5,a0],0x1000000),
([c0,a6A,c5,a0],0x1000000),
([c0,a6C,c5,a0],0x1000000),
([s3,m6,c5,a0],0x1000000),
([p7,m6,c5,a0],0x1000000),
([q3,m6,c5,a0],0x1000000),
([k0,m6,c5,a0],0x1000000),
([s3,C9,c5,a0],0x1000000),
([d1,C9,c5,a0],0x1000000),
([s1,j3,c5,a0],0x1000000),
([k9,j3,c5,a0],0x1000000),
([o0,i9,c5,a0],0x1000000),
([l6,i9,c5,a0],0x1000000),
([K0,e0,c5,a0],0x1000000),
([C7,e0,c5,a0],0x1000000),
([e0,K1,c5,a0],0x1000000),
([n0,o6,c5,a0],0x1000000),
([i8,o6,c5,a0],0x1000000),
([i9,o6,c5,a0],0x1000000),
([r0,j6,c5,a0],0x1000000),
([q2,j6,c5,a0],0x1000000),
([j3,j6,c5,a0],0x1000000),
([s2,c6,c5,a0],0x1000000),
([a6n,c6,c5,a0],0x1000000),
([a6k,c6,c5,a0],0x1000000),
([a6s,c6,c5,a0],0x1000000),
([a6t,c6,c5,a0],0x1000000),
([a6p,c6,c5,a0],0x1000000),
([a71,c6,c5,a0],0x1000000),
([a78,c6,c5,a0],0x1000000),
([a6m,c6,c5,a0],0x1000000),
([a6u,c6,c5,a0],0x1000000),
([a7i,c6,c5,a0],0x1000000),
([a79,c6,c5,a0],0x1000000),
([a7g,c6,c5,a0],0x1000000),
([a72,c6,c5,a0],0x1000000),
([a6r,c6,c5,a0],0x1000000),
([a6q,c6,c5,a0],0x1000000),
([b0,a7h,c5,a0],0x1000000),
([n8,n5,c5,a0],0x1000000),
([m7,n5,c5,a0],0x1000000),
([j1,n5,c5,a0],0x1000000),
([c0,a7H,c5,a0],0x1000000),
([r9,r6,c5,a0],0x1000000),
([q7,r6,c5,a0],0x1000000),
([j5,r6,c5,a0],0x1000000),
([d0,K4,c5,a0],0x1000000),
([b0,a6z,c5,a0],0x1000000),
([s2,i7,c5,a0],0x1000000),
([n8,i7,c5,a0],0x1000000),
([m7,i7,c5,a0],0x1000000),
([j1,i7,c5,a0],0x1000000),
([c0,a6K,c5,a0],0x1000000),
([s2,l5,c5,a0],0x1000000),
([r9,l5,c5,a0],0x1000000),
([q7,l5,c5,a0],0x1000000),
([j5,l5,c5,a0],0x1000000),
([s2,C5,c5,a0],0x1000000),
([d0,C5,c5,a0],0x1000000),
([b0,a6W,c5,a0],0x1000000),
([b0,a6V,c5,a0],0x1000000),
([p9,j7,c5,a0],0x1000000),
([l9,j7,c5,a0],0x1000000),
([k1,j7,c5,a0],0x1000000),
([n8,o5,c5,a0],0x1000000),
([m7,o5,c5,a0],0x1000000),
([j1,o5,c5,a0],0x1000000),
([K8,e7,c5,a0],0x1000000),
([D1,e7,c5,a0],0x1000000),
([K9,e7,c5,a0],0x1000000),
([c0,a7q,c5,a0],0x1000000),
([p7,j8,c5,a0],0x1000000),
([q3,j8,c5,a0],0x1000000),
([k0,j8,c5,a0],0x1000000),
([r9,j4,c5,a0],0x1000000),
([q7,j4,c5,a0],0x1000000),
([j5,j4,c5,a0],0x1000000),
([M4,e9,c5,a0],0x1000000),
([a7t,e9,c5,a0],0x1000000),
([M5,e9,c5,a0],0x1000000),
([d2,N3,c5,a0],0x1000000),
([d1,L3,c5,a0],0x1000000),
([d0,K5,c5,a0],0x1000000),
([w7,x5,c5,a0],0x1000000),
([b0,c6,a74,a0],0x1000000),
([e4,l9,m0,a0],0x1000000),
([s3,b0,m0,a0],0x1000000),
([o0,b0,m0,a0],0x1000000),
([l6,b0,m0,a0],0x1000000),
([b0,o6,m0,a0],0x1000000),
([n8,c6,m0,a0],0x1000000),
([m7,c6,m0,a0],0x1000000),
([j1,c6,m0,a0],0x1000000),
([c0,c6,a7x,a0],0x1000000),
([c0,s1,q4,a0],0x1000000),
([c0,k9,q4,a0],0x1000000),
([c0,j6,q4,a0],0x1000000),
([r9,c6,q4,a0],0x1000000),
([q7,c6,q4,a0],0x1000000),
([j5,c6,q4,a0],0x1000000),
([d0,c6,K3,a0],0x1000000),
([b0,c6,a6F,a0],0x1000000),
([o0,b0,l0,a0],0x1000000),
([l6,b0,l0,a0],0x1000000),
([e3,k9,l0,a0],0x1000000),
([b0,o6,l0,a0],0x1000000),
([s2,c6,l0,a0],0x1000000),
([n8,c6,l0,a0],0x1000000),
([m7,c6,l0,a0],0x1000000),
([j1,c6,l0,a0],0x1000000),
([c0,b0,a7A,a0],0x1000000),
([c0,p9,q8,a0],0x1000000),
([c0,l9,q8,a0],0x1000000),
([c0,k1,q8,a0],0x1000000),
([p7,b0,q8,a0],0x1000000),
([q3,b0,q8,a0],0x1000000),
([k0,b0,q8,a0],0x1000000),
([d1,b0,L1,a0],0x1000000),
([c0,d2,a7s,a0],0x1000000),
([c0,c6,a6O,a0],0x1000000),
([d7,l6,l7,a0],0x1000000),
([c0,s1,l7,a0],0x1000000),
([c0,k9,l7,a0],0x1000000),
([c0,j6,l7,a0],0x1000000),
([s2,c6,l7,a0],0x1000000),
([r9,c6,l7,a0],0x1000000),
([q7,c6,l7,a0],0x1000000),
([j5,c6,l7,a0],0x1000000),
([c0,b0,a7b,a0],0x1000000),
([d8,m7,m8,a0],0x1000000),
([c0,p9,m8,a0],0x1000000),
([c0,l9,m8,a0],0x1000000),
([c0,k1,m8,a0],0x1000000),
([s3,b0,m8,a0],0x1000000),
([p7,b0,m8,a0],0x1000000),
([q3,b0,m8,a0],0x1000000),
([k0,b0,m8,a0],0x1000000),
([c0,d2,M9,a0],0x1000000),
([s3,b0,D0,a0],0x1000000),
([d1,b0,D0,a0],0x1000000),
([s2,c6,C6,a0],0x1000000),
([d0,c6,C6,a0],0x1000000),
([b0,c6,a7e,a0],0x1000000),
([b0,c6,a7d,a0],0x1000000),
([b0,r7,k3,a0],0x1000000),
([b0,n6,k3,a0],0x1000000),
([b0,k8,k3,a0],0x1000000),
([p5,c6,k3,a0],0x1000000),
([n4,c6,k3,a0],0x1000000),
([k7,c6,k3,a0],0x1000000),
([o0,b0,j0,a0],0x1000000),
([l6,b0,j0,a0],0x1000000),
([D6,b0,e8,a0],0x1000000),
([L5,b0,e8,a0],0x1000000),
([b0,o6,j0,a0],0x1000000),
([n8,c6,j0,a0],0x1000000),
([m7,c6,j0,a0],0x1000000),
([j1,c6,j0,a0],0x1000000),
([b0,L8,e8,a0],0x1000000),
([D5,c6,e8,a0],0x1000000),
([L6,c6,e8,a0],0x1000000),
([L7,c6,e8,a0],0x1000000),
([c0,c6,a7C,a0],0x1000000),
([c0,r7,k4,a0],0x1000000),
([c0,n6,k4,a0],0x1000000),
([c0,k8,k4,a0],0x1000000),
([p3,c6,k4,a0],0x1000000),
([r5,c6,k4,a0],0x1000000),
([k6,c6,k4,a0],0x1000000),
([c0,s1,o8,a0],0x1000000),
([c0,a7G,f2,a0],0x1000000),
([c0,k9,o8,a0],0x1000000),
([c0,N5,f2,a0],0x1000000),
([c0,j6,o8,a0],0x1000000),
([r9,c6,o8,a0],0x1000000),
([q7,c6,o8,a0],0x1000000),
([j5,c6,o8,a0],0x1000000),
([c0,N8,f2,a0],0x1000000),
([a7F,c6,f2,a0],0x1000000),
([N6,c6,f2,a0],0x1000000),
([N7,c6,f2,a0],0x1000000),
([d3,c6,O3,a0],0x1000000),
([c9,c6,M1,a0],0x1000000),
([d0,c6,K6,a0],0x1000000),
([w8,c6,x6,a0],0x1000000),
([c0,b0,a7O,a0],0x1000000),
([c0,b0,a7N,a0],0x1000000),
([c0,p5,k5,a0],0x1000000),
([c0,n4,k5,a0],0x1000000),
([c0,k7,k5,a0],0x1000000),
([p3,b0,k5,a0],0x1000000),
([r5,b0,k5,a0],0x1000000),
([k6,b0,k5,a0],0x1000000),
([c0,p9,j9,a0],0x1000000),
([c0,l9,j9,a0],0x1000000),
([c0,k1,j9,a0],0x1000000),
([p7,b0,j9,a0],0x1000000),
([q3,b0,j9,a0],0x1000000),
([k0,b0,j9,a0],0x1000000),
([c0,E0,e6,a0],0x1000000),
([c0,O5,e6,a0],0x1000000),
([c0,O8,e6,a0],0x1000000),
([D9,b0,e6,a0],0x1000000),
([O6,b0,e6,a0],0x1000000),
([O7,b0,e6,a0],0x1000000),
([b0,d4,P1,a0],0x1000000),
([c9,b0,M2,a0],0x1000000),
([d1,b0,L4,a0],0x1000000),
([w9,b0,x9,a0],0x1000000),
([c0,d4,P2,a0],0x1000000),
([c0,d3,O4,a0],0x1000000),
([c0,d2,N4,a0],0x1000000),
([c0,w4,y1,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([a82,c0,a0],0x1000),
([D7,E0,a0],0x1000),
([D9,D8,a0],0x1000),
([D6,D3,a0],0x1000),
([D2,C9,a0],0x1000),
([D5,D4,a0],0x1000),
([C8,C5,a0],0x1000),
([D1,D0,a0],0x1000),
([C7,C6,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
theorem b0_C2x0:lv true b0_T b0_t 1 b0_D1 b0_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 24 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
theorem b0_C3x1:lv true b0_T b0_t 2 b0_D2 b0_D3 1:=lF (by decide +kernel)
theorem b0_C3x2:lv true b0_T b0_t 2 b0_D2 b0_D3 2:=lF (by decide +kernel)
theorem b0_C3x3:lv true b0_T b0_t 2 b0_D2 b0_D3 3:=lF (by decide +kernel)
theorem b0_C3x4:lv true b0_T b0_t 2 b0_D2 b0_D3 4:=lF (by decide +kernel)
theorem b0_C3x5:lv true b0_T b0_t 2 b0_D2 b0_D3 5:=lF (by decide +kernel)
theorem b0_C3x6:lv true b0_T b0_t 2 b0_D2 b0_D3 6:=lF (by decide +kernel)
theorem b0_C3x7:lv true b0_T b0_t 2 b0_D2 b0_D3 7:=lF (by decide +kernel)
theorem b0_C3x8:lv true b0_T b0_t 2 b0_D2 b0_D3 8:=lF (by decide +kernel)
theorem b0_C3x9:lv true b0_T b0_t 2 b0_D2 b0_D3 9:=lF (by decide +kernel)
theorem b0_C3x10:lv true b0_T b0_t 2 b0_D2 b0_D3 10:=lF (by decide +kernel)
theorem b0_C3x11:lv true b0_T b0_t 2 b0_D2 b0_D3 11:=lF (by decide +kernel)
theorem b0_C3x12:lv true b0_T b0_t 2 b0_D2 b0_D3 12:=lF (by decide +kernel)
theorem b0_C3x13:lv true b0_T b0_t 2 b0_D2 b0_D3 13:=lF (by decide +kernel)
theorem b0_C3x14:lv true b0_T b0_t 2 b0_D2 b0_D3 14:=lF (by decide +kernel)
theorem b0_C3x15:lv true b0_T b0_t 2 b0_D2 b0_D3 15:=lF (by decide +kernel)
theorem b0_C3x16:lv true b0_T b0_t 2 b0_D2 b0_D3 16:=lF (by decide +kernel)
theorem b0_C3x17:lv true b0_T b0_t 2 b0_D2 b0_D3 17:=lF (by decide +kernel)
theorem b0_C3x18:lv true b0_T b0_t 2 b0_D2 b0_D3 18:=lF (by decide +kernel)
theorem b0_C3x19:lv true b0_T b0_t 2 b0_D2 b0_D3 19:=lF (by decide +kernel)
theorem b0_C3x20:lv true b0_T b0_t 2 b0_D2 b0_D3 20:=lF (by decide +kernel)
theorem b0_C3x21:lv true b0_T b0_t 2 b0_D2 b0_D3 21:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 22 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  · exact b0_C3x2
  · exact b0_C3x3
  · exact b0_C3x4
  · exact b0_C3x5
  · exact b0_C3x6
  · exact b0_C3x7
  · exact b0_C3x8
  · exact b0_C3x9
  · exact b0_C3x10
  · exact b0_C3x11
  · exact b0_C3x12
  · exact b0_C3x13
  · exact b0_C3x14
  · exact b0_C3x15
  · exact b0_C3x16
  · exact b0_C3x17
  · exact b0_C3x18
  · exact b0_C3x19
  · exact b0_C3x20
  · exact b0_C3x21
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
theorem b0_C4x1:lv true b0_T b0_t 3 b0_D3 b0_D4 1:=lF (by decide +kernel)
theorem b0_C4x2:lv true b0_T b0_t 3 b0_D3 b0_D4 2:=lF (by decide +kernel)
theorem b0_C4x3:lv true b0_T b0_t 3 b0_D3 b0_D4 3:=lF (by decide +kernel)
theorem b0_C4x4:lv true b0_T b0_t 3 b0_D3 b0_D4 4:=lF (by decide +kernel)
theorem b0_C4x5:lv true b0_T b0_t 3 b0_D3 b0_D4 5:=lF (by decide +kernel)
theorem b0_C4x6:lv true b0_T b0_t 3 b0_D3 b0_D4 6:=lF (by decide +kernel)
theorem b0_C4x7:lv true b0_T b0_t 3 b0_D3 b0_D4 7:=lF (by decide +kernel)
theorem b0_C4x8:lv true b0_T b0_t 3 b0_D3 b0_D4 8:=lF (by decide +kernel)
theorem b0_C4x9:lv true b0_T b0_t 3 b0_D3 b0_D4 9:=lF (by decide +kernel)
theorem b0_C4x10:lv true b0_T b0_t 3 b0_D3 b0_D4 10:=lF (by decide +kernel)
theorem b0_C4x11:lv true b0_T b0_t 3 b0_D3 b0_D4 11:=lF (by decide +kernel)
theorem b0_C4x12:lv true b0_T b0_t 3 b0_D3 b0_D4 12:=lF (by decide +kernel)
theorem b0_C4x13:lv true b0_T b0_t 3 b0_D3 b0_D4 13:=lF (by decide +kernel)
theorem b0_C4x14:lv true b0_T b0_t 3 b0_D3 b0_D4 14:=lF (by decide +kernel)
theorem b0_C4x15:lv true b0_T b0_t 3 b0_D3 b0_D4 15:=lF (by decide +kernel)
theorem b0_C4x16:lv true b0_T b0_t 3 b0_D3 b0_D4 16:=lF (by decide +kernel)
theorem b0_C4x17:lv true b0_T b0_t 3 b0_D3 b0_D4 17:=lF (by decide +kernel)
theorem b0_C4x18:lv true b0_T b0_t 3 b0_D3 b0_D4 18:=lF (by decide +kernel)
theorem b0_C4x19:lv true b0_T b0_t 3 b0_D3 b0_D4 19:=lF (by decide +kernel)
theorem b0_C4x20:lv true b0_T b0_t 3 b0_D3 b0_D4 20:=lF (by decide +kernel)
theorem b0_C4x21:lv true b0_T b0_t 3 b0_D3 b0_D4 21:=lF (by decide +kernel)
theorem b0_C4x22:lv true b0_T b0_t 3 b0_D3 b0_D4 22:=lF (by decide +kernel)
theorem b0_C4x23:lv true b0_T b0_t 3 b0_D3 b0_D4 23:=lF (by decide +kernel)
theorem b0_C4x24:lv true b0_T b0_t 3 b0_D3 b0_D4 24:=lF (by decide +kernel)
theorem b0_C4x25:lv true b0_T b0_t 3 b0_D3 b0_D4 25:=lF (by decide +kernel)
theorem b0_C4x26:lv true b0_T b0_t 3 b0_D3 b0_D4 26:=lF (by decide +kernel)
theorem b0_C4x27:lv true b0_T b0_t 3 b0_D3 b0_D4 27:=lF (by decide +kernel)
theorem b0_C4x28:lv true b0_T b0_t 3 b0_D3 b0_D4 28:=lF (by decide +kernel)
theorem b0_C4x29:lv true b0_T b0_t 3 b0_D3 b0_D4 29:=lF (by decide +kernel)
theorem b0_C4x30:lv true b0_T b0_t 3 b0_D3 b0_D4 30:=lF (by decide +kernel)
theorem b0_C4x31:lv true b0_T b0_t 3 b0_D3 b0_D4 31:=lF (by decide +kernel)
theorem b0_C4x32:lv true b0_T b0_t 3 b0_D3 b0_D4 32:=lF (by decide +kernel)
theorem b0_C4x33:lv true b0_T b0_t 3 b0_D3 b0_D4 33:=lF (by decide +kernel)
theorem b0_C4x34:lv true b0_T b0_t 3 b0_D3 b0_D4 34:=lF (by decide +kernel)
theorem b0_C4x35:lv true b0_T b0_t 3 b0_D3 b0_D4 35:=lF (by decide +kernel)
theorem b0_C4x36:lv true b0_T b0_t 3 b0_D3 b0_D4 36:=lF (by decide +kernel)
theorem b0_C4x37:lv true b0_T b0_t 3 b0_D3 b0_D4 37:=lF (by decide +kernel)
theorem b0_C4x38:lv true b0_T b0_t 3 b0_D3 b0_D4 38:=lF (by decide +kernel)
theorem b0_C4x39:lv true b0_T b0_t 3 b0_D3 b0_D4 39:=lF (by decide +kernel)
theorem b0_C4x40:lv true b0_T b0_t 3 b0_D3 b0_D4 40:=lF (by decide +kernel)
theorem b0_C4x41:lv true b0_T b0_t 3 b0_D3 b0_D4 41:=lF (by decide +kernel)
theorem b0_C4x42:lv true b0_T b0_t 3 b0_D3 b0_D4 42:=lF (by decide +kernel)
theorem b0_C4x43:lv true b0_T b0_t 3 b0_D3 b0_D4 43:=lF (by decide +kernel)
theorem b0_C4x44:lv true b0_T b0_t 3 b0_D3 b0_D4 44:=lF (by decide +kernel)
theorem b0_C4x45:lv true b0_T b0_t 3 b0_D3 b0_D4 45:=lF (by decide +kernel)
theorem b0_C4x46:lv true b0_T b0_t 3 b0_D3 b0_D4 46:=lF (by decide +kernel)
theorem b0_C4x47:lv true b0_T b0_t 3 b0_D3 b0_D4 47:=lF (by decide +kernel)
theorem b0_C4x48:lv true b0_T b0_t 3 b0_D3 b0_D4 48:=lF (by decide +kernel)
theorem b0_C4x49:lv true b0_T b0_t 3 b0_D3 b0_D4 49:=lF (by decide +kernel)
theorem b0_C4x50:lv true b0_T b0_t 3 b0_D3 b0_D4 50:=lF (by decide +kernel)
theorem b0_C4x51:lv true b0_T b0_t 3 b0_D3 b0_D4 51:=lF (by decide +kernel)
theorem b0_C4x52:lv true b0_T b0_t 3 b0_D3 b0_D4 52:=lF (by decide +kernel)
theorem b0_C4x53:lv true b0_T b0_t 3 b0_D3 b0_D4 53:=lF (by decide +kernel)
theorem b0_C4x54:lv true b0_T b0_t 3 b0_D3 b0_D4 54:=lF (by decide +kernel)
theorem b0_C4x55:lv true b0_T b0_t 3 b0_D3 b0_D4 55:=lF (by decide +kernel)
theorem b0_C4x56:lv true b0_T b0_t 3 b0_D3 b0_D4 56:=lF (by decide +kernel)
theorem b0_C4x57:lv true b0_T b0_t 3 b0_D3 b0_D4 57:=lF (by decide +kernel)
theorem b0_C4x58:lv true b0_T b0_t 3 b0_D3 b0_D4 58:=lF (by decide +kernel)
theorem b0_C4x59:lv true b0_T b0_t 3 b0_D3 b0_D4 59:=lF (by decide +kernel)
theorem b0_C4x60:lv true b0_T b0_t 3 b0_D3 b0_D4 60:=lF (by decide +kernel)
theorem b0_C4x61:lv true b0_T b0_t 3 b0_D3 b0_D4 61:=lF (by decide +kernel)
theorem b0_C4x62:lv true b0_T b0_t 3 b0_D3 b0_D4 62:=lF (by decide +kernel)
theorem b0_C4x63:lv true b0_T b0_t 3 b0_D3 b0_D4 63:=lF (by decide +kernel)
theorem b0_C4x64:lv true b0_T b0_t 3 b0_D3 b0_D4 64:=lF (by decide +kernel)
theorem b0_C4x65:lv true b0_T b0_t 3 b0_D3 b0_D4 65:=lF (by decide +kernel)
theorem b0_C4x66:lv true b0_T b0_t 3 b0_D3 b0_D4 66:=lF (by decide +kernel)
theorem b0_C4x67:lv true b0_T b0_t 3 b0_D3 b0_D4 67:=lF (by decide +kernel)
theorem b0_C4x68:lv true b0_T b0_t 3 b0_D3 b0_D4 68:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 69 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  · exact b0_C4x5
  · exact b0_C4x6
  · exact b0_C4x7
  · exact b0_C4x8
  · exact b0_C4x9
  · exact b0_C4x10
  · exact b0_C4x11
  · exact b0_C4x12
  · exact b0_C4x13
  · exact b0_C4x14
  · exact b0_C4x15
  · exact b0_C4x16
  · exact b0_C4x17
  · exact b0_C4x18
  · exact b0_C4x19
  · exact b0_C4x20
  · exact b0_C4x21
  · exact b0_C4x22
  · exact b0_C4x23
  · exact b0_C4x24
  · exact b0_C4x25
  · exact b0_C4x26
  · exact b0_C4x27
  · exact b0_C4x28
  · exact b0_C4x29
  · exact b0_C4x30
  · exact b0_C4x31
  · exact b0_C4x32
  · exact b0_C4x33
  · exact b0_C4x34
  · exact b0_C4x35
  · exact b0_C4x36
  · exact b0_C4x37
  · exact b0_C4x38
  · exact b0_C4x39
  · exact b0_C4x40
  · exact b0_C4x41
  · exact b0_C4x42
  · exact b0_C4x43
  · exact b0_C4x44
  · exact b0_C4x45
  · exact b0_C4x46
  · exact b0_C4x47
  · exact b0_C4x48
  · exact b0_C4x49
  · exact b0_C4x50
  · exact b0_C4x51
  · exact b0_C4x52
  · exact b0_C4x53
  · exact b0_C4x54
  · exact b0_C4x55
  · exact b0_C4x56
  · exact b0_C4x57
  · exact b0_C4x58
  · exact b0_C4x59
  · exact b0_C4x60
  · exact b0_C4x61
  · exact b0_C4x62
  · exact b0_C4x63
  · exact b0_C4x64
  · exact b0_C4x65
  · exact b0_C4x66
  · exact b0_C4x67
  · exact b0_C4x68
  ))
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
theorem b0_C5x1:lv true b0_T b0_t 4 b0_D4 b0_D5 1:=lF (by decide +kernel)
theorem b0_C5x2:lv true b0_T b0_t 4 b0_D4 b0_D5 2:=lF (by decide +kernel)
theorem b0_C5x3:lv true b0_T b0_t 4 b0_D4 b0_D5 3:=lF (by decide +kernel)
theorem b0_C5x4:lv true b0_T b0_t 4 b0_D4 b0_D5 4:=lF (by decide +kernel)
theorem b0_C5x5:lv true b0_T b0_t 4 b0_D4 b0_D5 5:=lF (by decide +kernel)
theorem b0_C5x6:lv true b0_T b0_t 4 b0_D4 b0_D5 6:=lF (by decide +kernel)
theorem b0_C5x7:lv true b0_T b0_t 4 b0_D4 b0_D5 7:=lF (by decide +kernel)
theorem b0_C5x8:lv true b0_T b0_t 4 b0_D4 b0_D5 8:=lF (by decide +kernel)
theorem b0_C5x9:lv true b0_T b0_t 4 b0_D4 b0_D5 9:=lF (by decide +kernel)
theorem b0_C5x10:lv true b0_T b0_t 4 b0_D4 b0_D5 10:=lF (by decide +kernel)
theorem b0_C5x11:lv true b0_T b0_t 4 b0_D4 b0_D5 11:=lF (by decide +kernel)
theorem b0_C5x12:lv true b0_T b0_t 4 b0_D4 b0_D5 12:=lF (by decide +kernel)
theorem b0_C5x13:lv true b0_T b0_t 4 b0_D4 b0_D5 13:=lF (by decide +kernel)
theorem b0_C5x14:lv true b0_T b0_t 4 b0_D4 b0_D5 14:=lF (by decide +kernel)
theorem b0_C5x15:lv true b0_T b0_t 4 b0_D4 b0_D5 15:=lF (by decide +kernel)
theorem b0_C5x16:lv true b0_T b0_t 4 b0_D4 b0_D5 16:=lF (by decide +kernel)
theorem b0_C5x17:lv true b0_T b0_t 4 b0_D4 b0_D5 17:=lF (by decide +kernel)
theorem b0_C5x18:lv true b0_T b0_t 4 b0_D4 b0_D5 18:=lF (by decide +kernel)
theorem b0_C5x19:lv true b0_T b0_t 4 b0_D4 b0_D5 19:=lF (by decide +kernel)
theorem b0_C5x20:lv true b0_T b0_t 4 b0_D4 b0_D5 20:=lF (by decide +kernel)
theorem b0_C5x21:lv true b0_T b0_t 4 b0_D4 b0_D5 21:=lF (by decide +kernel)
theorem b0_C5x22:lv true b0_T b0_t 4 b0_D4 b0_D5 22:=lF (by decide +kernel)
theorem b0_C5x23:lv true b0_T b0_t 4 b0_D4 b0_D5 23:=lF (by decide +kernel)
theorem b0_C5x24:lv true b0_T b0_t 4 b0_D4 b0_D5 24:=lF (by decide +kernel)
theorem b0_C5x25:lv true b0_T b0_t 4 b0_D4 b0_D5 25:=lF (by decide +kernel)
theorem b0_C5x26:lv true b0_T b0_t 4 b0_D4 b0_D5 26:=lF (by decide +kernel)
theorem b0_C5x27:lv true b0_T b0_t 4 b0_D4 b0_D5 27:=lF (by decide +kernel)
theorem b0_C5x28:lv true b0_T b0_t 4 b0_D4 b0_D5 28:=lF (by decide +kernel)
theorem b0_C5x29:lv true b0_T b0_t 4 b0_D4 b0_D5 29:=lF (by decide +kernel)
theorem b0_C5x30:lv true b0_T b0_t 4 b0_D4 b0_D5 30:=lF (by decide +kernel)
theorem b0_C5x31:lv true b0_T b0_t 4 b0_D4 b0_D5 31:=lF (by decide +kernel)
theorem b0_C5x32:lv true b0_T b0_t 4 b0_D4 b0_D5 32:=lF (by decide +kernel)
theorem b0_C5x33:lv true b0_T b0_t 4 b0_D4 b0_D5 33:=lF (by decide +kernel)
theorem b0_C5x34:lv true b0_T b0_t 4 b0_D4 b0_D5 34:=lF (by decide +kernel)
theorem b0_C5x35:lv true b0_T b0_t 4 b0_D4 b0_D5 35:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 36 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  · exact b0_C5x2
  · exact b0_C5x3
  · exact b0_C5x4
  · exact b0_C5x5
  · exact b0_C5x6
  · exact b0_C5x7
  · exact b0_C5x8
  · exact b0_C5x9
  · exact b0_C5x10
  · exact b0_C5x11
  · exact b0_C5x12
  · exact b0_C5x13
  · exact b0_C5x14
  · exact b0_C5x15
  · exact b0_C5x16
  · exact b0_C5x17
  · exact b0_C5x18
  · exact b0_C5x19
  · exact b0_C5x20
  · exact b0_C5x21
  · exact b0_C5x22
  · exact b0_C5x23
  · exact b0_C5x24
  · exact b0_C5x25
  · exact b0_C5x26
  · exact b0_C5x27
  · exact b0_C5x28
  · exact b0_C5x29
  · exact b0_C5x30
  · exact b0_C5x31
  · exact b0_C5x32
  · exact b0_C5x33
  · exact b0_C5x34
  · exact b0_C5x35
  ))
theorem b0_C6x0:lv true b0_T b0_t 5 b0_D5 b0_D6 0:=lF (by decide +kernel)
theorem b0_C6x1:lv true b0_T b0_t 5 b0_D5 b0_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 24 b0_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  · exact b0_C6x1
  ))
theorem b0_C7x0:lv true b0_T b0_t 6 b0_D6 b0_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I7 : LevelN true b0_T 7 b0_D7 := levelStep b0_B b0_W b0_I6 (chunks 24 b0_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C7x0
  ))
theorem b0_L : LowN true b0_R b0_T 8 := lowSearch b0_B b0_I7 (by decide +kernel)
def b1_T : Nat := 0xfffffe0080800000fffffe0080800000
def b1_R : List Nat := [0, 1, 2, 3, 4, 5]
def b1_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,33,41),(4,7,23),(5,9,41)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x7f7ffe00000000007f7ffe00000000000000000000000000000000000000000001ff7e008080000001ff7e0080800000000000000000000000000000000000000001fe00008000000001fe00008000000000000000000000000000000000000000001e008080000000001e008080000000000000000000000000000000000000000006008080000000000600808000000000000000000000000000000000000000000200808000000000020080800000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D8 : List StD := ([
([c0,b0,c6,c5,a0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D7 : List StD := []
theorem b1_I7 : LevelN true b1_T 7 b1_D7 := by intro s h; cases h
theorem b1_C8x0:lv true b1_T b1_t 7 b1_D7 b1_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I8 : LevelN true b1_T 8 b1_D8 := levelStep b1_B b1_W b1_I7 (chunks 24 b1_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C8x0
  ))
theorem b1_L : LowN true b1_R b1_T 9 := lowSearch b1_B b1_I8 (by decide +kernel)
def b2_T : Nat := 0xeaaaeaaaeaaaaaa8eaaac888eaaa8888
def b2_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,1,17),(5,14,46),(6,5,69)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 1, 0]) := mkSlice (w:=0) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 1, 0])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x222200002220000000000000000000000000000000000000000000000000000040020000222000004000000000000000000000000000000000000000000000000000400200002222000062220000000000000000000000000000000000004000400040000200402240004022000000000000000000000000000000000000400040004000002040024000400200000000000000000000000000000000000040004000400000084000c88840008888000000000000000000000000000000002aaa2aaa2aaaaaa82aaa48882aaa8888))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D9 : List StD := ([
([c0,b0,c6,c5,a0,c7,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D8 : List StD := []
theorem b2_I8 : LevelN true b2_T 8 b2_D8 := by intro s h; cases h
theorem b2_C9x0:lv true b2_T b2_t 8 b2_D8 b2_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I9 : LevelN true b2_T 9 b2_D9 := levelStep b2_B b2_W b2_I8 (chunks 24 b2_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C9x0
  ))
theorem b2_L : LowN true b2_R b2_T 10 := lowSearch b2_B b2_I9 (by decide +kernel)
def b3_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [75]
def b3_P : List Nat := []
noncomputable def b3_D4 : List StD := ([
([c0,b0,c6,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([d8,b0,c6,c5],0x1000000),
([d7,b0,c6,c5],0x1000000),
([d9,b0,c6,c5],0x1000000),
([c9,b0,c6,c5],0x1000000),
([b0,e0,c6,c5],0x1000000),
([b0,c6,e7,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D2 : List StD := ([
([i8,c6,c5],0x1000),
([B9,c6,c5],0x1000),
([b0,i7,c5],0x1000),
([b0,x2,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D1 : List StD := []
theorem b3_I1 : LevelN true b3_T 1 b3_D1 := by intro s h; cases h
theorem b3_C2x0:lv true b3_T b3_t 1 b3_D1 b3_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I2 : LevelN true b3_T 2 b3_D2 := levelStep b3_B b3_W b3_I1 (chunks 24 b3_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C2x0
  ))
theorem b3_C3x0:lv true b3_T b3_t 2 b3_D2 b3_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 24 b3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  ))
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x55555555,5,[1, 2, 4, 3]) := mkSlice (w:=0) b4_B b3_B b3_L (by decide +kernel)
def b4_Z : List SliceD := [(0x55555555,5,[1, 2, 4, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa0000000000000000000000000000000000000502fc000502fc000502fc000502fc000000000000000000000000000000000000503c0000503c0000503c0000503c000000000000000000000000000000000000100c0000100c0000100c0000100c0000000000000000000000000000000000000a0400000a0400000a0400000a0400))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D5 : List StD := ([
([c0,b0,c6,c5,a0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D4 : List StD := []
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := by intro s h; cases h
theorem b4_C5x0:lv true b4_T b4_t 4 b4_D4 b4_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 24 b4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  ))
theorem b4_L : LowN true b4_R b4_T 6 := lowSearch b4_B b4_I5 (by decide +kernel)
def b5_T : Nat := 0xfff0c800fff0c800fff0c800fff0c800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b5_B b3_B b3_L (by decide +kernel)
def b5_Z : List SliceD := [(0xcccccccc,5,[0, 2, 4, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000f30c8000f30c8000f30c8000f30c8000000000000000000000000000000000000f0480000f0480000f0480000f04800000000000000000000000000000000000030c8000030c8000030c8000030c8000000000000000000000000000000000000104800001048000010480000104800))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D5 : List StD := ([
([c0,b0,c6,c5,a0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D4 : List StD := []
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := by intro s h; cases h
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  ))
theorem b5_L : LowN true b5_R b5_T 6 := lowSearch b5_B b5_I5 (by decide +kernel)
def b6_T : Nat := 0xeaaaeaaaeaaaaaa8eaaac888eaaa8888
def b6_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,1,17),(5,14,46),(6,5,69)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN false b6_R b6_T (0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 1, 0]) := mkSlice (w:=0) b6_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b6_S1 : SliceN false b6_R b6_T (0xf000f000f000f000f000f000f000f000,6,[5, 6, 4, 0, 1]) := mkSlice (w:=12) b6_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b6_S2 : SliceN false b6_R b6_T (0xf0f0f0f0f0f0f0f0,6,[5, 3, 4, 1, 0]) := mkSlice (w:=4) b6_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b6_S3 : SliceN false b6_R b6_T (0xff00ff00ff00ff00,6,[5, 2, 4, 1, 0]) := mkSlice (w:=8) b6_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b6_S4 : SliceN false b6_R b6_T (0xffff0000ffff0000000000000000,8,[1, 2, 3, 5, 0]) := mkSlice (w:=64) b6_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b6_S5 : SliceN false b6_R b6_T (0xffffffff0000000000000000,8,[1, 2, 3, 4, 0]) := mkSlice (w:=64) b6_B b0_B (lower_down b0_L) (by decide +kernel)
def b6_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 1, 0]),(0xf000f000f000f000f000f000f000f000,6,[5, 6, 4, 0, 1]),(0xf0f0f0f0f0f0f0f0,6,[5, 3, 4, 1, 0]),(0xff00ff00ff00ff00,6,[5, 2, 4, 1, 0]),(0xffff0000ffff0000000000000000,8,[1, 2, 3, 5, 0]),(0xffffffff0000000000000000,8,[1, 2, 3, 4, 0])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN false b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,b6_S5,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(1,[(1,0,3)]),(4,[(1,0,4)]),(4,[(1,0,4),(0,1,5)]),(0,[]),(5,[]),(0,[(0,4,5)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(0,[(0,0,5)]),(5,[(0,1,4)]),(0,[(1,0,5)]),(4,[(1,1,4)]),(0,[(0,1,5)]),(5,[(0,2,4)]),(0,[(1,1,5)]),(4,[(1,2,4)]),(4,[]),(0,[(0,0,4)]),(5,[(0,0,1)]),(0,[(1,0,4)]),(4,[(1,0,1)]),(0,[(0,1,4)]),(5,[(0,0,2)]),(0,[(1,1,4)]),(4,[(1,0,2)]),(0,[(0,0,1)]),(4,[(0,1,2)]),(0,[(1,0,1)]),(4,[(1,1,2)]),(4,[(0,0,4),(1,1,5)]),(4,[(0,0,4),(1,2,5)]),(4,[(0,0,4)]),(0,[(0,4,5),(1,2,6)]),(5,[(1,0,4),(0,1,5)]),(0,[(1,4,5),(0,1,6)]),(5,[(1,0,4),(0,2,5)]),(4,[(0,1,4),(1,0,5)]),(0,[(0,0,5),(1,1,6)]),(4,[(0,1,4),(1,2,5)]),(0,[(0,0,5),(1,2,6)]),(4,[(1,1,4),(0,0,5)]),(0,[(1,0,5),(0,1,6)]),(4,[(1,1,4),(0,2,5)]),(4,[(0,2,4),(1,0,5)]),(0,[(0,1,5),(1,0,6)]),(4,[(0,2,4),(1,1,5)]),(0,[(0,1,5),(1,2,6)]),(4,[(1,2,4),(0,0,5)]),(0,[(1,1,5),(0,0,6)]),(4,[(1,2,4),(0,1,5)]),(4,[(0,0,1)]),(4,[(0,0,2)]),(0,[(0,0,4),(0,1,6)]),(4,[(0,0,1),(1,0,1)]),(0,[(0,0,4),(1,0,1)]),(4,[(0,0,2),(1,0,2)]),(0,[(0,1,4),(1,0,1)]),(0,[(0,0,1),(1,0,1)]),(4,[(0,1,2),(1,1,2)]),(4,[(0,0,4),(1,3,5)]),(4,[(1,0,4),(0,2,5)]),(0,[(0,0,4),(0,1,6),(1,0,1)])]
def b6_t : Tabs := (b6_C.map (mkCut false b6_Z),[],[(73,118,78,17,65,30),(69,122,78,17,65,30),(17,78,118,69,45,30),(17,78,118,3,45,30),(3,124,78,17,45,30),(30,45,124,46,78,17),(17,78,122,3,45,30),(46,65,45,3,78,97),(30,65,122,69,118,73)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(101,0),(42,0),(75,0),(105,0),(9,0)],0x155515551555515515111155151110000000000000000000000000000000000015111000000000000000000000000000000000000000000000000000000000001444055514444000000000000000000000000000000000000000000000000000000001000100010200002000000000000000000000000000000000000000000015511100000000000000000000000000000000000000000000000000000000000000222200002220000000000000000000000000000000000000000000000000000040020000222000004000000000000000000000000000000000000000000000000000400200002222000062220000000000000000000000000000000000004000400040000200402240004022000000000000000000000000000000000000400040004000002040024000400200000000000000000000000000000000000040004000400000084000c88840008888000000000000000000000000000000002aaa2aaa2aaaaaa82aaa48882aaa8888))
theorem b6_W : TabsP false b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [0,66,67,1,2,68,69,70,3,71,4,5,75]
def b6_P : List Nat := [7,34,63,20,24,10,21,25,6,32,33,8,9,37,43,50,35,14,18,72,60,11,15,19,28,30,62,64,38,40,42,12,44,47,49,16,51,53,54,55,57,59,13,17,22,26,74,73,36,39,41,45,46,48,52,56,58,61,23,27,29,31]
noncomputable def b6_D10 : List StD := ([
([c0,b0,c6,c5,a0,c7,c8],0x1010190190101019010101900101019000101019000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D9 : List StD := ([
([s6,c0,b0,c6,c5,a0,c7],0x10380100100010380001038000010380000),
([d0,c0,b0,c6,c5,a0,c7,c8],0x1001c01c000000001d00000001c00001d011d01c0000),
([d1,c0,b0,c6,c5,a0,c7,c8],0x1002e02e000000004800000002e0000014802e0000),
([c9,c0,b0,c6,c5,a0,c7,c8],0x1002f02f000000004c00000002f0000014c02f0000),
([c0,d2,b0,c6,c5,a0,c7,c8],0x100404000407070400700400070704000007040000),
([c0,d3,b0,c6,c5,a0,c7,c8],0x100505018018050005001800500018018050000018050000),
([c0,b0,e0,c6,c5,a0,c7,c8],0x1000000000000600000000000600000),
([c0,b0,d4,c6,c5,a0,c7,c8],0x10039039000000000100007d0039000000390000),
([c0,b0,c6,e7,c5,a0,c7,c8],0x1005b05b000001000000002a000000005b0000),
([c0,b0,c6,e9,c5,a0,c7,c8],0x1005d05d000001000000007b000000005d0000),
([c0,b0,c6,c5,e8,a0,c7,c8],0x1005c05c001000000000002b000000005c0000),
([c0,b0,c6,c5,f2,a0,c7,c8],0x1005e05e001000000000007c000000005e0000),
([c0,b0,c6,c5,e6,a0,c7,c8],0x1003a03a001000000000007e003a0000003a0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D8 : List StD := ([
([c0,b0,B2,c6,c5,a0,c7],0x1000000000000000000000),
([c0,b0,w6,c6,c5,a0,c7],0x1000000060000600000600000),
([c0,b0,c6,a83,c5,a0,c7],0x102a00002a0000000000002a0000),
([c0,b0,c6,c5,a84,a0,c7],0x102b002b000000000000002b0000),
([c0,b0,w2,c6,a0,c7,c8],0x1001e01e000000003d001e00003d01e000),
([c0,b0,c6,y5,a0,c7,c8],0x10049049000000006c000000049000),
([c0,b0,w3,c5,a0,c7,c8],0x100000000000000000690000),
([c0,b0,z0,c5,a0,c7,c8],0x1004d04d000000006f00000004d000),
([c0,x8,c6,c5,a0,c7,c8],0x1001f01f000000001f00000001f000),
([c0,y0,c6,c5,a0,c7,c8],0x100280280000000028000000028000),
([c0,b0,x3,c5,a0,c7,c8],0x1001a01a000000001a00000001a000),
([c0,b0,x2,c5,a0,c7,c8],0x1004a04a000000006e00000004a000),
([c0,b0,c6,x4,a0,c7,c8],0x1001b01b000000001b00000001b000),
([c0,b0,c6,x7,a0,c7,c8],0x1003e03e000000006b00000003e000),
([c0,b0,d4,e6,a0,c7,c8],0x1002d02d000000007a002d000002d000),
([c0,b0,c6,c5,s7,c7,c8],0x1002000000000200000001c000),
([c0,b0,c6,c5,a0,w5,c8],0x10029029000000001d000000029000),
([c0,b0,c6,c5,a0,w0,c8],0x1003f03f000000004800000003f000),
([c0,b0,c6,c5,a0,w1,c8],0x1004b04b000000004c00000004b000),
([d0,s6,c0,b0,c6,c5,a0,c7],0x102000000000002000002000000200000),
([d1,s6,c0,b0,c6,c5,a0,c7],0x10000000000000000000000000000),
([c9,s6,c0,b0,c6,c5,a0,c7],0x10000000000000000000000000000),
([s6,c0,d2,b0,c6,c5,a0,c7],0x104e00000004e0000000000000004e00000),
([s6,c0,d3,b0,c6,c5,a0,c7],0x104f00000004f00000000000002c004f00000),
([s6,c0,b0,w6,c6,c5,a0,c7],0x100000001000000000000000000000),
([s6,c0,b0,e0,c6,c5,a0,c7],0x100000001000000000000000000000),
([c0,b0,B2,e0,c6,c5,a0,c7],0x100000006000000000000000000000),
([s6,c0,b0,d4,c6,c5,a0,c7],0x10000000000000000000000000000),
([c9,c0,d3,b0,c6,a0,c7,c8],0x10000000000000000000000000000),
([c0,b0,w2,e0,c6,a0,c7,c8],0x1000000003d01e0000000000000000000),
([c9,c0,b0,d4,c6,a0,c7,c8],0x10000000000000000000000000000),
([d1,c0,d2,b0,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,b0,w3,e0,c5,a0,c7,c8],0x1000000006900000000000000000000),
([d1,c0,b0,d4,c5,a0,c7,c8],0x10000000000000000000000000000),
([d0,c0,d2,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([d0,c0,d3,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([w7,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([w8,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([w9,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([G8,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([H6,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([C3,c0,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,w4,b0,c6,c5,a0,c7,c8],0x1005805800000000005800000000000000068),
([c0,x8,b0,c6,c5,a0,c7,c8],0x1000000000001f00000000000000000),
([c0,y0,b0,c6,c5,a0,c7,c8],0x1000000000002800000000000000000),
([c0,I5,b0,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,b0,w3,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,b0,G6,c6,c5,a0,c7,c8],0x100000000000010000000000000000),
([c0,b0,E7,c6,c5,a0,c7,c8],0x100000000000000006a000000000000),
([c0,b0,w2,c6,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,b0,H4,c6,c5,a0,c7,c8],0x100000000002c00100000000002c000000),
([c0,b0,B9,c6,c5,a0,c7,c8],0x100000000000000006d000000000000),
([d0,c0,b0,x3,c5,a0,c7,c8],0x100000000000000000000001a000000),
([c9,c0,b0,x2,c5,a0,c7,c8],0x10000000000000000000000000000),
([d1,c0,b0,e7,c5,a0,c7,c8],0x10000000000000000000000000000),
([c0,d2,b0,e9,c5,a0,c7,c8],0x1000000000007800000000000000000),
([d0,c0,b0,c6,x4,a0,c7,c8],0x100000000000000000000001b000000),
([d1,c0,b0,c6,x7,a0,c7,c8],0x10000000000000000000000000000),
([c9,c0,b0,c6,e8,a0,c7,c8],0x10000000000000000000000000000),
([c0,d3,b0,c6,f2,a0,c7,c8],0x1000000000007900000000000000000),
([c0,d3,b0,c6,e6,a0,c7,c8],0x1005a05a00000000005a0000000000000002c),
([c0,d2,b0,c5,e6,a0,c7,c8],0x10059059000000000059000000000000000),
([d0,c0,b0,c6,c5,s7,c7,c8],0x100000000000000000000002000000),
([d0,c0,b0,c6,c5,a0,w5,c8],0x100000000000000000000001d000000),
([d1,c0,b0,c6,c5,a0,w0,c8],0x10000000000000000000000000000),
([c9,c0,b0,c6,c5,a0,w1,c8],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D7 : List StD := ([
([s6,c0,b0,P4,c6,a0,c7],0x1030000000300000000030000),
([s6,c0,b0,w2,c6,a0,c7],0x1030000000300000000030000),
([c0,b0,w2,B2,c6,a0,c7],0x1000000000000000000000),
([c0,b0,P4,w6,c6,a0,c7],0x10000000000000000000300),
([s6,c0,b0,P3,c5,a0,c7],0x1000000000000000000000),
([s6,c0,b0,w3,c5,a0,c7],0x1000000000000000000000),
([c0,b0,w3,B2,c5,a0,c7],0x1000000000000000000000),
([c0,b0,P3,w6,c5,a0,c7],0x1000000000000000000000),
([c0,b0,a8d,c6,c5,a0,c7],0x1000000000000000000000),
([c0,b0,a8e,c6,c5,a0,c7],0x1000000000000000000000),
([d0,c0,w6,c6,c5,a0,c7],0x1000000000000000000000),
([c0,b0,c6,a8b,c5,a0,c7],0x1000000000000000000000),
([c0,b0,c6,c5,a8c,a0,c7],0x1000000000000000000000),
([s6,c0,b0,c6,c5,s7,c7],0x105f0000000000020000020000),
([s6,c0,b0,c6,c5,a0,w5],0x103b00000000000000003b0000),
([s6,c0,b0,c6,c5,a0,w0],0x1000000000000000000000),
([s6,c0,b0,c6,c5,a0,w1],0x1000000000000000000000),
([c0,b0,w3,w2,a0,c7,c8],0x1000000000000000000000),
([C3,c0,b0,d4,a0,c7,c8],0x1000000000000000000000),
([c9,c0,b0,z0,a0,c7,c8],0x1000000000000000000000),
([c9,c0,y0,c6,a0,c7,c8],0x1000000000000000000000),
([c0,b0,a8f,c6,a0,c7,c8],0x1000000000000000000000),
([c0,b0,w2,c6,a0,c7,c8],0x1000000000000000000000),
([d1,c0,b0,y5,a0,c7,c8],0x1000000000000000000000),
([c0,d3,b0,x2,a0,c7,c8],0x1000000000000000000000),
([d1,c0,x8,c5,a0,c7,c8],0x1000000000000000000000),
([c0,b0,a8h,c5,a0,c7,c8],0x1000000000000000000000),
([c0,d2,b0,x7,a0,c7,c8],0x1000000000000000000000),
([c0,w4,b0,e6,a0,c7,c8],0x1003c03c0000003c00000000000068),
([c0,b0,c6,c5,a85,c7,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a87,c7,c8],0x1000000000000000000000),
([c0,d2,c6,c5,s7,c7,c8],0x1000000000000000000000),
([c0,d3,c6,c5,s7,c7,c8],0x1000000000000000000000),
([c0,b0,x3,c5,s7,c7,c8],0x1000000000000000000000),
([c0,b0,c6,x4,s7,c7,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,a86,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,a88,c8],0x1000000000000000000000),
([c0,b0,x3,c5,a0,w5,c8],0x1000000000000000000000),
([c0,b0,c6,x4,a0,w5,c8],0x1000000000000000000000),
([c0,b0,c6,c5,s7,w5,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,a8a,c8],0x1000000000000000000000),
([c0,d2,b0,c5,a0,w0,c8],0x1000000000000000000000),
([c0,b0,d4,c5,a0,w0,c8],0x1000000000000000000000),
([c0,b0,e7,c5,a0,w0,c8],0x1000000000000000000000),
([c0,b0,c6,x7,a0,w0,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,a8g,c8],0x1000000000000000000000),
([c0,d3,b0,c6,a0,w1,c8],0x1000000000000000000000),
([c0,b0,d4,c6,a0,w1,c8],0x1000000000000000000000),
([c0,b0,x2,c5,a0,w1,c8],0x1000000000000000000000),
([c0,b0,c6,e8,a0,w1,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,a8i,c8],0x1000000000000000000000),
([c0,b0,c6,c5,a0,P5,c8],0x1000000000000000000000),
([c0,b0,c6,c5,s7,a89,c8],0x1003b000000000000005f0029000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D6 : List StD := ([
([c0,w6,c6,c5,s7,c7],0x1000000000000000),
([c0,w6,c6,c5,a0,w5],0x1000000000000000),
([c0,b0,y5,a0,w0,c8],0x1000000000000000),
([c0,x8,c5,a0,w0,c8],0x1000000000000000),
([c0,b0,z0,a0,w1,c8],0x1000000000000000),
([c0,y0,c6,a0,w1,c8],0x1000000000000000),
([c0,b0,d4,a0,P5,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D5 : List StD := []
theorem b6_I5 : LevelN false b6_T 5 b6_D5 := by intro s h; cases h
theorem b6_C6x0:lv false b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN false b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_C7x0:lv false b6_T b6_t 6 b6_D6 b6_D7 0:=lF (by decide +kernel)
theorem b6_C7x1:lv false b6_T b6_t 6 b6_D6 b6_D7 1:=lF (by decide +kernel)
theorem b6_C7x2:lv false b6_T b6_t 6 b6_D6 b6_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I7 : LevelN false b6_T 7 b6_D7 := levelStep b6_B b6_W b6_I6 (chunks 24 b6_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C7x0
  · exact b6_C7x1
  · exact b6_C7x2
  ))
theorem b6_C8x0:lv false b6_T b6_t 7 b6_D7 b6_D8 0:=lF (by decide +kernel)
theorem b6_C8x1:lv false b6_T b6_t 7 b6_D7 b6_D8 1:=lF (by decide +kernel)
theorem b6_C8x2:lv false b6_T b6_t 7 b6_D7 b6_D8 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I8 : LevelN false b6_T 8 b6_D8 := levelStep b6_B b6_W b6_I7 (chunks 24 b6_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C8x0
  · exact b6_C8x1
  · exact b6_C8x2
  ))
theorem b6_C9x0:lv false b6_T b6_t 8 b6_D8 b6_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I9 : LevelN false b6_T 9 b6_D9 := levelStep b6_B b6_W b6_I8 (chunks 24 b6_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C9x0
  ))
theorem b6_C10x0:lv false b6_T b6_t 9 b6_D9 b6_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I10 : LevelN false b6_T 10 b6_D10 := levelStep b6_B b6_W b6_I9 (chunks 24 b6_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C10x0
  ))
theorem b6_L : LowN false b6_R b6_T 11 := lowSearch b6_B b6_I10 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b6_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b6_T
theorem graph_proper : proper graph := (baseOK_ok b6_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = gfun (sample r) := by unfold gfun; decide +kernel
theorem theEval (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem fromOut (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (out : Repr u ((execute C.gates theInputs).map (nrm u)) graph) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok b6_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b6_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem physical (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=gfun x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  exact fromOut u C legal mono out
theorem physicalN (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=!(gfun x)) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    refine (theEval C legal C.output r).trans ((computes (sample r)).trans ?_)
    rw [←theTable r]
    exact (bit_neg r graph).symm
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  refine fromOut true C legal (by simp) ?_
  unfold Repr at out ⊢
  rwa [nrm_neg] at out
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b6_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (311926801104881932477951504546324449416 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [10, 16]⟩]
theorem wfits : FanInTwo ⟨wg, 17⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = ffun x := by
  decide +kernel
theorem notmem (g : Gate) (h : isNot g = true) : g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [isNot]
theorem isNotOf (g : Gate) (h : g.op = GateOp.not) : isNot g = true := by
  simp [isNot, h]
theorem bc_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) : gs.countP (fun q => !isNot q) < gs.length := by
  obtain ⟨g, mem, op⟩ := h
  rcases Nat.lt_or_ge (gs.countP (fun q => !isNot q)) gs.length with h | h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g mem
    simp [isNotOf g op] at eq
theorem no_nots (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ¬ ∃ g ∈ gs, g.op = GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g m
  have k := (hg g m).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
  rcases k with k | k | k
  · exact Or.inl k
  · exact Or.inr k
  · exact absurd ⟨g, m, k⟩ h
theorem mono_low (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 11 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b6_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 11 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 10 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b2_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.L_meta_115250

theorem PEqualNP.Outside.L_meta_115250 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926801104881932477951504546324449416 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926801104881932477951504546324449416 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro t ⟨C, hfan, hsize, heval⟩
  have hb := PEqualNP.Outside.L_meta_115250.lower C.gates C.output hfan heval
  have hsz : C.size = C.gates.length := rfl
  refine ⟨⟨PEqualNP.Outside.L_meta_115250.wg, 17⟩, ?_, ?_, fun x => PEqualNP.Outside.L_meta_115250.weval x⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_115250.wg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hw : PEqualNP.CircuitLowerBounds.Circuit.size ⟨PEqualNP.Outside.L_meta_115250.wg, 17⟩ = 11 := rfl
    omega
