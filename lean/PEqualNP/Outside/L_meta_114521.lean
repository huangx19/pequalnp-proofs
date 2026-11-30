import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114521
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
  bif Nat.blt i 317 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 318 then (match t.seps[i-317]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 332 then (match t.kws[i-318]? with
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
  | i::l,c => bif Nat.blt i 317 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 318 then (match t.seps[i-317]? with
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
    cases h1 : Nat.blt i 317
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 318
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-317]? with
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
      cases h1 : Nat.blt i 317
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 318
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 332
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-318]? with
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
          cases hg : t.seps[i-317]? with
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
    (fun i _ ih c => bi (Nat.blt i 317)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 318)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 317))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 317)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 318)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 317))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 317 = i - 317 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-317]? <;> rfl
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
  bi (Nat.blt i 332) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 332
  · have g : ¬ i < 332 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 317 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 318 = false := by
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

def a0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c6:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c7:=0xffff0000ffff0000ffff0000ffff0000
def b0:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def d1:=oA c0 a0
def e4:=oO c0 a0
def j1:=oD c0 a0
def e3:=oD a0 c0
def d2:=oA c5 a0
def f7:=oO c5 a0
def g6:=oD c5 a0
def v9:=oD a0 c5
def d5:=oA c5 c0
def g0:=oO c5 c0
def e5:=oD c5 c0
def q6:=oD c0 c5
def d3:=oA c6 a0
def f8:=oO c6 a0
def g7:=oD c6 a0
def w0:=oD a0 c6
def d6:=oA c6 c0
def g4:=oO c6 c0
def e6:=oD c6 c0
def q7:=oD c0 c6
def e9:=oA c6 c5
def f2:=oO c6 c5
def r5:=oD c6 c5
def r0:=oD c5 c6
def d4:=oA c7 a0
def f9:=oO c7 a0
def g8:=oD c7 a0
def w1:=oD a0 c7
def d7:=oA c7 c0
def g5:=oO c7 c0
def e7:=oD c7 c0
def q8:=oD c0 c7
def f3:=oA c7 c5
def f4:=oO c7 c5
def r7:=oD c7 c5
def r6:=oD c5 c7
def f5:=oA c7 c6
def f6:=oO c7 c6
def s1:=oD c7 c6
def s0:=oD c6 c7
def d9:=oA b0 a0
def i5:=oO b0 a0
def g9:=oD b0 a0
def w2:=oD a0 b0
def e0:=oA b0 c0
def i6:=oO b0 c0
def e8:=oD b0 c0
def q9:=oD c0 b0
def h7:=oA b0 c5
def h8:=oO b0 c5
def r9:=oD b0 c5
def r8:=oD c5 b0
def h9:=oA b0 c6
def i0:=oO b0 c6
def s3:=oD b0 c6
def s2:=oD c6 b0
def i3:=oA b0 c7
def i4:=oO b0 c7
def s5:=oD b0 c7
def s4:=oD c7 b0
def c9:=oA c8 a0
def d0:=oD c8 c0
def C4:=oA d1 c5
def u6:=oO d1 c5
def p5:=oD c5 d1
def C5:=oA d1 c6
def u7:=oO d1 c6
def p6:=oD c6 d1
def C6:=oA d1 c7
def u8:=oO d1 c7
def p7:=oD c7 d1
def X7:=oA d1 b0
def u5:=oO d1 b0
def p8:=oD b0 d1
def a3E:=oA d1 c8
def w4:=oD c8 d1
def p0:=oA e4 c5
def J7:=oO e4 c5
def y5:=oD e4 c5
def a3g:=oD c5 e4
def p3:=oA e4 c6
def J8:=oO e4 c6
def y6:=oD e4 c6
def a3h:=oD c6 e4
def p4:=oA e4 c7
def J9:=oO e4 c7
def y7:=oD e4 c7
def a3i:=oD c7 e4
def n8:=oA e4 b0
def b37:=oO e4 b0
def y8:=oD e4 b0
def a3j:=oD b0 e4
def u9:=oA e4 c8
def a0j:=oD c8 e4
def E3:=oD e4 d1
def a3p:=oA j1 c5
def a2A:=oO j1 c5
def U1:=oD c5 j1
def a3q:=oA j1 c6
def a2B:=oO j1 c6
def U2:=oD c6 j1
def a3r:=oA j1 c7
def a2C:=oO j1 c7
def U3:=oD c7 j1
def a3s:=oA j1 b0
def a3t:=oD b0 j1
def Q5:=oD c8 j1
def a3k:=oA e3 c5
def a2x:=oO e3 c5
def T8:=oD c5 e3
def a3l:=oA e3 c6
def a2y:=oO e3 c6
def T9:=oD c6 e3
def a3m:=oA e3 c7
def a2z:=oO e3 c7
def U0:=oD c7 e3
def a3n:=oA e3 b0
def a3o:=oD b0 e3
def w3:=oA e3 c8
def Q6:=oO d2 c0
def a3u:=oD c0 d2
def C7:=oA d2 c6
def x6:=oO d2 c6
def v0:=oD c6 d2
def C8:=oA d2 c7
def x7:=oO d2 c7
def v1:=oD c7 d2
def X8:=oA d2 b0
def w5:=oO d2 b0
def v2:=oD b0 d2
def Z4:=oA d2 c8
def A1:=oO d2 d1
def V5:=oO d2 e3
def x8:=oA f7 c0
def E4:=oD f7 c0
def C9:=oA f7 c6
def K0:=oO f7 c6
def Q7:=oD f7 c6
def D0:=oA f7 c7
def K1:=oO f7 c7
def Q8:=oD f7 c7
def z5:=oA f7 b0
def b38:=oO f7 b0
def Q9:=oD f7 b0
def a3v:=oA f7 c8
def S3:=oA f7 e4
def L0:=oD f7 j1
def s6:=oD f7 d2
def U6:=oO g6 c0
def N7:=oD c0 g6
def X9:=oA g6 c6
def a2H:=oO g6 c6
def N8:=oD c6 g6
def Y0:=oA g6 c7
def a2I:=oO g6 c7
def N9:=oD c7 g6
def Y1:=oA g6 b0
def Y2:=oD b0 g6
def E5:=oD c8 g6
def V4:=oD e4 g6
def a09:=oO g6 j1
def U4:=oO v9 c0
def U5:=oD c0 v9
def a2D:=oO v9 c6
def a2E:=oD c6 v9
def a2F:=oO v9 c7
def a2G:=oD c7 v9
def Z5:=oA v9 c8
def L1:=oO v9 d1
def a3F:=oO v9 e3
def z9:=oA d5 c6
def b3b:=oO d5 c6
def a06:=oD c6 d5
def A0:=oA d5 c7
def b3c:=oO d5 c7
def a07:=oD c7 d5
def S4:=oA d5 b0
def a1n:=oO d5 b0
def a08:=oD b0 d5
def F1:=oD c8 d5
def a5n:=oO d5 v9
def b3d:=oA g0 c6
def K3:=oO g0 c6
def b3e:=oA g0 c7
def K4:=oO g0 c7
def a1o:=oA g0 b0
def b3f:=oO g0 b0
def a0m:=oD c8 g0
def a5i:=oD g0 g6
def t0:=oD g0 d5
def a3H:=oA e5 c6
def w8:=oO e5 c6
def n9:=oD c6 e5
def a3I:=oA e5 c7
def w9:=oO e5 c7
def o0:=oD c7 e5
def a3J:=oA e5 b0
def y9:=oO e5 b0
def p9:=oD b0 e5
def a0k:=oA e5 c8
def D7:=oO q6 c6
def A6:=oD c6 q6
def D8:=oO q6 c7
def A7:=oD c7 q6
def M2:=oO q6 b0
def F2:=oD b0 q6
def a3G:=oD c8 q6
def R0:=oO d3 c0
def a3w:=oD c0 d3
def x9:=oO d3 c5
def v3:=oD c5 d3
def D1:=oA d3 c7
def y0:=oO d3 c7
def v4:=oD c7 d3
def Y3:=oA d3 b0
def w6:=oO d3 b0
def v5:=oD b0 d3
def Z7:=oA d3 c8
def A3:=oO d3 d1
def V7:=oO d3 e3
def T1:=oO d3 d2
def P0:=oO d3 v9
def y1:=oA f8 c0
def E6:=oD f8 c0
def D2:=oA f8 c5
def R1:=oD f8 c5
def D3:=oA f8 c7
def K2:=oO f8 c7
def R2:=oD f8 c7
def z6:=oA f8 b0
def b39:=oO f8 b0
def R3:=oD f8 b0
def a3x:=oA f8 c8
def S5:=oA f8 e4
def L2:=oD f8 j1
def b3q:=oA f8 f7
def W4:=oD f8 g6
def s7:=oD f8 d3
def U9:=oO g7 c0
def O0:=oD c0 g7
def a2N:=oO g7 c5
def O1:=oD c5 g7
def Y4:=oA g7 c7
def a2O:=oO g7 c7
def O2:=oD c7 g7
def Y5:=oA g7 b0
def Y6:=oD b0 g7
def E7:=oD c8 g7
def V6:=oD e4 g7
def a0d:=oO g7 j1
def W2:=oD f7 g7
def a3U:=oO g7 g6
def U7:=oO w0 c0
def U8:=oD c0 w0
def a2J:=oO w0 c5
def a2K:=oD c5 w0
def a2L:=oO w0 c7
def a2M:=oD c7 w0
def Z8:=oA w0 c8
def L3:=oO w0 d1
def a3K:=oO w0 e3
def P2:=oO w0 d2
def b3g:=oO d6 c5
def a0a:=oD c5 d6
def A2:=oA d6 c7
def b3h:=oO d6 c7
def a0b:=oD c7 d6
def S6:=oA d6 b0
def a1p:=oO d6 b0
def a0c:=oD b0 d6
def F3:=oD c8 d6
def a0B:=oO d6 d5
def W3:=oO d6 q6
def a5V:=oO d6 w0
def b3i:=oA g4 c5
def b3j:=oA g4 c7
def K5:=oO g4 c7
def a1q:=oA g4 b0
def b3k:=oO g4 b0
def a0q:=oD c8 g4
def b3r:=oA g4 g0
def P3:=oD g4 e5
def a5Q:=oD g4 g7
def t7:=oD g4 d6
def x2:=oO e6 c5
def o5:=oD c5 e6
def a3M:=oA e6 c7
def x3:=oO e6 c7
def o6:=oD c7 e6
def a3N:=oA e6 b0
def z0:=oO e6 b0
def q0:=oD b0 e6
def a0o:=oA e6 c8
def P1:=oD g0 e6
def a0C:=oO e6 e5
def D9:=oO q7 c5
def A8:=oD c5 q7
def E0:=oO q7 c7
def A9:=oD c7 q7
def M3:=oO q7 b0
def F4:=oD b0 q7
def a3L:=oD c8 q7
def W5:=oO q7 d5
def D6:=oA e9 c7
def b3s:=oO e9 c7
def a0A:=oA e9 b0
def a1t:=oO e9 b0
def b3t:=oA f2 c7
def K6:=oO f2 c7
def a1u:=oA f2 b0
def b3u:=oO f2 b0
def a5j:=oD f2 g6
def a8K:=oD f2 d5
def a5R:=oD f2 g7
def a9f:=oD f2 d6
def L6:=oD f2 e9
def B4:=oO r5 c7
def B5:=oD c7 r5
def G3:=oO r5 b0
def G4:=oD b0 r5
def B2:=oO r0 c7
def B3:=oD c7 r0
def G1:=oO r0 b0
def G2:=oD b0 r0
def R4:=oO d4 c0
def a3y:=oD c0 d4
def y2:=oO d4 c5
def v6:=oD c5 d4
def y3:=oO d4 c6
def v7:=oD c6 d4
def Y7:=oA d4 b0
def w7:=oO d4 b0
def v8:=oD b0 d4
def a00:=oA d4 c8
def A4:=oO d4 d1
def V9:=oO d4 e3
def T2:=oO d4 d2
def P4:=oO d4 v9
def T3:=oO d4 d3
def P9:=oO d4 w0
def y4:=oA f9 c0
def E8:=oD f9 c0
def D4:=oA f9 c5
def R5:=oD f9 c5
def D5:=oA f9 c6
def R6:=oD f9 c6
def z8:=oA f9 b0
def b3a:=oO f9 b0
def R7:=oD f9 b0
def a3z:=oA f9 c8
def S7:=oA f9 e4
def L4:=oD f9 j1
def b3v:=oA f9 f7
def W8:=oD f9 g6
def b3A:=oA f9 f8
def X3:=oD f9 g7
def s8:=oD f9 d4
def V2:=oO g8 c0
def O3:=oD c0 g8
def a2T:=oO g8 c5
def O4:=oD c5 g8
def a2U:=oO g8 c6
def O5:=oD c6 g8
def Y8:=oA g8 b0
def Y9:=oD b0 g8
def E9:=oD c8 g8
def V8:=oD e4 g8
def a0h:=oO g8 j1
def W6:=oD f7 g8
def a3V:=oO g8 g6
def X1:=oD f8 g8
def a40:=oO g8 g7
def V0:=oO w1 c0
def V1:=oD c0 w1
def a2P:=oO w1 c5
def a2Q:=oD c5 w1
def a2R:=oO w1 c6
def a2S:=oD c6 w1
def a01:=oA w1 c8
def L5:=oO w1 d1
def a3O:=oO w1 e3
def P6:=oO w1 d2
def Q1:=oO w1 d3
def b3l:=oO d7 c5
def a0e:=oD c5 d7
def b3m:=oO d7 c6
def a0f:=oD c6 d7
def S8:=oA d7 b0
def a1r:=oO d7 b0
def a0g:=oD b0 d7
def F5:=oD c8 d7
def a0E:=oO d7 d5
def W7:=oO d7 q6
def a0L:=oO d7 d6
def X2:=oO d7 q7
def a6q:=oO d7 w1
def b3n:=oA g5 c5
def b3o:=oA g5 c6
def a1s:=oA g5 b0
def b3p:=oO g5 b0
def a0u:=oD c8 g5
def b3w:=oA g5 g0
def P7:=oD g5 e5
def b3B:=oA g5 g4
def Q2:=oD g5 e6
def a6l:=oD g5 g8
def t8:=oD g5 d7
def x4:=oO e7 c5
def o8:=oD c5 e7
def x5:=oO e7 c6
def o9:=oD c6 e7
def a3Q:=oA e7 b0
def z1:=oO e7 b0
def q1:=oD b0 e7
def a0s:=oA e7 c8
def P5:=oD g0 e7
def a0F:=oO e7 e5
def Q0:=oD g4 e7
def a0M:=oO e7 e6
def E1:=oO q8 c5
def B0:=oD c5 q8
def E2:=oO q8 c6
def B1:=oD c6 q8
def M4:=oO q8 b0
def F6:=oD b0 q8
def a3P:=oD c8 q8
def W9:=oO q8 d5
def X4:=oO q8 d6
def b3x:=oO f3 c6
def a0D:=oA f3 b0
def a1v:=oO f3 b0
def b3D:=oO f3 e9
def C1:=oO f3 r0
def b3y:=oA f4 c6
def a1w:=oA f4 b0
def b3z:=oO f4 b0
def a5k:=oD f4 g6
def a8L:=oD f4 d5
def b3C:=oA f4 f2
def C2:=oD f4 r5
def a6m:=oD f4 g8
def a9H:=oD f4 d7
def L7:=oD f4 f3
def B8:=oO r7 c6
def B9:=oD c6 r7
def G7:=oO r7 b0
def G8:=oD b0 r7
def C0:=oD f2 r7
def B6:=oO r6 c6
def B7:=oD c6 r6
def G5:=oO r6 b0
def G6:=oD b0 r6
def C3:=oO r6 e9
def a0K:=oA f5 b0
def a1x:=oO f5 b0
def a1y:=oA f6 b0
def b3E:=oO f6 b0
def a5S:=oD f6 g7
def a9g:=oD f6 d6
def a6n:=oD f6 g8
def a9I:=oD f6 d7
def L9:=oD f6 f5
def H9:=oO s1 b0
def I0:=oD b0 s1
def H7:=oO s0 b0
def H8:=oD b0 s0
def j6:=oO d9 c0
def V3:=oD c0 d9
def i7:=oO d9 c5
def u2:=oD c5 d9
def i8:=oO d9 c6
def u3:=oD c6 d9
def i9:=oO d9 c7
def u4:=oD c7 d9
def a03:=oA d9 c8
def j2:=oO d9 d1
def a3S:=oO d9 e3
def j8:=oO d9 d2
def a0G:=oO d9 v9
def j9:=oO d9 d3
def a0N:=oO d9 w0
def k0:=oO d9 d4
def a0R:=oO d9 w1
def j0:=oA i5 c0
def A5:=oD i5 c0
def j3:=oA i5 c5
def K7:=oD i5 c5
def j4:=oA i5 c6
def K8:=oD i5 c6
def j5:=oA i5 c7
def K9:=oD i5 c7
def a3A:=oA i5 c8
def j7:=oA i5 e4
def S9:=oD i5 j1
def l0:=oA i5 f7
def a3Y:=oD i5 g6
def l9:=oA i5 f8
def a43:=oD i5 g7
def m9:=oA i5 f9
def a47:=oD i5 g8
def s9:=oD i5 d9
def a3D:=oO g9 c0
def Z0:=oD c0 g9
def Z1:=oD c5 g9
def Z2:=oD c6 g9
def Z3:=oD c7 g9
def F0:=oD c8 g9
def a3R:=oD e4 g9
def O9:=oO g9 j1
def a3W:=oD f7 g9
def X0:=oO g9 g6
def a41:=oD f8 g9
def X5:=oO g9 g7
def a45:=oD f9 g9
def X6:=oO g9 g8
def a3B:=oO w2 c0
def a3C:=oD c0 w2
def a04:=oA w2 c8
def T0:=oO w2 d1
def W0:=oO w2 e3
def a0I:=oO w2 d2
def a2Y:=oO w2 v9
def a0P:=oO w2 d3
def a34:=oO w2 w0
def a0T:=oO w2 d4
def a3a:=oO w2 w1
def k4:=oO e0 c5
def O6:=oD c5 e0
def k5:=oO e0 c6
def O7:=oD c6 e0
def k6:=oO e0 c7
def O8:=oD c7 e0
def F7:=oD c8 e0
def k1:=oO e0 d5
def a3X:=oO e0 q6
def k2:=oO e0 d6
def a42:=oO e0 q7
def k3:=oO e0 d7
def a46:=oO e0 q8
def a6S:=oO e0 w2
def k7:=oA i6 c5
def a2V:=oD i6 c5
def k8:=oA i6 c6
def a2W:=oD i6 c6
def k9:=oA i6 c7
def a2X:=oD i6 c7
def a0y:=oD c8 i6
def l4:=oA i6 g0
def a0J:=oD i6 e5
def m0:=oA i6 g4
def a0Q:=oD i6 e6
def n0:=oA i6 g5
def a0U:=oD i6 e7
def a6N:=oD i6 g9
def t9:=oD i6 e0
def z2:=oO e8 c5
def q2:=oD c5 e8
def z3:=oO e8 c6
def q3:=oD c6 e8
def z4:=oO e8 c7
def q4:=oD c7 e8
def a0w:=oA e8 c8
def a0H:=oD g0 e8
def P8:=oO e8 e5
def a0O:=oD g4 e8
def Q3:=oO e8 e6
def a0S:=oD g5 e8
def Q4:=oO e8 e7
def M5:=oO q9 c5
def F8:=oD c5 q9
def M6:=oO q9 c6
def F9:=oD c6 q9
def M7:=oO q9 c7
def G0:=oD c7 q9
def a3T:=oD c8 q9
def a3Z:=oO q9 d5
def a2Z:=oO q9 q6
def a44:=oO q9 d6
def a35:=oO q9 q7
def a48:=oO q9 d7
def a3b:=oO q9 q8
def l5:=oO h7 c6
def a30:=oD c6 h7
def l6:=oO h7 c7
def a31:=oD c7 h7
def m7:=oO h7 e9
def I2:=oO h7 r0
def n6:=oO h7 f3
def J0:=oO h7 r6
def l7:=oA h8 c6
def a32:=oD h8 c6
def l8:=oA h8 c7
def a33:=oD h8 c7
def a5l:=oD h8 g6
def a8M:=oD h8 d5
def m5:=oA h8 f2
def I5:=oD h8 r5
def n4:=oA h8 f4
def J3:=oD h8 r7
def a6O:=oD h8 g9
def b06:=oD h8 e0
def L8:=oD h8 h7
def H3:=oO r9 c6
def H4:=oD c6 r9
def H5:=oO r9 c7
def H6:=oD c7 r9
def I1:=oD f2 r9
def a38:=oO r9 r5
def I9:=oD f4 r9
def a3e:=oO r9 r7
def G9:=oO r8 c6
def H0:=oD c6 r8
def H1:=oO r8 c7
def H2:=oD c7 r8
def I6:=oO r8 e9
def a36:=oO r8 r0
def J4:=oO r8 f3
def a3c:=oO r8 r6
def m6:=oO h9 c7
def a37:=oD c7 h9
def n7:=oO h9 f5
def J2:=oO h9 s0
def m8:=oA i0 c7
def a39:=oD i0 c7
def a5T:=oD i0 g7
def a9h:=oD i0 d6
def n5:=oA i0 f6
def J5:=oD i0 s1
def a6P:=oD i0 g9
def b07:=oD i0 e0
def M0:=oD i0 h9
def I7:=oO s3 c7
def I8:=oD c7 s3
def J1:=oD f6 s3
def a3f:=oO s3 s1
def I3:=oO s2 c7
def I4:=oD c7 s2
def J6:=oO s2 f5
def a3d:=oO s2 s0
def a6o:=oD i4 g8
def a9J:=oD i4 d7
def a6Q:=oD i4 g9
def b08:=oD i4 e0
def M1:=oD i4 i3
def d8:=oO c9 c0
def R8:=oD c0 c9
def R9:=oO c9 c5
def Z6:=oD c5 c9
def S0:=oO c9 c6
def Z9:=oD c6 c9
def S1:=oO c9 c7
def a02:=oD c7 c9
def S2:=oO c9 b0
def a05:=oD b0 c9
def a0V:=oO c9 j1
def a5m:=oD f7 c9
def a5J:=oO c9 g6
def N2:=oO c9 d5
def a8j:=oD c9 d5
def a8k:=oO c9 q6
def a8l:=oD c9 q6
def a5U:=oD f8 c9
def a6g:=oO c9 g7
def N3:=oO c9 d6
def a8m:=oD c9 d6
def a8n:=oO c9 q7
def a8o:=oD c9 q7
def a6p:=oD f9 c9
def a6K:=oO c9 g8
def N4:=oO c9 d7
def a8p:=oD c9 d7
def a8q:=oO c9 q8
def a8r:=oD c9 q8
def a6R:=oD i5 c9
def a7b:=oO c9 g9
def N5:=oO c9 e0
def a8s:=oD c9 e0
def a8t:=oO c9 q9
def a8u:=oD c9 q9
def a0i:=oO d0 a0
def q5:=oD a0 d0
def a0l:=oO d0 c5
def a0n:=oD c5 d0
def a0p:=oO d0 c6
def a0r:=oD c6 d0
def a0t:=oO d0 c7
def a0v:=oD c7 d0
def a0x:=oO d0 b0
def a0z:=oD b0 d0
def a0X:=oA d0 f7
def a5o:=oD f7 d0
def a5K:=oO d0 g6
def a5u:=oD d0 g6
def a8J:=oO d0 d5
def a8T:=oO d0 q6
def a0Z:=oA d0 f8
def a5W:=oD f8 d0
def a6h:=oO d0 g7
def a62:=oD d0 g7
def a9e:=oO d0 d6
def a9o:=oO d0 q7
def a18:=oA d0 f9
def a6r:=oD f9 d0
def a6L:=oO d0 g8
def a6x:=oD d0 g8
def a9G:=oO d0 d7
def a9Q:=oO d0 q8
def a1a:=oA d0 i5
def a6T:=oD i5 d0
def a7c:=oO d0 g9
def a6Z:=oD d0 g9
def b05:=oO d0 e0
def b0f:=oO d0 q9
def a49:=oD c6 C4
def a4a:=oD c7 C4
def a4b:=oD b0 C4
def a4c:=oD c8 C4
def a1X:=oO C4 d9
def a1F:=oO C4 e0
def a1z:=oO C4 h7
def b3F:=oA u6 h8
def a9i:=oD p5 d3
def a63:=oD p5 q7
def a4d:=oO p5 r0
def a9K:=oD p5 d4
def a6y:=oD p5 q8
def a4h:=oO p5 r6
def b09:=oD p5 d9
def a70:=oD p5 q9
def a4l:=oO p5 r8
def a4e:=oD c7 C5
def a4f:=oD b0 C5
def a4g:=oD c8 C5
def a23:=oO C5 d9
def a1L:=oO C5 e0
def a1A:=oO C5 h9
def b3G:=oA u7 i0
def a8N:=oD p6 d2
def a5v:=oD p6 q6
def a9L:=oD p6 d4
def a6z:=oD p6 q8
def a4i:=oO p6 s0
def b0a:=oD p6 d9
def a71:=oD p6 q9
def a4m:=oO p6 s2
def a4j:=oD b0 C6
def a4k:=oD c8 C6
def a29:=oO C6 d9
def a1R:=oO C6 e0
def a1B:=oO C6 i3
def b3H:=oA u8 i4
def a8O:=oD p7 d2
def a5w:=oD p7 q6
def a9j:=oD p7 d3
def a64:=oD p7 q7
def b0b:=oD p7 d9
def a72:=oD p7 q9
def a4n:=oO p7 s4
def a4o:=oD c8 X7
def b4D:=oA u5 e4
def a8P:=oD p8 d2
def a5x:=oD p8 q6
def a9k:=oD p8 d3
def a65:=oD p8 q7
def a9M:=oD p8 d4
def a6A:=oD p8 q8
def a7d:=oO a3E c5
def a7e:=oD c5 a3E
def a7f:=oO a3E c6
def a7g:=oD c6 a3E
def a7h:=oO a3E c7
def a7i:=oD c7 a3E
def a7j:=oO a3E b0
def a7k:=oD b0 a3E
def a0W:=oD w4 d5
def a5y:=oD w4 q6
def a0Y:=oD w4 d6
def a66:=oD w4 q7
def a17:=oD w4 d7
def a6B:=oD w4 q8
def a19:=oD w4 e0
def a73:=oD w4 q9
def a91:=oA p0 f8
def a5Y:=oD p0 e6
def a4t:=oO p0 r0
def a9u:=oA p0 f9
def a6t:=oD p0 e7
def a4x:=oO p0 r6
def a9U:=oA p0 i5
def a6V:=oD p0 e8
def b3I:=oO p0 h7
def a4B:=oO p0 r8
def a20:=oA J7 i5
def a1I:=oA J7 i6
def a1C:=oA J7 h8
def a4p:=oD c6 a3g
def a4q:=oD c7 a3g
def a4r:=oD b0 a3g
def a4s:=oD c8 a3g
def a8v:=oA p3 f7
def a5q:=oD p3 e5
def a9v:=oA p3 f9
def a6u:=oD p3 e7
def a4y:=oO p3 s0
def a9V:=oA p3 i5
def a6W:=oD p3 e8
def b3J:=oO p3 h9
def a4C:=oO p3 s2
def a26:=oA J8 i5
def a1O:=oA J8 i6
def a1D:=oA J8 i0
def a4u:=oD c7 a3h
def a4v:=oD b0 a3h
def a4w:=oD c8 a3h
def a8w:=oA p4 f7
def a5r:=oD p4 e5
def a92:=oA p4 f8
def a5Z:=oD p4 e6
def a9W:=oA p4 i5
def a6X:=oD p4 e8
def b3K:=oO p4 i3
def a4D:=oO p4 s4
def a2c:=oA J9 i5
def a1U:=oA J9 i6
def a1E:=oA J9 i4
def a4z:=oD b0 a3i
def a4A:=oD c8 a3i
def a8x:=oA n8 f7
def a5s:=oD n8 e5
def a93:=oA n8 f8
def a60:=oD n8 e6
def a9w:=oA n8 f9
def a6v:=oD n8 e7
def a4E:=oD c8 a3j
def a8y:=oA u9 f7
def a8R:=oD u9 g6
def a94:=oA u9 f8
def a9m:=oD u9 g7
def a9x:=oA u9 f9
def a9O:=oD u9 g8
def a9X:=oA u9 i5
def b0d:=oD u9 g9
def b0h:=oO a0j c5
def b0i:=oD c5 a0j
def b0j:=oO a0j c6
def b0k:=oD c6 a0j
def b0l:=oO a0j c7
def b0m:=oD c7 a0j
def b0n:=oO a0j b0
def b0o:=oD b0 a0j
def a4V:=oD c8 a3p
def a50:=oO a3p r0
def a54:=oO a3p r6
def a58:=oO a3p r8
def a4W:=oD c6 U1
def a4X:=oD c7 U1
def a4Y:=oD b0 U1
def a4Z:=oD c8 a3q
def a55:=oO a3q s0
def a59:=oO a3q s2
def a51:=oD c7 U2
def a52:=oD b0 U2
def a53:=oD c8 a3r
def a5a:=oO a3r s4
def a56:=oD b0 U3
def a57:=oD c8 a3s
def a8U:=oA Q5 f7
def a8Q:=oD Q5 g6
def a5t:=oD Q5 d5
def a5b:=oD Q5 q6
def a9p:=oA Q5 f8
def a9l:=oD Q5 g7
def a61:=oD Q5 d6
def a5L:=oD Q5 q7
def a9R:=oA Q5 f9
def a9N:=oD Q5 g8
def a6w:=oD Q5 d7
def a6i:=oD Q5 q8
def b0g:=oA Q5 i5
def b0c:=oD Q5 g9
def a6Y:=oD Q5 e0
def a6M:=oD Q5 q9
def a4F:=oD c6 a3k
def a4G:=oD c7 a3k
def a4H:=oD b0 a3k
def a4I:=oD c8 T8
def a4J:=oO T8 r0
def a4N:=oO T8 r6
def a4R:=oO T8 r8
def a4K:=oD c7 a3l
def a4L:=oD b0 a3l
def a4M:=oD c8 T9
def a4O:=oO T9 s0
def a4S:=oO T9 s2
def a4P:=oD b0 a3m
def a4Q:=oD c8 U0
def a4T:=oO U0 s4
def a4U:=oD c8 a3o
def N6:=oO w3 j1
def b3L:=oA Q6 i6
def a5c:=oD c7 C7
def a5d:=oD b0 C7
def a2f:=oO C7 d9
def a1M:=oO C7 h7
def a1G:=oO C7 h9
def b3M:=oA x6 i0
def b2o:=oA v0 f7
def b1A:=oD v0 d4
def a6C:=oD v0 r6
def a5e:=oO v0 s0
def b1K:=oD v0 d9
def a74:=oD v0 r8
def a5g:=oO v0 s2
def a5f:=oD b0 C8
def a2l:=oO C8 d9
def a1S:=oO C8 h7
def a1H:=oO C8 i3
def b3N:=oA x7 i4
def b2p:=oA v1 f7
def b1q:=oD v1 d3
def a67:=oD v1 r0
def b1L:=oD v1 d9
def a75:=oD v1 r8
def a5h:=oO v1 s4
def b4E:=oA w5 f7
def b2q:=oA v2 f7
def b1r:=oD v2 d3
def a68:=oD v2 r0
def b1B:=oD v2 d4
def a6D:=oD v2 r6
def a7l:=oD a0 Z4
def a1b:=oO Z4 c0
def a7m:=oD c0 Z4
def a7n:=oO Z4 c6
def a7o:=oD c6 Z4
def a7p:=oO Z4 c7
def a7q:=oD c7 Z4
def a7r:=oO Z4 b0
def a7s:=oD b0 Z4
def M8:=oO Z4 d5
def a7I:=oO Z4 e9
def a7X:=oO Z4 f3
def a8c:=oO Z4 h7
def b46:=oO A1 d9
def b3O:=oO x8 e0
def b3P:=oO C9 h9
def a2i:=oA K0 i5
def a1P:=oA K0 h8
def a1J:=oA K0 i0
def b3Q:=oO D0 i3
def a2o:=oA K1 i5
def a1V:=oA K1 h8
def a1K:=oA K1 i4
def a5p:=oO a3v c0
def b1w:=oD a3v g7
def b1G:=oD a3v g8
def b1Q:=oD a3v g9
def b43:=oA S3 i5
def a5z:=oD c8 X9
def b2r:=oD f2 X9
def a6a:=oO X9 r6
def a5D:=oO X9 s0
def a6d:=oO X9 r8
def a5G:=oO X9 s2
def a5A:=oD c7 N8
def a5B:=oD b0 N8
def b2u:=oD x6 N8
def a5C:=oD c8 Y0
def a6E:=oO Y0 r0
def b2s:=oD f4 Y0
def a6H:=oO Y0 r8
def a5H:=oO Y0 s4
def a5E:=oD b0 N9
def b2z:=oD x7 N9
def a5F:=oD c8 Y1
def a76:=oO Y1 r0
def a78:=oO Y1 r6
def b2t:=oD h8 Y1
def b2D:=oD w5 Y2
def a5I:=oO E5 c0
def b1y:=oA E5 f8
def b1s:=oD E5 g7
def b1I:=oA E5 f9
def b1C:=oD E5 g8
def b1S:=oA E5 i5
def b1M:=oD E5 g9
def a7z:=oD a0 Z5
def T4:=oO Z5 q6
def a7J:=oO Z5 r5
def a7Y:=oO Z5 r7
def a8d:=oO Z5 r9
def a8z:=oD c8 z9
def b2K:=oD f2 z9
def a98:=oO z9 r6
def a8D:=oO z9 s0
def a2g:=oO z9 e0
def a24:=oO z9 h7
def a9b:=oO z9 r8
def a1Y:=oO z9 h9
def a8G:=oO z9 s2
def b44:=oA b3b i0
def a8A:=oD c7 a06
def a8B:=oD b0 a06
def a8C:=oD c8 A0
def a9A:=oO A0 r0
def b2L:=oD f4 A0
def a2m:=oO A0 e0
def a2a:=oO A0 h7
def a9D:=oO A0 r8
def a1Z:=oO A0 i3
def a8H:=oO A0 s4
def b45:=oA b3c i4
def a8E:=oD b0 a07
def a8F:=oD c8 S4
def b00:=oO S4 r0
def b02:=oO S4 r6
def b2M:=oD h8 S4
def b4H:=oA a1n g0
def a8I:=oD a0 F1
def b1t:=oD F1 d6
def b1z:=oD F1 q7
def b1D:=oD F1 d7
def b1J:=oD F1 q8
def b1N:=oD F1 e0
def b1T:=oD F1 q9
def b47:=oO b3d h9
def a2j:=oA K3 i6
def a27:=oA K3 h8
def a21:=oA K3 i0
def b48:=oO b3e i3
def a2p:=oA K4 i6
def a2d:=oA K4 h8
def a22:=oA K4 i4
def b0C:=oO a0m c0
def a1f:=oD f7 a0m
def b0L:=oO a0m r5
def b0Z:=oO a0m r7
def b1k:=oO a0m r9
def b2N:=oD c6 t0
def b2O:=oD c7 t0
def b2P:=oD b0 t0
def a8V:=oD c7 a3H
def a8W:=oD b0 a3H
def b2S:=oD w8 a06
def b1E:=oD n9 e7
def a9y:=oD n9 r6
def a8X:=oO n9 s0
def b1O:=oD n9 e8
def a9Y:=oD n9 r8
def a8Z:=oO n9 s2
def a8Y:=oD b0 a3I
def b2W:=oD w9 a07
def b1u:=oD o0 e6
def a95:=oD o0 r0
def b1P:=oD o0 e8
def a9Z:=oD o0 r8
def a90:=oO o0 s4
def b2Z:=oD y9 a08
def b1v:=oD p9 e6
def a96:=oD p9 r0
def b1F:=oD p9 e7
def a9z:=oD p9 r6
def b0p:=oO a0k c0
def b0q:=oO a0k c6
def b0r:=oD c6 a0k
def b0s:=oO a0k c7
def b0t:=oD c7 a0k
def b0u:=oO a0k b0
def b0v:=oD b0 a0k
def a1g:=oO a0k g6
def b0K:=oO a0k e9
def b0Y:=oO a0k f3
def b1j:=oO a0k h7
def a8S:=oD a0 a3G
def b1x:=oD a3G d6
def b1H:=oD a3G d7
def b1R:=oD a3G e0
def b3R:=oA R0 i6
def b3S:=oA x9 h8
def b1U:=oD v3 d4
def a5M:=oO v3 r6
def b24:=oD v3 d9
def a5O:=oO v3 r8
def a5N:=oD b0 D1
def a2r:=oO D1 d9
def a1T:=oO D1 h9
def a1N:=oO D1 i3
def b3T:=oA y0 i4
def b2v:=oA v4 f8
def b25:=oD v4 d9
def a77:=oD v4 s2
def a5P:=oO v4 s4
def b4F:=oA w6 f8
def b2w:=oA v5 f8
def b1V:=oD v5 d4
def a6F:=oD v5 s0
def a7A:=oD a0 Z7
def a1c:=oO Z7 c0
def a7B:=oD c0 Z7
def a7C:=oO Z7 c5
def a7D:=oD c5 Z7
def a7E:=oO Z7 c7
def a7F:=oD c7 Z7
def a7G:=oO Z7 b0
def a7H:=oD b0 Z7
def M9:=oO Z7 d6
def a7t:=oO Z7 e9
def a7Z:=oO Z7 f5
def a8e:=oO Z7 h9
def b4c:=oO A3 d9
def b4o:=oO T1 d9
def b3U:=oO y1 e0
def b3V:=oO D2 h7
def b3W:=oO D3 i3
def a2u:=oA K2 i5
def a1W:=oA K2 i0
def a1Q:=oA K2 i4
def a5X:=oO a3x c0
def b20:=oD a3x g8
def b2a:=oD a3x g9
def b49:=oA S5 i5
def b4l:=oA b3q i5
def a69:=oD c8 Y4
def b2x:=oD f6 Y4
def a6I:=oO Y4 s2
def a6e:=oO Y4 s4
def a6b:=oD b0 O2
def b2A:=oD y0 O2
def a6c:=oD c8 Y5
def a79:=oO Y5 s0
def b2y:=oD i0 Y5
def b2E:=oD w6 Y6
def a6f:=oO E7 c0
def b22:=oA E7 f9
def b1W:=oD E7 g8
def b2c:=oA E7 i5
def b26:=oD E7 g9
def a7O:=oD a0 Z8
def T5:=oO Z8 q7
def a7u:=oO Z8 r0
def a80:=oO Z8 s1
def a8f:=oO Z8 s3
def b4a:=oA b3g h8
def a97:=oD c8 A2
def b2Q:=oD f6 A2
def a2s:=oO A2 e0
def a2b:=oO A2 h9
def a9E:=oO A2 s2
def a25:=oO A2 i3
def a9c:=oO A2 s4
def b4b:=oA b3h i4
def a99:=oD b0 a0b
def a9a:=oD c8 S6
def b03:=oO S6 s0
def b2R:=oD i0 S6
def b4I:=oA a1p g4
def a9d:=oD a0 F3
def b1X:=oD F3 d7
def b23:=oD F3 q8
def b27:=oD F3 e0
def b2d:=oD F3 q9
def b4p:=oO a0B e0
def b4d:=oO b3i h7
def b4e:=oO b3j i3
def a2v:=oA K5 i6
def a2e:=oA K5 i0
def a28:=oA K5 i4
def b0Q:=oO a0q c0
def a1h:=oD f8 a0q
def b0x:=oO a0q r0
def b18:=oO a0q s1
def b1m:=oO a0q s3
def b4m:=oA b3r i6
def b2T:=oD c7 t7
def b2U:=oD b0 t7
def b1Y:=oD o5 e7
def a9q:=oO o5 r6
def b28:=oD o5 e8
def a9s:=oO o5 r8
def a9r:=oD b0 a3M
def b2X:=oD x3 a0b
def b29:=oD o6 e8
def b01:=oD o6 s2
def a9t:=oO o6 s4
def b30:=oD z0 a0c
def b1Z:=oD q0 e7
def a9B:=oD q0 s0
def b0D:=oO a0o c0
def b0E:=oO a0o c5
def b0F:=oD c5 a0o
def b0G:=oO a0o c7
def b0H:=oD c7 a0o
def b0I:=oO a0o b0
def b0J:=oD b0 a0o
def a1i:=oO a0o g7
def b0w:=oO a0o e9
def b17:=oO a0o f5
def b1l:=oO a0o h9
def a9n:=oD a0 a3L
def b21:=oD a3L d7
def b2b:=oD a3L e0
def a2t:=oO D6 h7
def a2n:=oO D6 h9
def a2h:=oO D6 i3
def b4n:=oA b3s i4
def b4K:=oA a1t f2
def b4q:=oO b3t i3
def a2w:=oA K6 h8
def a2q:=oA K6 i0
def a2k:=oA K6 i4
def b3X:=oA R4 i6
def b3Y:=oA y2 h8
def b2e:=oD v6 d9
def a6j:=oO v6 r8
def b3Z:=oA y3 i0
def b2f:=oD v7 d9
def a6k:=oO v7 s2
def b4G:=oA w7 f9
def b2B:=oA v8 f9
def a7P:=oD a0 a00
def a1d:=oO a00 c0
def a7Q:=oD c0 a00
def a7R:=oO a00 c5
def a7S:=oD c5 a00
def a7T:=oO a00 c6
def a7U:=oD c6 a00
def a7V:=oO a00 b0
def a7W:=oD b0 a00
def N0:=oO a00 d7
def a7v:=oO a00 f3
def a7K:=oO a00 f5
def a8g:=oO a00 i3
def b4i:=oO A4 d9
def b4u:=oO T2 d9
def b4A:=oO T3 d9
def b40:=oO y4 e0
def b41:=oO D4 h7
def b42:=oO D5 h9
def a6s:=oO a3z c0
def b2k:=oD a3z g9
def b4f:=oA S7 i5
def b4r:=oA b3v i5
def b4x:=oA b3A i5
def a6G:=oD c8 Y8
def b2C:=oD i4 Y8
def b2F:=oD w7 Y9
def a6J:=oO E9 c0
def b2m:=oA E9 i5
def b2g:=oD E9 g9
def a83:=oD a0 a01
def T6:=oO a01 q8
def a7w:=oO a01 r6
def a7L:=oO a01 s0
def a8h:=oO a01 s5
def b4g:=oA b3l h8
def b4h:=oA b3m i0
def a9C:=oD c8 S8
def b2V:=oD i4 S8
def b4J:=oA a1r g5
def a9F:=oD a0 F5
def b2h:=oD F5 e0
def b2n:=oD F5 q9
def b4v:=oO a0E e0
def b4B:=oO a0L e0
def b4j:=oO b3n h7
def b4k:=oO b3o h9
def b1b:=oO a0u c0
def a1j:=oD f9 a0u
def b0z:=oO a0u r6
def b0N:=oO a0u s0
def b1o:=oO a0u s5
def b4s:=oA b3w i6
def b4y:=oA b3B i6
def b2Y:=oD b0 t8
def b2i:=oD o8 e8
def a9S:=oO o8 r8
def b2j:=oD o9 e8
def a9T:=oO o9 s2
def b31:=oD z1 a0g
def b0R:=oO a0s c0
def b0S:=oO a0s c5
def b0T:=oD c5 a0s
def b0U:=oO a0s c6
def b0V:=oD c6 a0s
def b0W:=oO a0s b0
def b0X:=oD b0 a0s
def a1k:=oO a0s g8
def b0y:=oO a0s f3
def b0M:=oO a0s f5
def b1n:=oO a0s i3
def a9P:=oD a0 a3P
def b2l:=oD a3P e0
def b4t:=oA b3x i0
def b4L:=oA a1v f4
def b4C:=oO b3D h7
def b4w:=oO b3y h9
def b4z:=oA b3C h8
def b4M:=oA a1x f6
def a84:=oD a0 a03
def a1e:=oO a03 c0
def a85:=oD c0 a03
def a86:=oO a03 c5
def a87:=oD c5 a03
def a88:=oO a03 c6
def a89:=oD c6 a03
def a8a:=oO a03 c7
def a8b:=oD c7 a03
def N1:=oO a03 e0
def a7x:=oO a03 h7
def a7M:=oO a03 h9
def a81:=oO a03 i3
def a6U:=oO a3A c0
def a7a:=oO F0 c0
def a8i:=oD a0 a04
def T7:=oO a04 q9
def a7y:=oO a04 r8
def a7N:=oO a04 s2
def a82:=oO a04 s4
def b04:=oD a0 F7
def b1p:=oO a0y c0
def a1l:=oD i5 a0y
def b0B:=oO a0y r8
def b0P:=oO a0y s2
def b1a:=oO a0y s4
def b1c:=oO a0w c0
def b1d:=oO a0w c5
def b1e:=oD c5 a0w
def b1f:=oO a0w c6
def b1g:=oD c6 a0w
def b1h:=oO a0w c7
def b1i:=oD c7 a0w
def a1m:=oO a0w g9
def b0A:=oO a0w h7
def b0O:=oO a0w h9
def b19:=oO a0w i3
def b0e:=oD a0 a3T
def b2G:=oD R9 Z4
def b2H:=oD S0 Z7
def b2I:=oD S1 a00
def b2J:=oD S2 a03
def b32:=oD a0i w3
def b33:=oD a0l a0k
def b34:=oD a0p a0o
def b35:=oD a0t a0s
def b36:=oD a0x a0w
def b0_T : Nat := 0xfffffffe80000000fffffffe80000000
def b0_R : List Nat := [0, 1, 2, 3, 4, 5]
def b0_E : List (Nat × Nat × Nat) := [(0,30,31),(1,29,31),(2,27,31),(3,23,31),(4,15,31),(5,1,33)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x7ffffffe000000007ffffffe000000000000000000000000000000000000000000017ffe8000000000017ffe80000000000000000000000000000000000000000000017e800000000000017e80000000000000000000000000000000000000000000001680000000000000168000000000000000000000000000000000000000000000048000000000000004800000000000000000000000000000000000000000000002800000000000000280000000))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [332]
def b0_P : List Nat := []
noncomputable def b0_D7 : List StD := ([
([a0,c0,c5,c6,c7,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D6 : List StD := ([
([w2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([q9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([q8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r6,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s0,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w0,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([q7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r0,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([s3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([v9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([q6,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([r9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e6,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([g6,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([g7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([g8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([g9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,e0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,f3,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,h7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,h9,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,g4,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,f2,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,i3,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,g5,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f4,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f6,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i6],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,h8],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i4],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([s4,s5,a0,c0,c5,c6],0x1000000000000000),
([s2,s3,a0,c0,c5,c7],0x1000000000000000),
([r8,r9,a0,c0,c6,c7],0x1000000000000000),
([q9,e8,a0,c5,c6,c7],0x1000000000000000),
([w2,g9,c0,c5,c6,c7],0x1000000000000000),
([s0,s1,a0,c0,c5,b0],0x1000000000000000),
([r6,r7,a0,c0,c6,b0],0x1000000000000000),
([q8,e7,a0,c5,c6,b0],0x1000000000000000),
([w1,g8,c0,c5,c6,b0],0x1000000000000000),
([K9,a0,c0,c5,c6,b0],0x1000000000000000),
([a2X,a0,c0,c5,c6,b0],0x1000000000000000),
([a33,a0,c0,c5,c6,b0],0x1000000000000000),
([a39,a0,c0,c5,c6,b0],0x1000000000000000),
([a37,a0,c0,c5,c6,b0],0x1000000000000000),
([a31,a0,c0,c5,c6,b0],0x1000000000000000),
([O8,a0,c0,c5,c6,b0],0x1000000000000000),
([u4,a0,c0,c5,c6,b0],0x1000000000000000),
([a0,O2,c0,c5,c6,b0],0x1000000000000000),
([a0,N9,c0,c5,c6,b0],0x1000000000000000),
([a0,U3,c0,c5,c6,b0],0x1000000000000000),
([a0,c0,o6,c5,c6,b0],0x1000000000000000),
([a0,c0,o0,c5,c6,b0],0x1000000000000000),
([a0,c0,U0,c5,c6,b0],0x1000000000000000),
([a0,c0,c5,B5,c6,b0],0x1000000000000000),
([a0,c0,c5,A7,c6,b0],0x1000000000000000),
([a0,c0,c5,a2G,c6,b0],0x1000000000000000),
([a0,c0,c5,c6,B3,b0],0x1000000000000000),
([a0,c0,c5,c6,A9,b0],0x1000000000000000),
([a0,c0,c5,c6,a2M,b0],0x1000000000000000),
([r0,r5,a0,c0,c7,b0],0x1000000000000000),
([q7,e6,a0,c5,c7,b0],0x1000000000000000),
([w0,g7,c0,c5,c7,b0],0x1000000000000000),
([a3d,a0,c0,c5,c7,b0],0x1000000000000000),
([K8,a0,c0,c5,c7,b0],0x1000000000000000),
([a2W,a0,c0,c5,c7,b0],0x1000000000000000),
([a32,a0,c0,c5,c7,b0],0x1000000000000000),
([a3f,a0,c0,c5,c7,b0],0x1000000000000000),
([a30,a0,c0,c5,c7,b0],0x1000000000000000),
([O7,a0,c0,c5,c7,b0],0x1000000000000000),
([u3,a0,c0,c5,c7,b0],0x1000000000000000),
([O5,a0,c0,c5,c7,b0],0x1000000000000000),
([a0,N8,c0,c5,c7,b0],0x1000000000000000),
([a0,U2,c0,c5,c7,b0],0x1000000000000000),
([a0,o9,c0,c5,c7,b0],0x1000000000000000),
([a0,c0,n9,c5,c7,b0],0x1000000000000000),
([a0,c0,T9,c5,c7,b0],0x1000000000000000),
([a0,c0,B9,c5,c7,b0],0x1000000000000000),
([a0,c0,c5,A6,c7,b0],0x1000000000000000),
([a0,c0,c5,a2E,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,j5,b0],0x1000000000000000),
([a0,c0,c5,c6,k9,b0],0x1000000000000000),
([a0,c0,c5,B7,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,l8,b0],0x1000000000000000),
([a0,c0,c5,B1,c7,b0],0x1000000000000000),
([a0,c0,c5,a2S,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,m8,b0],0x1000000000000000),
([q6,e5,a0,c6,c7,b0],0x1000000000000000),
([v9,g6,c0,c6,c7,b0],0x1000000000000000),
([a3c,a0,c0,c6,c7,b0],0x1000000000000000),
([a36,a0,c0,c6,c7,b0],0x1000000000000000),
([K7,a0,c0,c6,c7,b0],0x1000000000000000),
([a2V,a0,c0,c6,c7,b0],0x1000000000000000),
([a38,a0,c0,c6,c7,b0],0x1000000000000000),
([a3e,a0,c0,c6,c7,b0],0x1000000000000000),
([O6,a0,c0,c6,c7,b0],0x1000000000000000),
([u2,a0,c0,c6,c7,b0],0x1000000000000000),
([O4,a0,c0,c6,c7,b0],0x1000000000000000),
([O1,a0,c0,c6,c7,b0],0x1000000000000000),
([a0,U1,c0,c6,c7,b0],0x1000000000000000),
([a0,o8,c0,c6,c7,b0],0x1000000000000000),
([a0,o5,c0,c6,c7,b0],0x1000000000000000),
([a0,c0,T8,c6,c7,b0],0x1000000000000000),
([a0,c0,C3,c6,c7,b0],0x1000000000000000),
([a0,c0,A8,c6,c7,b0],0x1000000000000000),
([a0,c0,a2K,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,j4,c7,b0],0x1000000000000000),
([a0,c0,c5,k8,c7,b0],0x1000000000000000),
([a0,c0,C1,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,l7,c7,b0],0x1000000000000000),
([a0,c0,B0,c6,c7,b0],0x1000000000000000),
([a0,c0,a2Q,c6,c7,b0],0x1000000000000000),
([e3,j1,c5,c6,c7,b0],0x1000000000000000),
([a3b,a0,c5,c6,c7,b0],0x1000000000000000),
([a35,a0,c5,c6,c7,b0],0x1000000000000000),
([a2Z,a0,c5,c6,c7,b0],0x1000000000000000),
([A5,a0,c5,c6,c7,b0],0x1000000000000000),
([P8,a0,c5,c6,c7,b0],0x1000000000000000),
([Q3,a0,c5,c6,c7,b0],0x1000000000000000),
([Q4,a0,c5,c6,c7,b0],0x1000000000000000),
([V3,a0,c5,c6,c7,b0],0x1000000000000000),
([O3,a0,c5,c6,c7,b0],0x1000000000000000),
([O0,a0,c5,c6,c7,b0],0x1000000000000000),
([N7,a0,c5,c6,c7,b0],0x1000000000000000),
([a0,W9,c5,c6,c7,b0],0x1000000000000000),
([a0,W5,c5,c6,c7,b0],0x1000000000000000),
([a0,U5,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,n7,c7,b0],0x1000000000000000),
([a0,X4,c5,c6,c7,b0],0x1000000000000000),
([a0,W3,c5,c6,c7,b0],0x1000000000000000),
([a0,U8,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,j3,c6,c7,b0],0x1000000000000000),
([a0,c0,k7,c6,c7,b0],0x1000000000000000),
([a0,X2,c5,c6,c7,b0],0x1000000000000000),
([a0,W7,c5,c6,c7,b0],0x1000000000000000),
([a0,V1,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,m7,c6,c7,b0],0x1000000000000000),
([a3a,c0,c5,c6,c7,b0],0x1000000000000000),
([a34,c0,c5,c6,c7,b0],0x1000000000000000),
([a2Y,c0,c5,c6,c7,b0],0x1000000000000000),
([W0,c0,c5,c6,c7,b0],0x1000000000000000),
([O9,c0,c5,c6,c7,b0],0x1000000000000000),
([X0,c0,c5,c6,c7,b0],0x1000000000000000),
([X5,c0,c5,c6,c7,b0],0x1000000000000000),
([X6,c0,c5,c6,c7,b0],0x1000000000000000),
([L5,c0,c5,c6,c7,b0],0x1000000000000000),
([L3,c0,c5,c6,c7,b0],0x1000000000000000),
([L1,c0,c5,c6,c7,b0],0x1000000000000000),
([P6,c0,c5,c6,c7,b0],0x1000000000000000),
([P2,c0,c5,c6,c7,b0],0x1000000000000000),
([V5,c0,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,n6,c6,c7,b0],0x1000000000000000),
([Q1,c0,c5,c6,c7,b0],0x1000000000000000),
([P0,c0,c5,c6,c7,b0],0x1000000000000000),
([V7,c0,c5,c6,c7,b0],0x1000000000000000),
([a0,j0,c5,c6,c7,b0],0x1000000000000000),
([a0,k1,c5,c6,c7,b0],0x1000000000000000),
([P9,c0,c5,c6,c7,b0],0x1000000000000000),
([P4,c0,c5,c6,c7,b0],0x1000000000000000),
([V9,c0,c5,c6,c7,b0],0x1000000000000000),
([a0,k2,c5,c6,c7,b0],0x1000000000000000),
([a0,k3,c5,c6,c7,b0],0x1000000000000000),
([j2,c0,c5,c6,c7,b0],0x1000000000000000),
([j8,c0,c5,c6,c7,b0],0x1000000000000000),
([j9,c0,c5,c6,c7,b0],0x1000000000000000),
([k0,c0,c5,c6,c7,b0],0x1000000000000000),
([V8,c0,c5,c6,c7,b0],0x1000000000000000),
([W6,c0,c5,c6,c7,b0],0x1000000000000000),
([X1,c0,c5,c6,c7,b0],0x1000000000000000),
([V6,c0,c5,c6,c7,b0],0x1000000000000000),
([W2,c0,c5,c6,c7,b0],0x1000000000000000),
([X3,c0,c5,c6,c7,b0],0x1000000000000000),
([V4,c0,c5,c6,c7,b0],0x1000000000000000),
([W4,c0,c5,c6,c7,b0],0x1000000000000000),
([W8,c0,c5,c6,c7,b0],0x1000000000000000),
([L0,c0,c5,c6,c7,b0],0x1000000000000000),
([L2,c0,c5,c6,c7,b0],0x1000000000000000),
([L4,c0,c5,c6,c7,b0],0x1000000000000000),
([a0,V0,c5,c6,c7,b0],0x1000000000000000),
([a0,P5,c5,c6,c7,b0],0x1000000000000000),
([a0,Q0,c5,c6,c7,b0],0x1000000000000000),
([a0,U7,c5,c6,c7,b0],0x1000000000000000),
([a0,P1,c5,c6,c7,b0],0x1000000000000000),
([a0,Q2,c5,c6,c7,b0],0x1000000000000000),
([a0,U4,c5,c6,c7,b0],0x1000000000000000),
([a0,P3,c5,c6,c7,b0],0x1000000000000000),
([a0,P7,c5,c6,c7,b0],0x1000000000000000),
([a0,U6,c5,c6,c7,b0],0x1000000000000000),
([a0,U9,c5,c6,c7,b0],0x1000000000000000),
([a0,V2,c5,c6,c7,b0],0x1000000000000000),
([d1,e4,c5,c6,c7,b0],0x1000000000000000),
([a0,j6,c5,c6,c7,b0],0x1000000000000000),
([c0,j7,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,a2P,c6,c7,b0],0x1000000000000000),
([a0,c0,E1,c6,c7,b0],0x1000000000000000),
([a0,c0,C0,c6,c7,b0],0x1000000000000000),
([a0,c0,a2J,c6,c7,b0],0x1000000000000000),
([a0,c0,D9,c6,c7,b0],0x1000000000000000),
([a0,c0,C2,c6,c7,b0],0x1000000000000000),
([a0,c0,a2x,c6,c7,b0],0x1000000000000000),
([a0,c0,x2,c6,c7,b0],0x1000000000000000),
([a0,c0,x4,c6,c7,b0],0x1000000000000000),
([a0,c0,a2A,c6,c7,b0],0x1000000000000000),
([a0,c0,a2N,c6,c7,b0],0x1000000000000000),
([a0,c0,a2T,c6,c7,b0],0x1000000000000000),
([a0,c0,i7,c6,c7,b0],0x1000000000000000),
([d2,c0,f7,c6,c7,b0],0x1000000000000000),
([c0,c5,l0,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,a2R,c7,b0],0x1000000000000000),
([a0,d5,g0,c6,c7,b0],0x1000000000000000),
([a0,c0,k4,c6,c7,b0],0x1000000000000000),
([a0,c5,l4,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,E2,c7,b0],0x1000000000000000),
([a0,c0,c5,B6,c7,b0],0x1000000000000000),
([a0,c0,c5,a2D,c7,b0],0x1000000000000000),
([a0,c0,c5,D7,c7,b0],0x1000000000000000),
([a0,c0,c5,B8,c7,b0],0x1000000000000000),
([a0,c0,c5,a2y,c7,b0],0x1000000000000000),
([a0,c0,c5,w8,c7,b0],0x1000000000000000),
([a0,c0,c5,x5,c7,b0],0x1000000000000000),
([a0,c0,c5,a2B,c7,b0],0x1000000000000000),
([a0,c0,c5,a2H,c7,b0],0x1000000000000000),
([a0,c0,c5,a2U,c7,b0],0x1000000000000000),
([a0,c0,c5,i8,c7,b0],0x1000000000000000),
([d3,c0,c5,f8,c7,b0],0x1000000000000000),
([c0,c5,c6,l9,c7,b0],0x1000000000000000),
([a0,c0,c5,k5,c7,b0],0x1000000000000000),
([a0,d6,c5,g4,c7,b0],0x1000000000000000),
([a0,c5,c6,m0,c7,b0],0x1000000000000000),
([a0,c0,e9,f2,c7,b0],0x1000000000000000),
([a0,c0,c5,l5,c7,b0],0x1000000000000000),
([a0,c0,c6,m5,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,a2L,b0],0x1000000000000000),
([a0,c0,c5,c6,E0,b0],0x1000000000000000),
([a0,c0,c5,c6,B2,b0],0x1000000000000000),
([a0,c0,c5,c6,a2F,b0],0x1000000000000000),
([a0,c0,c5,c6,D8,b0],0x1000000000000000),
([a0,c0,c5,c6,B4,b0],0x1000000000000000),
([a0,c0,c5,c6,a2z,b0],0x1000000000000000),
([a0,c0,c5,c6,w9,b0],0x1000000000000000),
([a0,c0,c5,c6,x3,b0],0x1000000000000000),
([a0,c0,c5,c6,a2C,b0],0x1000000000000000),
([a0,c0,c5,c6,a2I,b0],0x1000000000000000),
([a0,c0,c5,c6,a2O,b0],0x1000000000000000),
([a0,c0,c5,c6,i9,b0],0x1000000000000000),
([d4,c0,c5,c6,f9,b0],0x1000000000000000),
([c0,c5,c6,c7,m9,b0],0x1000000000000000),
([a0,c0,c5,c6,k6,b0],0x1000000000000000),
([a0,d7,c5,c6,g5,b0],0x1000000000000000),
([a0,c5,c6,c7,n0,b0],0x1000000000000000),
([a0,c0,c5,c6,l6,b0],0x1000000000000000),
([a0,c0,f3,c6,f4,b0],0x1000000000000000),
([a0,c0,c6,c7,n4,b0],0x1000000000000000),
([a0,c0,c5,f5,f6,b0],0x1000000000000000),
([a0,c0,c5,c6,m6,b0],0x1000000000000000),
([a0,c0,c5,c7,n5,b0],0x1000000000000000),
([d9,c0,c5,c6,c7,i5],0x1000000000000000),
([a0,e0,c5,c6,c7,i6],0x1000000000000000),
([a0,c0,h7,c6,c7,h8],0x1000000000000000),
([a0,c0,c5,h9,c7,i0],0x1000000000000000),
([a0,c0,c5,c6,i3,i4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([M1,a0,c0,c5,c6],0x10000000000),
([M0,a0,c0,c5,c7],0x10000000000),
([L8,a0,c0,c6,c7],0x10000000000),
([t9,a0,c5,c6,c7],0x10000000000),
([s9,c0,c5,c6,c7],0x10000000000),
([L9,a0,c0,c5,b0],0x10000000000),
([L7,a0,c0,c6,b0],0x10000000000),
([t8,a0,c5,c6,b0],0x10000000000),
([s8,c0,c5,c6,b0],0x10000000000),
([L6,a0,c0,c7,b0],0x10000000000),
([t7,a0,c5,c7,b0],0x10000000000),
([s7,c0,c5,c7,b0],0x10000000000),
([t0,a0,c6,c7,b0],0x10000000000),
([s6,c0,c6,c7,b0],0x10000000000),
([E3,c5,c6,c7,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D3 : List StD := []
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := by intro s h; cases h
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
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
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 10 (by omega) (by decide +kernel) (by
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
  ))
theorem b0_C6x0:lv true b0_T b0_t 5 b0_D5 b0_D6 0:=lF (by decide +kernel)
theorem b0_C6x1:lv true b0_T b0_t 5 b0_D5 b0_D6 1:=lF (by decide +kernel)
theorem b0_C6x2:lv true b0_T b0_t 5 b0_D5 b0_D6 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 24 b0_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  · exact b0_C6x1
  · exact b0_C6x2
  ))
theorem b0_C7x0:lv true b0_T b0_t 6 b0_D6 b0_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I7 : LevelN true b0_T 7 b0_D7 := levelStep b0_B b0_W b0_I6 (chunks 24 b0_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C7x0
  ))
theorem b0_L : LowN true b0_R b0_T 8 := lowSearch b0_B b0_I7 (by decide +kernel)
def b1_T : Nat := 0xfff08800fff08800fff08800fff08800
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x77f0000077f0000077f0000077f00000000000000000000000000000000000000f7088000f7088000f7088000f7088000000000000000000000000000000000000f0080000f0080000f0080000f0080000000000000000000000000000000000003088000030880000308800003088000000000000000000000000000000000000108800001088000010880000108800))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [332]
noncomputable def b1_D4 : List StD := ([
([a0,c0,c5,c6,c7],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([d1,c5,c6,c7],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
theorem b1_C3x0:lv true b1_T b1_t 2 b1_D2 b1_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 24 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_C4x0:lv true b1_T b1_t 3 b1_D3 b1_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  ))
theorem b1_L : LowN true b1_R b1_T 5 := lowSearch b1_B b1_I4 (by decide +kernel)
def b2_T : Nat := 0xeaaaaaaaaaaaaaa8c888888888888888
def b2_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,58,62),(3,54,62),(4,46,62),(5,30,62),(6,5,69)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xffffffffffffffff0000000000000000,8,[1, 2, 3, 4, 5, 0]) := mkSlice (w:=64) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0xf000f000f000f000f000f000f000f000,5,[4, 5, 6, 1, 0]) := mkSlice (w:=12) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0xf0f00000f0f00000f0f00000f0f00000,5,[3, 5, 6, 1, 0]) := mkSlice (w:=20) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S3 : SliceN true b2_R b2_T (0xf0f0f0f000000000f0f0f0f000000000,5,[3, 4, 6, 1, 0]) := mkSlice (w:=36) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S4 : SliceN true b2_R b2_T (0xff000000ff000000ff000000ff000000,5,[2, 5, 6, 1, 0]) := mkSlice (w:=24) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S5 : SliceN true b2_R b2_T (0xff00ff0000000000ff00ff0000000000,5,[2, 4, 6, 1, 0]) := mkSlice (w:=40) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S6 : SliceN true b2_R b2_T (0xffff000000000000ffff000000000000,5,[2, 3, 6, 1, 0]) := mkSlice (w:=48) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xffffffffffffffff0000000000000000,8,[1, 2, 3, 4, 5, 0]),(0xf000f000f000f000f000f000f000f000,5,[4, 5, 6, 1, 0]),(0xf0f00000f0f00000f0f00000f0f00000,5,[3, 5, 6, 1, 0]),(0xf0f0f0f000000000f0f0f0f000000000,5,[3, 4, 6, 1, 0]),(0xff000000ff000000ff000000ff000000,5,[2, 5, 6, 1, 0]),(0xff00ff0000000000ff00ff0000000000,5,[2, 4, 6, 1, 0]),(0xffff000000000000ffff000000000000,5,[2, 3, 6, 1, 0])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,b2_S3,b2_S4,b2_S5,b2_S6,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[]),(6,[]),(0,[(0,0,5)]),(0,[(1,0,5)]),(0,[(3,0,5)]),(0,[(2,0,5)]),(0,[(0,1,2)]),(0,[(0,1,5)]),(0,[(1,1,5)]),(0,[(3,1,5)]),(0,[(2,1,5)]),(0,[(0,2,5)]),(0,[(1,2,5)]),(0,[(3,2,5)]),(0,[(2,2,5)]),(0,[(0,3,5)]),(0,[(1,3,5)]),(0,[(3,3,5)]),(0,[(2,3,5)]),(0,[(0,4,5)]),(0,[(1,4,5)]),(0,[(3,4,5)]),(0,[(2,4,5)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,0,5),(1,1,6)]),(0,[(0,0,5),(2,1,6)]),(0,[(0,0,5),(1,2,6)]),(0,[(0,0,5),(2,2,6)]),(0,[(0,0,5),(1,3,6)]),(0,[(0,0,5),(2,3,6)]),(0,[(0,0,5),(1,4,6)]),(0,[(0,0,5),(2,4,6)]),(0,[(0,0,5),(1,0,5)]),(0,[(1,0,5),(0,1,6)]),(0,[(1,0,5),(3,1,6)]),(0,[(1,0,5),(0,2,6)]),(0,[(1,0,5),(3,2,6)]),(0,[(1,0,5),(0,3,6)]),(0,[(1,0,5),(3,3,6)]),(0,[(1,0,5),(0,4,6)]),(0,[(1,0,5),(3,4,6)]),(0,[(3,0,5),(2,0,5)]),(0,[(0,1,5),(1,0,6)]),(0,[(0,1,5),(2,0,6)]),(0,[(0,1,5),(1,2,6)]),(0,[(0,1,5),(2,2,6)]),(0,[(0,1,5),(1,3,6)]),(0,[(0,1,5),(2,3,6)]),(0,[(0,1,5),(1,4,6)]),(0,[(0,1,5),(2,4,6)]),(0,[(0,1,5),(1,1,5)]),(0,[(1,1,5),(0,0,6)]),(0,[(1,1,5),(3,0,6)]),(0,[(1,1,5),(0,2,6)]),(0,[(1,1,5),(3,2,6)]),(0,[(1,1,5),(0,3,6)]),(0,[(1,1,5),(3,3,6)]),(0,[(1,1,5),(0,4,6)]),(0,[(1,1,5),(3,4,6)]),(0,[(3,1,5),(2,1,5)]),(0,[(0,2,5),(1,0,6)]),(0,[(0,2,5),(2,0,6)]),(0,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(2,1,6)]),(0,[(0,2,5),(1,3,6)]),(0,[(0,2,5),(2,3,6)]),(0,[(0,2,5),(1,4,6)]),(0,[(0,2,5),(2,4,6)]),(0,[(0,2,5),(1,2,5)]),(0,[(1,2,5),(0,0,6)]),(0,[(1,2,5),(3,0,6)]),(0,[(1,2,5),(0,1,6)]),(0,[(1,2,5),(3,1,6)]),(0,[(1,2,5),(0,3,6)]),(0,[(1,2,5),(3,3,6)]),(0,[(1,2,5),(0,4,6)]),(0,[(1,2,5),(3,4,6)]),(0,[(3,2,5),(2,2,5)]),(0,[(0,3,5),(1,0,6)]),(0,[(0,3,5),(2,0,6)]),(0,[(0,3,5),(1,1,6)]),(0,[(0,3,5),(2,1,6)]),(0,[(0,3,5),(1,2,6)]),(0,[(0,3,5),(2,2,6)]),(0,[(0,3,5),(1,4,6)]),(0,[(0,3,5),(2,4,6)]),(0,[(0,3,5),(1,3,5)]),(0,[(1,3,5),(0,0,6)]),(0,[(1,3,5),(3,0,6)]),(0,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(3,1,6)]),(0,[(1,3,5),(0,2,6)]),(0,[(1,3,5),(3,2,6)]),(0,[(1,3,5),(0,4,6)]),(0,[(1,3,5),(3,4,6)]),(0,[(3,3,5),(2,3,5)]),(0,[(0,4,5),(1,0,6)]),(0,[(0,4,5),(2,0,6)]),(0,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(2,1,6)]),(0,[(0,4,5),(1,2,6)]),(0,[(0,4,5),(2,2,6)]),(0,[(0,4,5),(1,3,6)]),(0,[(0,4,5),(2,3,6)]),(0,[(0,4,5),(1,4,5)]),(0,[(1,4,5),(0,0,6)]),(0,[(1,4,5),(3,0,6)]),(0,[(1,4,5),(0,1,6)]),(0,[(1,4,5),(3,1,6)]),(0,[(1,4,5),(0,2,6)]),(0,[(1,4,5),(3,2,6)]),(0,[(1,4,5),(0,3,6)]),(0,[(1,4,5),(3,3,6)]),(0,[(3,4,5),(2,4,5)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,0,1),(1,2,6)]),(0,[(2,0,1),(2,2,6)]),(0,[(2,0,1),(1,3,6)]),(0,[(2,0,1),(2,3,6)]),(0,[(2,0,1),(1,4,6)]),(0,[(2,0,1),(2,4,6)]),(0,[(2,0,1),(3,0,1)]),(0,[(3,0,1),(1,2,6)]),(0,[(3,0,1),(2,2,6)]),(0,[(3,0,1),(1,3,6)]),(0,[(3,0,1),(2,3,6)]),(0,[(3,0,1),(1,4,6)]),(0,[(3,0,1),(2,4,6)]),(0,[(0,0,2),(1,0,2)]),(0,[(2,0,2),(1,1,6)]),(0,[(2,0,2),(2,1,6)]),(0,[(2,0,2),(1,3,6)]),(0,[(2,0,2),(2,3,6)]),(0,[(2,0,2),(1,4,6)]),(0,[(2,0,2),(2,4,6)]),(0,[(2,0,2),(3,0,2)]),(0,[(3,0,2),(1,1,6)]),(0,[(3,0,2),(2,1,6)]),(0,[(3,0,2),(1,3,6)]),(0,[(3,0,2),(2,3,6)]),(0,[(3,0,2),(1,4,6)]),(0,[(3,0,2),(2,4,6)]),(0,[(0,0,3),(1,0,3)]),(0,[(2,0,3),(1,1,6)]),(0,[(2,0,3),(2,1,6)]),(0,[(2,0,3),(1,2,6)]),(0,[(2,0,3),(2,2,6)]),(0,[(2,0,3),(1,4,6)]),(0,[(2,0,3),(2,4,6)]),(0,[(2,0,3),(3,0,3)]),(0,[(3,0,3),(1,1,6)]),(0,[(3,0,3),(2,1,6)]),(0,[(3,0,3),(1,2,6)]),(0,[(3,0,3),(2,2,6)]),(0,[(3,0,3),(1,4,6)]),(0,[(3,0,3),(2,4,6)]),(0,[(0,0,4),(1,0,4)]),(0,[(2,0,4),(1,1,6)]),(0,[(2,0,4),(2,1,6)]),(0,[(2,0,4),(1,2,6)]),(0,[(2,0,4),(2,2,6)]),(0,[(2,0,4),(1,3,6)]),(0,[(2,0,4),(2,3,6)]),(0,[(2,0,4),(3,0,4)]),(0,[(3,0,4),(1,1,6)]),(0,[(3,0,4),(2,1,6)]),(0,[(3,0,4),(1,2,6)]),(0,[(3,0,4),(2,2,6)]),(0,[(3,0,4),(1,3,6)]),(0,[(3,0,4),(2,3,6)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,0,6)]),(0,[(2,1,2),(2,0,6)]),(0,[(2,1,2),(1,3,6)]),(0,[(2,1,2),(2,3,6)]),(0,[(2,1,2),(1,4,6)]),(0,[(2,1,2),(2,4,6)]),(0,[(2,1,2),(3,1,2)]),(0,[(3,1,2),(1,0,6)]),(0,[(3,1,2),(2,0,6)]),(0,[(3,1,2),(1,3,6)]),(0,[(3,1,2),(2,3,6)]),(0,[(3,1,2),(1,4,6)]),(0,[(3,1,2),(2,4,6)]),(0,[(0,1,3),(1,1,3)]),(0,[(2,1,3),(1,0,6)]),(0,[(2,1,3),(2,0,6)]),(0,[(2,1,3),(1,2,6)]),(0,[(2,1,3),(2,2,6)]),(0,[(2,1,3),(1,4,6)]),(0,[(2,1,3),(2,4,6)]),(0,[(2,1,3),(3,1,3)]),(0,[(3,1,3),(1,0,6)]),(0,[(3,1,3),(2,0,6)]),(0,[(3,1,3),(1,2,6)]),(0,[(3,1,3),(2,2,6)]),(0,[(3,1,3),(1,4,6)]),(0,[(3,1,3),(2,4,6)]),(0,[(0,1,4),(1,1,4)]),(0,[(2,1,4),(1,0,6)]),(0,[(2,1,4),(2,0,6)]),(0,[(2,1,4),(1,2,6)]),(0,[(2,1,4),(2,2,6)]),(0,[(2,1,4),(1,3,6)]),(0,[(2,1,4),(2,3,6)]),(0,[(2,1,4),(3,1,4)]),(0,[(3,1,4),(1,0,6)]),(0,[(3,1,4),(2,0,6)]),(0,[(3,1,4),(1,2,6)]),(0,[(3,1,4),(2,2,6)]),(0,[(3,1,4),(1,3,6)]),(0,[(3,1,4),(2,3,6)]),(0,[(0,2,3),(1,2,3)]),(0,[(2,2,3),(1,0,6)]),(0,[(2,2,3),(2,0,6)]),(0,[(2,2,3),(1,1,6)]),(0,[(2,2,3),(2,1,6)]),(0,[(2,2,3),(1,4,6)]),(0,[(2,2,3),(2,4,6)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,2,3),(1,0,6)]),(0,[(3,2,3),(2,0,6)]),(0,[(3,2,3),(1,1,6)]),(0,[(3,2,3),(2,1,6)]),(0,[(3,2,3),(1,4,6)]),(0,[(3,2,3),(2,4,6)]),(0,[(0,2,4),(1,2,4)]),(0,[(2,2,4),(1,0,6)]),(0,[(2,2,4),(2,0,6)]),(0,[(2,2,4),(1,1,6)]),(0,[(2,2,4),(2,1,6)]),(0,[(2,2,4),(1,3,6)]),(0,[(2,2,4),(2,3,6)]),(0,[(2,2,4),(3,2,4)]),(0,[(3,2,4),(1,0,6)]),(0,[(3,2,4),(2,0,6)]),(0,[(3,2,4),(1,1,6)]),(0,[(3,2,4),(2,1,6)]),(0,[(3,2,4),(1,3,6)]),(0,[(3,2,4),(2,3,6)]),(0,[(0,3,4),(1,3,4)]),(0,[(2,3,4),(1,0,6)]),(0,[(2,3,4),(2,0,6)]),(0,[(2,3,4),(1,1,6)]),(0,[(2,3,4),(2,1,6)]),(0,[(2,3,4),(1,2,6)]),(0,[(2,3,4),(2,2,6)]),(0,[(2,3,4),(3,3,4)]),(0,[(3,3,4),(1,0,6)]),(0,[(3,3,4),(2,0,6)]),(0,[(3,3,4),(1,1,6)]),(0,[(3,3,4),(2,1,6)]),(0,[(3,3,4),(1,2,6)]),(0,[(3,3,4),(2,2,6)]),(0,[(0,0,5),(1,0,5),(3,6,7)]),(0,[(3,0,5),(2,0,5),(1,6,7)]),(0,[(0,1,5),(1,1,5),(3,6,7)]),(0,[(3,1,5),(2,1,5),(1,6,7)]),(0,[(0,2,5),(1,2,5),(3,6,7)]),(0,[(3,2,5),(2,2,5),(1,6,7)]),(0,[(0,3,5),(1,3,5),(3,6,7)]),(0,[(3,3,5),(2,3,5),(1,6,7)]),(0,[(0,4,5),(1,4,5),(3,6,7)]),(0,[(3,4,5),(2,4,5),(1,6,7)]),(0,[(0,0,1),(1,0,1),(3,6,7)]),(0,[(0,0,2),(1,0,2),(3,6,7)]),(0,[(0,0,3),(1,0,3),(3,6,7)]),(0,[(0,0,4),(1,0,4),(3,6,7)]),(0,[(0,1,2),(1,1,2),(3,6,7)]),(0,[(0,1,3),(1,1,3),(3,6,7)]),(0,[(0,1,4),(1,1,4),(3,6,7)]),(0,[(0,2,3),(1,2,3),(3,6,7)]),(0,[(0,2,4),(1,2,4),(3,6,7)]),(0,[(0,3,4),(1,3,4),(3,6,7)])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(62,0)],0x1000000000000002000000000000000000000000000000000000000000000000222222222222222000000000000000000000000000000000000000000000000040000002222222204000000000000000000000000000000000000000000000004000000000022220400000000000000000000000000000000000000000000000400000000000022040000000000000000000000000000000000000000000000040000000000000204000000000000000000000000000000000000000000000004000000000000008c888888888888888000000000000000000000000000000002aaaaaaaaaaaaaa84888888888888888))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,332]
def b2_P : List Nat := [47,51,55,59,63,67,68,69,70,71,72,73,74,76,77,78,79,80,81,82,83,84,94,112,130,148,13,15,17,19,21,23,25,27,28,30,32,34,36,38,40,42,45,46,49,50,53,54,57,58,61,62,65,66,307,308,309,310,95,96,98,100,102,113,114,116,118,120,131,132,134,136,138,149,150,152,154,156,157,159,161,163,171,173,175,177,185,187,189,191,199,201,203,205,213,217,219,224,226,227,231,233,238,240,241,245,247,252,254,255,259,261,266,268,269,273,275,280,282,283,287,289,294,296,12,14,16,18,20,22,24,26,29,31,33,35,37,39,41,43,44,48,52,56,60,64,297,298,299,301,303,305,311,312,313,314,315,316,75,87,88,89,90,91,92,93,97,99,101,105,106,107,108,109,110,111,115,117,119,123,124,125,126,127,128,129,133,135,137,141,142,143,144,145,146,147,151,153,155,158,160,162,164,165,166,167,168,169,170,172,174,176,178,179,180,181,182,183,184,186,188,190,192,193,194,195,196,197,198,200,202,204,206,207,208,209,210,211,212,216,218,220,223,225,230,232,234,237,239,244,246,248,251,253,258,260,262,265,267,272,274,276,279,281,286,288,290,293,295,300,302,304,306,85,86,103,104,121,122,139,140,214,215,221,222,228,229,235,236,242,243,249,250,256,257,263,264,270,271,277,278,284,285,291,292]
noncomputable def b2_D9 : List StD := ([
([a0,c0,c5,c6,c7,b0,c8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D8 : List StD := ([
([d0,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w2,a0,c0,c5,c6,c7,b0,c8],0x10000000000028c0000028c00000028c000000),
([q9,a0,c0,c5,c6,c7,b0,c8],0x105a00000000005a000005a0000005a000000),
([r8,a0,c0,c5,c6,c7,b0,c8],0x105f00000000005f000005f0000005f000000),
([s2,a0,c0,c5,c6,c7,b0,c8],0x106b00000000006b000006b0000006b000000),
([s4,a0,c0,c5,c6,c7,b0,c8],0x106d00000000006d000006d0000006d000000),
([w1,a0,c0,c5,c6,c7,b0,c8],0x10000000000028a0000028a00000028a000000),
([q8,a0,c0,c5,c6,c7,b0,c8],0x1005800000000058000005800000058000000),
([r6,a0,c0,c5,c6,c7,b0,c8],0x1005d0000000005d000005d0000005d000000),
([s0,a0,c0,c5,c6,c7,b0,c8],0x1006900000000069000006900000069000000),
([s5,a0,c0,c5,c6,c7,b0,c8],0x1006e0000000006e000006e0000006e000000),
([w0,a0,c0,c5,c6,c7,b0,c8],0x10000000000028800000288000000288000000),
([q7,a0,c0,c5,c6,c7,b0,c8],0x100004e00000004e000004e0000004e000000),
([r0,a0,c0,c5,c6,c7,b0,c8],0x100005b00000005b000005b0000005b000000),
([s1,a0,c0,c5,c6,c7,b0,c8],0x100006a00000006a000006a0000006a000000),
([s3,a0,c0,c5,c6,c7,b0,c8],0x100006c00000006c000006c0000006c000000),
([v9,a0,c0,c5,c6,c7,b0,c8],0x1000000000001fe000001fe0000001fe000000),
([q6,a0,c0,c5,c6,c7,b0,c8],0x100000004c00004c000004c0000004c000000),
([r5,a0,c0,c5,c6,c7,b0,c8],0x100000005c00005c000005c0000005c000000),
([r7,a0,c0,c5,c6,c7,b0,c8],0x100000005e00005e000005e0000005e000000),
([r9,a0,c0,c5,c6,c7,b0,c8],0x1000000068000068000006800000068000000),
([e3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,c5,c6,c7,b0,c8],0x10000000000028e0000028e00000028e000000),
([e6,a0,c0,c5,c6,c7,b0,c8],0x10000000000029800000298000000298000000),
([e7,a0,c0,c5,c6,c7,b0,c8],0x10000000000029a0000029a00000029a000000),
([e8,a0,c0,c5,c6,c7,b0,c8],0x10000000000029c0000029c00000029c000000),
([j1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([g6,a0,c0,c5,c6,c7,b0,c8],0x100000003c00003c000003c0000003c000000),
([g7,a0,c0,c5,c6,c7,b0,c8],0x100003e00000003e000003e0000003e000000),
([g8,a0,c0,c5,c6,c7,b0,c8],0x1004800000000048000004800000048000000),
([g9,a0,c0,c5,c6,c7,b0,c8],0x104a00000000004a000004a0000004a000000),
([d1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,c5,c6,c7,b0,c8],0x1000000000001fd000001fd0000001fd000000),
([d3,a0,c0,c5,c6,c7,b0,c8],0x1000000000001ff000001ff0000001ff000000),
([d4,a0,c0,c5,c6,c7,b0,c8],0x10000000000028900000289000000289000000),
([d9,a0,c0,c5,c6,c7,b0,c8],0x10000000000028b0000028b00000028b000000),
([a0,d5,c0,c5,c6,c7,b0,c8],0x100000004b00004b000004b0000004b000000),
([a0,d6,c0,c5,c6,c7,b0,c8],0x100004d00000004d000004d0000004d000000),
([a0,d7,c0,c5,c6,c7,b0,c8],0x1004f0000000004f000004f0000004f000000),
([a0,e0,c0,c5,c6,c7,b0,c8],0x1059000000000059000005900000059000000),
([a0,c0,e4,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,e9,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,f3,c5,c6,c7,b0,c8],0x1001000001000010000010000001000000),
([a0,c0,h7,c5,c6,c7,b0,c8],0x1020000002000020000020000002000000),
([a0,c0,c5,f7,c6,c7,b0,c8],0x100000003b00003b000003b0000003b000000),
([a0,c0,c5,g0,c6,c7,b0,c8],0x1000000028d00000000028d00000028d000000),
([a0,c0,c5,f5,c6,c7,b0,c8],0x1003003000300000000030000003000000),
([a0,c0,c5,h9,c6,c7,b0,c8],0x1040004000400000000040000004000000),
([a0,c0,c5,c6,f8,c7,b0,c8],0x100003d0003d0000000003d0000003d000000),
([a0,c0,c5,c6,g4,c7,b0,c8],0x1000028f00000000000028f00000028f000000),
([a0,c0,c5,c6,f2,c7,b0,c8],0x1000029d00000000000029d00000029d000000),
([a0,c0,c5,c6,i3,c7,b0,c8],0x1050500500000000000050000005000000),
([a0,c0,c5,c6,c7,f9,b0,c8],0x1003f003f0000000000003f0000003f000000),
([a0,c0,c5,c6,c7,g5,b0,c8],0x10029900000000000000299000000299000000),
([a0,c0,c5,c6,c7,f4,b0,c8],0x10029e0000000000000029e00000029e000000),
([a0,c0,c5,c6,c7,f6,b0,c8],0x1002a8000000000000002a80000002a8000000),
([a0,c0,c5,c6,c7,b0,i5,c8],0x1049049000000000000004900000049000000),
([a0,c0,c5,c6,c7,b0,i6,c8],0x1029b00000000000000029b00000029b000000),
([a0,c0,c5,c6,c7,b0,h8,c8],0x1029f00000000000000029f00000029f000000),
([a0,c0,c5,c6,c7,b0,i0,c8],0x102a90000000000000002a90000002a9000000),
([a0,c0,c5,c6,c7,b0,i4,c8],0x102aa0000000000000002aa0000002aa000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D7 : List StD := ([
([s4,s5,a0,c0,c5,c6,c8],0x1000049b00049b00000000000000),
([w3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j1,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([q5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,F0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E7,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,Q5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,u9,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a3G,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a3v,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a3L,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a3x,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a3P,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a3z,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a3T],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a3A],0x1000000000000000000000),
([s2,s3,a0,c0,c5,c7,c8],0x1000048e00048e00000000000000),
([r8,r9,a0,c0,c6,c7,c8],0x100003fc0003fc00000000000000),
([q9,e8,a0,c5,c6,c7,c8],0x100000003d900000000000000),
([w2,g9,c0,c5,c6,c7,c8],0x1000000019e000019e0000000000),
([y8,a0,c0,c5,c6,c7,c8],0x100000002d00002d0000000000),
([Q9,a0,c0,c5,c6,c7,c8],0x100000002d900002d90000000000),
([R3,a0,c0,c5,c6,c7,c8],0x100000002eb00002eb0000000000),
([R7,a0,c0,c5,c6,c7,c8],0x100000002fd00002fd0000000000),
([v8,a0,c0,c5,c6,c7,c8],0x100000002f900002f90000000000),
([v5,a0,c0,c5,c6,c7,c8],0x100000002df00002df0000000000),
([v2,a0,c0,c5,c6,c7,c8],0x100000002cd00002cd0000000000),
([p8,a0,c0,c5,c6,c7,c8],0x100000001d00001d0000000000),
([a0,c0,q1,c5,c6,c7,c8],0x1000000000003cd000003cd00000),
([a0,c0,q0,c5,c6,c7,c8],0x1000000000003bb000003bb00000),
([a0,c0,p9,c5,c6,c7,c8],0x1000000000003a9000003a900000),
([a0,c0,n8,c5,c6,c7,c8],0x1000000000002c000002c00000),
([a0,c0,c5,G8,c6,c7,c8],0x100000001d800001d8000001d800000),
([a0,c0,c5,G4,c6,c7,c8],0x100000001cb00001cb000001cb00000),
([a0,c0,c5,F2,c6,c7,c8],0x100000001aa00001aa000001aa00000),
([a0,c0,c5,z5,c6,c7,c8],0x100000007e00007e000007e00000),
([a0,c0,c5,c6,I0,c7,c8],0x100001ea00000001ea000001ea00000),
([a0,c0,c5,c6,G2,c7,c8],0x100001c900000001c9000001c900000),
([a0,c0,c5,c6,F4,c7,c8],0x100001ae00000001ae000001ae00000),
([a0,c0,c5,c6,z6,c7,c8],0x1000018b000000018b0000018b00000),
([a0,c0,c5,c6,c7,H8,c8],0x1001e80000000001e8000001e800000),
([a0,c0,c5,c6,c7,G6,c8],0x1001ce0000000001ce000001ce00000),
([a0,c0,c5,c6,c7,F6,c8],0x1001ba0000000001ba000001ba00000),
([a0,c0,c5,c6,c7,z8,c8],0x1001980000000001980000019800000),
([s0,s1,a0,c0,c5,b0,c8],0x1000048900048900000000000000),
([r6,r7,a0,c0,c6,b0,c8],0x100003ef0003ef00000000000000),
([q8,e7,a0,c5,c6,b0,c8],0x100000003bf00000000000000),
([w1,g8,c0,c5,c6,b0,c8],0x1000000019900001990000000000),
([y7,a0,c0,c5,c6,b0,c8],0x100000002b00002b0000000000),
([Q8,a0,c0,c5,c6,b0,c8],0x100000002d800002d80000000000),
([R2,a0,c0,c5,c6,b0,c8],0x100000002ea00002ea0000000000),
([K9,a0,c0,c5,c6,b0,c8],0x1000000038f000038f0000000000),
([u4,a0,c0,c5,c6,b0,c8],0x1000000038b000038b0000000000),
([v4,a0,c0,c5,c6,b0,c8],0x100000002dd00002dd0000000000),
([v1,a0,c0,c5,c6,b0,c8],0x100000002cb00002cb0000000000),
([p7,a0,c0,c5,c6,b0,c8],0x100000001b00001b0000000000),
([a0,q4,c0,c5,c6,b0,c8],0x100000003df0000000003df00000),
([a0,c0,o6,c5,c6,b0,c8],0x1000000000003b9000003b900000),
([a0,c0,o0,c5,c6,b0,c8],0x10000000000039f0000039f00000),
([a0,c0,p4,c5,c6,b0,c8],0x1000000000002a000002a00000),
([a0,c0,H6,c5,c6,b0,c8],0x100001dd00000001dd000001dd00000),
([a0,c0,c5,B5,c6,b0,c8],0x100000001ca00001ca000001ca00000),
([a0,c0,c5,A7,c6,b0,c8],0x100000001a900001a9000001a900000),
([a0,c0,c5,D0,c6,b0,c8],0x100000007d00007d000007d00000),
([a0,c0,c5,I8,c6,b0,c8],0x1001ef0000000001ef000001ef00000),
([a0,c0,c5,c6,B3,b0,c8],0x100001c800000001c8000001c800000),
([a0,c0,c5,c6,A9,b0,c8],0x100001ad00000001ad000001ad00000),
([a0,c0,c5,c6,D3,b0,c8],0x1000018a000000018a0000018a00000),
([r0,r5,a0,c0,c7,b0,c8],0x100003ea0003ea00000000000000),
([q7,e6,a0,c5,c7,b0,c8],0x100000003ad00000000000000),
([w0,g7,c0,c5,c7,b0,c8],0x1000000018c000018c0000000000),
([y6,a0,c0,c5,c7,b0,c8],0x10000000290000290000000000),
([Q7,a0,c0,c5,c7,b0,c8],0x100000002cf00002cf0000000000),
([R6,a0,c0,c5,c7,b0,c8],0x100000002fc00002fc0000000000),
([K8,a0,c0,c5,c7,b0,c8],0x1000000038e000038e0000000000),
([u3,a0,c0,c5,c7,b0,c8],0x1000000038900003890000000000),
([v7,a0,c0,c5,c7,b0,c8],0x100000002ef00002ef0000000000),
([v0,a0,c0,c5,c7,b0,c8],0x100000002c900002c90000000000),
([p6,a0,c0,c5,c7,b0,c8],0x10000000190000190000000000),
([a0,q3,c0,c5,c7,b0,c8],0x100000003dd0000000003dd00000),
([a0,o9,c0,c5,c7,b0,c8],0x100000003cb0000000003cb00000),
([a0,c0,n9,c5,c7,b0,c8],0x10000000000039d0000039d00000),
([a0,c0,p3,c5,c7,b0,c8],0x10000000000028000002800000),
([a0,c0,H4,c5,c7,b0,c8],0x100001dc00000001dc000001dc00000),
([a0,c0,B9,c5,c7,b0,c8],0x100001cf00000001cf000001cf00000),
([a0,c0,c5,A6,c7,b0,c8],0x100000001a800001a8000001a800000),
([a0,c0,c5,C9,c7,b0,c8],0x100000007c00007c000007c00000),
([a0,c0,c5,c6,I4,b0,c8],0x101ed00000000001ed000001ed00000),
([a0,c0,c5,c6,H2,b0,c8],0x101db00000000001db000001db00000),
([a0,c0,c5,c6,G0,b0,c8],0x101be00000000001be000001be00000),
([a0,c0,c5,c6,j5,b0,c8],0x1019d000000000019d0000019d00000),
([a0,c0,c5,J6,c7,b0,c8],0x1001fc0000000001fc000001fc00000),
([a0,c0,c5,B7,c7,b0,c8],0x1001cd0000000001cd000001cd00000),
([a0,c0,c5,B1,c7,b0,c8],0x1001b90000000001b9000001b900000),
([a0,c0,c5,D5,c7,b0,c8],0x10018f00000000018f0000018f00000),
([q6,e5,a0,c6,c7,b0,c8],0x1000000039b00000000000000),
([v9,g6,c0,c6,c7,b0,c8],0x100000007f00007f0000000000),
([y5,a0,c0,c6,c7,b0,c8],0x100000001f00001f0000000000),
([R1,a0,c0,c6,c7,b0,c8],0x100000002e900002e90000000000),
([R5,a0,c0,c6,c7,b0,c8],0x100000002fb00002fb0000000000),
([K7,a0,c0,c6,c7,b0,c8],0x1000000038d000038d0000000000),
([u2,a0,c0,c6,c7,b0,c8],0x100000002ff00002ff0000000000),
([v6,a0,c0,c6,c7,b0,c8],0x100000002ed00002ed0000000000),
([v3,a0,c0,c6,c7,b0,c8],0x100000002db00002db0000000000),
([p5,a0,c0,c6,c7,b0,c8],0x100000007000070000000000),
([a0,q2,c0,c6,c7,b0,c8],0x100000003db0000000003db00000),
([a0,o8,c0,c6,c7,b0,c8],0x100000003c90000000003c900000),
([a0,o5,c0,c6,c7,b0,c8],0x100000003af0000000003af00000),
([a0,c0,p0,c6,c7,b0,c8],0x1000000000001e000001e00000),
([a0,c0,I6,c6,c7,b0,c8],0x100001ee00000001ee000001ee00000),
([a0,c0,C3,c6,c7,b0,c8],0x100001e900000001e9000001e900000),
([a0,c0,A8,c6,c7,b0,c8],0x100001ac00000001ac000001ac00000),
([a0,c0,D2,c6,c7,b0,c8],0x1000018900000001890000018900000),
([a0,c0,c5,J2,c7,b0,c8],0x101fa00000000001fa000001fa00000),
([a0,c0,c5,H0,c7,b0,c8],0x101da00000000001da000001da00000),
([a0,c0,c5,F9,c7,b0,c8],0x101bd00000000001bd000001bd00000),
([a0,c0,c5,j4,c7,b0,c8],0x1019c000000000019c0000019c00000),
([a0,c0,J4,c6,c7,b0,c8],0x1001fb0000000001fb000001fb00000),
([a0,c0,C1,c6,c7,b0,c8],0x1001df0000000001df000001df00000),
([a0,c0,B0,c6,c7,b0,c8],0x1001b80000000001b8000001b800000),
([a0,c0,D4,c6,c7,b0,c8],0x10018e00000000018e0000018e00000),
([e3,j1,c5,c6,c7,b0,c8],0x1000000000002e000002e00000),
([E4,a0,c5,c6,c7,b0,c8],0x1000000000007b000007b00000),
([E6,a0,c5,c6,c7,b0,c8],0x1000000000001880000018800000),
([E8,a0,c5,c6,c7,b0,c8],0x10000000000018d0000018d00000),
([A5,a0,c5,c6,c7,b0,c8],0x10000000000019a0000019a00000),
([a0,x8,c5,c6,c7,b0,c8],0x100000002f00002f000002f00000),
([a0,y1,c5,c6,c7,b0,c8],0x1000038000000038000003800000),
([a0,c0,J0,c6,c7,b0,c8],0x101f900000000001f9000001f900000),
([a0,c0,I2,c6,c7,b0,c8],0x101ec00000000001ec000001ec00000),
([a0,c0,F8,c6,c7,b0,c8],0x101bc00000000001bc000001bc00000),
([a0,c0,j3,c6,c7,b0,c8],0x1019b000000000019b0000019b00000),
([a0,y4,c5,c6,c7,b0,c8],0x1003900000000039000003900000),
([a0,j0,c5,c6,c7,b0,c8],0x103a00000000003a000003a00000),
([a0,c0,M5,c6,c7,b0,c8],0x1000000000003ce000003ce00000),
([a0,c0,I1,c6,c7,b0,c8],0x10000000000048c0000048c00000),
([a0,c0,I9,c6,c7,b0,c8],0x1000000000004990000049900000),
([a0,c0,E1,c6,c7,b0,c8],0x1000000000003bc000003bc00000),
([a0,c0,c5,M6,c7,b0,c8],0x1000000000003cf000003cf00000),
([a0,c0,c5,G9,c7,b0,c8],0x1000000000003fa000003fa00000),
([a0,c0,C0,c6,c7,b0,c8],0x1000000000003ff000003ff00000),
([a0,c0,J3,c6,c7,b0,c8],0x10000000000049c0000049c00000),
([a0,c0,c5,J1,c7,b0,c8],0x10000000000049a0000049a00000),
([a0,c0,D9,c6,c7,b0,c8],0x1000000000003aa000003aa00000),
([a0,c0,C2,c6,c7,b0,c8],0x10000000000048a0000048a00000),
([a0,c0,I5,c6,c7,b0,c8],0x10000000000048f0000048f00000),
([a0,c0,c5,c6,M7,b0,c8],0x1000000000003d8000003d800000),
([a0,c0,c5,c6,H1,b0,c8],0x1000000000003fb000003fb00000),
([a0,c0,c5,c6,I3,b0,c8],0x10000000000048d0000048d00000),
([a0,c0,x2,c6,c7,b0,c8],0x1000000000003ae000003ae00000),
([a0,c0,x4,c6,c7,b0,c8],0x1000000000003c8000003c800000),
([a0,c0,z2,c6,c7,b0,c8],0x1000000000003da000003da00000),
([a0,c0,u6,c6,c7,b0,c8],0x100000000000600000600000),
([a0,c0,x9,c6,c7,b0,c8],0x1000000000002da000002da00000),
([a0,c0,y2,c6,c7,b0,c8],0x1000000000002ec000002ec00000),
([a0,c0,i7,c6,c7,b0,c8],0x1000000000002fe000002fe00000),
([d2,c0,f7,c6,c7,b0,c8],0x1000000000002ce0000000000),
([a0,d5,g0,c6,c7,b0,c8],0x10000000000019f0000019f00000),
([a0,c0,c5,E2,c7,b0,c8],0x1000000000003bd000003bd00000),
([a0,c0,c5,B6,c7,b0,c8],0x1000000000003ed000003ed00000),
([a0,c0,c5,J5,c7,b0,c8],0x10000000000049d0000049d00000),
([a0,c0,c5,D7,c7,b0,c8],0x1000000000003980000039800000),
([a0,c0,c5,B8,c7,b0,c8],0x1000000000003f8000003f800000),
([a0,c0,c5,H3,c7,b0,c8],0x1000000000003fd000003fd00000),
([a0,c0,c5,w8,c7,b0,c8],0x10000000000039c0000039c00000),
([a0,c0,c5,x5,c7,b0,c8],0x1000000000003ca000003ca00000),
([a0,c0,c5,z3,c7,b0,c8],0x1000000000003dc000003dc00000),
([a0,c0,c5,u7,c7,b0,c8],0x10000000000018000001800000),
([a0,c0,c5,x6,c7,b0,c8],0x1000000000002c8000002c800000),
([a0,c0,c5,y3,c7,b0,c8],0x1000000000002ee000002ee00000),
([a0,c0,c5,i8,c7,b0,c8],0x1000000000003880000038800000),
([d3,c0,c5,f8,c7,b0,c8],0x1000000000002e80000000000),
([a0,c0,c5,c6,c7,M4,c8],0x1000000000003be000003be00000),
([a0,d6,c5,g4,c7,b0,c8],0x1000000000001ab000001ab00000),
([a0,c0,c5,c6,c7,G5,c8],0x1000000000003ee000003ee00000),
([a0,c0,c5,c6,c7,H7,c8],0x1000000000004880000048800000),
([a0,c0,e9,f2,c7,b0,c8],0x100001bf00000001bf000001bf00000),
([a0,c0,c5,c6,E0,b0,c8],0x1000000000003ab000003ab00000),
([a0,c0,c5,c6,B2,b0,c8],0x1000000000003e8000003e800000),
([a0,c0,c5,c6,I7,b0,c8],0x1000000000004980000049800000),
([a0,c0,c5,c6,D8,b0,c8],0x1000000000003990000039900000),
([a0,c0,c5,c6,c7,M3,c8],0x1000000000003ac000003ac00000),
([a0,c0,c5,c6,c7,G1,c8],0x1000000000003e9000003e900000),
([a0,c0,c5,c6,B4,b0,c8],0x1000000000003eb000003eb00000),
([a0,c0,c5,c6,H5,b0,c8],0x1000000000003fe000003fe00000),
([a0,c0,c5,c6,c7,H9,c8],0x10000000000048b0000048b00000),
([a0,c0,c5,c6,w9,b0,c8],0x10000000000039e0000039e00000),
([a0,c0,c5,c6,x3,b0,c8],0x1000000000003b8000003b800000),
([a0,c0,c5,c6,z4,b0,c8],0x1000000000003de000003de00000),
([a0,c0,c5,c6,u8,b0,c8],0x1000000000001a000001a00000),
([a0,c0,c5,c6,x7,b0,c8],0x1000000000002ca000002ca00000),
([a0,c0,c5,c6,y0,b0,c8],0x1000000000002dc000002dc00000),
([a0,c0,c5,c6,i9,b0,c8],0x10000000000038a0000038a00000),
([d4,c0,c5,c6,f9,b0,c8],0x1000000000002fa0000000000),
([a0,c0,c5,c6,c7,M2,c8],0x10000000000039a0000039a00000),
([a0,d7,c5,c6,g5,b0,c8],0x1000000000001af000001af00000),
([a0,c0,c5,c6,c7,G3,c8],0x1000000000003ec000003ec00000),
([a0,c0,c5,c6,c7,G7,c8],0x1000000000003f9000003f900000),
([a0,c0,f3,c6,f4,b0,c8],0x1001cc0000000001cc000001cc00000),
([a0,c0,c5,f5,f6,b0,c8],0x1001de0000000001de000001de00000),
([a0,c0,c5,c6,c7,y9,c8],0x1000000000003a8000003a800000),
([a0,c0,c5,c6,c7,z0,c8],0x1000000000003ba000003ba00000),
([a0,c0,c5,c6,c7,z1,c8],0x1000000000003cc000003cc00000),
([a0,c0,c5,c6,c7,u5,c8],0x1000000000001c000001c00000),
([a0,c0,c5,c6,c7,w5,c8],0x1000000000002cc000002cc00000),
([a0,c0,c5,c6,c7,w6,c8],0x1000000000002de000002de00000),
([a0,c0,c5,c6,c7,w7,c8],0x1000000000002f8000002f800000),
([d9,c0,c5,c6,c7,i5,c8],0x10000000000038c0000000000),
([a0,e0,c5,c6,c7,i6,c8],0x1000000000001bb000001bb00000),
([a0,c0,h7,c6,c7,h8,c8],0x101d900000000001d9000001d900000),
([a0,c0,c5,h9,c7,i0,c8],0x101eb00000000001eb000001eb00000),
([a0,c0,c5,c6,i3,i4,c8],0x101f800000000001f8000001f800000),
([w3,e3,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0y,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w2,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q9,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r8,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s2,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s4,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0u,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w1,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q8,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r6,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s0,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s5,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0q,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w0,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q7,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r0,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s1,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s3,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0m,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([v9,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q6,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r5,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r7,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r9,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0j,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w3,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e3,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0k,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e5,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0o,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e6,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0s,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e7,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0w,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e8,d0,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,j1,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,g6,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,g7,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,g8,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,g9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,d1,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,q5,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w4,d1,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,d2,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,d3,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,d4,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a04,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w2,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s2,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s4,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a01,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w1,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r6,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s0,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s5,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w0,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q7,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r0,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s1,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([s3,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z5,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([v9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([q6,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r5,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r7,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([r9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([w3,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e3,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e5,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e6,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,d9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e7,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([e8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([j1,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([R8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g6,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z6,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g7,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g8,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a02,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a05,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a3E,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d1,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z4,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d2,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([Z7,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d3,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a00,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d4,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([a03,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d9,c9,a0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g9,a0,F0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g8,a0,E9,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g7,a0,E7,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([g6,a0,E5,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,a0i,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([j1,a0,Q5,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,d5,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,a0n,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([F1,a0,d5,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,d5,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,d6,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,a0r,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([F3,a0,d6,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,d6,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,d7,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,a0v,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([F5,a0,d7,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,d7,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,e0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([F7,a0,e0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,a0z,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,e0,c0,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,e4,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,d8,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,e4,c5,c6,c7,b0],0x10000000000000000000000000000),
([a0,c0,u9,e4,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,e9,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,e9,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,f3,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,f3,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,h7,c5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,h7,c5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,a0l,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,R9,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,f7,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,f7,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,g0,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,g0,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,f5,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,f5,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,h9,c6,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,h9,c6,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,a0p,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,S0,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,f8,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,f8,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,g4,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,g4,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,f2,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,f2,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,i3,c7,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,i3,c7,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,a0t,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,S1,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,f9,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,f9,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,g5,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,g5,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,f4,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,f4,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,f6,b0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,f6,b0],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,a0x],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,S2],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,i5],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,i5],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,i6],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,i6],0x10000000000000000000000000000),
([q9,e8,a0,c0,c5,c6,c7,c8],0x100000003d9000000000000000000000),
([r8,e8,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s2,e8,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s4,e8,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([w2,g9,a0,c0,c5,c6,c7,c8],0x10000000000019e00000000000000000),
([s5,g9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s3,g9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([r9,g9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([e8,g9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([p8,d1,a0,c0,c5,c6,c7,c8],0x100000000000000001d000000000000),
([v2,d2,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([v5,d3,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([v8,d4,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([q9,d9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([r8,d9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s2,d9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s4,d9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([g9,d9,a0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([w2,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s5,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([s3,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([r9,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([e8,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([d9,a0,e0,c0,c5,c6,c7,c8],0x10000000000000000000000000000),
([e7,a0,c0,q1,c5,c6,c7,c8],0x10000000000000000000000000000),
([e6,a0,c0,q0,c5,c6,c7,c8],0x10000000000000000000000000000),
([e5,a0,c0,p9,c5,c6,c7,c8],0x10000000000000000000000000000),
([y8,a0,c0,e4,c5,c6,c7,c8],0x100000002d000000000000000000000),
([a0,c0,n8,e4,c5,c6,c7,c8],0x100000002c000000000000000000000),
([e8,a0,c0,h7,c5,c6,c7,c8],0x10000000000000000000000000000),
([d9,a0,c0,h7,c5,c6,c7,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,h9,c6,c7,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,h9,c6,c7,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,c6,i3,c7,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,c6,i3,c7,c8],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,h8],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,h8],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,i0],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,i0],0x10000000000000000000000000000),
([q8,e7,a0,c0,c5,c6,b0,c8],0x100000003bf000000000000000000000),
([r6,e7,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s0,e7,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s5,e7,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s4,g8,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([w1,g8,a0,c0,c5,c6,b0,c8],0x10000000000019900000000000000000),
([s1,g8,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([r7,g8,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([e7,g8,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([p7,d1,a0,c0,c5,c6,b0,c8],0x100000000000000001b000000000000),
([v1,d2,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([v4,d3,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([q8,d4,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([r6,d4,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s0,d4,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s5,d4,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([g8,d4,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([u4,d9,a0,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s4,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([w1,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([s1,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([r7,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([e7,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([d4,a0,d7,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([e8,a0,q4,c0,c5,c6,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,o6,c5,c6,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,o0,c5,c6,b0,c8],0x10000000000000000000000000000),
([y7,a0,c0,e4,c5,c6,b0,c8],0x100000002b000000000000000000000),
([a0,c0,p4,e4,c5,c6,b0,c8],0x100000002a000000000000000000000),
([e7,a0,c0,f3,c5,c6,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,f3,c5,c6,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,f5,c6,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,f5,c6,b0,c8],0x10000000000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0,i4],0x10000000000000000000000000000),
([c9,a0,c0,c5,c6,c7,b0,i4],0x10000000000000000000000000000),
([q7,e6,a0,c0,c5,c7,b0,c8],0x100000003ad000000000000000000000),
([r0,e6,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s1,e6,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s3,e6,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s2,g7,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s0,g7,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([w0,g7,a0,c0,c5,c7,b0,c8],0x10000000000018c00000000000000000),
([r5,g7,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([e6,g7,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([p6,d1,a0,c0,c5,c7,b0,c8],0x1000000000000000019000000000000),
([v0,d2,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([q7,d3,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([r0,d3,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s1,d3,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s3,d3,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([g7,d3,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([v7,d4,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([u3,d9,a0,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s2,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([s0,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([w0,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([r5,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,d6,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([e8,a0,q3,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,o9,c0,c5,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,n9,c5,c7,b0,c8],0x10000000000000000000000000000),
([y6,a0,c0,e4,c5,c7,b0,c8],0x1000000029000000000000000000000),
([a0,c0,p3,e4,c5,c7,b0,c8],0x1000000028000000000000000000000),
([e6,a0,c0,e9,c5,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,e9,c5,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,c6,i3,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,c6,i3,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,f5,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,f5,c7,b0,c8],0x10000000000000000000000000000),
([q6,e5,a0,c0,c6,c7,b0,c8],0x1000000039b000000000000000000000),
([r5,e5,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r7,e5,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r9,e5,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r8,g6,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r6,g6,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r0,g6,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([v9,g6,a0,c0,c6,c7,b0,c8],0x1000000000007f00000000000000000),
([e5,g6,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([p5,d1,a0,c0,c6,c7,b0,c8],0x100000000000000007000000000000),
([q6,d2,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r5,d2,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r7,d2,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r9,d2,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([g6,d2,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([v3,d3,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([v6,d4,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([u2,d9,a0,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r8,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r6,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([r0,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([v9,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,d5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([e8,a0,q2,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,o8,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,o5,c0,c6,c7,b0,c8],0x10000000000000000000000000000),
([y5,a0,c0,e4,c6,c7,b0,c8],0x100000001f000000000000000000000),
([a0,c0,p0,e4,c6,c7,b0,c8],0x100000001e000000000000000000000),
([e5,a0,c0,e9,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,e9,c6,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,h9,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,h9,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,f3,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,f3,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,e5,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,e6,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,e7,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,e8,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,j1,a0,c5,c6,c7,b0,c8],0x1000000000002e00000000000000000),
([e5,d1,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e6,d1,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e7,d1,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e8,d1,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([j1,d1,a0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,a0,d5,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,d5,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,a0,d6,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,d6,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,h7,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,h7,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,a0,d7,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,d7,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,j1,c0,c5,c6,c7,b0,c8],0x1000000000002e00000000000000000),
([e3,d1,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e3,a0,e0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,e0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3g,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3h,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3i,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3j,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3k,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3l,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3m,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3n,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([W0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3O,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3K,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3F,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3H,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3I,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3J,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0e,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0a,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([E4,a0,c0,c5,c6,c7,b0,c8],0x1000000000007b00000000000000000),
([a3M,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3N,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0f,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([E6,a0,c0,c5,c6,c7,b0,c8],0x10000000000018800000000000000000),
([a0C,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3Q,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([E8,a0,c0,c5,c6,c7,b0,c8],0x10000000000018d00000000000000000),
([a0F,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0M,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([A5,a0,c0,c5,c6,c7,b0,c8],0x10000000000019a00000000000000000),
([P8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Q3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Q4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0g,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0b,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0c,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a06,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a07,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a08,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3p,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3q,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3r,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3s,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([V3,a0,c0,c5,c6,c7,b0,c8],0x1000000000004b900000000000000000),
([a3y,a0,c0,c5,c6,c7,b0,c8],0x1000000000004af00000000000000000),
([a3w,a0,c0,c5,c6,c7,b0,c8],0x1000000000004ad00000000000000000),
([a3u,a0,c0,c5,c6,c7,b0,c8],0x1000000000004ab00000000000000000),
([X9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([g6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([u2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a09,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([g7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([u3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0d,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3U,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([g8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([u4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0h,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3V,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a40,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([g9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([X0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([X5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([X6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([v2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([p5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([p6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([p7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([p8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([C4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([C5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([C6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([X7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([T0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Z0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([L5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([L3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([L1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([N7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([C7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([C8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([X8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0I,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Z1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([P6,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([P2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([V5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([A1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([D1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0P,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Z2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Q1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([O5,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([P0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([V7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([A3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([T1,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Y7,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0T,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([Z3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([P9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([P4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([V9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([A4,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([T2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([T3,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0R,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0N,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0G,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a3S,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([j2,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([j8,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([j9,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([k0,a0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a3R,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a3W,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a41,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a45,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,V8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W6,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,X1,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,Y9,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a47,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,V6,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,O2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,X3,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,Y6,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a43,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,V4,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,N8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W4,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,N9,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,Y2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a3Y,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,U1,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,L0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,U2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,L2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,U3,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,L4,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a3t,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,S9,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,z9,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,A0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,S4,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,d5,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a3Z,c0,c5,c6,c7,b0,c8],0x1000000000004cd00000000000000000),
([a0,q2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W9,c0,c5,c6,c7,b0,c8],0x1000000000004c900000000000000000),
([a0,o8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W5,c0,c5,c6,c7,b0,c8],0x1000000000004bd00000000000000000),
([a0,o5,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,U5,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,x8,c0,c5,c6,c7,b0,c8],0x1000000000002f00000000000000000),
([a0,A2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,S6,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,d6,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a44,c0,c5,c6,c7,b0,c8],0x1000000000004dd00000000000000000),
([a0,q3,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,X4,c0,c5,c6,c7,b0,c8],0x1000000000004d900000000000000000),
([a0,o9,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,W3,c0,c5,c6,c7,b0,c8],0x1000000000004bb00000000000000000),
([a0,U8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,y1,c0,c5,c6,c7,b0,c8],0x1000000000003800000000000000000),
([a0,a0B,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,S8,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,d7,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a48,c0,c5,c6,c7,b0,c8],0x1000000000004e900000000000000000),
([a0,q4,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,X2,c0,c5,c6,c7,b0,c8],0x1000000000004cf00000000000000000),
([a0,W7,c0,c5,c6,c7,b0,c8],0x1000000000004bf00000000000000000),
([a0,V1,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,y4,c0,c5,c6,c7,b0,c8],0x1000000000003900000000000000000),
([a0,a0E,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a0L,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,e0,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,a46,c0,c5,c6,c7,b0,c8],0x1000000000004df00000000000000000),
([a0,a42,c0,c5,c6,c7,b0,c8],0x1000000000004db00000000000000000),
([a0,a3X,c0,c5,c6,c7,b0,c8],0x1000000000004cb00000000000000000),
([a0,a3C,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,j0,c0,c5,c6,c7,b0,c8],0x1000000000003a00000000000000000),
([a0,k1,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,k2,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,k3,c0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a3B,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0H,c5,c6,c7,b0,c8],0x100000000000000004ca000000000000),
([a0,c0,a0O,c5,c6,c7,b0,c8],0x100000000000000004da000000000000),
([a0,c0,a0S,c5,c6,c7,b0,c8],0x100000000000000004de000000000000),
([a0,c0,V0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,P5,c5,c6,c7,b0,c8],0x100000000000000004be000000000000),
([a0,c0,Q0,c5,c6,c7,b0,c8],0x100000000000000004ce000000000000),
([a0,c0,q1,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0U,c5,c6,c7,b0,c8],0x100000000000000004e8000000000000),
([a0,c0,U7,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,P1,c5,c6,c7,b0,c8],0x100000000000000004ba000000000000),
([a0,c0,o6,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,Q2,c5,c6,c7,b0,c8],0x100000000000000004d8000000000000),
([a0,c0,q0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0Q,c5,c6,c7,b0,c8],0x100000000000000004dc000000000000),
([a0,c0,U4,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,n9,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,P3,c5,c6,c7,b0,c8],0x100000000000000004bc000000000000),
([a0,c0,o0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,P7,c5,c6,c7,b0,c8],0x100000000000000004c8000000000000),
([a0,c0,p9,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0J,c5,c6,c7,b0,c8],0x100000000000000004cc000000000000),
([a0,c0,T8,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,U6,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,T9,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,U9,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,U0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,V2,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a3o,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a3D,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,p0,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,S3,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,Q6,c5,c6,c7,b0,c8],0x100000000000000004aa000000000000),
([a0,c0,p3,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,S5,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,R0,c5,c6,c7,b0,c8],0x100000000000000004ac000000000000),
([a0,c0,p4,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,S7,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,R4,c5,c6,c7,b0,c8],0x100000000000000004ae000000000000),
([e3,a0,e4,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,e4,c5,c6,c7,b0,c8],0x100000000000000002bf000000000000),
([a0,c0,n8,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,j7,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,j6,c5,c6,c7,b0,c8],0x100000000000000004b8000000000000),
([j1,c0,e4,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,c0,e4,c5,c6,c7,b0,c8],0x100000000000000002bf000000000000),
([a0,c0,D6,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0A,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,c0,a0D,c5,c6,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,x2,c6,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,x4,c6,c7,b0,c8],0x10000000000000000000000000000),
([e8,a0,c0,z2,c6,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,c0,u6,c6,c7,b0,c8],0x100000000000000000000006000000),
([d3,a0,c0,x9,c6,c7,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,y2,c6,c7,b0,c8],0x10000000000000000000000000000),
([d9,a0,c0,i7,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,f7,c6,c7,b0,c8],0x10000000000000000000000000000),
([d2,a0,c0,f7,c6,c7,b0,c8],0x100000000000000002ce000000000000),
([g6,a0,c0,g0,c6,c7,b0,c8],0x10000000000000000000000000000),
([a0,d5,c0,g0,c6,c7,b0,c8],0x10000000000019f00000000000000000),
([a0,c0,c5,a0K,c6,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,c5,w8,c7,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,x5,c7,b0,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,z3,c7,b0,c8],0x10000000000000000000000000000),
([d1,a0,c0,c5,u7,c7,b0,c8],0x1000000000000000000000018000000),
([d2,a0,c0,c5,x6,c7,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,y3,c7,b0,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,i8,c7,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,f8,c7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,f8,c7,b0,c8],0x100000000000000002e8000000000000),
([g7,a0,c0,c5,g4,c7,b0,c8],0x10000000000000000000000000000),
([a0,d6,c0,c5,g4,c7,b0,c8],0x1000000000001ab00000000000000000),
([g7,a0,c0,c5,f2,c7,b0,c8],0x10000000000000000000000000000),
([a0,d6,c0,c5,f2,c7,b0,c8],0x10000000000000000000000000000),
([g6,a0,c0,c6,f2,c7,b0,c8],0x10000000000000000000000000000),
([a0,d5,c0,c6,f2,c7,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,c5,c6,w9,b0,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,c6,x3,b0,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,c6,z4,b0,c8],0x10000000000000000000000000000),
([d1,a0,c0,c5,c6,u8,b0,c8],0x100000000000000000000001a000000),
([d2,a0,c0,c5,c6,x7,b0,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,c6,y0,b0,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,c6,i9,b0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,c6,f9,b0,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,c6,f9,b0,c8],0x100000000000000002fa000000000000),
([g8,a0,c0,c5,c6,g5,b0,c8],0x10000000000000000000000000000),
([a0,d7,c0,c5,c6,g5,b0,c8],0x1000000000001af00000000000000000),
([g8,a0,c0,c5,c6,f4,b0,c8],0x10000000000000000000000000000),
([a0,d7,c0,c5,c6,f4,b0,c8],0x10000000000000000000000000000),
([g6,a0,c0,c6,c7,f4,b0,c8],0x10000000000000000000000000000),
([a0,d5,c0,c6,c7,f4,b0,c8],0x10000000000000000000000000000),
([g8,a0,c0,c5,c6,f6,b0,c8],0x10000000000000000000000000000),
([a0,d7,c0,c5,c6,f6,b0,c8],0x10000000000000000000000000000),
([g7,a0,c0,c5,c7,f6,b0,c8],0x10000000000000000000000000000),
([a0,d6,c0,c5,c7,f6,b0,c8],0x10000000000000000000000000000),
([e5,a0,c0,c5,c6,c7,y9,c8],0x10000000000000000000000000000),
([e6,a0,c0,c5,c6,c7,z0,c8],0x10000000000000000000000000000),
([e7,a0,c0,c5,c6,c7,z1,c8],0x10000000000000000000000000000),
([d1,a0,c0,c5,c6,c7,u5,c8],0x100000000000000000000001c000000),
([d2,a0,c0,c5,c6,c7,w5,c8],0x10000000000000000000000000000),
([d3,a0,c0,c5,c6,c7,w6,c8],0x10000000000000000000000000000),
([d4,a0,c0,c5,c6,c7,w7,c8],0x10000000000000000000000000000),
([e8,a0,c0,c5,c6,c7,i5,c8],0x10000000000000000000000000000),
([d9,a0,c0,c5,c6,c7,i5,c8],0x1000000000000000038c000000000000),
([g9,a0,c0,c5,c6,c7,i6,c8],0x10000000000000000000000000000),
([a0,e0,c0,c5,c6,c7,i6,c8],0x1000000000001bb00000000000000000),
([g9,a0,c0,c5,c6,c7,h8,c8],0x10000000000000000000000000000),
([a0,e0,c0,c5,c6,c7,h8,c8],0x10000000000000000000000000000),
([g9,a0,c0,c5,c6,c7,i0,c8],0x10000000000000000000000000000),
([a0,e0,c0,c5,c6,c7,i0,c8],0x10000000000000000000000000000),
([g9,a0,c0,c5,c6,c7,i4,c8],0x10000000000000000000000000000),
([a0,e0,c0,c5,c6,c7,i4,c8],0x10000000000000000000000000000),
([g6,a0,c0,c6,c7,b0,h8,c8],0x10000000000000000000000000000),
([a0,d5,c0,c6,c7,b0,h8,c8],0x10000000000000000000000000000),
([g7,a0,c0,c5,c7,b0,i0,c8],0x10000000000000000000000000000),
([a0,d6,c0,c5,c7,b0,i0,c8],0x10000000000000000000000000000),
([g8,a0,c0,c5,c6,b0,i4,c8],0x10000000000000000000000000000),
([a0,d7,c0,c5,c6,b0,i4,c8],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D6 : List StD := ([
([M1,a0,c0,c5,c6,c8],0x100002be0002be00000000),
([d1,d8,c5,c6,c7,b0],0x1000000000000000),
([M0,a0,c0,c5,c7,c8],0x100002bd0002bd00000000),
([L8,a0,c0,c6,c7,c8],0x100002bb0002bb00000000),
([t9,a0,c5,c6,c7,c8],0x100000007a00000000),
([s9,c0,c5,c6,c7,c8],0x100000002b800000000),
([L9,a0,c0,c5,b0,c8],0x100002bc0002bc00000000),
([L7,a0,c0,c6,b0,c8],0x100002ba0002ba00000000),
([t8,a0,c5,c6,b0,c8],0x100000007900000000),
([s8,c0,c5,c6,b0,c8],0x100000002af00000000),
([L6,a0,c0,c7,b0,c8],0x100002b90002b900000000),
([t7,a0,c5,c7,b0,c8],0x100000007800000000),
([s7,c0,c5,c7,b0,c8],0x100000002ae00000000),
([t0,a0,c6,c7,b0,c8],0x100000006f00000000),
([s6,c0,c6,c7,b0,c8],0x100000002ad00000000),
([s4,s5,d0,a0,c0,c5,c6],0x1000000000000000000000),
([s4,s5,c9,a0,c0,c5,c6],0x1000000000000000000000),
([s2,s3,d0,a0,c0,c5,c7],0x1000000000000000000000),
([s2,s3,c9,a0,c0,c5,c7],0x1000000000000000000000),
([r8,r9,d0,a0,c0,c6,c7],0x1000000000000000000000),
([r8,r9,c9,a0,c0,c6,c7],0x1000000000000000000000),
([q9,e8,d0,a0,c5,c6,c7],0x1000000000000000000000),
([q9,e8,c9,a0,c5,c6,c7],0x1000000000000000000000),
([w2,d0,g9,c0,c5,c6,c7],0x1000000000000000000000),
([y8,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([b0B,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([Q9,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([b0P,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([R3,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([b1a,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([R7,d0,a0,c0,c5,c6,c7],0x1000000000000000000000),
([w2,g9,c9,c0,c5,c6,c7],0x1000000000000000000000),
([a04,a05,a0,c0,c5,c6,c7],0x1000000000000000000000),
([d0,v8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([w2,g9,F0,c0,c5,c6,c7],0x1000000000000000000000),
([d0,v5,a0,c0,c5,c6,c7],0x1000000000000000000000),
([d0,v2,a0,c0,c5,c6,c7],0x1000000000000000000000),
([d0,a1m,a0,c0,c5,c6,c7],0x1000000000000000000000),
([d0,p8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([p8,w4,a0,c0,c5,c6,c7],0x1000000000000000000000),
([p8,d1,c9,c0,c5,c6,c7],0x10000000000000001d000000),
([a1m,q5,a0,c0,c5,c6,c7],0x1000000000000000000000),
([T7,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([y8,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7y,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([Q9,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7N,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([R3,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a82,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([R7,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([v8,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7W,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([v5,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7H,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([v2,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7s,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([p8,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a7k,c9,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a0y,a0,a0z,c0,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,q1,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,b0X,c5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,q1,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,q0,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,b0J,c5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,q0,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,p9,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,b0v,c5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,p9,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,n8,c5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,b0o,c5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,N1,c5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,n8,c5,c6,c7],0x1000000000000000000000),
([y8,a0,c0,u9,c5,c6,c7],0x1000000000000000000000),
([T7,a0,c0,d8,c5,c6,c7],0x1000000000000002d0000000),
([a0,c0,n8,u9,c5,c6,c7],0x1000000000000000000000),
([a0,c0,N1,d8,c5,c6,c7],0x100000000000000000002c00),
([d0,a0,c0,c5,G8,c6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,G8,c6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,G4,c6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,G4,c6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,b0A,c6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,F2,c6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,F2,c6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,a7x,c6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,z5,c6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,z5,c6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,I0,c7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,I0,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,G2,c7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,G2,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b0O,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,F4,c7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,F4,c7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a7M,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,z6,c7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,z6,c7],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,H8],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,H8],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,G6],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,G6],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,b19],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,F6],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,F6],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,a81],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,z8],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,z8],0x1000000000000000000000),
([s0,s1,d0,a0,c0,c5,b0],0x1000000000000000000000),
([s0,s1,c9,a0,c0,c5,b0],0x1000000000000000000000),
([r6,r7,d0,a0,c0,c6,b0],0x1000000000000000000000),
([r6,r7,c9,a0,c0,c6,b0],0x1000000000000000000000),
([q8,e7,d0,a0,c5,c6,b0],0x1000000000000000000000),
([q8,e7,c9,a0,c5,c6,b0],0x1000000000000000000000),
([w1,d0,g8,c0,c5,c6,b0],0x1000000000000000000000),
([y7,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([b0z,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([Q8,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([b0N,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([R2,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([b1o,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([K9,d0,a0,c0,c5,c6,b0],0x1000000000000000000000),
([w1,g8,c9,c0,c5,c6,b0],0x1000000000000000000000),
([a01,a02,a0,c0,c5,c6,b0],0x1000000000000000000000),
([d0,u4,a0,c0,c5,c6,b0],0x1000000000000000000000),
([d0,v4,a0,c0,c5,c6,b0],0x1000000000000000000000),
([d0,v1,a0,c0,c5,c6,b0],0x1000000000000000000000),
([d0,a1k,a0,c0,c5,c6,b0],0x1000000000000000000000),
([d0,p7,a0,c0,c5,c6,b0],0x1000000000000000000000),
([p7,w4,a0,c0,c5,c6,b0],0x1000000000000000000000),
([p7,d1,c9,c0,c5,c6,b0],0x10000000000000001b000000),
([a1k,q5,a0,c0,c5,c6,b0],0x1000000000000000000000),
([T6,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([y7,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a7w,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([Q8,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a7L,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([R2,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a8h,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([K9,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([u4,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a8b,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([v4,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a7F,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([v1,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a7q,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([p7,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([a7i,c9,a0,c0,c5,c6,b0],0x1000000000000000000000),
([w1,g8,E9,c0,c5,c6,b0],0x1000000000000000000000),
([a0u,a0,a0v,c0,c5,c6,b0],0x1000000000000000000000),
([d0,a0,q4,c0,c5,c6,b0],0x1000000000000000000000),
([d0,a0,b1i,c0,c5,c6,b0],0x1000000000000000000000),
([c9,a0,q4,c0,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,o6,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,b0H,c5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,o6,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,o0,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,b0t,c5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,o0,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,p4,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,b0m,c5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,N0,c5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,p4,c5,c6,b0],0x1000000000000000000000),
([y7,a0,c0,u9,c5,c6,b0],0x1000000000000000000000),
([T6,a0,c0,d8,c5,c6,b0],0x1000000000000002b0000000),
([a0,c0,p4,u9,c5,c6,b0],0x1000000000000000000000),
([a0,c0,N0,d8,c5,c6,b0],0x100000000000000000002a00),
([d0,a0,c0,H6,c5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,H6,c5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,B5,c6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,B5,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b0y,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,A7,c6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,A7,c6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7v,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,D0,c6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,D0,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,I8,c6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,I8,c6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,B3,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,B3,b0],0x1000000000000000000000),
([q9,e8,a0,q4,c5,c6,c8],0x1000000000000000000000),
([s5,O8,a0,c0,c5,c6,c8],0x1000000000000000000000),
([s4,a0g,a0,c0,c5,c6,c8],0x1000000000000000000000),
([v4,v5,a0,c0,c5,c6,c8],0x1000000000000000000000),
([v1,v2,a0,c0,c5,c6,c8],0x1000000000000000000000),
([p7,p8,a0,c0,c5,c6,c8],0x1000000000000000000000),
([s5,Z3,a0,c0,c5,c6,c8],0x1000000000000000000000),
([s4,a0,Y9,c0,c5,c6,c8],0x1000000000000000000000),
([q8,e7,a0,q1,c5,c6,c8],0x1000000000000000000000),
([a0,c0,o6,q0,c5,c6,c8],0x1000000000000000000000),
([a0,c0,o0,p9,c5,c6,c8],0x1000000000000000000000),
([y8,a0,c0,p4,c5,c6,c8],0x1000000000000000000000),
([y7,a0,c0,n8,c5,c6,c8],0x1000000000000000000000),
([a0,c0,p4,n8,c5,c6,c8],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b0M,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,A9,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,A9,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a7K,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,D3,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,D3,b0],0x1000000000000000000000),
([r0,r5,d0,a0,c0,c7,b0],0x1000000000000000000000),
([r0,r5,c9,a0,c0,c7,b0],0x1000000000000000000000),
([q7,e6,d0,a0,c5,c7,b0],0x1000000000000000000000),
([q7,e6,c9,a0,c5,c7,b0],0x1000000000000000000000),
([w0,d0,g7,c0,c5,c7,b0],0x1000000000000000000000),
([y6,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([b0x,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([Q7,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([b18,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([R6,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([b1m,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([K8,d0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([w0,g7,c9,c0,c5,c7,b0],0x1000000000000000000000),
([Z8,Z9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([d0,u3,a0,c0,c5,c7,b0],0x1000000000000000000000),
([d0,v7,a0,c0,c5,c7,b0],0x1000000000000000000000),
([d0,v0,a0,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a1i,a0,c0,c5,c7,b0],0x1000000000000000000000),
([d0,p6,a0,c0,c5,c7,b0],0x1000000000000000000000),
([p6,w4,a0,c0,c5,c7,b0],0x1000000000000000000000),
([p6,d1,c9,c0,c5,c7,b0],0x100000000000000019000000),
([a1i,q5,a0,c0,c5,c7,b0],0x1000000000000000000000),
([T5,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([y6,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a7u,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([Q7,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a80,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([R6,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a8f,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([K8,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([u3,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a89,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([v7,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a7U,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([v0,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a7o,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([p6,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([a7g,c9,a0,c0,c5,c7,b0],0x1000000000000000000000),
([w0,g7,E7,c0,c5,c7,b0],0x1000000000000000000000),
([a0q,a0,a0r,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a0,q3,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a0,b1g,c0,c5,c7,b0],0x1000000000000000000000),
([c9,a0,q3,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a0,o9,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a0,b0V,c0,c5,c7,b0],0x1000000000000000000000),
([c9,a0,o9,c0,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,n9,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0r,c5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,n9,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,p3,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0k,c5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,M9,c5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,p3,c5,c7,b0],0x1000000000000000000000),
([y6,a0,c0,u9,c5,c7,b0],0x1000000000000000000000),
([T5,a0,c0,d8,c5,c7,b0],0x100000000000000290000000),
([a0,c0,p3,u9,c5,c7,b0],0x1000000000000000000000),
([a0,c0,M9,d8,c5,c7,b0],0x100000000000000000002800),
([d0,a0,c0,H4,c5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,H4,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,B9,c5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,B9,c5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b0w,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,A6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,A6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7t,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,C9,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,C9,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,I4,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,I4,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,H2,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,H2,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b1n,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,G0,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,G0,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a8g,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,j5,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,j5,b0],0x1000000000000000000000),
([d0,a0,c0,c5,J6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,J6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,B7,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,B7,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b17,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,B1,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,B1,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7Z,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,D5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,D5,c7,b0],0x1000000000000000000000),
([q6,e5,d0,a0,c6,c7,b0],0x1000000000000000000000),
([q6,e5,c9,a0,c6,c7,b0],0x1000000000000000000000),
([v9,d0,g6,c0,c6,c7,b0],0x1000000000000000000000),
([y5,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([b0L,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([R1,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([b0Z,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([R5,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([b1k,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([K7,d0,a0,c0,c6,c7,b0],0x1000000000000000000000),
([v9,g6,c9,c0,c6,c7,b0],0x1000000000000000000000),
([Z5,Z6,a0,c0,c6,c7,b0],0x1000000000000000000000),
([d0,u2,a0,c0,c6,c7,b0],0x1000000000000000000000),
([d0,v6,a0,c0,c6,c7,b0],0x1000000000000000000000),
([d0,v3,a0,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a1g,a0,c0,c6,c7,b0],0x1000000000000000000000),
([d0,p5,a0,c0,c6,c7,b0],0x1000000000000000000000),
([p5,w4,a0,c0,c6,c7,b0],0x1000000000000000000000),
([p5,d1,c9,c0,c6,c7,b0],0x10000000000000007000000),
([a1g,q5,a0,c0,c6,c7,b0],0x1000000000000000000000),
([T4,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([y5,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a7J,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([R1,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a7Y,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([R5,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a8d,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([K7,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([u2,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a87,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([v6,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a7S,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([v3,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a7D,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([p5,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([a7e,c9,a0,c0,c6,c7,b0],0x1000000000000000000000),
([v9,g6,E5,c0,c6,c7,b0],0x1000000000000000000000),
([a0m,a0,a0n,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,q2,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b1e,c0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,q2,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,o8,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b0T,c0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,o8,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,o5,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b0F,c0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,o5,c0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,p0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0i,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,M8,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,p0,c6,c7,b0],0x1000000000000000000000),
([y5,a0,c0,u9,c6,c7,b0],0x1000000000000000000000),
([T4,a0,c0,d8,c6,c7,b0],0x1000000000000001f0000000),
([a0,c0,p0,u9,c6,c7,b0],0x1000000000000000000000),
([a0,c0,M8,d8,c6,c7,b0],0x100000000000000000001e00),
([d0,a0,c0,I6,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,I6,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,C3,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,C3,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0K,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,A8,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,A8,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,D2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a7I,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,D2,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,J2,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,J2,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,H0,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,H0,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b1l,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,F9,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,F9,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,j4,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a8e,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,j4,c7,b0],0x1000000000000000000000),
([d0,a0,c0,J4,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,J4,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,C1,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,C1,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0Y,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,B0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,B0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,D4,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a7X,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,D4,c6,c7,b0],0x1000000000000000000000),
([w3,e3,j1,c5,c6,c7,b0],0x1000000000000000000000),
([e3,d0,j1,c5,c6,c7,b0],0x1000000000000000000000),
([a0X,E4,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a0Z,E6,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a18,E8,a0,c5,c6,c7,b0],0x1000000000000000000000),
([E4,d0,a0,c5,c6,c7,b0],0x1000000000000000000000),
([E6,d0,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a1a,A5,a0,c5,c6,c7,b0],0x1000000000000000000000),
([E8,d0,a0,c5,c6,c7,b0],0x1000000000000000000000),
([A5,d0,a0,c5,c6,c7,b0],0x1000000000000000000000),
([e3,j1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([w3,R8,a0,c5,c6,c7,b0],0x1000000000000000000000),
([e5,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([e6,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([e7,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([e8,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([j1,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([R8,d1,c9,c5,c6,c7,b0],0x1000000000000000000000),
([E4,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([E6,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([E8,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([A5,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a85,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a7Q,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a7B,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([a7m,c9,a0,c5,c6,c7,b0],0x1000000000000000000000),
([e3,j1,Q5,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c9,d5,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,x8,c5,c6,c7,b0],0x1000000000000000000000),
([a0W,a0,x8,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,x8,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c9,d6,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,y1,c5,c6,c7,b0],0x1000000000000000000000),
([a0Y,a0,y1,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,y1,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,J0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,J0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,I2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,I2,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b1j,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,F8,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,F8,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,j3,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a8c,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,j3,c6,c7,b0],0x1000000000000000000000),
([d1,c9,d7,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,y4,c5,c6,c7,b0],0x1000000000000000000000),
([a17,a0,y4,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,y4,c5,c6,c7,b0],0x1000000000000000000000),
([w3,j1,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0j,q5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w3,d1,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w3,q5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([e3,q5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c9,e0,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,j0,c5,c6,c7,b0],0x1000000000000000000000),
([a19,a0,j0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,j0,c5,c6,c7,b0],0x1000000000000000000000),
([b0e,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a84,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9P,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7P,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9n,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7A,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8S,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7l,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6Z,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8s,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4U,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6x,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8p,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4Q,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a62,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8m,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4M,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5u,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8j,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4I,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0X,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0Z,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a18,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a1a,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b2h,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b27,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1N,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a19,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6Y,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1R,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b2b,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b2l,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b0f,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1X,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1D,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a17,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6w,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1H,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b21,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b2n,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9Q,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9C,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1t,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0Y,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a61,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1x,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b23,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b2d,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9o,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9a,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a97,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0W,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5t,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1z,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1J,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b1T,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([F1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8T,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8F,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8C,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8z,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5m,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a09,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5U,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0d,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6p,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0h,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6R,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([O9,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5y,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a5K,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a66,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6h,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6B,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a6L,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a73,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7c,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4o,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4k,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4g,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a4c,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8I,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9d,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a9F,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([b04,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([T0,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([L5,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([L3,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([L1,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7z,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8l,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A1,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a7O,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8o,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A3,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a83,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8r,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A4,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8i,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a8u,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j2,c9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b2g,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b26,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1M,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b0c,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b0d,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8t,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1Q,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b2a,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b2k,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,F0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1W,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1C,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9N,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9O,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8q,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1G,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b20,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b2m,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6G,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b1p,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1s,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9l,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9m,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8n,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1w,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b22,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b2c,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E7,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6c,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a69,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8Q,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8R,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8k,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1y,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1I,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b1S,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,E5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5F,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5C,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5z,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5b,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a8U,c0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,L0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5L,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9p,c0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,L2,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6i,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a9R,c0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,L4,c0,c5,c6,c7,b0],0x1000000000000000000000),
([w3,a0i,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6M,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,b0g,c0,c5,c6,c7,b0],0x1000000000000000000000),
([c9,S9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a57,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a53,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a4Z,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a4V,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5o,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a5W,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6r,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a6T,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b1b,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,M5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,M5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,I1,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,I1,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,I9,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,I9,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b0Q,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,b0C,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a8y,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,N2,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,a1b,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a94,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,N3,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,a1c,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a9x,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,N4,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,a1d,c5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,a1e,c5,c6,c7,b0],0x1000000000000000000000),
([q9,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([q8,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([q7,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([q6,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([w3,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([e3,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c9,d8,c5,c6,c7,b0],0x1000000000000000000000),
([d1,a0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a9X,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,N5,c5,c6,c7,b0],0x1000000000000000000000),
([j1,c0,u9,c5,c6,c7,b0],0x1000000000000000000000),
([j1,c0,a0V,c5,c6,c7,b0],0x1000000000000000000000),
([j1,c0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c0,u9,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c0,d8,c5,c6,c7,b0],0x1000000000000000000000),
([q5,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a4E,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a7a,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a4A,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a6J,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a4w,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a6f,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a4s,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a5I,c5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,E1,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,E1,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,M6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,M6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,G9,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,G9,c7,b0],0x1000000000000000000000),
([d0,a0,c0,C0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,C0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,J3,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,J3,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,J1,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,J1,c7,b0],0x1000000000000000000000),
([d0,a0,c0,D9,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,D9,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,C2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,C2,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,I5,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,I5,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,M7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,M7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,H1,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,H1,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,I3,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,I3,b0],0x1000000000000000000000),
([d0,a0,c0,b0h,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0E,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,x2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,x2,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b0S,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,x4,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,x4,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,b1d,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,z2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,z2,c6,c7,b0],0x1000000000000000000000),
([a0k,a0,c0,a0l,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a8J,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,u6,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,a1f,c6,c7,b0],0x1000000000000000000000),
([w4,a0,c0,u6,c6,c7,b0],0x1000000000000000000000),
([d1,c9,c0,u6,c6,c7,b0],0x10000000000000000000006),
([q5,a0,c0,a1f,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a7d,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,u6,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,x9,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a7C,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,x9,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,y2,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a7R,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,y2,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,i7,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,a86,c6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,i7,c6,c7,b0],0x1000000000000000000000),
([d0,d2,c0,f7,c6,c7,b0],0x1000000000000000000000),
([Z4,a0,c0,R9,c6,c7,b0],0x1000000000000000000000),
([d2,c9,c0,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a5J,c6,c7,b0],0x1000000000000000000000),
([d0,a0,d5,g0,c6,c7,b0],0x1000000000000000000000),
([F1,a0,d5,g0,c6,c7,b0],0x1000000000000000000000),
([c9,a0,d5,g0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c5,b0p,c6,c7,b0],0x1000000000000000000000),
([a0,d8,c5,g0,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,E2,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,E2,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a5p,c6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,B6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,B6,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,J5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,J5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,D7,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,D7,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,B8,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,B8,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,H3,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,H3,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b0j,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b0q,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,w8,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,w8,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b0U,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,x5,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,x5,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,b1f,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,z3,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,z3,c7,b0],0x1000000000000000000000),
([a0o,a0,c0,c5,a0p,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a9e,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7f,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,u7,c7,b0],0x1000000000000000000000),
([w4,a0,c0,c5,u7,c7,b0],0x1000000000000000000000),
([d1,c9,c0,c5,u7,c7,b0],0x100000000000000000000018),
([c9,a0,c0,c5,u7,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,a1h,c7,b0],0x1000000000000000000000),
([q5,a0,c0,c5,a1h,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7n,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,x6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,x6,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a7T,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,y3,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,y3,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,a88,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,i8,c7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,i8,c7,b0],0x1000000000000000000000),
([d0,d3,c0,c5,f8,c7,b0],0x1000000000000000000000),
([Z7,a0,c0,c5,S0,c7,b0],0x1000000000000000000000),
([d3,c9,c0,c5,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a6g,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,M4],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,M4],0x1000000000000000000000),
([d0,a0,d6,c5,g4,c7,b0],0x1000000000000000000000),
([F3,a0,d6,c5,g4,c7,b0],0x1000000000000000000000),
([c9,a0,d6,c5,g4,c7,b0],0x1000000000000000000000),
([d0,a0,c5,c6,b0D,c7,b0],0x1000000000000000000000),
([a0,d8,c5,c6,g4,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,G5],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,G5],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,H7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,H7],0x1000000000000000000000),
([a0,c0,c5,c6,a5X,c7,b0],0x1000000000000000000000),
([d0,a0,c0,e9,f2,c7,b0],0x1000000000000000000000),
([c9,a0,c0,e9,f2,c7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,E0,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,E0,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,B2,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,B2,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,I7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,I7,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,D8,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,D8,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,M3],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,M3],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,G1],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,G1],0x1000000000000000000000),
([d0,a0,c0,c5,c6,B4,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,B4,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,H5,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,H5,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,H9],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,H9],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b0l,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b0s,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,w9,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,w9,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b0G,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,x3,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,x3,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,b1h,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,z4,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,z4,b0],0x1000000000000000000000),
([a0s,a0,c0,c5,c6,a0t,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a9G,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a7h,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,u8,b0],0x1000000000000000000000),
([w4,a0,c0,c5,c6,u8,b0],0x1000000000000000000000),
([d1,c9,c0,c5,c6,u8,b0],0x10000000000000000000001a),
([c9,a0,c0,c5,c6,u8,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,a1j,b0],0x1000000000000000000000),
([q5,a0,c0,c5,c6,a1j,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a7p,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,x7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,x7,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a7E,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,y0,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,y0,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,a8a,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,i9,b0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,i9,b0],0x1000000000000000000000),
([a00,a0,c0,c5,c6,S1,b0],0x1000000000000000000000),
([d0,d4,c0,c5,c6,f9,b0],0x1000000000000000000000),
([d4,c9,c0,c5,c6,f9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a6K,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,M2],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,M2],0x1000000000000000000000),
([d0,a0,d7,c5,c6,g5,b0],0x1000000000000000000000),
([F5,a0,d7,c5,c6,g5,b0],0x1000000000000000000000),
([c9,a0,d7,c5,c6,g5,b0],0x1000000000000000000000),
([d0,a0,c5,c6,c7,b0R,b0],0x1000000000000000000000),
([a0,d8,c5,c6,c7,g5,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,G3],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,G3],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,G7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,G7],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a6s,b0],0x1000000000000000000000),
([d0,a0,c0,f3,c6,f4,b0],0x1000000000000000000000),
([c9,a0,c0,f3,c6,f4,b0],0x1000000000000000000000),
([d0,a0,c0,c5,f5,f6,b0],0x1000000000000000000000),
([c9,a0,c0,c5,f5,f6,b0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0n],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0u],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,y9],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,y9],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0I],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,z0],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,z0],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,b0W],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,z1],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,z1],0x1000000000000000000000),
([a0w,a0,c0,c5,c6,c7,a0x],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b05],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,a7j],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,u5],0x1000000000000000000000),
([w4,a0,c0,c5,c6,c7,u5],0x1000000000000000000000),
([d1,c9,c0,c5,c6,c7,u5],0x10000000000000000000001c),
([c9,a0,c0,c5,c6,c7,u5],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,a1l],0x1000000000000000000000),
([q5,a0,c0,c5,c6,c7,a1l],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,a7r],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,w5],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,w5],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,a7G],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,w6],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,w6],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,a7V],0x1000000000000000000000),
([d0,a0,c0,c5,c6,c7,w7],0x1000000000000000000000),
([c9,a0,c0,c5,c6,c7,w7],0x1000000000000000000000),
([a03,a0,c0,c5,c6,c7,S2],0x1000000000000000000000),
([d0,d9,c0,c5,c6,c7,i5],0x1000000000000000000000),
([d9,c9,c0,c5,c6,c7,i5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a7b],0x1000000000000000000000),
([d0,a0,e0,c5,c6,c7,i6],0x1000000000000000000000),
([F7,a0,e0,c5,c6,c7,i6],0x1000000000000000000000),
([c9,a0,e0,c5,c6,c7,i6],0x1000000000000000000000),
([d0,a0,c5,c6,c7,b0,b1c],0x1000000000000000000000),
([a0,d8,c5,c6,c7,b0,i6],0x1000000000000000000000),
([d0,a0,c0,h7,c6,c7,h8],0x1000000000000000000000),
([c9,a0,c0,h7,c6,c7,h8],0x1000000000000000000000),
([d0,a0,c0,c5,h9,c7,i0],0x1000000000000000000000),
([c9,a0,c0,c5,h9,c7,i0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a6U],0x1000000000000000000000),
([q9,e8,a0,q3,c5,c7,c8],0x1000000000000000000000),
([s3,O7,a0,c0,c5,c7,c8],0x1000000000000000000000),
([s2,a0c,a0,c0,c5,c7,c8],0x1000000000000000000000),
([v7,v8,a0,c0,c5,c7,c8],0x1000000000000000000000),
([v0,v2,a0,c0,c5,c7,c8],0x1000000000000000000000),
([p6,p8,a0,c0,c5,c7,c8],0x1000000000000000000000),
([s3,Z2,a0,c0,c5,c7,c8],0x1000000000000000000000),
([s2,a0,Y6,c0,c5,c7,c8],0x1000000000000000000000),
([a0,o9,c0,q1,c5,c7,c8],0x1000000000000000000000),
([q7,e6,a0,q0,c5,c7,c8],0x1000000000000000000000),
([a0,c0,n9,p9,c5,c7,c8],0x1000000000000000000000),
([y8,a0,c0,p3,c5,c7,c8],0x1000000000000000000000),
([y6,a0,c0,n8,c5,c7,c8],0x1000000000000000000000),
([a0,c0,p3,n8,c5,c7,c8],0x1000000000000000000000),
([d0,a0,c0,c5,c6,i3,i4],0x1000000000000000000000),
([c9,a0,c0,c5,c6,i3,i4],0x1000000000000000000000),
([Q4,a0,c0,c5,c6,i3,c8],0x1000000000000000000000),
([k0,a0,c0,c5,c6,i3,c8],0x1000000000000000000000),
([e8,a0,c0,c5,c6,I4,c8],0x1000000000000000000000),
([d9,a0,c0,c5,c6,I4,c8],0x1000000000000000000000),
([e8,a0,c0,c5,c6,H2,c8],0x1000000000000000000000),
([d9,a0,c0,c5,c6,H2,c8],0x1000000000000000000000),
([e8,a0,c0,c5,c6,G0,c8],0x1000000000000000000000),
([d9,a0,c0,c5,c6,G0,c8],0x1000000000000000000000),
([e8,a0,c0,c5,c6,j5,c8],0x1000000000000000000000),
([d9,a0,c0,c5,c6,j5,c8],0x1000000000000000000000),
([q9,e8,a0,q2,c6,c7,c8],0x1000000000000000000000),
([r9,O6,a0,c0,c6,c7,c8],0x1000000000000000000000),
([r8,a08,a0,c0,c6,c7,c8],0x1000000000000000000000),
([v6,v8,a0,c0,c6,c7,c8],0x1000000000000000000000),
([v3,v5,a0,c0,c6,c7,c8],0x1000000000000000000000),
([p5,p8,a0,c0,c6,c7,c8],0x1000000000000000000000),
([r9,Z1,a0,c0,c6,c7,c8],0x1000000000000000000000),
([r8,a0,Y2,c0,c6,c7,c8],0x1000000000000000000000),
([a0,o8,c0,q1,c6,c7,c8],0x1000000000000000000000),
([a0,o5,c0,q0,c6,c7,c8],0x1000000000000000000000),
([q6,e5,a0,p9,c6,c7,c8],0x1000000000000000000000),
([y8,a0,c0,p0,c6,c7,c8],0x1000000000000000000000),
([y5,a0,c0,n8,c6,c7,c8],0x1000000000000000000000),
([a0,c0,p0,n8,c6,c7,c8],0x1000000000000000000000),
([Q3,a0,c0,c5,h9,c7,c8],0x1000000000000000000000),
([j9,a0,c0,c5,h9,c7,c8],0x1000000000000000000000),
([e8,a0,c0,c5,J2,c7,c8],0x1000000000000000000000),
([d9,a0,c0,c5,J2,c7,c8],0x1000000000000000000000),
([e8,a0,c0,c5,H0,c7,c8],0x1000000000000000000000),
([d9,a0,c0,c5,H0,c7,c8],0x1000000000000000000000),
([e8,a0,c0,c5,F9,c7,c8],0x1000000000000000000000),
([d9,a0,c0,c5,F9,c7,c8],0x1000000000000000000000),
([e8,a0,c0,c5,j4,c7,c8],0x1000000000000000000000),
([d9,a0,c0,c5,j4,c7,c8],0x1000000000000000000000),
([e8,t9,a0,c5,c6,c7,c8],0x1000000000000000000000),
([e8,Z0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([P8,a0,c0,h7,c6,c7,c8],0x1000000000000000000000),
([j8,a0,c0,h7,c6,c7,c8],0x1000000000000000000000),
([e8,a0,c0,J0,c6,c7,c8],0x1000000000000000000000),
([d9,a0,c0,J0,c6,c7,c8],0x1000000000000000000000),
([e8,a0,c0,I2,c6,c7,c8],0x1000000000000000000000),
([d9,a0,c0,I2,c6,c7,c8],0x1000000000000000000000),
([e8,a0,c0,F8,c6,c7,c8],0x1000000000000000000000),
([d9,a0,c0,F8,c6,c7,c8],0x1000000000000000000000),
([e8,a0,c0,j3,c6,c7,c8],0x1000000000000000000000),
([d9,a0,c0,j3,c6,c7,c8],0x1000000000000000000000),
([g9,s9,c0,c5,c6,c7,c8],0x100000000000000004a900000),
([g9,T0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([g9,a0I,c0,c5,c6,c7,c8],0x1000000000000000000000),
([g9,a0P,c0,c5,c6,c7,c8],0x1000000000000000000000),
([t9,a0,e0,c5,c6,c7,c8],0x100000007a00000000000000),
([j2,a0,e0,c5,c6,c7,c8],0x1000000000000000000000),
([e8,a0,j0,c5,c6,c7,c8],0x1000000000000000000000),
([d9,a0,j0,c5,c6,c7,c8],0x1000000000000000000000),
([g9,a0T,c0,c5,c6,c7,c8],0x1000000000000000000000),
([t9,a0,c0,c5,c6,c7,c8],0x100000007a00000000000000),
([b06,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([b07,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([b08,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a56,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a52,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a4Y,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5E,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5B,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a6b,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([s9,d9,c0,c5,c6,c7,c8],0x1000000000000000000000),
([s9,a0,c0,c5,c6,c7,c8],0x1000000000002b80000000000),
([b1V,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([b1B,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a9M,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([v8,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([b1r,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a9k,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a6F,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([v5,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5N,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a8P,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a68,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a6D,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([v2,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5f,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5d,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a5x,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a65,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a6A,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([p8,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a4j,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a4f,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a4b,a0,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a6N,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a6O,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a6P,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a6Q,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a8E,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a8B,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a99,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,a6S,c0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,b1Z,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,b1F,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a6v,c5,c6,c7,c8],0x1000000000000000000000),
([e3,a0,q1,c5,c6,c7,c8],0x1000000000000000000000),
([d1,a0,q1,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,q1,c5,c6,c7,c8],0x1000000000000000000000),
([a0,e0,a0U,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,b1v,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a60,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a9B,c5,c6,c7,c8],0x1000000000000000000000),
([e3,a0,q0,c5,c6,c7,c8],0x1000000000000000000000),
([d1,a0,q0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,q0,c5,c6,c7,c8],0x1000000000000000000000),
([a0,e0,a0Q,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a9r,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a5s,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a96,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a9z,c5,c6,c7,c8],0x1000000000000000000000),
([e3,a0,p9,c5,c6,c7,c8],0x1000000000000000000000),
([d1,a0,p9,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,p9,c5,c6,c7,c8],0x1000000000000000000000),
([a0,e0,a0J,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a8Y,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a8W,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4P,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4L,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4H,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a8x,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a93,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a9w,c5,c6,c7,c8],0x1000000000000000000000),
([e3,a0,n8,c5,c6,c7,c8],0x1000000000000000000000),
([d1,a0,n8,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,n8,c5,c6,c7,c8],0x1000000000000000000000),
([d9,c0,j7,c5,c6,c7,c8],0x1000000000000000000000),
([a0,e0,j6,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4z,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4v,c5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,a4r,c5,c6,c7,c8],0x1000000000000000000000),
([e5,a0,c0,G8,c6,c7,c8],0x1000000000000000000000),
([d2,a0,c0,G8,c6,c7,c8],0x1000000000000000000000),
([g9,a0,c0,J3,c6,c7,c8],0x1000000000000000000000),
([a0,e0,c0,J3,c6,c7,c8],0x1000000000000000000000),
([e5,a0,c0,G4,c6,c7,c8],0x1000000000000000000000),
([d2,a0,c0,G4,c6,c7,c8],0x1000000000000000000000),
([g9,a0,c0,I5,c6,c7,c8],0x1000000000000000000000),
([a0,e0,c0,I5,c6,c7,c8],0x1000000000000000000000),
([a0,c0,q0,x2,c6,c7,c8],0x1000000000000000000000),
([a0,c0,q1,x4,c6,c7,c8],0x1000000000000000000000),
([e5,a0,c0,F2,c6,c7,c8],0x1000000000000000000000),
([d2,a0,c0,F2,c6,c7,c8],0x1000000000000000000000),
([g9,a0,c0,z2,c6,c7,c8],0x1000000000000000000000),
([a0,e0,c0,z2,c6,c7,c8],0x1000000000000000000000),
([p8,a0,c0,u6,c6,c7,c8],0x1000000000000000000000),
([v5,a0,c0,x9,c6,c7,c8],0x1000000000000000000000),
([v8,a0,c0,y2,c6,c7,c8],0x1000000000000000000000),
([e5,a0,c0,z5,c6,c7,c8],0x1000000000000000000000),
([d2,a0,c0,z5,c6,c7,c8],0x1000000000000000000000),
([g9,a0,c0,i7,c6,c7,c8],0x1000000000000000000000),
([a0,e0,c0,i7,c6,c7,c8],0x1000000000000000000000),
([v2,d2,c0,f7,c6,c7,c8],0x1000000000000000000000),
([e6,a0,c0,c5,I0,c7,c8],0x1000000000000000000000),
([d3,a0,c0,c5,I0,c7,c8],0x1000000000000000000000),
([g9,a0,c0,c5,J5,c7,c8],0x1000000000000000000000),
([a0,e0,c0,c5,J5,c7,c8],0x1000000000000000000000),
([e6,a0,c0,c5,G2,c7,c8],0x1000000000000000000000),
([d3,a0,c0,c5,G2,c7,c8],0x1000000000000000000000),
([g9,a0,c0,c5,H3,c7,c8],0x1000000000000000000000),
([a0,e0,c0,c5,H3,c7,c8],0x1000000000000000000000),
([a0,c0,p9,c5,w8,c7,c8],0x1000000000000000000000),
([a0,c0,q1,c5,x5,c7,c8],0x1000000000000000000000),
([e6,a0,c0,c5,F4,c7,c8],0x1000000000000000000000),
([d3,a0,c0,c5,F4,c7,c8],0x1000000000000000000000),
([g9,a0,c0,c5,z3,c7,c8],0x1000000000000000000000),
([a0,e0,c0,c5,z3,c7,c8],0x1000000000000000000000),
([p8,a0,c0,c5,u7,c7,c8],0x1000000000000000000000),
([v2,a0,c0,c5,x6,c7,c8],0x1000000000000000000000),
([v8,a0,c0,c5,y3,c7,c8],0x1000000000000000000000),
([e6,a0,c0,c5,z6,c7,c8],0x1000000000000000000000),
([d3,a0,c0,c5,z6,c7,c8],0x1000000000000000000000),
([g9,a0,c0,c5,i8,c7,c8],0x1000000000000000000000),
([a0,e0,c0,c5,i8,c7,c8],0x1000000000000000000000),
([v5,d3,c0,c5,f8,c7,c8],0x1000000000000000000000),
([e7,a0,c0,c5,c6,H8,c8],0x1000000000000000000000),
([d4,a0,c0,c5,c6,H8,c8],0x1000000000000000000000),
([g9,a0,c0,c5,c6,I7,c8],0x1000000000000000000000),
([a0,e0,c0,c5,c6,I7,c8],0x1000000000000000000000),
([e7,a0,c0,c5,c6,G6,c8],0x1000000000000000000000),
([d4,a0,c0,c5,c6,G6,c8],0x1000000000000000000000),
([g9,a0,c0,c5,c6,H5,c8],0x1000000000000000000000),
([a0,e0,c0,c5,c6,H5,c8],0x1000000000000000000000),
([a0,c0,p9,c5,c6,w9,c8],0x1000000000000000000000),
([a0,c0,q0,c5,c6,x3,c8],0x1000000000000000000000),
([e7,a0,c0,c5,c6,F6,c8],0x1000000000000000000000),
([d4,a0,c0,c5,c6,F6,c8],0x1000000000000000000000),
([g9,a0,c0,c5,c6,z4,c8],0x1000000000000000000000),
([a0,e0,c0,c5,c6,z4,c8],0x1000000000000000000000),
([p8,a0,c0,c5,c6,u8,c8],0x1000000000000000000000),
([v2,a0,c0,c5,c6,x7,c8],0x1000000000000000000000),
([v5,a0,c0,c5,c6,y0,c8],0x1000000000000000000000),
([e7,a0,c0,c5,c6,z8,c8],0x1000000000000000000000),
([d4,a0,c0,c5,c6,z8,c8],0x1000000000000000000000),
([g9,a0,c0,c5,c6,i9,c8],0x1000000000000000000000),
([a0,e0,c0,c5,c6,i9,c8],0x1000000000000000000000),
([v8,d4,c0,c5,c6,f9,c8],0x1000000000000000000000),
([q8,e7,a0,o9,c5,b0,c8],0x1000000000000000000000),
([s1,a0f,a0,c0,c5,b0,c8],0x1000000000000000000000),
([s0,a0b,a0,c0,c5,b0,c8],0x1000000000000000000000),
([u3,u4,a0,c0,c5,b0,c8],0x1000000000000000000000),
([v0,v1,a0,c0,c5,b0,c8],0x1000000000000000000000),
([p6,p7,a0,c0,c5,b0,c8],0x1000000000000000000000),
([s1,O5,a0,c0,c5,b0,c8],0x1000000000000000000000),
([s0,a0,O2,c0,c5,b0,c8],0x1000000000000000000000),
([a0,q3,q4,c0,c5,b0,c8],0x1000000000000000000000),
([q7,e6,a0,o6,c5,b0,c8],0x1000000000000000000000),
([a0,c0,n9,o0,c5,b0,c8],0x1000000000000000000000),
([y7,a0,c0,p3,c5,b0,c8],0x1000000000000000000000),
([y6,a0,c0,p4,c5,b0,c8],0x1000000000000000000000),
([a0,c0,p3,p4,c5,b0,c8],0x1000000000000000000000),
([a0M,a0,c0,c5,f5,b0,c8],0x1000000000000000000000),
([T3,a0,c0,c5,f5,b0,c8],0x1000000000000000000000),
([e7,a0,c0,c5,J6,b0,c8],0x1000000000000000000000),
([d4,a0,c0,c5,J6,b0,c8],0x1000000000000000000000),
([e6,a0,c0,c5,I8,b0,c8],0x1000000000000000000000),
([d3,a0,c0,c5,I8,b0,c8],0x1000000000000000000000),
([e7,a0,c0,c5,B7,b0,c8],0x1000000000000000000000),
([d4,a0,c0,c5,B7,b0,c8],0x1000000000000000000000),
([e7,a0,c0,c5,B1,b0,c8],0x1000000000000000000000),
([d4,a0,c0,c5,B1,b0,c8],0x1000000000000000000000),
([e7,a0,c0,c5,D5,b0,c8],0x1000000000000000000000),
([d4,a0,c0,c5,D5,b0,c8],0x1000000000000000000000),
([q8,e7,a0,o8,c6,b0,c8],0x1000000000000000000000),
([r7,a0e,a0,c0,c6,b0,c8],0x1000000000000000000000),
([r6,a07,a0,c0,c6,b0,c8],0x1000000000000000000000),
([u2,u4,a0,c0,c6,b0,c8],0x1000000000000000000000),
([v3,v4,a0,c0,c6,b0,c8],0x1000000000000000000000),
([p5,p7,a0,c0,c6,b0,c8],0x1000000000000000000000),
([r7,O4,a0,c0,c6,b0,c8],0x1000000000000000000000),
([r6,a0,N9,c0,c6,b0,c8],0x1000000000000000000000),
([a0,q2,q4,c0,c6,b0,c8],0x1000000000000000000000),
([a0,o5,c0,o6,c6,b0,c8],0x1000000000000000000000),
([q6,e5,a0,o0,c6,b0,c8],0x1000000000000000000000),
([y7,a0,c0,p0,c6,b0,c8],0x1000000000000000000000),
([y5,a0,c0,p4,c6,b0,c8],0x1000000000000000000000),
([a0,c0,p0,p4,c6,b0,c8],0x1000000000000000000000),
([a0F,a0,c0,f3,c6,b0,c8],0x1000000000000000000000),
([T2,a0,c0,f3,c6,b0,c8],0x1000000000000000000000),
([e7,a0,c0,J4,c6,b0,c8],0x1000000000000000000000),
([d4,a0,c0,J4,c6,b0,c8],0x1000000000000000000000),
([e5,a0,c0,H6,c6,b0,c8],0x1000000000000000000000),
([d2,a0,c0,H6,c6,b0,c8],0x1000000000000000000000),
([e7,a0,c0,C1,c6,b0,c8],0x1000000000000000000000),
([d4,a0,c0,C1,c6,b0,c8],0x1000000000000000000000),
([e7,a0,c0,B0,c6,b0,c8],0x1000000000000000000000),
([d4,a0,c0,B0,c6,b0,c8],0x1000000000000000000000),
([e7,a0,c0,D4,c6,b0,c8],0x1000000000000000000000),
([d4,a0,c0,D4,c6,b0,c8],0x1000000000000000000000),
([e7,t8,a0,c5,c6,b0,c8],0x1000000000000000000000),
([e7,O3,a0,c5,c6,b0,c8],0x1000000000000000000000),
([t8,a0,d7,c5,c6,b0,c8],0x100000007900000000000000),
([A4,a0,d7,c5,c6,b0,c8],0x1000000000000000000000),
([e3,a0,q4,c5,c6,b0,c8],0x1000000000000000000000),
([d1,a0,q4,c5,c6,b0,c8],0x1000000000000000000000),
([e7,a0,y4,c5,c6,b0,c8],0x1000000000000000000000),
([d4,a0,y4,c5,c6,b0,c8],0x1000000000000000000000),
([g8,s8,c0,c5,c6,b0,c8],0x100000000000000004a800000),
([g8,L5,c0,c5,c6,b0,c8],0x1000000000000000000000),
([g8,P6,c0,c5,c6,b0,c8],0x1000000000000000000000),
([g8,Q1,c0,c5,c6,b0,c8],0x1000000000000000000000),
([s8,d4,c0,c5,c6,b0,c8],0x1000000000000000000000),
([t8,a0,c0,c5,c6,b0,c8],0x100000007900000000000000),
([a9H,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a9I,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a9J,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5a,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a51,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a4X,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5H,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5A,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a6e,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([g8,a0R,c0,c5,c6,b0,c8],0x1000000000000000000000),
([b25,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([b1L,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([b0b,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([u4,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([s8,a0,c0,c5,c6,b0,c8],0x1000000000002af0000000000),
([b1q,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a9j,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a77,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([v4,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5P,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a8O,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a67,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a75,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([v1,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5h,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5c,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a5w,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a64,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a72,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([p7,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a4n,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a4e,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a4a,a0,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6l,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6m,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6n,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6o,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a8H,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a8A,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a9c,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,b29,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,b1P,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6X,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,q4,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,a6q,c0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,d7,a0S,c5,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,I9,c6,b0,c8],0x1000000000000000000000),
([a0,d7,c0,I9,c6,b0,c8],0x1000000000000000000000),
([a0,c0,b1u,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a5Z,c5,c6,b0,c8],0x1000000000000000000000),
([e3,a0,o6,c5,c6,b0,c8],0x1000000000000000000000),
([d1,a0,o6,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,b01,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,o6,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a9t,c5,c6,b0,c8],0x1000000000000000000000),
([a0,d7,Q2,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a5r,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a95,c5,c6,b0,c8],0x1000000000000000000000),
([e3,a0,o0,c5,c6,b0,c8],0x1000000000000000000000),
([d1,a0,o0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a9Z,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,o0,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a90,c5,c6,b0,c8],0x1000000000000000000000),
([a0,d7,P7,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a8V,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4T,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4K,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4G,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a8w,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a92,c5,c6,b0,c8],0x1000000000000000000000),
([e3,a0,p4,c5,c6,b0,c8],0x1000000000000000000000),
([d1,a0,p4,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a9W,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,p4,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4D,c5,c6,b0,c8],0x1000000000000000000000),
([d4,c0,S7,c5,c6,b0,c8],0x1000000000000000000000),
([a0,d7,R4,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4u,c5,c6,b0,c8],0x1000000000000000000000),
([a0,c0,a4q,c5,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,J1,b0,c8],0x1000000000000000000000),
([a0,d7,c0,c5,J1,b0,c8],0x1000000000000000000000),
([e5,a0,c0,B5,c6,b0,c8],0x1000000000000000000000),
([d2,a0,c0,B5,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,C2,c6,b0,c8],0x1000000000000000000000),
([a0,d7,c0,C2,c6,b0,c8],0x1000000000000000000000),
([a0,c0,o6,x2,c6,b0,c8],0x1000000000000000000000),
([e5,a0,c0,A7,c6,b0,c8],0x1000000000000000000000),
([d2,a0,c0,A7,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,x4,c6,b0,c8],0x1000000000000000000000),
([a0,d7,c0,x4,c6,b0,c8],0x1000000000000000000000),
([a0,q4,c0,z2,c6,b0,c8],0x1000000000000000000000),
([p7,a0,c0,u6,c6,b0,c8],0x1000000000000000000000),
([v4,a0,c0,x9,c6,b0,c8],0x1000000000000000000000),
([e5,a0,c0,D0,c6,b0,c8],0x1000000000000000000000),
([d2,a0,c0,D0,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,y2,c6,b0,c8],0x1000000000000000000000),
([a0,d7,c0,y2,c6,b0,c8],0x1000000000000000000000),
([u4,a0,c0,i7,c6,b0,c8],0x1000000000000000000000),
([v1,d2,c0,f7,c6,b0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,c6,H9,c8],0x1000000000000000000000),
([a0,d7,c0,c5,c6,H9,c8],0x1000000000000000000000),
([g8,a0,c0,c5,c6,G7,c8],0x1000000000000000000000),
([a0,d7,c0,c5,c6,G7,c8],0x1000000000000000000000),
([a0,c0,o0,c5,c6,y9,c8],0x1000000000000000000000),
([a0,c0,o6,c5,c6,z0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,c6,z1,c8],0x1000000000000000000000),
([a0,d7,c0,c5,c6,z1,c8],0x1000000000000000000000),
([p7,a0,c0,c5,c6,u5,c8],0x1000000000000000000000),
([v1,a0,c0,c5,c6,w5,c8],0x1000000000000000000000),
([v4,a0,c0,c5,c6,w6,c8],0x1000000000000000000000),
([g8,a0,c0,c5,c6,w7,c8],0x1000000000000000000000),
([a0,d7,c0,c5,c6,w7,c8],0x1000000000000000000000),
([u4,d9,c0,c5,c6,i5,c8],0x1000000000000000000000),
([e6,a0,c0,c5,B3,b0,c8],0x1000000000000000000000),
([d3,a0,c0,c5,B3,b0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,B8,b0,c8],0x1000000000000000000000),
([a0,d7,c0,c5,B8,b0,c8],0x1000000000000000000000),
([Y8,a0,c0,c5,c6,i4,c8],0x1000000000000000000000),
([a0,S8,c0,c5,c6,i4,c8],0x1000000000000000000000),
([a0,c0,o0,c5,w8,b0,c8],0x1000000000000000000000),
([e6,a0,c0,c5,A9,b0,c8],0x1000000000000000000000),
([d3,a0,c0,c5,A9,b0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,x5,b0,c8],0x1000000000000000000000),
([a0,d7,c0,c5,x5,b0,c8],0x1000000000000000000000),
([a0,q4,c0,c5,z3,b0,c8],0x1000000000000000000000),
([p7,a0,c0,c5,u7,b0,c8],0x1000000000000000000000),
([v1,a0,c0,c5,x6,b0,c8],0x1000000000000000000000),
([e6,a0,c0,c5,D3,b0,c8],0x1000000000000000000000),
([d3,a0,c0,c5,D3,b0,c8],0x1000000000000000000000),
([g8,a0,c0,c5,y3,b0,c8],0x1000000000000000000000),
([a0,d7,c0,c5,y3,b0,c8],0x1000000000000000000000),
([u4,a0,c0,c5,i8,b0,c8],0x1000000000000000000000),
([v4,d3,c0,c5,f8,b0,c8],0x1000000000000000000000),
([q7,e6,a0,o5,c7,b0,c8],0x1000000000000000000000),
([r5,a0a,a0,c0,c7,b0,c8],0x1000000000000000000000),
([r0,a06,a0,c0,c7,b0,c8],0x1000000000000000000000),
([u2,u3,a0,c0,c7,b0,c8],0x1000000000000000000000),
([v6,v7,a0,c0,c7,b0,c8],0x1000000000000000000000),
([p5,p6,a0,c0,c7,b0,c8],0x1000000000000000000000),
([r5,O1,a0,c0,c7,b0,c8],0x1000000000000000000000),
([r0,a0,N8,c0,c7,b0,c8],0x1000000000000000000000),
([a0,q2,q3,c0,c7,b0,c8],0x1000000000000000000000),
([a0,o8,o9,c0,c7,b0,c8],0x1000000000000000000000),
([q6,e5,a0,n9,c7,b0,c8],0x1000000000000000000000),
([y6,a0,c0,p0,c7,b0,c8],0x1000000000000000000000),
([y5,a0,c0,p3,c7,b0,c8],0x1000000000000000000000),
([a0,c0,p0,p3,c7,b0,c8],0x1000000000000000000000),
([a0C,a0,c0,e9,c7,b0,c8],0x1000000000000000000000),
([T1,a0,c0,e9,c7,b0,c8],0x1000000000000000000000),
([e6,a0,c0,I6,c7,b0,c8],0x1000000000000000000000),
([d3,a0,c0,I6,c7,b0,c8],0x1000000000000000000000),
([e5,a0,c0,H4,c7,b0,c8],0x1000000000000000000000),
([d2,a0,c0,H4,c7,b0,c8],0x1000000000000000000000),
([e6,a0,c0,C3,c7,b0,c8],0x1000000000000000000000),
([d3,a0,c0,C3,c7,b0,c8],0x1000000000000000000000),
([e5,a0,c0,B9,c7,b0,c8],0x1000000000000000000000),
([d2,a0,c0,B9,c7,b0,c8],0x1000000000000000000000),
([e6,a0,c0,A8,c7,b0,c8],0x1000000000000000000000),
([d3,a0,c0,A8,c7,b0,c8],0x1000000000000000000000),
([e6,a0,c0,D2,c7,b0,c8],0x1000000000000000000000),
([d3,a0,c0,D2,c7,b0,c8],0x1000000000000000000000),
([e6,t7,a0,c5,c7,b0,c8],0x1000000000000000000000),
([e6,O0,a0,c5,c7,b0,c8],0x1000000000000000000000),
([t7,a0,d6,c5,c7,b0,c8],0x100000007800000000000000),
([A3,a0,d6,c5,c7,b0,c8],0x1000000000000000000000),
([e3,a0,q3,c5,c7,b0,c8],0x1000000000000000000000),
([d1,a0,q3,c5,c7,b0,c8],0x1000000000000000000000),
([e3,a0,o9,c5,c7,b0,c8],0x1000000000000000000000),
([d1,a0,o9,c5,c7,b0,c8],0x1000000000000000000000),
([e6,a0,y1,c5,c7,b0,c8],0x1000000000000000000000),
([d3,a0,y1,c5,c7,b0,c8],0x1000000000000000000000),
([g7,s7,c0,c5,c7,b0,c8],0x1000000000000000049f00000),
([g7,L3,c0,c5,c7,b0,c8],0x1000000000000000000000),
([g7,P2,c0,c5,c7,b0,c8],0x1000000000000000000000),
([s7,d3,c0,c5,c7,b0,c8],0x1000000000000000000000),
([g7,P9,c0,c5,c7,b0,c8],0x1000000000000000000000),
([t7,a0,c0,c5,c7,b0,c8],0x100000007800000000000000),
([a9f,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a9g,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a9h,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a59,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a55,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a4W,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a5G,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a5D,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([g7,a0N,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a6I,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([b2f,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([b1K,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([b0a,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([u3,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([b1A,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a9L,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a79,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([v7,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a6k,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([s7,a0,c0,c5,c7,b0,c8],0x1000000000002ae0000000000),
([a8N,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a6C,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a74,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([v0,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a5g,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a5e,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a5v,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a6z,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a71,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([p6,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a4m,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a4i,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a49,a0,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a5Q,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a5R,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a5S,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a5T,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a8G,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a8D,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a9E,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,b2j,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,b1O,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a6W,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,q3,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,b1E,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a6u,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,b03,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,o9,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a9T,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,d6,a0O,c5,c7,b0,c8],0x1000000000000000000000),
([a0,a5V,c0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,d6,Q0,c5,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,I1,c7,b0,c8],0x1000000000000000000000),
([a0,d6,c0,I1,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,I3,b0,c8],0x1000000000000000000000),
([a0,d6,c0,c5,I3,b0,c8],0x1000000000000000000000),
([a0,c0,a5q,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9y,c5,c7,b0,c8],0x1000000000000000000000),
([e3,a0,n9,c5,c7,b0,c8],0x1000000000000000000000),
([d1,a0,n9,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9Y,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,n9,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a8Z,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a8X,c5,c7,b0,c8],0x1000000000000000000000),
([a0,d6,P3,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4S,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4O,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4F,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a8v,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9v,c5,c7,b0,c8],0x1000000000000000000000),
([e3,a0,p3,c5,c7,b0,c8],0x1000000000000000000000),
([d1,a0,p3,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9V,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,p3,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4C,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4y,c5,c7,b0,c8],0x1000000000000000000000),
([d3,c0,S5,c5,c7,b0,c8],0x1000000000000000000000),
([a0,d6,R0,c5,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4p,c5,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,C0,c7,b0,c8],0x1000000000000000000000),
([a0,d6,c0,C0,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,c7,H7,c8],0x1000000000000000000000),
([a0,d6,c0,c5,c7,H7,c8],0x1000000000000000000000),
([e5,a0,c0,A6,c7,b0,c8],0x1000000000000000000000),
([d2,a0,c0,A6,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,x2,c7,b0,c8],0x1000000000000000000000),
([a0,d6,c0,x2,c7,b0,c8],0x1000000000000000000000),
([a0,o9,c0,x4,c7,b0,c8],0x1000000000000000000000),
([a0,q3,c0,z2,c7,b0,c8],0x1000000000000000000000),
([p6,a0,c0,u6,c7,b0,c8],0x1000000000000000000000),
([e5,a0,c0,C9,c7,b0,c8],0x1000000000000000000000),
([d2,a0,c0,C9,c7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,x9,c7,b0,c8],0x1000000000000000000000),
([a0,d6,c0,x9,c7,b0,c8],0x1000000000000000000000),
([v7,a0,c0,y2,c7,b0,c8],0x1000000000000000000000),
([u3,a0,c0,i7,c7,b0,c8],0x1000000000000000000000),
([v0,d2,c0,f7,c7,b0,c8],0x1000000000000000000000),
([e5,t0,a0,c6,c7,b0,c8],0x1000000000000000000000),
([e5,N7,a0,c6,c7,b0,c8],0x1000000000000000000000),
([t0,a0,d5,c6,c7,b0,c8],0x100000006f00000000000000),
([A1,a0,d5,c6,c7,b0,c8],0x1000000000000000000000),
([e3,a0,q2,c6,c7,b0,c8],0x1000000000000000000000),
([d1,a0,q2,c6,c7,b0,c8],0x1000000000000000000000),
([e3,a0,o8,c6,c7,b0,c8],0x1000000000000000000000),
([d1,a0,o8,c6,c7,b0,c8],0x1000000000000000000000),
([e3,a0,o5,c6,c7,b0,c8],0x1000000000000000000000),
([d1,a0,o5,c6,c7,b0,c8],0x1000000000000000000000),
([e5,a0,x8,c6,c7,b0,c8],0x1000000000000000000000),
([d2,a0,x8,c6,c7,b0,c8],0x1000000000000000000000),
([g6,s6,c0,c6,c7,b0,c8],0x1000000000000000049e00000),
([g6,L1,c0,c6,c7,b0,c8],0x1000000000000000000000),
([s6,d2,c0,c6,c7,b0,c8],0x1000000000000000000000),
([g6,P0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([g6,P4,c0,c6,c7,b0,c8],0x1000000000000000000000),
([t0,a0,c0,c6,c7,b0,c8],0x100000006f00000000000000),
([a8K,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a8L,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a8M,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a58,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a54,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a50,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6d,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6a,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([g6,a0G,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6H,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([b2e,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([b24,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([b09,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([u2,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([b1U,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a9K,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a78,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([v6,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6j,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a9i,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6E,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a76,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([v3,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a5O,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a5M,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([s6,a0,c0,c6,c7,b0,c8],0x1000000000002ad0000000000),
([a63,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a6y,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a70,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([p5,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a4l,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a4h,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a4d,a0,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5i,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5j,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5k,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5l,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9b,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a98,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9D,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,b2i,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,b28,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a6V,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,q2,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,b1Y,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a6t,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,b02,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,o8,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9S,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,d5,a0H,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5Y,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9A,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,b00,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,o5,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9s,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a9q,c0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,a5n,c0,c6,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,G9,c7,b0,c8],0x1000000000000000000000),
([a0,d5,c0,G9,c7,b0,c8],0x1000000000000000000000),
([a0,d5,P5,c6,c7,b0,c8],0x1000000000000000000000),
([a0,d5,P1,c6,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,H1,b0,c8],0x1000000000000000000000),
([a0,d5,c0,c6,H1,b0,c8],0x1000000000000000000000),
([a0,c0,a4R,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4N,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4J,c6,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,B6,c7,b0,c8],0x1000000000000000000000),
([a0,d5,c0,B6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a91,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9u,c6,c7,b0,c8],0x1000000000000000000000),
([e3,a0,p0,c6,c7,b0,c8],0x1000000000000000000000),
([d1,a0,p0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a9U,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,p0,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4B,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4x,c6,c7,b0,c8],0x1000000000000000000000),
([a0,c0,a4t,c6,c7,b0,c8],0x1000000000000000000000),
([d2,c0,S3,c6,c7,b0,c8],0x1000000000000000000000),
([a0,d5,Q6,c6,c7,b0,c8],0x1000000000000000000000),
([e3,j1,c5,c6,c7,b0,c8],0x1000000000000000000000),
([e3,E3,c5,c6,c7,b0,c8],0x100000000000000002ac00000),
([j1,E3,c5,c6,c7,b0,c8],0x100000000000000002ac00000),
([E3,a0,c5,c6,c7,b0,c8],0x1000000000002ab0000000000),
([e3,L0,c5,c6,c7,b0,c8],0x1000000000000000000000),
([e3,L2,c5,c6,c7,b0,c8],0x1000000000000000000000),
([e3,L4,c5,c6,c7,b0,c8],0x1000000000000000000000),
([e3,S9,c5,c6,c7,b0,c8],0x1000000000000000000000),
([E3,c0,c5,c6,c7,b0,c8],0x1000000000002ab0000000000),
([g6,a0,c0,w8,c7,b0,c8],0x1000000000000000000000),
([a0,d5,c0,w8,c7,b0,c8],0x1000000000000000000000),
([a0,o8,c0,x5,c7,b0,c8],0x1000000000000000000000),
([a0,q2,c0,z3,c7,b0,c8],0x1000000000000000000000),
([p5,a0,c0,u7,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,x6,c7,b0,c8],0x1000000000000000000000),
([a0,d5,c0,x6,c7,b0,c8],0x1000000000000000000000),
([v6,a0,c0,y3,c7,b0,c8],0x1000000000000000000000),
([u2,a0,c0,i8,c7,b0,c8],0x1000000000000000000000),
([v3,d3,c0,f8,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,c7,G5,c8],0x1000000000000000000000),
([a0,d5,c0,c6,c7,G5,c8],0x1000000000000000000000),
([X9,a0,c0,f2,c7,b0,c8],0x1000000000000000000000),
([a0,z9,c0,f2,c7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,B2,b0,c8],0x1000000000000000000000),
([a0,d5,c0,c6,B2,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,B4,b0,c8],0x1000000000000000000000),
([a0,d6,c0,c5,B4,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,c7,G1,c8],0x1000000000000000000000),
([a0,d5,c0,c6,c7,G1,c8],0x1000000000000000000000),
([a0,c0,n9,c5,w9,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,w9,b0,c8],0x1000000000000000000000),
([a0,d5,c0,c6,w9,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,x3,b0,c8],0x1000000000000000000000),
([a0,d6,c0,c5,x3,b0,c8],0x1000000000000000000000),
([a0,q3,c0,c5,z4,b0,c8],0x1000000000000000000000),
([a0,o5,c0,c6,x3,b0,c8],0x1000000000000000000000),
([a0,q2,c0,c6,z4,b0,c8],0x1000000000000000000000),
([p6,a0,c0,c5,u8,b0,c8],0x1000000000000000000000),
([p5,a0,c0,c6,u8,b0,c8],0x1000000000000000000000),
([v0,a0,c0,c5,x7,b0,c8],0x1000000000000000000000),
([g6,a0,c0,c6,x7,b0,c8],0x1000000000000000000000),
([a0,d5,c0,c6,x7,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,y0,b0,c8],0x1000000000000000000000),
([a0,d6,c0,c5,y0,b0,c8],0x1000000000000000000000),
([u3,a0,c0,c5,i9,b0,c8],0x1000000000000000000000),
([v7,d4,c0,c5,f9,b0,c8],0x1000000000000000000000),
([v3,a0,c0,c6,y0,b0,c8],0x1000000000000000000000),
([u2,a0,c0,c6,i9,b0,c8],0x1000000000000000000000),
([v6,d4,c0,c6,f9,b0,c8],0x1000000000000000000000),
([g7,a0,c0,c5,c7,G3,c8],0x1000000000000000000000),
([a0,d6,c0,c5,c7,G3,c8],0x1000000000000000000000),
([Y0,a0,c0,c6,f4,b0,c8],0x1000000000000000000000),
([a0,A0,c0,c6,f4,b0,c8],0x1000000000000000000000),
([Y4,a0,c0,c5,f6,b0,c8],0x1000000000000000000000),
([a0,A2,c0,c5,f6,b0,c8],0x1000000000000000000000),
([a0,c0,n9,c5,c7,y9,c8],0x1000000000000000000000),
([g6,a0,c0,c6,c7,y9,c8],0x1000000000000000000000),
([a0,d5,c0,c6,c7,y9,c8],0x1000000000000000000000),
([g7,a0,c0,c5,c7,z0,c8],0x1000000000000000000000),
([a0,d6,c0,c5,c7,z0,c8],0x1000000000000000000000),
([a0,o5,c0,c6,c7,z0,c8],0x1000000000000000000000),
([a0,o9,c0,c5,c7,z1,c8],0x1000000000000000000000),
([a0,o8,c0,c6,c7,z1,c8],0x1000000000000000000000),
([p6,a0,c0,c5,c7,u5,c8],0x1000000000000000000000),
([p5,a0,c0,c6,c7,u5,c8],0x1000000000000000000000),
([v0,a0,c0,c5,c7,w5,c8],0x1000000000000000000000),
([g6,a0,c0,c6,c7,w5,c8],0x1000000000000000000000),
([a0,d5,c0,c6,c7,w5,c8],0x1000000000000000000000),
([g7,a0,c0,c5,c7,w6,c8],0x1000000000000000000000),
([a0,d6,c0,c5,c7,w6,c8],0x1000000000000000000000),
([v3,a0,c0,c6,c7,w6,c8],0x1000000000000000000000),
([v7,a0,c0,c5,c7,w7,c8],0x1000000000000000000000),
([u3,d9,c0,c5,c7,i5,c8],0x1000000000000000000000),
([v6,a0,c0,c6,c7,w7,c8],0x1000000000000000000000),
([u2,d9,c0,c6,c7,i5,c8],0x1000000000000000000000),
([Y1,a0,c0,c6,c7,h8,c8],0x1000000000000000000000),
([a0,S4,c0,c6,c7,h8,c8],0x1000000000000000000000),
([Y5,a0,c0,c5,c7,i0,c8],0x1000000000000000000000),
([a0,S6,c0,c5,c7,i0,c8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([M1,d0,a0,c0,c5,c6],0x1000000000000000),
([M1,c9,a0,c0,c5,c6],0x1000000000000000),
([M0,d0,a0,c0,c5,c7],0x1000000000000000),
([M0,c9,a0,c0,c5,c7],0x1000000000000000),
([L8,d0,a0,c0,c6,c7],0x1000000000000000),
([L8,c9,a0,c0,c6,c7],0x1000000000000000),
([d0,t9,a0,c5,c6,c7],0x1000000000000000),
([t9,F7,a0,c5,c6,c7],0x1000000000000000),
([t9,c9,a0,c5,c6,c7],0x1000000000000000),
([d0,s9,c0,c5,c6,c7],0x1000000000000000),
([j2,c9,e0,c5,c6,c7],0x1000000000000000),
([d9,c9,j0,c5,c6,c7],0x1000000000000000),
([s9,c9,c0,c5,c6,c7],0x1000000000000000),
([b2J,a0,c0,c5,c6,c7],0x1000000000000000),
([s9,F0,c0,c5,c6,c7],0x1000000000000000),
([a0,b36,c0,c5,c6,c7],0x1000000000000000),
([d1,c9,q1,c5,c6,c7],0x1000000000000000),
([d1,c9,q0,c5,c6,c7],0x1000000000000000),
([d1,c9,p9,c5,c6,c7],0x1000000000000000),
([T7,d1,d8,c5,c6,c7],0x1000000000000000),
([p8,d1,d8,c5,c6,c7],0x1000000000000000),
([d1,c9,N1,c5,c6,c7],0x1000000000000000),
([d1,N1,d8,c5,c6,c7],0x1000000000000000),
([L9,d0,a0,c0,c5,b0],0x1000000000000000),
([L9,c9,a0,c0,c5,b0],0x1000000000000000),
([L7,d0,a0,c0,c6,b0],0x1000000000000000),
([L7,c9,a0,c0,c6,b0],0x1000000000000000),
([d0,t8,a0,c5,c6,b0],0x1000000000000000),
([t8,F5,a0,c5,c6,b0],0x1000000000000000),
([t8,c9,a0,c5,c6,b0],0x1000000000000000),
([A4,c9,d7,c5,c6,b0],0x1000000000000000),
([d1,c9,q4,c5,c6,b0],0x1000000000000000),
([d4,c9,y4,c5,c6,b0],0x1000000000000000),
([d0,s8,c0,c5,c6,b0],0x1000000000000000),
([s8,c9,c0,c5,c6,b0],0x1000000000000000),
([b2I,a0,c0,c5,c6,b0],0x1000000000000000),
([s8,E9,c0,c5,c6,b0],0x1000000000000000),
([a0,b35,c0,c5,c6,b0],0x1000000000000000),
([d1,c9,o6,c5,c6,b0],0x1000000000000000),
([d1,c9,o0,c5,c6,b0],0x1000000000000000),
([d1,c9,N0,c5,c6,b0],0x1000000000000000),
([T6,d1,d8,c5,c6,b0],0x1000000000000000),
([p7,d1,d8,c5,c6,b0],0x1000000000000000),
([d1,N0,d8,c5,c6,b0],0x1000000000000000),
([t9,a0,b31,c5,c6,c8],0x1000000000000000),
([t9,a0,q4,c5,c6,c8],0x1000000000000000),
([t8,a0,b2Y,c5,c6,c8],0x1000000000000000),
([b2F,s9,c0,c5,c6,c8],0x1000000000000000),
([u4,s9,c0,c5,c6,c8],0x1000000000000000),
([b2B,s8,c0,c5,c6,c8],0x1000000000000000),
([s8,v8,c0,c5,c6,c8],0x1000000000000000),
([b2V,a0,c0,c5,c6,c8],0x1000000000000000),
([a0,b2C,c0,c5,c6,c8],0x1000000000000000),
([t8,a0,q1,c5,c6,c8],0x1000000000000000),
([L6,d0,a0,c0,c7,b0],0x1000000000000000),
([L6,c9,a0,c0,c7,b0],0x1000000000000000),
([d0,t7,a0,c5,c7,b0],0x1000000000000000),
([t7,F3,a0,c5,c7,b0],0x1000000000000000),
([t7,c9,a0,c5,c7,b0],0x1000000000000000),
([A3,c9,d6,c5,c7,b0],0x1000000000000000),
([d1,c9,q3,c5,c7,b0],0x1000000000000000),
([d1,c9,o9,c5,c7,b0],0x1000000000000000),
([d3,c9,y1,c5,c7,b0],0x1000000000000000),
([d0,s7,c0,c5,c7,b0],0x1000000000000000),
([s7,c9,c0,c5,c7,b0],0x1000000000000000),
([b2H,a0,c0,c5,c7,b0],0x1000000000000000),
([s7,E7,c0,c5,c7,b0],0x1000000000000000),
([a0,b34,c0,c5,c7,b0],0x1000000000000000),
([d1,c9,n9,c5,c7,b0],0x1000000000000000),
([d1,c9,M9,c5,c7,b0],0x1000000000000000),
([T5,d1,d8,c5,c7,b0],0x1000000000000000),
([p6,d1,d8,c5,c7,b0],0x1000000000000000),
([d1,M9,d8,c5,c7,b0],0x1000000000000000),
([d0,t0,a0,c6,c7,b0],0x1000000000000000),
([t0,F1,a0,c6,c7,b0],0x1000000000000000),
([t0,c9,a0,c6,c7,b0],0x1000000000000000),
([A1,c9,d5,c6,c7,b0],0x1000000000000000),
([d1,c9,q2,c6,c7,b0],0x1000000000000000),
([d1,c9,o8,c6,c7,b0],0x1000000000000000),
([d1,c9,o5,c6,c7,b0],0x1000000000000000),
([d2,c9,x8,c6,c7,b0],0x1000000000000000),
([d0,s6,c0,c6,c7,b0],0x1000000000000000),
([s6,c9,c0,c6,c7,b0],0x1000000000000000),
([b2G,a0,c0,c6,c7,b0],0x1000000000000000),
([s6,E5,c0,c6,c7,b0],0x1000000000000000),
([a0,b33,c0,c6,c7,b0],0x1000000000000000),
([d1,c9,M8,c6,c7,b0],0x1000000000000000),
([T4,d1,d8,c6,c7,b0],0x1000000000000000),
([p5,d1,d8,c6,c7,b0],0x1000000000000000),
([d1,M8,d8,c6,c7,b0],0x1000000000000000),
([e3,N6,c5,c6,c7,b0],0x1000000000000000),
([N6,d1,c5,c6,c7,b0],0x1000000000000000),
([N6,c0,c5,c6,c7,b0],0x1000000000000000),
([b32,c0,c5,c6,c7,b0],0x1000000000000000),
([d1,N2,c5,c6,c7,b0],0x1000000000000000),
([d1,N3,c5,c6,c7,b0],0x1000000000000000),
([d1,N4,c5,c6,c7,b0],0x1000000000000000),
([N6,d8,c5,c6,c7,b0],0x1000000000000000),
([d1,N5,c5,c6,c7,b0],0x1000000000000000),
([d1,a0V,c5,c6,c7,b0],0x1000000000000000),
([d1,d8,c5,c6,c7,b0],0x1000000000000000),
([q5,d8,c5,c6,c7,b0],0x1000000000000000),
([A1,d8,c5,c6,c7,b0],0x1000000000000000),
([A3,d8,c5,c6,c7,b0],0x1000000000000000),
([A4,d8,c5,c6,c7,b0],0x1000000000000000),
([j2,d8,c5,c6,c7,b0],0x1000000000000000),
([a0,d8,M5,c6,c7,b0],0x1000000000000000),
([a0,d8,E1,c6,c7,b0],0x1000000000000000),
([a0,d8,c5,M6,c7,b0],0x1000000000000000),
([a0,d8,D9,c6,c7,b0],0x1000000000000000),
([a0,d8,c5,c6,M7,b0],0x1000000000000000),
([d1,d8,u6,c6,c7,b0],0x1000000000000000),
([a0,d8,u6,c6,c7,b0],0x1000000000000000),
([a0,a1b,R9,c6,c7,b0],0x1000000000000000),
([a0,N2,g0,c6,c7,b0],0x1000000000000000),
([a0,d8,c5,E2,c7,b0],0x1000000000000000),
([a0,d8,c5,D7,c7,b0],0x1000000000000000),
([d1,d8,c5,u7,c7,b0],0x1000000000000000),
([a0,d8,c5,u7,c7,b0],0x1000000000000000),
([a0,a1c,c5,S0,c7,b0],0x1000000000000000),
([a0,d8,c5,c6,c7,M4],0x1000000000000000),
([a0,N3,c5,g4,c7,b0],0x1000000000000000),
([a0,d8,c5,c6,E0,b0],0x1000000000000000),
([a0,d8,c5,c6,D8,b0],0x1000000000000000),
([a0,d8,c5,c6,c7,M3],0x1000000000000000),
([d1,d8,c5,c6,u8,b0],0x1000000000000000),
([a0,d8,c5,c6,u8,b0],0x1000000000000000),
([a0,a1d,c5,c6,S1,b0],0x1000000000000000),
([a0,d8,c5,c6,c7,M2],0x1000000000000000),
([a0,N4,c5,c6,g5,b0],0x1000000000000000),
([d1,d8,c5,c6,c7,u5],0x1000000000000000),
([a0,d8,c5,c6,c7,u5],0x1000000000000000),
([a0,a1e,c5,c6,c7,S2],0x1000000000000000),
([a0,N5,c5,c6,c7,i6],0x1000000000000000),
([t9,a0,b30,c5,c7,c8],0x1000000000000000),
([t9,a0,q3,c5,c7,c8],0x1000000000000000),
([t7,a0,b2U,c5,c7,c8],0x1000000000000000),
([b2E,s9,c0,c5,c7,c8],0x1000000000000000),
([u3,s9,c0,c5,c7,c8],0x1000000000000000),
([b2w,s7,c0,c5,c7,c8],0x1000000000000000),
([s7,v5,c0,c5,c7,c8],0x1000000000000000),
([b2R,a0,c0,c5,c7,c8],0x1000000000000000),
([a0,b2y,c0,c5,c7,c8],0x1000000000000000),
([t7,a0,q0,c5,c7,c8],0x1000000000000000),
([t9,a0,b2Z,c6,c7,c8],0x1000000000000000),
([t9,a0,q2,c6,c7,c8],0x1000000000000000),
([t0,a0,b2P,c6,c7,c8],0x1000000000000000),
([b2D,s9,c0,c6,c7,c8],0x1000000000000000),
([u2,s9,c0,c6,c7,c8],0x1000000000000000),
([b2q,s6,c0,c6,c7,c8],0x1000000000000000),
([s6,v2,c0,c6,c7,c8],0x1000000000000000),
([b2M,a0,c0,c6,c7,c8],0x1000000000000000),
([a0,b2t,c0,c6,c7,c8],0x1000000000000000),
([t0,a0,p9,c6,c7,c8],0x1000000000000000),
([t8,a0,b2X,c5,b0,c8],0x1000000000000000),
([t8,a0,o9,c5,b0,c8],0x1000000000000000),
([t7,a0,b2T,c5,b0,c8],0x1000000000000000),
([b2A,s8,c0,c5,b0,c8],0x1000000000000000),
([v7,s8,c0,c5,b0,c8],0x1000000000000000),
([b2v,s7,c0,c5,b0,c8],0x1000000000000000),
([s7,v4,c0,c5,b0,c8],0x1000000000000000),
([b2Q,a0,c0,c5,b0,c8],0x1000000000000000),
([a0,b2x,c0,c5,b0,c8],0x1000000000000000),
([t7,a0,o6,c5,b0,c8],0x1000000000000000),
([t8,a0,b2W,c6,b0,c8],0x1000000000000000),
([t8,a0,o8,c6,b0,c8],0x1000000000000000),
([t0,a0,b2O,c6,b0,c8],0x1000000000000000),
([b2z,s8,c0,c6,b0,c8],0x1000000000000000),
([v6,s8,c0,c6,b0,c8],0x1000000000000000),
([b2p,s6,c0,c6,b0,c8],0x1000000000000000),
([s6,v1,c0,c6,b0,c8],0x1000000000000000),
([b2L,a0,c0,c6,b0,c8],0x1000000000000000),
([a0,b2s,c0,c6,b0,c8],0x1000000000000000),
([t0,a0,o0,c6,b0,c8],0x1000000000000000),
([t7,a0,b2S,c7,b0,c8],0x1000000000000000),
([t7,a0,o5,c7,b0,c8],0x1000000000000000),
([t0,a0,b2N,c7,b0,c8],0x1000000000000000),
([b2u,s7,c0,c7,b0,c8],0x1000000000000000),
([v3,s7,c0,c7,b0,c8],0x1000000000000000),
([b2o,s6,c0,c7,b0,c8],0x1000000000000000),
([s6,v0,c0,c7,b0,c8],0x1000000000000000),
([b2K,a0,c0,c7,b0,c8],0x1000000000000000),
([a0,b2r,c0,c7,b0,c8],0x1000000000000000),
([t0,a0,n9,c7,b0,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([j2,N5,c5,c6,c7],0x10000000000),
([A4,N4,c5,c6,b0],0x10000000000),
([A3,N3,c5,c7,b0],0x10000000000),
([A1,N2,c6,c7,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_C5x0:lv true b2_T b2_t 4 b2_D4 b2_D5 0:=lF (by decide +kernel)
theorem b2_C5x1:lv true b2_T b2_t 4 b2_D4 b2_D5 1:=lF (by decide +kernel)
theorem b2_C5x2:lv true b2_T b2_t 4 b2_D4 b2_D5 2:=lF (by decide +kernel)
theorem b2_C5x3:lv true b2_T b2_t 4 b2_D4 b2_D5 3:=lF (by decide +kernel)
theorem b2_C5x4:lv true b2_T b2_t 4 b2_D4 b2_D5 4:=lF (by decide +kernel)
theorem b2_C5x5:lv true b2_T b2_t 4 b2_D4 b2_D5 5:=lF (by decide +kernel)
theorem b2_C5x6:lv true b2_T b2_t 4 b2_D4 b2_D5 6:=lF (by decide +kernel)
theorem b2_C5x7:lv true b2_T b2_t 4 b2_D4 b2_D5 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  · exact b2_C5x2
  · exact b2_C5x3
  · exact b2_C5x4
  · exact b2_C5x5
  · exact b2_C5x6
  · exact b2_C5x7
  ))
theorem b2_C6x0:lv true b2_T b2_t 5 b2_D5 b2_D6 0:=lF (by decide +kernel)
theorem b2_C6x1:lv true b2_T b2_t 5 b2_D5 b2_D6 1:=lF (by decide +kernel)
theorem b2_C6x2:lv true b2_T b2_t 5 b2_D5 b2_D6 2:=lF (by decide +kernel)
theorem b2_C6x3:lv true b2_T b2_t 5 b2_D5 b2_D6 3:=lF (by decide +kernel)
theorem b2_C6x4:lv true b2_T b2_t 5 b2_D5 b2_D6 4:=lF (by decide +kernel)
theorem b2_C6x5:lv true b2_T b2_t 5 b2_D5 b2_D6 5:=lF (by decide +kernel)
theorem b2_C6x6:lv true b2_T b2_t 5 b2_D5 b2_D6 6:=lF (by decide +kernel)
theorem b2_C6x7:lv true b2_T b2_t 5 b2_D5 b2_D6 7:=lF (by decide +kernel)
theorem b2_C6x8:lv true b2_T b2_t 5 b2_D5 b2_D6 8:=lF (by decide +kernel)
theorem b2_C6x9:lv true b2_T b2_t 5 b2_D5 b2_D6 9:=lF (by decide +kernel)
theorem b2_C6x10:lv true b2_T b2_t 5 b2_D5 b2_D6 10:=lF (by decide +kernel)
theorem b2_C6x11:lv true b2_T b2_t 5 b2_D5 b2_D6 11:=lF (by decide +kernel)
theorem b2_C6x12:lv true b2_T b2_t 5 b2_D5 b2_D6 12:=lF (by decide +kernel)
theorem b2_C6x13:lv true b2_T b2_t 5 b2_D5 b2_D6 13:=lF (by decide +kernel)
theorem b2_C6x14:lv true b2_T b2_t 5 b2_D5 b2_D6 14:=lF (by decide +kernel)
theorem b2_C6x15:lv true b2_T b2_t 5 b2_D5 b2_D6 15:=lF (by decide +kernel)
theorem b2_C6x16:lv true b2_T b2_t 5 b2_D5 b2_D6 16:=lF (by decide +kernel)
theorem b2_C6x17:lv true b2_T b2_t 5 b2_D5 b2_D6 17:=lF (by decide +kernel)
theorem b2_C6x18:lv true b2_T b2_t 5 b2_D5 b2_D6 18:=lF (by decide +kernel)
theorem b2_C6x19:lv true b2_T b2_t 5 b2_D5 b2_D6 19:=lF (by decide +kernel)
theorem b2_C6x20:lv true b2_T b2_t 5 b2_D5 b2_D6 20:=lF (by decide +kernel)
theorem b2_C6x21:lv true b2_T b2_t 5 b2_D5 b2_D6 21:=lF (by decide +kernel)
theorem b2_C6x22:lv true b2_T b2_t 5 b2_D5 b2_D6 22:=lF (by decide +kernel)
theorem b2_C6x23:lv true b2_T b2_t 5 b2_D5 b2_D6 23:=lF (by decide +kernel)
theorem b2_C6x24:lv true b2_T b2_t 5 b2_D5 b2_D6 24:=lF (by decide +kernel)
theorem b2_C6x25:lv true b2_T b2_t 5 b2_D5 b2_D6 25:=lF (by decide +kernel)
theorem b2_C6x26:lv true b2_T b2_t 5 b2_D5 b2_D6 26:=lF (by decide +kernel)
theorem b2_C6x27:lv true b2_T b2_t 5 b2_D5 b2_D6 27:=lF (by decide +kernel)
theorem b2_C6x28:lv true b2_T b2_t 5 b2_D5 b2_D6 28:=lF (by decide +kernel)
theorem b2_C6x29:lv true b2_T b2_t 5 b2_D5 b2_D6 29:=lF (by decide +kernel)
theorem b2_C6x30:lv true b2_T b2_t 5 b2_D5 b2_D6 30:=lF (by decide +kernel)
theorem b2_C6x31:lv true b2_T b2_t 5 b2_D5 b2_D6 31:=lF (by decide +kernel)
theorem b2_C6x32:lv true b2_T b2_t 5 b2_D5 b2_D6 32:=lF (by decide +kernel)
theorem b2_C6x33:lv true b2_T b2_t 5 b2_D5 b2_D6 33:=lF (by decide +kernel)
theorem b2_C6x34:lv true b2_T b2_t 5 b2_D5 b2_D6 34:=lF (by decide +kernel)
theorem b2_C6x35:lv true b2_T b2_t 5 b2_D5 b2_D6 35:=lF (by decide +kernel)
theorem b2_C6x36:lv true b2_T b2_t 5 b2_D5 b2_D6 36:=lF (by decide +kernel)
theorem b2_C6x37:lv true b2_T b2_t 5 b2_D5 b2_D6 37:=lF (by decide +kernel)
theorem b2_C6x38:lv true b2_T b2_t 5 b2_D5 b2_D6 38:=lF (by decide +kernel)
theorem b2_C6x39:lv true b2_T b2_t 5 b2_D5 b2_D6 39:=lF (by decide +kernel)
theorem b2_C6x40:lv true b2_T b2_t 5 b2_D5 b2_D6 40:=lF (by decide +kernel)
theorem b2_C6x41:lv true b2_T b2_t 5 b2_D5 b2_D6 41:=lF (by decide +kernel)
theorem b2_C6x42:lv true b2_T b2_t 5 b2_D5 b2_D6 42:=lF (by decide +kernel)
theorem b2_C6x43:lv true b2_T b2_t 5 b2_D5 b2_D6 43:=lF (by decide +kernel)
theorem b2_C6x44:lv true b2_T b2_t 5 b2_D5 b2_D6 44:=lF (by decide +kernel)
theorem b2_C6x45:lv true b2_T b2_t 5 b2_D5 b2_D6 45:=lF (by decide +kernel)
theorem b2_C6x46:lv true b2_T b2_t 5 b2_D5 b2_D6 46:=lF (by decide +kernel)
theorem b2_C6x47:lv true b2_T b2_t 5 b2_D5 b2_D6 47:=lF (by decide +kernel)
theorem b2_C6x48:lv true b2_T b2_t 5 b2_D5 b2_D6 48:=lF (by decide +kernel)
theorem b2_C6x49:lv true b2_T b2_t 5 b2_D5 b2_D6 49:=lF (by decide +kernel)
theorem b2_C6x50:lv true b2_T b2_t 5 b2_D5 b2_D6 50:=lF (by decide +kernel)
theorem b2_C6x51:lv true b2_T b2_t 5 b2_D5 b2_D6 51:=lF (by decide +kernel)
theorem b2_C6x52:lv true b2_T b2_t 5 b2_D5 b2_D6 52:=lF (by decide +kernel)
theorem b2_C6x53:lv true b2_T b2_t 5 b2_D5 b2_D6 53:=lF (by decide +kernel)
theorem b2_C6x54:lv true b2_T b2_t 5 b2_D5 b2_D6 54:=lF (by decide +kernel)
theorem b2_C6x55:lv true b2_T b2_t 5 b2_D5 b2_D6 55:=lF (by decide +kernel)
theorem b2_C6x56:lv true b2_T b2_t 5 b2_D5 b2_D6 56:=lF (by decide +kernel)
theorem b2_C6x57:lv true b2_T b2_t 5 b2_D5 b2_D6 57:=lF (by decide +kernel)
theorem b2_C6x58:lv true b2_T b2_t 5 b2_D5 b2_D6 58:=lF (by decide +kernel)
theorem b2_C6x59:lv true b2_T b2_t 5 b2_D5 b2_D6 59:=lF (by decide +kernel)
theorem b2_C6x60:lv true b2_T b2_t 5 b2_D5 b2_D6 60:=lF (by decide +kernel)
theorem b2_C6x61:lv true b2_T b2_t 5 b2_D5 b2_D6 61:=lF (by decide +kernel)
theorem b2_C6x62:lv true b2_T b2_t 5 b2_D5 b2_D6 62:=lF (by decide +kernel)
theorem b2_C6x63:lv true b2_T b2_t 5 b2_D5 b2_D6 63:=lF (by decide +kernel)
theorem b2_C6x64:lv true b2_T b2_t 5 b2_D5 b2_D6 64:=lF (by decide +kernel)
theorem b2_C6x65:lv true b2_T b2_t 5 b2_D5 b2_D6 65:=lF (by decide +kernel)
theorem b2_C6x66:lv true b2_T b2_t 5 b2_D5 b2_D6 66:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 24 b2_D6 67 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  · exact b2_C6x1
  · exact b2_C6x2
  · exact b2_C6x3
  · exact b2_C6x4
  · exact b2_C6x5
  · exact b2_C6x6
  · exact b2_C6x7
  · exact b2_C6x8
  · exact b2_C6x9
  · exact b2_C6x10
  · exact b2_C6x11
  · exact b2_C6x12
  · exact b2_C6x13
  · exact b2_C6x14
  · exact b2_C6x15
  · exact b2_C6x16
  · exact b2_C6x17
  · exact b2_C6x18
  · exact b2_C6x19
  · exact b2_C6x20
  · exact b2_C6x21
  · exact b2_C6x22
  · exact b2_C6x23
  · exact b2_C6x24
  · exact b2_C6x25
  · exact b2_C6x26
  · exact b2_C6x27
  · exact b2_C6x28
  · exact b2_C6x29
  · exact b2_C6x30
  · exact b2_C6x31
  · exact b2_C6x32
  · exact b2_C6x33
  · exact b2_C6x34
  · exact b2_C6x35
  · exact b2_C6x36
  · exact b2_C6x37
  · exact b2_C6x38
  · exact b2_C6x39
  · exact b2_C6x40
  · exact b2_C6x41
  · exact b2_C6x42
  · exact b2_C6x43
  · exact b2_C6x44
  · exact b2_C6x45
  · exact b2_C6x46
  · exact b2_C6x47
  · exact b2_C6x48
  · exact b2_C6x49
  · exact b2_C6x50
  · exact b2_C6x51
  · exact b2_C6x52
  · exact b2_C6x53
  · exact b2_C6x54
  · exact b2_C6x55
  · exact b2_C6x56
  · exact b2_C6x57
  · exact b2_C6x58
  · exact b2_C6x59
  · exact b2_C6x60
  · exact b2_C6x61
  · exact b2_C6x62
  · exact b2_C6x63
  · exact b2_C6x64
  · exact b2_C6x65
  · exact b2_C6x66
  ))
theorem b2_C7x0:lv true b2_T b2_t 6 b2_D6 b2_D7 0:=lF (by decide +kernel)
theorem b2_C7x1:lv true b2_T b2_t 6 b2_D6 b2_D7 1:=lF (by decide +kernel)
theorem b2_C7x2:lv true b2_T b2_t 6 b2_D6 b2_D7 2:=lF (by decide +kernel)
theorem b2_C7x3:lv true b2_T b2_t 6 b2_D6 b2_D7 3:=lF (by decide +kernel)
theorem b2_C7x4:lv true b2_T b2_t 6 b2_D6 b2_D7 4:=lF (by decide +kernel)
theorem b2_C7x5:lv true b2_T b2_t 6 b2_D6 b2_D7 5:=lF (by decide +kernel)
theorem b2_C7x6:lv true b2_T b2_t 6 b2_D6 b2_D7 6:=lF (by decide +kernel)
theorem b2_C7x7:lv true b2_T b2_t 6 b2_D6 b2_D7 7:=lF (by decide +kernel)
theorem b2_C7x8:lv true b2_T b2_t 6 b2_D6 b2_D7 8:=lF (by decide +kernel)
theorem b2_C7x9:lv true b2_T b2_t 6 b2_D6 b2_D7 9:=lF (by decide +kernel)
theorem b2_C7x10:lv true b2_T b2_t 6 b2_D6 b2_D7 10:=lF (by decide +kernel)
theorem b2_C7x11:lv true b2_T b2_t 6 b2_D6 b2_D7 11:=lF (by decide +kernel)
theorem b2_C7x12:lv true b2_T b2_t 6 b2_D6 b2_D7 12:=lF (by decide +kernel)
theorem b2_C7x13:lv true b2_T b2_t 6 b2_D6 b2_D7 13:=lF (by decide +kernel)
theorem b2_C7x14:lv true b2_T b2_t 6 b2_D6 b2_D7 14:=lF (by decide +kernel)
theorem b2_C7x15:lv true b2_T b2_t 6 b2_D6 b2_D7 15:=lF (by decide +kernel)
theorem b2_C7x16:lv true b2_T b2_t 6 b2_D6 b2_D7 16:=lF (by decide +kernel)
theorem b2_C7x17:lv true b2_T b2_t 6 b2_D6 b2_D7 17:=lF (by decide +kernel)
theorem b2_C7x18:lv true b2_T b2_t 6 b2_D6 b2_D7 18:=lF (by decide +kernel)
theorem b2_C7x19:lv true b2_T b2_t 6 b2_D6 b2_D7 19:=lF (by decide +kernel)
theorem b2_C7x20:lv true b2_T b2_t 6 b2_D6 b2_D7 20:=lF (by decide +kernel)
theorem b2_C7x21:lv true b2_T b2_t 6 b2_D6 b2_D7 21:=lF (by decide +kernel)
theorem b2_C7x22:lv true b2_T b2_t 6 b2_D6 b2_D7 22:=lF (by decide +kernel)
theorem b2_C7x23:lv true b2_T b2_t 6 b2_D6 b2_D7 23:=lF (by decide +kernel)
theorem b2_C7x24:lv true b2_T b2_t 6 b2_D6 b2_D7 24:=lF (by decide +kernel)
theorem b2_C7x25:lv true b2_T b2_t 6 b2_D6 b2_D7 25:=lF (by decide +kernel)
theorem b2_C7x26:lv true b2_T b2_t 6 b2_D6 b2_D7 26:=lF (by decide +kernel)
theorem b2_C7x27:lv true b2_T b2_t 6 b2_D6 b2_D7 27:=lF (by decide +kernel)
theorem b2_C7x28:lv true b2_T b2_t 6 b2_D6 b2_D7 28:=lF (by decide +kernel)
theorem b2_C7x29:lv true b2_T b2_t 6 b2_D6 b2_D7 29:=lF (by decide +kernel)
theorem b2_C7x30:lv true b2_T b2_t 6 b2_D6 b2_D7 30:=lF (by decide +kernel)
theorem b2_C7x31:lv true b2_T b2_t 6 b2_D6 b2_D7 31:=lF (by decide +kernel)
theorem b2_C7x32:lv true b2_T b2_t 6 b2_D6 b2_D7 32:=lF (by decide +kernel)
theorem b2_C7x33:lv true b2_T b2_t 6 b2_D6 b2_D7 33:=lF (by decide +kernel)
theorem b2_C7x34:lv true b2_T b2_t 6 b2_D6 b2_D7 34:=lF (by decide +kernel)
theorem b2_C7x35:lv true b2_T b2_t 6 b2_D6 b2_D7 35:=lF (by decide +kernel)
theorem b2_C7x36:lv true b2_T b2_t 6 b2_D6 b2_D7 36:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 24 b2_D7 37 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  · exact b2_C7x1
  · exact b2_C7x2
  · exact b2_C7x3
  · exact b2_C7x4
  · exact b2_C7x5
  · exact b2_C7x6
  · exact b2_C7x7
  · exact b2_C7x8
  · exact b2_C7x9
  · exact b2_C7x10
  · exact b2_C7x11
  · exact b2_C7x12
  · exact b2_C7x13
  · exact b2_C7x14
  · exact b2_C7x15
  · exact b2_C7x16
  · exact b2_C7x17
  · exact b2_C7x18
  · exact b2_C7x19
  · exact b2_C7x20
  · exact b2_C7x21
  · exact b2_C7x22
  · exact b2_C7x23
  · exact b2_C7x24
  · exact b2_C7x25
  · exact b2_C7x26
  · exact b2_C7x27
  · exact b2_C7x28
  · exact b2_C7x29
  · exact b2_C7x30
  · exact b2_C7x31
  · exact b2_C7x32
  · exact b2_C7x33
  · exact b2_C7x34
  · exact b2_C7x35
  · exact b2_C7x36
  ))
theorem b2_C8x0:lv true b2_T b2_t 7 b2_D7 b2_D8 0:=lF (by decide +kernel)
theorem b2_C8x1:lv true b2_T b2_t 7 b2_D7 b2_D8 1:=lF (by decide +kernel)
theorem b2_C8x2:lv true b2_T b2_t 7 b2_D7 b2_D8 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I8 : LevelN true b2_T 8 b2_D8 := levelStep b2_B b2_W b2_I7 (chunks 24 b2_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C8x0
  · exact b2_C8x1
  · exact b2_C8x2
  ))
theorem b2_C9x0:lv true b2_T b2_t 8 b2_D8 b2_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I9 : LevelN true b2_T 9 b2_D9 := levelStep b2_B b2_W b2_I8 (chunks 24 b2_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C9x0
  ))
theorem b2_L : LowN true b2_R b2_T 10 := lowSearch b2_B b2_I9 (by decide +kernel)
def b3_T : Nat := 0xfffffffe80000000fffffffe80000000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,30,31),(1,29,31),(2,27,31),(3,23,31),(4,15,31),(5,1,33)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN false b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut false b3_Z),[],[(31,32,23,40,15,48),(40,23,32,31,15,33),(36,27,32,31,15,33),(48,15,32,31,23,33),(31,32,27,36,23,40),(31,32,27,36,15,48),(34,29,32,31,15,33),(33,30,32,31,15,34),(31,32,29,34,23,40),(31,32,29,34,27,36),(31,32,29,34,15,48),(31,32,30,33,23,40),(31,32,30,33,27,36),(31,32,30,33,29,34)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,18),(0,19),(0,10),(0,21),(0,11),(0,6)],0x5e800000000000005e800000000000000000000000000000000000000000000bfe8000000000000bfe8000000000000000000000000000000000000000002ffffe80000000002ffffe8000000000000000000000000000000000000000000005fe80000000000005fe8000000000000000000000000000000000000000000bfffe80000000000bfffe80000000000000000000000000000000000000000005fffe800000000005fffe80000000000000000000000000000000000000007ffffffe000000007ffffffe000000000000000000000000000000000000000000017ffe8000000000017ffe80000000000000000000000000000000000000000000017e800000000000017e80000000000000000000000000000000000000000000001680000000000000168000000000000000000000000000000000000000000000048000000000000004800000000000000000000000000000000000000000000002800000000000000280000000))
theorem b3_W : TabsP false b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [318,319,320,321,322,323,324,325,326,327,328,329,332]
def b3_P : List Nat := [330,331]
noncomputable def b3_D9 : List StD := ([
([a0,c0,c5,c6,c7,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D8 : List StD := ([
([d1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,c6,c7,b0],0x10100000000000000000000),
([a0,d7,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,e0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,c6,c7,b0],0x10200000000000000000000),
([a0,c0,f3,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,h7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,h9,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,g4,c7,b0],0x10100000000000000000000),
([a0,c0,c5,c6,f2,c7,b0],0x10200000000000000000000),
([a0,c0,c5,c6,i3,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,g5,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f4,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,f6,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i6],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,h8],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,i4],0x100000000002000010000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D7 : List StD := ([
([a0,c0,c5,c6,j5,b0],0x1000000000000000),
([a0,c0,c5,c6,k9,b0],0x1000000000000000),
([a0,c0,c5,c6,l8,b0],0x1000000000000000),
([a0,c0,c5,c6,m8,b0],0x1000000000000000),
([a0,c0,c5,j4,c7,b0],0x1000000000000000),
([a0,c0,c5,k8,c7,b0],0x1000000000000000),
([a0,c0,c5,l7,c7,b0],0x1000000000000000),
([a0,c0,c5,n7,c7,b0],0x1000000000000000),
([a0,c0,j3,c6,c7,b0],0x1000000000000000),
([a0,c0,k7,c6,c7,b0],0x1000000000000000),
([a0,c0,m7,c6,c7,b0],0x1000000000000000),
([a0,c0,n6,c6,c7,b0],0x1000000000000000),
([a0,j0,c5,c6,c7,b0],0x1000000000000000),
([a0,k1,c5,c6,c7,b0],0x1000000000000000),
([a0,k2,c5,c6,c7,b0],0x1000000000000000),
([a0,k3,c5,c6,c7,b0],0x1000000000000000),
([j2,c0,c5,c6,c7,b0],0x1000000000000000),
([j8,c0,c5,c6,c7,b0],0x1000000000000000),
([j9,c0,c5,c6,c7,b0],0x1000000000000000),
([k0,c0,c5,c6,c7,b0],0x1000000000000000),
([d1,e4,c5,c6,c7,b0],0x1000000000000000),
([a0,j6,c5,c6,c7,b0],0x1000000000000000),
([c0,j7,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,i7,c6,c7,b0],0x1000000000000000),
([d2,c0,f7,c6,c7,b0],0x1000000000000000),
([c0,c5,l0,c6,c7,b0],0x1000000000000000),
([a0,d5,g0,c6,c7,b0],0x1000000000000000),
([a0,c0,k4,c6,c7,b0],0x1000000000000000),
([a0,c5,l4,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,i8,c7,b0],0x1000000000000000),
([d3,c0,c5,f8,c7,b0],0x1000000000000000),
([c0,c5,c6,l9,c7,b0],0x1000000000000000),
([a0,c0,c5,k5,c7,b0],0x1000000000000000),
([a0,d6,c5,g4,c7,b0],0x10100000000000000),
([a0,c5,c6,m0,c7,b0],0x1000000000000000),
([a0,c0,e9,f2,c7,b0],0x10200000000000000),
([a0,c0,c5,l5,c7,b0],0x1000000000000000),
([a0,c0,c6,m5,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,i9,b0],0x1000000000000000),
([d4,c0,c5,c6,f9,b0],0x1000000000000000),
([c0,c5,c6,c7,m9,b0],0x1000000000000000),
([a0,c0,c5,c6,k6,b0],0x1000000000000000),
([a0,d7,c5,c6,g5,b0],0x1000000000000000),
([a0,c5,c6,c7,n0,b0],0x1000000000000000),
([a0,c0,c5,c6,l6,b0],0x1000000000000000),
([a0,c0,f3,c6,f4,b0],0x1000000000000000),
([a0,c0,c6,c7,n4,b0],0x1000000000000000),
([a0,c0,c5,f5,f6,b0],0x1000000000000000),
([a0,c0,c5,c6,m6,b0],0x1000000000000000),
([a0,c0,c5,c7,n5,b0],0x1000000000000000),
([d4,a0,c0,c5,c6,i3,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,i3,b0],0x1000000000000000000000),
([a0,c0,f3,c5,c6,i3,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,i3,b0],0x1000000000000000000000),
([d3,a0,c0,c5,h9,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,h9,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,h9,c7,b0],0x1000000000000000000000),
([d2,a0,c0,h7,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c0,h7,c6,c7,b0],0x1000000000000000000000),
([d1,a0,e0,c5,c6,c7,b0],0x1000000000000000000000),
([C4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([C5,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d1,d9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([C6,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([X7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([C7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d2,d9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([C8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([X8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d3,d9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([D1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([Y3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([d4,d9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([T1,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([Y7,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([A4,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([T2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([T3,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j2,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j8,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([j9,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([k0,a0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,z9,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d5,e0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,A0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,S4,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,x8,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d6,e0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,A2,c0,c5,c6,c7,b0],0x10000000000010000000000),
([a0,S6,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,y1,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d7,e0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a0B,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,S8,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,y4,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a0E,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,a0L,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,j0,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,k1,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,k2,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,k3,c0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,p0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,S3,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,Q6,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,p3,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,S5,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,R0,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,p4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,S7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,R4,c5,c6,c7,b0],0x1000000000000000000000),
([d9,a0,j6,c5,c6,c7,b0],0x1000000000000000000000),
([d1,a0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d5,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d6,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,n8,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,j7,c5,c6,c7,b0],0x1000000000000000000000),
([e0,c0,j7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,j6,c5,c6,c7,b0],0x1000000000000000000000),
([a0,d7,e4,c5,c6,c7,b0],0x1000000000000000000000),
([d1,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([d2,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([d3,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([d4,c0,e4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e9,h7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,D6,c5,c6,c7,b0],0x10000000200000000000000),
([a0,c0,a0A,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,D2,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,b3i,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,f3,h7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,a0D,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,D4,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,b3n,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,b3D,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,j3,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,k7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,m7,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,n6,c5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,u6,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,C9,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3q,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,x9,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,D0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3v,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,y2,c6,c7,b0],0x1000000000000000000000),
([d9,a0,c0,i7,c6,c7,b0],0x1000000000000000000000),
([d2,a0,c0,f7,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c0,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e9,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,z5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,l0,c6,c7,b0],0x1000000000000000000000),
([c0,h7,c5,l0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,f3,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,i7,c6,c7,b0],0x1000000000000000000000),
([d1,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([d2,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([d3,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([d4,c0,c5,f7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3d,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3r,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3g,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3e,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3w,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3l,c6,c7,b0],0x1000000000000000000000),
([a0,e0,c0,k4,c6,c7,b0],0x1000000000000000000000),
([d2,a0,c0,g0,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c0,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,e9,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a1o,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,l4,c6,c7,b0],0x1000000000000000000000),
([a0,h7,c5,l4,c6,c7,b0],0x1000000000000000000000),
([a0,c0,f3,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,k4,c6,c7,b0],0x1000000000000000000000),
([d1,a0,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,d5,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,d6,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,d7,c5,g0,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,h9,c7,b0],0x1000000000000000000000),
([a0,c0,c5,J7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,a0K,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,D5,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3o,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,b3y,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,j4,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,k8,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,l7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,n7,c6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,u7,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,x6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,D3,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3A,c7,b0],0x1000000000000000000000),
([d9,a0,c0,c5,i8,c7,b0],0x1000000000000000000000),
([d3,a0,c0,c5,f8,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,f8,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,y3,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,z6,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,l9,c7,b0],0x1000000000000000000000),
([c0,c5,h9,c6,l9,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,i8,c7,b0],0x1000000000000000000000),
([d1,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([d2,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([d3,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([d4,c0,c5,c6,f8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3b,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3j,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3B,c7,b0],0x1000000000000000000000),
([a0,e0,c0,c5,k5,c7,b0],0x1000000000000000000000),
([d3,a0,c0,c5,g4,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,g4,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,g4,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3m,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a1q,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,m0,c7,b0],0x1000000000000000000000),
([a0,c5,h9,c6,m0,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,g4,c7,b0],0x10000100000000000000000),
([a0,c0,c5,c6,k5,c7,b0],0x1000000000000000000000),
([d1,a0,c5,c6,g4,c7,b0],0x1000000000000000000000),
([a0,d5,c5,c6,g4,c7,b0],0x1000000000000000000000),
([a0,d6,c5,c6,g4,c7,b0],0x1000000000000000000000),
([a0,d7,c5,c6,g4,c7,b0],0x10000000000010000000000),
([a0,c0,c5,c6,J8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3t,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3C,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,b3x,c7,b0],0x1000000000000000000000),
([a0,c0,h7,c5,l5,c7,b0],0x1000000000000000000000),
([d3,a0,c0,c5,f2,c7,b0],0x1000000000000000000000),
([a0,d6,c0,c5,f2,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c5,f2,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,a1u,c7,b0],0x1000000000000000000000),
([a0,c0,c5,f5,f2,c7,b0],0x10000200000000000000000),
([a0,c0,c5,c6,m5,c7,b0],0x1000000000000000000000),
([a0,c0,h9,c6,m5,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,l5,c7,b0],0x1000000000000000000000),
([d2,a0,c0,c6,f2,c7,b0],0x1000000000000000000000),
([a0,d5,c0,c6,f2,c7,b0],0x1000000000000000000000),
([a0,c0,e9,c6,f2,c7,b0],0x1000000000000000000000),
([a0,c0,f3,c6,f2,c7,b0],0x10000000200000000000000),
([a0,c0,c5,c6,K0,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,K3,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,j5,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,k9,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,l8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,m8,c7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,u8,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,x7,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,y0,b0],0x1000000000000000000000),
([d9,a0,c0,c5,c6,i9,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,f9,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,f9,b0],0x1000000000000000000000),
([a0,c0,f3,c5,c6,f9,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,f9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,z8,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,m9,b0],0x1000000000000000000000),
([c0,c5,c6,i3,c7,m9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,i9,b0],0x1000000000000000000000),
([d1,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([d2,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([d3,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([d4,c0,c5,c6,c7,f9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b3c,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b3h,b0],0x1000000000000000000000),
([a0,e0,c0,c5,c6,k6,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,g5,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,g5,b0],0x1000000000000000000000),
([a0,c0,f3,c5,c6,g5,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,g5,b0],0x10000100000000000000000),
([a0,c0,c5,c6,c7,a1s,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,n0,b0],0x1000000000000000000000),
([a0,c5,c6,i3,c7,n0,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,k6,b0],0x1000000000000000000000),
([d1,a0,c5,c6,c7,g5,b0],0x1000000000000000000000),
([a0,d5,c5,c6,c7,g5,b0],0x1000000000000000000000),
([a0,d6,c5,c6,c7,g5,b0],0x10010000000000000000000),
([a0,d7,c5,c6,c7,g5,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,J9,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b3s,b0],0x1000000000000000000000),
([a0,c0,h7,c5,c6,l6,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,f4,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,f4,b0],0x1000000000000000000000),
([a0,c0,f3,c5,c6,f4,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,f4,b0],0x10000200000000000000000),
([a0,c0,c5,c6,c7,a1w,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,n4,b0],0x1000000000000000000000),
([a0,c0,c6,i3,c7,n4,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,l6,b0],0x1000000000000000000000),
([d2,a0,c0,c6,c7,f4,b0],0x1000000000000000000000),
([a0,d5,c0,c6,c7,f4,b0],0x1000000000000000000000),
([a0,c0,e9,c6,c7,f4,b0],0x10020000000000000000000),
([a0,c0,f3,c6,c7,f4,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,K1,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,K4,b0],0x1000000000000000000000),
([d4,a0,c0,c5,c6,f6,b0],0x1000000000000000000000),
([a0,d7,c0,c5,c6,f6,b0],0x10000000000010000000000),
([a0,c0,f3,c5,c6,f6,b0],0x10000000200000000000000),
([a0,c0,c5,h9,c6,m6,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c6,f6,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,a1y,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,n5,b0],0x1000000000000000000000),
([a0,c0,c5,i3,c7,n5,b0],0x1000000000000000000000),
([d3,a0,c0,c5,c7,f6,b0],0x1000000000000000000000),
([a0,d6,c0,c5,c7,f6,b0],0x10010000000000000000000),
([a0,c0,e9,c5,c7,f6,b0],0x10020000000000000000000),
([a0,c0,c5,c6,c7,m6,b0],0x1000000000000000000000),
([a0,c0,c5,f5,c7,f6,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,K2,b0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,K5,b0],0x10010000000000000000000),
([a0,c0,c5,c6,c7,K6,b0],0x10020000000000000000000),
([a0,c0,c5,c6,c7,b0,u5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,w5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,w6],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,w7],0x1000000000000000000000),
([a0,c0,c5,c6,j5,b0,i5],0x1000000000000000000000),
([a0,c0,c5,j4,c7,b0,i5],0x1000000000000000000000),
([a0,c0,j3,c6,c7,b0,i5],0x1000000000000000000000),
([a0,j0,c5,c6,c7,b0,i5],0x1000000000000000000000),
([d9,c0,c5,c6,c7,b0,i5],0x1000000000000000000000),
([c0,e4,c5,c6,c7,b0,i5],0x1000000000000000000000),
([c0,c5,f7,c6,c7,b0,i5],0x1000000000000000000000),
([c0,c5,c6,f8,c7,b0,i5],0x1000000000000000000000),
([c0,c5,c6,c7,f9,b0,i5],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1n],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1p],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1r],0x100000010000000010000000),
([a0,c0,c5,c6,k9,b0,i6],0x1000000000000000000000),
([a0,c0,c5,k8,c7,b0,i6],0x1000000000000000000000),
([a0,c0,k7,c6,c7,b0,i6],0x1000000000000000000000),
([a0,e0,c5,c6,c7,b0,i6],0x1000000000000000000000),
([j2,c0,c5,c6,c7,b0,i6],0x1000000000000000000000),
([a0,e4,c5,c6,c7,b0,i6],0x1000000000000000000000),
([a0,c5,g0,c6,c7,b0,i6],0x1000000000000000000000),
([a0,c5,c6,g4,c7,b0,i6],0x1000000000000000000000),
([a0,c5,c6,c7,g5,b0,i6],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b37],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1t],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1v],0x100000020000200000000000),
([a0,c0,c5,c6,l8,b0,h8],0x1000000000000000000000),
([a0,c0,c5,l7,c7,b0,h8],0x1000000000000000000000),
([a0,c0,h7,c6,c7,b0,h8],0x1000000000000000000000),
([a0,k1,c5,c6,c7,b0,h8],0x1000000000000000000000),
([j8,c0,c5,c6,c7,b0,h8],0x1000000000000000000000),
([a0,c0,f7,c6,c7,b0,h8],0x1000000000000000000000),
([a0,c0,g0,c6,c7,b0,h8],0x1000000000000000000000),
([a0,c0,c6,f2,c7,b0,h8],0x1000000000000000000000),
([a0,c0,c6,c7,f4,b0,h8],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b38],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3f],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,a1x],0x10000000002020001010000000),
([a0,c0,c5,c6,m8,b0,i0],0x1000000000000000000000),
([a0,c0,c5,h9,c7,b0,i0],0x1000000000000000000000),
([a0,c0,m7,c6,c7,b0,i0],0x1000000000000000000000),
([a0,k2,c5,c6,c7,b0,i0],0x1000000000000000000000),
([j9,c0,c5,c6,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,f8,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,g4,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,f2,c7,b0,i0],0x1000000000000000000000),
([a0,c0,c5,c7,f6,b0,i0],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b39],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3k],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3u],0x1000000000000000000000),
([a0,c0,c5,c6,i3,b0,i4],0x1000000000000000000000),
([a0,c0,c5,n7,c7,b0,i4],0x1000000000000000000000),
([a0,c0,n6,c6,c7,b0,i4],0x1000000000000000000000),
([a0,k3,c5,c6,c7,b0,i4],0x1000000000000000000000),
([k0,c0,c5,c6,c7,b0,i4],0x1000000000000000000000),
([a0,c0,c5,c6,f9,b0,i4],0x1000000000000000000000),
([a0,c0,c5,c6,g5,b0,i4],0x100000010000000010000000),
([a0,c0,c5,c6,f4,b0,i4],0x100000020000200000000000),
([a0,c0,c5,c6,f6,b0,i4],0x10000000002020001010000000),
([a0,c0,c5,c6,c7,b0,b3a],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3p],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3z],0x1000000000000000000000),
([a0,c0,c5,c6,c7,b0,b3E],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([a0,c0,c5,n7,i3,b0],0x1000000000000000),
([a0,c0,n6,c6,i3,b0],0x1000000000000000),
([a0,k3,c5,c6,i3,b0],0x1000000000000000),
([k0,c0,c5,c6,i3,b0],0x1000000000000000),
([a0,c0,c5,c6,a1B,b0],0x1000000000000000),
([a0,c0,c5,c6,a1H,b0],0x1000000000000000),
([a0,c0,c5,c6,a1N,b0],0x1000000000000000),
([a0,c0,c5,j4,j5,b0],0x1000000000000000),
([a0,c0,j3,c6,j5,b0],0x1000000000000000),
([a0,j0,c5,c6,j5,b0],0x1000000000000000),
([d9,c0,c5,c6,j5,b0],0x1000000000000000),
([a0,c0,c5,c6,j5,b0],0x1000000000000000),
([c0,e4,c5,c6,j5,b0],0x1000000000000000),
([c0,c5,f7,c6,j5,b0],0x1000000000000000),
([a0,c0,c5,c6,a1Z,b0],0x1000000000000000),
([a0,c0,c5,c6,a25,b0],0x1000000000000000),
([a0,c0,c5,k8,k9,b0],0x1000000000000000),
([a0,c0,k7,c6,k9,b0],0x1000000000000000),
([a0,e0,c5,c6,k9,b0],0x1000000000000000),
([j2,c0,c5,c6,k9,b0],0x1000000000000000),
([a0,c0,c5,c6,k9,b0],0x1000000000000000),
([a0,e4,c5,c6,k9,b0],0x1000000000000000),
([a0,c5,g0,c6,k9,b0],0x1000000000000000),
([a0,c0,c5,c6,b3K,b0],0x1000000000000000),
([a0,c0,c5,c6,a2h,b0],0x1000000000000000),
([a0,c0,c5,l7,l8,b0],0x1000000000000000),
([a0,c0,h7,c6,l8,b0],0x1000000000000000),
([a0,k1,c5,c6,l8,b0],0x1000000000000000),
([j8,c0,c5,c6,l8,b0],0x1000000000000000),
([a0,c0,c5,c6,l8,b0],0x1000000000000000),
([a0,c0,f7,c6,l8,b0],0x1000000000000000),
([a0,c0,g0,c6,l8,b0],0x1000000000000000),
([a0,c0,c5,c6,b3Q,b0],0x1000000000000000),
([a0,c0,c5,c6,b48,b0],0x1000000000000000),
([a0,c0,c5,h9,m8,b0],0x1000000000000000),
([a0,c0,m7,c6,m8,b0],0x1000000000000000),
([a0,k2,c5,c6,m8,b0],0x1000000000000000),
([j9,c0,c5,c6,m8,b0],0x1000000000000000),
([a0,c0,c5,c6,m8,b0],0x1000000000000000),
([a0,c0,c5,c6,b3W,b0],0x1000000000000000),
([a0,c0,c5,c6,b4e,b0],0x1000000000000000),
([a0,c0,c5,c6,b4q,b0],0x1000000000000000),
([a0,c0,m7,h9,c7,b0],0x1000000000000000),
([a0,k2,c5,h9,c7,b0],0x1000000000000000),
([j9,c0,c5,h9,c7,b0],0x1000000000000000),
([a0,c0,c5,a1A,c7,b0],0x1000000000000000),
([a0,c0,c5,a1G,c7,b0],0x1000000000000000),
([a0,c0,c5,a1T,c7,b0],0x1000000000000000),
([a0,c0,j3,j4,c7,b0],0x1000000000000000),
([a0,j0,c5,j4,c7,b0],0x1000000000000000),
([d9,c0,c5,j4,c7,b0],0x1000000000000000),
([a0,c0,c5,j4,c7,b0],0x1000000000000000),
([c0,e4,c5,j4,c7,b0],0x1000000000000000),
([a0,c0,c5,a1Y,c7,b0],0x1000000000000000),
([a0,c0,c5,a2b,c7,b0],0x1000000000000000),
([a0,c0,k7,k8,c7,b0],0x1000000000000000),
([a0,e0,c5,k8,c7,b0],0x1000000000000000),
([j2,c0,c5,k8,c7,b0],0x1000000000000000),
([a0,c0,c5,k8,c7,b0],0x1000000000000000),
([a0,e4,c5,k8,c7,b0],0x1000000000000000),
([a0,c0,c5,b3J,c7,b0],0x1000000000000000),
([a0,c0,c5,a2n,c7,b0],0x1000000000000000),
([a0,c0,h7,l7,c7,b0],0x1000000000000000),
([a0,k1,c5,l7,c7,b0],0x1000000000000000),
([j8,c0,c5,l7,c7,b0],0x1000000000000000),
([a0,c0,c5,l7,c7,b0],0x1000000000000000),
([a0,c0,c5,b3P,c7,b0],0x1000000000000000),
([a0,c0,c5,b47,c7,b0],0x1000000000000000),
([a0,c0,n6,n7,c7,b0],0x1000000000000000),
([a0,k3,c5,n7,c7,b0],0x1000000000000000),
([k0,c0,c5,n7,c7,b0],0x1000000000000000),
([a0,c0,c5,n7,c7,b0],0x1000000000000000),
([a0,c0,c5,b42,c7,b0],0x1000000000000000),
([a0,c0,c5,b4k,c7,b0],0x1000000000000000),
([a0,k1,h7,c6,c7,b0],0x1000000000000000),
([j8,c0,h7,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,b4w,c7,b0],0x1000000000000000),
([a0,c0,a1z,c6,c7,b0],0x1000000000000000),
([a0,c0,a1M,c6,c7,b0],0x1000000000000000),
([a0,c0,a1S,c6,c7,b0],0x1000000000000000),
([a0,j0,j3,c6,c7,b0],0x1000000000000000),
([d9,c0,j3,c6,c7,b0],0x1000000000000000),
([a0,c0,j3,c6,c7,b0],0x1000000000000000),
([a0,c0,a24,c6,c7,b0],0x1000000000000000),
([a0,c0,a2a,c6,c7,b0],0x1000000000000000),
([a0,e0,k7,c6,c7,b0],0x1000000000000000),
([j2,c0,k7,c6,c7,b0],0x1000000000000000),
([a0,c0,k7,c6,c7,b0],0x1000000000000000),
([a0,c0,b3I,c6,c7,b0],0x1000000000000000),
([a0,c0,a2t,c6,c7,b0],0x1000000000000000),
([a0,k2,m7,c6,c7,b0],0x1000000000000000),
([j9,c0,m7,c6,c7,b0],0x1000000000000000),
([a0,c0,m7,c6,c7,b0],0x1000000000000000),
([a0,c0,b3V,c6,c7,b0],0x1000000000000000),
([a0,c0,b4d,c6,c7,b0],0x1000000000000000),
([a0,k3,n6,c6,c7,b0],0x1000000000000000),
([k0,c0,n6,c6,c7,b0],0x1000000000000000),
([a0,c0,n6,c6,c7,b0],0x1000000000000000),
([a0,c0,b41,c6,c7,b0],0x1000000000000000),
([a0,c0,b4j,c6,c7,b0],0x1000000000000000),
([j2,e0,c5,c6,c7,b0],0x1000000000000000),
([a0,a1F,c5,c6,c7,b0],0x1000000000000000),
([a0,a1L,c5,c6,c7,b0],0x1000000000000000),
([a0,a1R,c5,c6,c7,b0],0x1000000000000000),
([d9,j0,c5,c6,c7,b0],0x1000000000000000),
([a0,j0,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,b4C,c6,c7,b0],0x1000000000000000),
([a0,a2g,c5,c6,c7,b0],0x1000000000000000),
([a0,a2m,c5,c6,c7,b0],0x1000000000000000),
([j8,k1,c5,c6,c7,b0],0x1000000000000000),
([a0,k1,c5,c6,c7,b0],0x1000000000000000),
([a0,b3O,c5,c6,c7,b0],0x1000000000000000),
([a0,a2s,c5,c6,c7,b0],0x1000000000000000),
([j9,k2,c5,c6,c7,b0],0x1000000000000000),
([a0,k2,c5,c6,c7,b0],0x1000000000000000),
([a0,b3U,c5,c6,c7,b0],0x1000000000000000),
([a0,b4p,c5,c6,c7,b0],0x1000000000000000),
([k0,k3,c5,c6,c7,b0],0x1000000000000000),
([a0,k3,c5,c6,c7,b0],0x1000000000000000),
([a0,b40,c5,c6,c7,b0],0x1000000000000000),
([a0,b4v,c5,c6,c7,b0],0x1000000000000000),
([a1X,c0,c5,c6,c7,b0],0x1000000000000000),
([a23,c0,c5,c6,c7,b0],0x1000000000000000),
([a29,c0,c5,c6,c7,b0],0x1000000000000000),
([j2,c0,c5,c6,c7,b0],0x1000000000000000),
([a0,b4B,c5,c6,c7,b0],0x1000000000000000),
([a2f,c0,c5,c6,c7,b0],0x1000000000000000),
([a2l,c0,c5,c6,c7,b0],0x1000000000000000),
([j8,c0,c5,c6,c7,b0],0x1000000000000000),
([b46,c0,c5,c6,c7,b0],0x1000000000000000),
([a2r,c0,c5,c6,c7,b0],0x1000000000000000),
([j9,c0,c5,c6,c7,b0],0x1000000000000000),
([b4c,c0,c5,c6,c7,b0],0x1000000000000000),
([b4o,c0,c5,c6,c7,b0],0x1000000000000000),
([k0,c0,c5,c6,c7,b0],0x1000000000000000),
([b4i,c0,c5,c6,c7,b0],0x1000000000000000),
([b4u,c0,c5,c6,c7,b0],0x1000000000000000),
([b4A,c0,c5,c6,c7,b0],0x1000000000000000),
([c0,b43,c5,c6,c7,b0],0x1000000000000000),
([a0,b3L,c5,c6,c7,b0],0x1000000000000000),
([c0,b49,c5,c6,c7,b0],0x1000000000000000),
([a0,b3R,c5,c6,c7,b0],0x1000000000000000),
([c0,e4,j3,c6,c7,b0],0x1000000000000000),
([a0,e4,k7,c6,c7,b0],0x1000000000000000),
([c0,b4f,c5,c6,c7,b0],0x1000000000000000),
([a0,b3X,c5,c6,c7,b0],0x1000000000000000),
([C4,e4,c5,c6,c7,b0],0x1000000000000000),
([C5,e4,c5,c6,c7,b0],0x1000000000000000),
([d1,n8,c5,c6,c7,b0],0x1000000000000000),
([d1,j7,c5,c6,c7,b0],0x1000000000000000),
([d1,j6,c5,c6,c7,b0],0x1000000000000000),
([C6,e4,c5,c6,c7,b0],0x1000000000000000),
([d2,j6,c5,c6,c7,b0],0x1000000000000000),
([d3,j6,c5,c6,c7,b0],0x1000000000000000),
([d4,j6,c5,c6,c7,b0],0x1000000000000000),
([j2,j6,c5,c6,c7,b0],0x1000000000000000),
([a0,j6,c5,c6,c7,b0],0x1000000000000000),
([j2,e4,c5,c6,c7,b0],0x1000000000000000),
([d5,j7,c5,c6,c7,b0],0x1000000000000000),
([d6,j7,c5,c6,c7,b0],0x1000000000000000),
([d7,j7,c5,c6,c7,b0],0x1000000000000000),
([j0,j7,c5,c6,c7,b0],0x1000000000000000),
([c0,j7,c5,c6,c7,b0],0x1000000000000000),
([j0,e4,c5,c6,c7,b0],0x1000000000000000),
([a0,c0,b3F,c6,c7,b0],0x1000000000000000),
([c0,c5,b4l,c6,c7,b0],0x1000000000000000),
([a0,c0,b3S,c6,c7,b0],0x1000000000000000),
([c0,c5,f7,j4,c7,b0],0x1000000000000000),
([a0,c0,f7,l7,c7,b0],0x1000000000000000),
([c0,c5,b4r,c6,c7,b0],0x1000000000000000),
([a0,c0,b3Y,c6,c7,b0],0x1000000000000000),
([d2,c0,z5,c6,c7,b0],0x1000000000000000),
([d2,c0,l0,c6,c7,b0],0x1000000000000000),
([d5,c0,l0,c6,c7,b0],0x1000000000000000),
([d1,c0,i7,c6,c7,b0],0x1000000000000000),
([d2,c0,i7,c6,c7,b0],0x1000000000000000),
([d3,c0,i7,c6,c7,b0],0x1000000000000000),
([d4,c0,i7,c6,c7,b0],0x1000000000000000),
([j8,c0,i7,c6,c7,b0],0x1000000000000000),
([a0,c0,i7,c6,c7,b0],0x1000000000000000),
([C4,c0,f7,c6,c7,b0],0x1000000000000000),
([C7,c0,f7,c6,c7,b0],0x1000000000000000),
([C8,c0,f7,c6,c7,b0],0x1000000000000000),
([a0,k1,f7,c6,c7,b0],0x1000000000000000),
([j8,c0,f7,c6,c7,b0],0x1000000000000000),
([a0,j6,i7,c6,c7,b0],0x1000000000000000),
([c0,e9,l0,c6,c7,b0],0x1000000000000000),
([c0,f3,l0,c6,c7,b0],0x1000000000000000),
([c0,j3,l0,c6,c7,b0],0x1000000000000000),
([c0,c5,l0,c6,c7,b0],0x1000000000000000),
([c0,j3,f7,c6,c7,b0],0x1000000000000000),
([j0,c5,f7,c6,c7,b0],0x1000000000000000),
([a0,c5,b4m,c6,c7,b0],0x1000000000000000),
([a0,c0,b4a,c6,c7,b0],0x1000000000000000),
([a0,c5,g0,k8,c7,b0],0x1000000000000000),
([a0,c0,g0,l7,c7,b0],0x1000000000000000),
([a0,c5,b4s,c6,c7,b0],0x1000000000000000),
([a0,c0,b4g,c6,c7,b0],0x1000000000000000),
([d2,a0,l4,c6,c7,b0],0x1000000000000000),
([d1,a0,k4,c6,c7,b0],0x1000000000000000),
([C4,a0,g0,c6,c7,b0],0x1000000000000000),
([a0,z9,g0,c6,c7,b0],0x1000000000000000),
([a0,d5,a1o,c6,c7,b0],0x1000000000000000),
([a0,d5,l4,c6,c7,b0],0x1000000000000000),
([a0,A0,g0,c6,c7,b0],0x1000000000000000),
([a0,d5,k4,c6,c7,b0],0x1000000000000000),
([a0,d6,k4,c6,c7,b0],0x1000000000000000),
([a0,d7,k4,c6,c7,b0],0x1000000000000000),
([a0,k1,k4,c6,c7,b0],0x1000000000000000),
([a0,c0,k4,c6,c7,b0],0x1000000000000000),
([a0,k1,g0,c6,c7,b0],0x1000000000000000),
([j8,c0,g0,c6,c7,b0],0x1000000000000000),
([c0,j7,k4,c6,c7,b0],0x1000000000000000),
([a0,e9,l4,c6,c7,b0],0x1000000000000000),
([a0,f3,l4,c6,c7,b0],0x1000000000000000),
([a0,k7,l4,c6,c7,b0],0x1000000000000000),
([a0,c5,l4,c6,c7,b0],0x1000000000000000),
([a0,k7,g0,c6,c7,b0],0x1000000000000000),
([j2,c5,g0,c6,c7,b0],0x1000000000000000),
([c5,l0,l4,c6,c7,b0],0x1000000000000000),
([a0,d5,J7,c6,c7,b0],0x1000000000000000),
([a0,c0,a1C,c6,c7,b0],0x1000000000000000),
([d2,c0,J7,c6,c7,b0],0x1000000000000000),
([c0,c5,a20,c6,c7,b0],0x1000000000000000),
([a0,c5,a1I,c6,c7,b0],0x1000000000000000),
([d1,c5,J7,c6,c7,b0],0x1000000000000000),
([a0,c0,c5,b3G,c7,b0],0x1000000000000000),
([a0,c0,c5,b3M,c7,b0],0x1000000000000000),
([c0,c5,c6,f8,j5,b0],0x1000000000000000),
([c0,c5,c6,b4x,c7,b0],0x1000000000000000),
([a0,c0,c5,f8,m8,b0],0x1000000000000000),
([a0,c0,c5,b3Z,c7,b0],0x1000000000000000),
([d3,c0,c5,z6,c7,b0],0x1000000000000000),
([d3,c0,c5,l9,c7,b0],0x1000000000000000),
([d6,c0,c5,l9,c7,b0],0x1000000000000000),
([c0,e9,c5,l9,c7,b0],0x1000000000000000),
([d1,c0,c5,i8,c7,b0],0x1000000000000000),
([d2,c0,c5,i8,c7,b0],0x1000000000000000),
([d3,c0,c5,i8,c7,b0],0x1000000000000000),
([d4,c0,c5,i8,c7,b0],0x1000000000000000),
([j9,c0,c5,i8,c7,b0],0x1000000000000000),
([a0,c0,c5,i8,c7,b0],0x1000000000000000),
([a0,j6,c5,i8,c7,b0],0x1000000000000000),
([a0,c0,m7,f8,c7,b0],0x1000000000000000),
([C5,c0,c5,f8,c7,b0],0x1000000000000000),
([C7,c0,c5,f8,c7,b0],0x1000000000000000),
([D1,c0,c5,f8,c7,b0],0x1000000000000000),
([a0,k2,c5,f8,c7,b0],0x1000000000000000),
([j9,c0,c5,f8,c7,b0],0x1000000000000000),
([a0,c0,i7,i8,c7,b0],0x1000000000000000),
([c0,c5,f5,l9,c7,b0],0x1000000000000000),
([c0,c5,j4,l9,c7,b0],0x1000000000000000),
([c0,c5,c6,l9,c7,b0],0x1000000000000000),
([c0,c5,j4,f8,c7,b0],0x1000000000000000),
([c0,j3,c6,f8,c7,b0],0x1000000000000000),
([j0,c5,c6,f8,c7,b0],0x1000000000000000),
([a0,c0,c5,b44,c7,b0],0x1000000000000000),
([a0,c5,c6,g4,k9,b0],0x1000000000000000),
([a0,c5,c6,b4y,c7,b0],0x1000000000000000),
([a0,c0,c5,g4,m8,b0],0x1000000000000000),
([a0,c0,c5,b4h,c7,b0],0x1000000000000000),
([a0,d6,c5,a1q,c7,b0],0x1000000000000000),
([d3,a0,c5,m0,c7,b0],0x1000000000000000),
([a0,d6,c5,m0,c7,b0],0x1000000000000000),
([a0,e9,c5,m0,c7,b0],0x1000000000000000),
([d1,a0,c5,k5,c7,b0],0x1000000000000000),
([a0,d5,c5,k5,c7,b0],0x1000000000000000),
([a0,d6,c5,k5,c7,b0],0x1000000000000000),
([a0,d7,c5,k5,c7,b0],0x1000000000000000),
([a0,k2,c5,k5,c7,b0],0x1000000000000000),
([a0,c0,c5,k5,c7,b0],0x1000000000000000),
([c0,j7,c5,k5,c7,b0],0x1000000000000000),
([C5,a0,c5,g4,c7,b0],0x1000000000000000),
([a0,z9,c5,g4,c7,b0],0x1000000000000000),
([a0,A2,c5,g4,c7,b0],0x10000000100000000),
([a0,c0,m7,g4,c7,b0],0x1000000000000000),
([a0,k2,c5,g4,c7,b0],0x1000000000000000),
([j9,c0,c5,g4,c7,b0],0x1000000000000000),
([a0,c0,k4,k5,c7,b0],0x1000000000000000),
([a0,c5,f5,m0,c7,b0],0x1000000000000000),
([a0,c5,k8,m0,c7,b0],0x1000000000000000),
([a0,c5,c6,m0,c7,b0],0x1000000000000000),
([a0,c5,k8,g4,c7,b0],0x1000000000000000),
([a0,k7,c6,g4,c7,b0],0x1000000000000000),
([j2,c5,c6,g4,c7,b0],0x1000000000000000),
([c5,c6,l9,m0,c7,b0],0x1000000000000000),
([a0,c0,c5,a1D,c7,b0],0x1000000000000000),
([a0,d6,c5,J8,c7,b0],0x1000000000000000),
([d3,c0,c5,J8,c7,b0],0x1000000000000000),
([c0,c5,c6,a26,c7,b0],0x1000000000000000),
([a0,c5,c6,a1O,c7,b0],0x1000000000000000),
([d1,c5,c6,J8,c7,b0],0x1000000000000000),
([a0,c0,c6,f2,l8,b0],0x1000000000000000),
([a0,c0,c5,f2,m8,b0],0x1000000000000000),
([a0,c0,c6,b4z,c7,b0],0x1000000000000000),
([d3,a0,c0,m5,c7,b0],0x1000000000000000),
([a0,d6,c0,m5,c7,b0],0x1000000000000000),
([d2,a0,c0,l5,c7,b0],0x1000000000000000),
([a0,d5,c0,l5,c7,b0],0x1000000000000000),
([C7,a0,c0,f2,c7,b0],0x1000000000000000),
([a0,z9,c0,f2,c7,b0],0x1000000000000000),
([a0,c0,c5,b4t,c7,b0],0x1000000000000000),
([a0,c0,e9,a1u,c7,b0],0x1000000000000000),
([a0,c0,D6,f2,c7,b0],0x10000200000000000),
([a0,c0,e9,m5,c7,b0],0x1000000000000000),
([a0,c0,e9,l5,c7,b0],0x1000000000000000),
([a0,c0,f3,l5,c7,b0],0x1000000000000000),
([a0,c0,m7,l5,c7,b0],0x1000000000000000),
([a0,c0,c5,l5,c7,b0],0x1000000000000000),
([a0,c0,m7,f2,c7,b0],0x1000000000000000),
([a0,k2,c5,f2,c7,b0],0x1000000000000000),
([j9,c0,c5,f2,c7,b0],0x1000000000000000),
([c0,c5,l0,l5,c7,b0],0x1000000000000000),
([a0,c5,l4,l5,c7,b0],0x1000000000000000),
([a0,c0,f5,m5,c7,b0],0x1000000000000000),
([a0,c0,l7,m5,c7,b0],0x1000000000000000),
([a0,c0,c6,m5,c7,b0],0x1000000000000000),
([a0,c0,l7,f2,c7,b0],0x1000000000000000),
([a0,k1,c6,f2,c7,b0],0x1000000000000000),
([j8,c0,c6,f2,c7,b0],0x1000000000000000),
([c0,c6,l9,m5,c7,b0],0x1000000000000000),
([a0,c6,m0,m5,c7,b0],0x1000000000000000),
([a0,c0,e9,K0,c7,b0],0x1000000000000000),
([a0,c0,c5,a1J,c7,b0],0x1000000000000000),
([d3,c0,c5,K0,c7,b0],0x1000000000000000),
([c0,c5,c6,a2i,c7,b0],0x1000000000000000),
([a0,c0,c6,a1P,c7,b0],0x1000000000000000),
([d2,c0,c6,K0,c7,b0],0x1000000000000000),
([a0,c0,e9,K3,c7,b0],0x1000000000000000),
([a0,c0,c5,a21,c7,b0],0x1000000000000000),
([a0,d6,c5,K3,c7,b0],0x1000000000000000),
([a0,c5,c6,a2j,c7,b0],0x1000000000000000),
([a0,c0,c6,a27,c7,b0],0x1000000000000000),
([a0,d5,c6,K3,c7,b0],0x1000000000000000),
([a0,c0,c5,c6,b3H,b0],0x1000000000000000),
([a0,c0,c5,c6,b3N,b0],0x1000000000000000),
([a0,c0,c5,c6,b3T,b0],0x1000000000000000),
([d4,c0,c5,c6,z8,b0],0x1000000000000000),
([d4,c0,c5,c6,m9,b0],0x1000000000000000),
([d7,c0,c5,c6,m9,b0],0x1000000000000000),
([c0,f3,c5,c6,m9,b0],0x1000000000000000),
([c0,c5,f5,c6,m9,b0],0x1000000000000000),
([d1,c0,c5,c6,i9,b0],0x1000000000000000),
([d2,c0,c5,c6,i9,b0],0x1000000000000000),
([d3,c0,c5,c6,i9,b0],0x1000000000000000),
([d4,c0,c5,c6,i9,b0],0x1000000000000000),
([k0,c0,c5,c6,i9,b0],0x1000000000000000),
([a0,c0,c5,c6,i9,b0],0x1000000000000000),
([a0,j6,c5,c6,i9,b0],0x1000000000000000),
([a0,c0,c5,n7,f9,b0],0x1000000000000000),
([C6,c0,c5,c6,f9,b0],0x1000000000000000),
([C8,c0,c5,c6,f9,b0],0x1000000000000000),
([a0,c0,n6,c6,f9,b0],0x1000000000000000),
([D1,c0,c5,c6,f9,b0],0x1000000000000000),
([a0,k3,c5,c6,f9,b0],0x1000000000000000),
([k0,c0,c5,c6,f9,b0],0x1000000000000000),
([a0,c0,i7,c6,i9,b0],0x1000000000000000),
([a0,c0,c5,i8,i9,b0],0x1000000000000000),
([c0,c5,c6,j5,m9,b0],0x1000000000000000),
([c0,c5,c6,c7,m9,b0],0x1000000000000000),
([c0,c5,c6,j5,f9,b0],0x1000000000000000),
([c0,c5,j4,c7,f9,b0],0x1000000000000000),
([c0,j3,c6,c7,f9,b0],0x1000000000000000),
([j0,c5,c6,c7,f9,b0],0x1000000000000000),
([a0,c0,c5,c6,b45,b0],0x1000000000000000),
([a0,c0,c5,c6,b4b,b0],0x1000000000000000),
([a0,d7,c5,c6,a1s,b0],0x1000000000000000),
([d4,a0,c5,c6,n0,b0],0x1000000000000000),
([a0,d7,c5,c6,n0,b0],0x1000000000000000),
([a0,f3,c5,c6,n0,b0],0x1000000000000000),
([a0,c5,f5,c6,n0,b0],0x1000000000000000),
([d1,a0,c5,c6,k6,b0],0x1000000000000000),
([a0,d5,c5,c6,k6,b0],0x1000000000000000),
([a0,d6,c5,c6,k6,b0],0x1000000000000000),
([a0,d7,c5,c6,k6,b0],0x1000000000000000),
([a0,k3,c5,c6,k6,b0],0x1000000000000000),
([a0,c0,c5,c6,k6,b0],0x1000000000000000),
([c0,j7,c5,c6,k6,b0],0x1000000000000000),
([C6,a0,c5,c6,g5,b0],0x1000000000000000),
([a0,A0,c5,c6,g5,b0],0x1000000000000000),
([a0,c0,c5,n7,g5,b0],0x1000000000000000),
([a0,A2,c5,c6,g5,b0],0x10000000100000000),
([a0,c0,n6,c6,g5,b0],0x1000000000000000),
([a0,k3,c5,c6,g5,b0],0x1000000000000000),
([k0,c0,c5,c6,g5,b0],0x1000000000000000),
([a0,c0,k4,c6,k6,b0],0x1000000000000000),
([a0,c0,c5,k5,k6,b0],0x1000000000000000),
([a0,c5,c6,k9,n0,b0],0x1000000000000000),
([a0,c5,c6,c7,n0,b0],0x1000000000000000),
([c5,c6,c7,m9,n0,b0],0x1000000000000000),
([a0,c5,c6,k9,g5,b0],0x1000000000000000),
([a0,c5,k8,c7,g5,b0],0x1000000000000000),
([a0,k7,c6,c7,g5,b0],0x1000000000000000),
([j2,c5,c6,c7,g5,b0],0x1000000000000000),
([a0,c0,c5,c6,a1E,b0],0x1000000000000000),
([a0,d7,c5,c6,J9,b0],0x1000000000000000),
([d4,c0,c5,c6,J9,b0],0x1000000000000000),
([c0,c5,c6,c7,a2c,b0],0x1000000000000000),
([a0,c5,c6,c7,a1U,b0],0x1000000000000000),
([d1,c5,c6,c7,J9,b0],0x1000000000000000),
([a0,c0,c5,c6,b4n,b0],0x1000000000000000),
([a0,c0,f3,c6,a1w,b0],0x1000000000000000),
([d4,a0,c0,c6,n4,b0],0x1000000000000000),
([a0,d7,c0,c6,n4,b0],0x1000000000000000),
([a0,c0,f3,c6,n4,b0],0x1000000000000000),
([a0,c0,f5,c6,n4,b0],0x1000000000000000),
([d2,a0,c0,c6,l6,b0],0x1000000000000000),
([a0,d5,c0,c6,l6,b0],0x1000000000000000),
([C8,a0,c0,c6,f4,b0],0x1000000000000000),
([a0,A0,c0,c6,f4,b0],0x1000000000000000),
([a0,c0,e9,c6,l6,b0],0x1000000000000000),
([a0,c0,D6,c6,f4,b0],0x10000200000000000),
([a0,c0,f3,c6,l6,b0],0x1000000000000000),
([a0,c0,n6,c6,l6,b0],0x1000000000000000),
([a0,c0,c5,c6,l6,b0],0x1000000000000000),
([a0,c0,c5,n7,f4,b0],0x1000000000000000),
([a0,c0,n6,c6,f4,b0],0x1000000000000000),
([a0,k3,c5,c6,f4,b0],0x1000000000000000),
([k0,c0,c5,c6,f4,b0],0x1000000000000000),
([c0,c5,l0,c6,l6,b0],0x1000000000000000),
([a0,c5,l4,c6,l6,b0],0x1000000000000000),
([a0,c0,c5,l5,l6,b0],0x1000000000000000),
([a0,c0,c6,l8,n4,b0],0x1000000000000000),
([a0,c0,c6,c7,n4,b0],0x1000000000000000),
([c0,c6,c7,m9,n4,b0],0x1000000000000000),
([a0,c6,c7,n0,n4,b0],0x1000000000000000),
([a0,c0,c6,l8,f4,b0],0x1000000000000000),
([a0,c0,l7,c7,f4,b0],0x1000000000000000),
([a0,k1,c6,c7,f4,b0],0x1000000000000000),
([j8,c0,c6,c7,f4,b0],0x1000000000000000),
([a0,c0,c5,c6,a1K,b0],0x1000000000000000),
([a0,c0,f3,c6,K1,b0],0x1000000000000000),
([d4,c0,c5,c6,K1,b0],0x1000000000000000),
([c0,c5,c6,c7,a2o,b0],0x1000000000000000),
([a0,c0,c6,c7,a1V,b0],0x1000000000000000),
([d2,c0,c6,c7,K1,b0],0x1000000000000000),
([a0,c0,c5,c6,a22,b0],0x1000000000000000),
([a0,c0,f3,c6,K4,b0],0x1000000000000000),
([a0,d7,c5,c6,K4,b0],0x1000000000000000),
([a0,c5,c6,c7,a2p,b0],0x1000000000000000),
([a0,c0,c6,c7,a2d,b0],0x1000000000000000),
([a0,d5,c6,c7,K4,b0],0x1000000000000000),
([d4,a0,c0,c5,n5,b0],0x1000000000000000),
([a0,d7,c0,c5,n5,b0],0x1000000000000000),
([a0,c0,f3,c5,n5,b0],0x1000000000000000),
([d3,a0,c0,c5,m6,b0],0x1000000000000000),
([a0,d6,c0,c5,m6,b0],0x1000000000000000),
([D1,a0,c0,c5,f6,b0],0x1000000000000000),
([a0,A2,c0,c5,f6,b0],0x10000000100000000),
([a0,c0,e9,c5,m6,b0],0x1000000000000000),
([a0,c0,D6,c5,f6,b0],0x10000200000000000),
([a0,c0,c5,f5,a1y,b0],0x1000000000000000),
([a0,c0,c5,f5,n5,b0],0x1000000000000000),
([a0,c0,c5,f5,m6,b0],0x1000000000000000),
([a0,c0,c5,n7,m6,b0],0x1000000000000000),
([a0,c0,c5,c6,m6,b0],0x1000000000000000),
([a0,c0,c5,n7,f6,b0],0x1000000000000000),
([a0,c0,n6,c6,f6,b0],0x1000000000000000),
([a0,k3,c5,c6,f6,b0],0x1000000000000000),
([k0,c0,c5,c6,f6,b0],0x1000000000000000),
([c0,c5,c6,l9,m6,b0],0x1000000000000000),
([a0,c5,c6,m0,m6,b0],0x1000000000000000),
([a0,c0,c6,m5,m6,b0],0x1000000000000000),
([a0,c0,c5,m8,n5,b0],0x1000000000000000),
([a0,c0,c5,c7,n5,b0],0x1000000000000000),
([a0,c0,c5,m8,f6,b0],0x1000000000000000),
([a0,c0,m7,c7,f6,b0],0x1000000000000000),
([a0,k2,c5,c7,f6,b0],0x1000000000000000),
([j9,c0,c5,c7,f6,b0],0x1000000000000000),
([c0,c5,c7,m9,n5,b0],0x1000000000000000),
([a0,c5,c7,n0,n5,b0],0x1000000000000000),
([a0,c0,c7,n4,n5,b0],0x1000000000000000),
([a0,c0,c5,f5,K2,b0],0x1000000000000000),
([a0,c0,c5,c6,a1Q,b0],0x1000000000000000),
([d4,c0,c5,c6,K2,b0],0x1000000000000000),
([c0,c5,c6,c7,a2u,b0],0x1000000000000000),
([a0,c0,c5,c7,a1W,b0],0x1000000000000000),
([d3,c0,c5,c7,K2,b0],0x1000000000000000),
([a0,c0,c5,f5,K5,b0],0x10010000000000000),
([a0,c0,c5,c6,a28,b0],0x1000000000000000),
([a0,d7,c5,c6,K5,b0],0x10000000100000000),
([a0,c5,c6,c7,a2v,b0],0x1000000000000000),
([a0,c0,c5,c7,a2e,b0],0x1000000000000000),
([a0,d6,c5,c7,K5,b0],0x10010000000000000),
([a0,c0,c5,f5,K6,b0],0x10020000000000000),
([a0,c0,c5,c6,a2k,b0],0x1000000000000000),
([a0,c0,f3,c6,K6,b0],0x10000200000000000),
([a0,c0,c6,c7,a2w,b0],0x1000000000000000),
([a0,c0,c5,c7,a2q,b0],0x1000000000000000),
([a0,c0,e9,c7,K6,b0],0x10020000000000000),
([e4,c5,c6,c7,b0,u5],0x1000000000000000),
([c0,f7,c6,c7,b0,w5],0x1000000000000000),
([c0,c5,f8,c7,b0,w6],0x1000000000000000),
([c0,c5,c6,f9,b0,w7],0x1000000000000000),
([j6,c5,c6,c7,b0,i5],0x1000000000000000),
([c0,i7,c6,c7,b0,i5],0x1000000000000000),
([c0,c5,i8,c7,b0,i5],0x1000000000000000),
([c0,c5,c6,i9,b0,i5],0x1000000000000000),
([a0,g0,c6,c7,b0,a1n],0x1000000000000000),
([a0,c5,g4,c7,b0,a1p],0x1000000000000000),
([a0,c5,c6,g5,b0,a1r],0x10000001000000000),
([j7,c5,c6,c7,b0,i6],0x1000000000000000),
([a0,k4,c6,c7,b0,i6],0x1000000000000000),
([a0,c5,k5,c7,b0,i6],0x1000000000000000),
([a0,c5,c6,k6,b0,i6],0x1000000000000000),
([a0,c0,f2,c7,b0,a1t],0x1000000000000000),
([a0,c0,c6,f4,b0,a1v],0x10000002000000000),
([c0,l0,c6,c7,b0,h8],0x1000000000000000),
([a0,l4,c6,c7,b0,h8],0x1000000000000000),
([a0,c0,l5,c7,b0,h8],0x1000000000000000),
([a0,c0,c6,l6,b0,h8],0x1000000000000000),
([a0,c0,c5,f6,b0,a1x],0x100000020001000000),
([c0,c5,l9,c7,b0,i0],0x1000000000000000),
([a0,c5,m0,c7,b0,i0],0x1000000000000000),
([a0,c0,m5,c7,b0,i0],0x1000000000000000),
([a0,c0,c5,m6,b0,i0],0x1000000000000000),
([c0,c5,c6,m9,b0,i4],0x1000000000000000),
([a0,c5,c6,n0,b0,i4],0x1000000000000000),
([a0,c0,c6,n4,b0,i4],0x1000000000000000),
([a0,c0,c5,n5,b0,i4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([e4,c5,c6,a1B,b0],0x10000000000),
([c0,f7,c6,a1H,b0],0x10000000000),
([j6,c5,c6,j5,b0],0x10000000000),
([c0,i7,c6,j5,b0],0x10000000000),
([a0,g0,c6,a1Z,b0],0x10000000000),
([j7,c5,c6,k9,b0],0x10000000000),
([a0,k4,c6,k9,b0],0x10000000000),
([c0,l0,c6,l8,b0],0x10000000000),
([a0,l4,c6,l8,b0],0x10000000000),
([e4,c5,a1A,c7,b0],0x10000000000),
([j6,c5,j4,c7,b0],0x10000000000),
([j7,c5,k8,c7,b0],0x10000000000),
([e4,a1z,c6,c7,b0],0x10000000000),
([j6,j3,c6,c7,b0],0x10000000000),
([j7,k7,c6,c7,b0],0x10000000000),
([b4D,c5,c6,c7,b0],0x10000000000),
([c0,f7,a1G,c7,b0],0x10000000000),
([c0,i7,j4,c7,b0],0x10000000000),
([c0,l0,l7,c7,b0],0x10000000000),
([c0,b4E,c6,c7,b0],0x10000000000),
([k1,l0,c6,c7,b0],0x10000000000),
([j0,i7,c6,c7,b0],0x10000000000),
([a1F,f7,c6,c7,b0],0x10000000000),
([a0,g0,a1Y,c7,b0],0x10000000000),
([a0,k4,k8,c7,b0],0x10000000000),
([a0,l4,l7,c7,b0],0x10000000000),
([a0,b4H,c6,c7,b0],0x10000000000),
([j8,l4,c6,c7,b0],0x10000000000),
([j2,k4,c6,c7,b0],0x10000000000),
([a1X,g0,c6,c7,b0],0x10000000000),
([C4,J7,c6,c7,b0],0x10000000000),
([d1,a1C,c6,c7,b0],0x10000000000),
([d2,a1I,c6,c7,b0],0x10000000000),
([d5,a20,c6,c7,b0],0x10000000000),
([c0,c5,f8,a1N,b0],0x10000000000),
([c0,c5,i8,j5,b0],0x10000000000),
([c0,c5,l9,m8,b0],0x10000000000),
([c0,c5,b4F,c7,b0],0x10000000000),
([c0,m7,l9,c7,b0],0x10000000000),
([k2,c5,l9,c7,b0],0x10000000000),
([c0,j3,i8,c7,b0],0x10000000000),
([j0,c5,i8,c7,b0],0x10000000000),
([c0,a1M,f8,c7,b0],0x10000000000),
([a1L,c5,f8,c7,b0],0x10000000000),
([a0,c5,g4,a25,b0],0x10000000000),
([a0,c5,k5,k9,b0],0x10000000000),
([a0,c5,m0,m8,b0],0x10000000000),
([a0,c5,b4I,c7,b0],0x10000000000),
([a0,m7,m0,c7,b0],0x10000000000),
([j9,c5,m0,c7,b0],0x10000000000),
([a0,k7,k5,c7,b0],0x10000000000),
([j2,c5,k5,c7,b0],0x10000000000),
([a0,a24,g4,c7,b0],0x10000000000),
([a23,c5,g4,c7,b0],0x10000000000),
([d6,c5,a26,c7,b0],0x10000000000),
([d3,c5,a1O,c7,b0],0x10000000000),
([d1,c5,a1D,c7,b0],0x10000000000),
([C5,c5,J8,c7,b0],0x10000000000),
([a0,c0,f2,a2h,b0],0x10000000000),
([a0,c0,l5,l8,b0],0x10000000000),
([a0,c0,m5,m8,b0],0x10000000000),
([a0,c0,b4K,c7,b0],0x10000000000),
([a0,k2,m5,c7,b0],0x10000000000),
([j9,c0,m5,c7,b0],0x10000000000),
([a0,k1,l5,c7,b0],0x10000000000),
([j8,c0,l5,c7,b0],0x10000000000),
([a0,a2g,f2,c7,b0],0x10000000000),
([a2f,c0,f2,c7,b0],0x10000000000),
([d3,c0,a1P,c7,b0],0x10000000000),
([d2,c0,a1J,c7,b0],0x10000000000),
([C7,c0,K0,c7,b0],0x10000000000),
([c0,e9,a2i,c7,b0],0x10000000000),
([a0,z9,K3,c7,b0],0x10000000000),
([a0,d5,a21,c7,b0],0x10000000000),
([a0,d6,a27,c7,b0],0x10000000000),
([a0,e9,a2j,c7,b0],0x10000000000),
([c0,c5,c6,b4G,b0],0x10000000000),
([c0,c5,n7,m9,b0],0x10000000000),
([c0,n6,c6,m9,b0],0x10000000000),
([k3,c5,c6,m9,b0],0x10000000000),
([c0,c5,j4,i9,b0],0x10000000000),
([c0,j3,c6,i9,b0],0x10000000000),
([j0,c5,c6,i9,b0],0x10000000000),
([c0,c5,a1T,f9,b0],0x10000000000),
([c0,a1S,c6,f9,b0],0x10000000000),
([a1R,c5,c6,f9,b0],0x10000000000),
([a0,c5,c6,b4J,b0],0x10000000000),
([a0,c5,n7,n0,b0],0x10000000000),
([a0,n6,c6,n0,b0],0x10000000000),
([k0,c5,c6,n0,b0],0x10000000000),
([a0,c5,k8,k6,b0],0x10000000000),
([a0,k7,c6,k6,b0],0x10000000000),
([j2,c5,c6,k6,b0],0x10000000000),
([a0,c5,a2b,g5,b0],0x10000000000),
([a0,a2a,c6,g5,b0],0x10000000000),
([a29,c5,c6,g5,b0],0x10000000000),
([d7,c5,c6,a2c,b0],0x10000000000),
([d4,c5,c6,a1U,b0],0x10000000000),
([d1,c5,c6,a1E,b0],0x10000000000),
([C6,c5,c6,J9,b0],0x10000000000),
([a0,c0,c6,b4L,b0],0x10000000000),
([a0,c0,n7,n4,b0],0x10000000000),
([a0,k3,c6,n4,b0],0x10000000000),
([k0,c0,c6,n4,b0],0x10000000000),
([a0,c0,l7,l6,b0],0x10000000000),
([a0,k1,c6,l6,b0],0x10000000000),
([j8,c0,c6,l6,b0],0x10000000000),
([a0,c0,a2n,f4,b0],0x10000000000),
([a0,a2m,c6,f4,b0],0x10000000000),
([a2l,c0,c6,f4,b0],0x10000000000),
([c0,f3,c6,a2o,b0],0x10000000000),
([d4,c0,c6,a1V,b0],0x10000000000),
([d2,c0,c6,a1K,b0],0x10000000000),
([C8,c0,c6,K1,b0],0x10000000000),
([a0,f3,c6,a2p,b0],0x10000000000),
([a0,d7,c6,a2d,b0],0x10000000000),
([a0,d5,c6,a22,b0],0x10000000000),
([a0,A0,c6,K4,b0],0x10000000000),
([a0,c0,c5,b4M,b0],0x10000000000),
([a0,c0,n6,n5,b0],0x10000000000),
([a0,k3,c5,n5,b0],0x10000000000),
([k0,c0,c5,n5,b0],0x10000000000),
([a0,c0,m7,m6,b0],0x10000000000),
([a0,k2,c5,m6,b0],0x10000000000),
([j9,c0,c5,m6,b0],0x10000000000),
([a0,c0,a2t,f6,b0],0x10000000000),
([a0,a2s,c5,f6,b0],0x10000000000),
([a2r,c0,c5,f6,b0],0x10000000000),
([d4,c0,c5,a1W,b0],0x10000000000),
([d3,c0,c5,a1Q,b0],0x10000000000),
([D1,c0,c5,K2,b0],0x10000000000),
([a0,d7,c5,a2e,b0],0x10000000000),
([a0,d6,c5,a28,b0],0x10000000000),
([a0,A2,c5,K5,b0],0x100001000000),
([a0,c0,D6,K6,b0],0x100200000000),
([a0,c0,e9,a2k,b0],0x10000000000),
([a0,c0,f3,a2q,b0],0x10000000000),
([c0,c5,f5,a2u,b0],0x10000000000),
([a0,c5,f5,a2v,b0],0x10000000000),
([a0,c0,f5,a2w,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D4 : List StD := []
theorem b3_I4 : LevelN false b3_T 4 b3_D4 := by intro s h; cases h
theorem b3_C5x0:lv false b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
theorem b3_C5x1:lv false b3_T b3_t 4 b3_D4 b3_D5 1:=lF (by decide +kernel)
theorem b3_C5x2:lv false b3_T b3_t 4 b3_D4 b3_D5 2:=lF (by decide +kernel)
theorem b3_C5x3:lv false b3_T b3_t 4 b3_D4 b3_D5 3:=lF (by decide +kernel)
theorem b3_C5x4:lv false b3_T b3_t 4 b3_D4 b3_D5 4:=lF (by decide +kernel)
theorem b3_C5x5:lv false b3_T b3_t 4 b3_D4 b3_D5 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN false b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  · exact b3_C5x1
  · exact b3_C5x2
  · exact b3_C5x3
  · exact b3_C5x4
  · exact b3_C5x5
  ))
theorem b3_C6x0:lv false b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
theorem b3_C6x1:lv false b3_T b3_t 5 b3_D5 b3_D6 1:=lF (by decide +kernel)
theorem b3_C6x2:lv false b3_T b3_t 5 b3_D5 b3_D6 2:=lF (by decide +kernel)
theorem b3_C6x3:lv false b3_T b3_t 5 b3_D5 b3_D6 3:=lF (by decide +kernel)
theorem b3_C6x4:lv false b3_T b3_t 5 b3_D5 b3_D6 4:=lF (by decide +kernel)
theorem b3_C6x5:lv false b3_T b3_t 5 b3_D5 b3_D6 5:=lF (by decide +kernel)
theorem b3_C6x6:lv false b3_T b3_t 5 b3_D5 b3_D6 6:=lF (by decide +kernel)
theorem b3_C6x7:lv false b3_T b3_t 5 b3_D5 b3_D6 7:=lF (by decide +kernel)
theorem b3_C6x8:lv false b3_T b3_t 5 b3_D5 b3_D6 8:=lF (by decide +kernel)
theorem b3_C6x9:lv false b3_T b3_t 5 b3_D5 b3_D6 9:=lF (by decide +kernel)
theorem b3_C6x10:lv false b3_T b3_t 5 b3_D5 b3_D6 10:=lF (by decide +kernel)
theorem b3_C6x11:lv false b3_T b3_t 5 b3_D5 b3_D6 11:=lF (by decide +kernel)
theorem b3_C6x12:lv false b3_T b3_t 5 b3_D5 b3_D6 12:=lF (by decide +kernel)
theorem b3_C6x13:lv false b3_T b3_t 5 b3_D5 b3_D6 13:=lF (by decide +kernel)
theorem b3_C6x14:lv false b3_T b3_t 5 b3_D5 b3_D6 14:=lF (by decide +kernel)
theorem b3_C6x15:lv false b3_T b3_t 5 b3_D5 b3_D6 15:=lF (by decide +kernel)
theorem b3_C6x16:lv false b3_T b3_t 5 b3_D5 b3_D6 16:=lF (by decide +kernel)
theorem b3_C6x17:lv false b3_T b3_t 5 b3_D5 b3_D6 17:=lF (by decide +kernel)
theorem b3_C6x18:lv false b3_T b3_t 5 b3_D5 b3_D6 18:=lF (by decide +kernel)
theorem b3_C6x19:lv false b3_T b3_t 5 b3_D5 b3_D6 19:=lF (by decide +kernel)
theorem b3_C6x20:lv false b3_T b3_t 5 b3_D5 b3_D6 20:=lF (by decide +kernel)
theorem b3_C6x21:lv false b3_T b3_t 5 b3_D5 b3_D6 21:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN false b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 22 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  · exact b3_C6x1
  · exact b3_C6x2
  · exact b3_C6x3
  · exact b3_C6x4
  · exact b3_C6x5
  · exact b3_C6x6
  · exact b3_C6x7
  · exact b3_C6x8
  · exact b3_C6x9
  · exact b3_C6x10
  · exact b3_C6x11
  · exact b3_C6x12
  · exact b3_C6x13
  · exact b3_C6x14
  · exact b3_C6x15
  · exact b3_C6x16
  · exact b3_C6x17
  · exact b3_C6x18
  · exact b3_C6x19
  · exact b3_C6x20
  · exact b3_C6x21
  ))
theorem b3_C7x0:lv false b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
theorem b3_C7x1:lv false b3_T b3_t 6 b3_D6 b3_D7 1:=lF (by decide +kernel)
theorem b3_C7x2:lv false b3_T b3_t 6 b3_D6 b3_D7 2:=lF (by decide +kernel)
theorem b3_C7x3:lv false b3_T b3_t 6 b3_D6 b3_D7 3:=lF (by decide +kernel)
theorem b3_C7x4:lv false b3_T b3_t 6 b3_D6 b3_D7 4:=lF (by decide +kernel)
theorem b3_C7x5:lv false b3_T b3_t 6 b3_D6 b3_D7 5:=lF (by decide +kernel)
theorem b3_C7x6:lv false b3_T b3_t 6 b3_D6 b3_D7 6:=lF (by decide +kernel)
theorem b3_C7x7:lv false b3_T b3_t 6 b3_D6 b3_D7 7:=lF (by decide +kernel)
theorem b3_C7x8:lv false b3_T b3_t 6 b3_D6 b3_D7 8:=lF (by decide +kernel)
theorem b3_C7x9:lv false b3_T b3_t 6 b3_D6 b3_D7 9:=lF (by decide +kernel)
theorem b3_C7x10:lv false b3_T b3_t 6 b3_D6 b3_D7 10:=lF (by decide +kernel)
theorem b3_C7x11:lv false b3_T b3_t 6 b3_D6 b3_D7 11:=lF (by decide +kernel)
theorem b3_C7x12:lv false b3_T b3_t 6 b3_D6 b3_D7 12:=lF (by decide +kernel)
theorem b3_C7x13:lv false b3_T b3_t 6 b3_D6 b3_D7 13:=lF (by decide +kernel)
theorem b3_C7x14:lv false b3_T b3_t 6 b3_D6 b3_D7 14:=lF (by decide +kernel)
theorem b3_C7x15:lv false b3_T b3_t 6 b3_D6 b3_D7 15:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN false b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 16 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  · exact b3_C7x1
  · exact b3_C7x2
  · exact b3_C7x3
  · exact b3_C7x4
  · exact b3_C7x5
  · exact b3_C7x6
  · exact b3_C7x7
  · exact b3_C7x8
  · exact b3_C7x9
  · exact b3_C7x10
  · exact b3_C7x11
  · exact b3_C7x12
  · exact b3_C7x13
  · exact b3_C7x14
  · exact b3_C7x15
  ))
theorem b3_C8x0:lv false b3_T b3_t 7 b3_D7 b3_D8 0:=lF (by decide +kernel)
theorem b3_C8x1:lv false b3_T b3_t 7 b3_D7 b3_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I8 : LevelN false b3_T 8 b3_D8 := levelStep b3_B b3_W b3_I7 (chunks 24 b3_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C8x0
  · exact b3_C8x1
  ))
theorem b3_C9x0:lv false b3_T b3_t 8 b3_D8 b3_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I9 : LevelN false b3_T 9 b3_D9 := levelStep b3_B b3_W b3_I8 (chunks 24 b3_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C9x0
  ))
theorem b3_L : LowN false b3_R b3_T 10 := lowSearch b3_B b3_I9 (by decide +kernel)
def b4_T : Nat := 0xeaaaaaaaaaaaaaa8c888888888888888
def b4_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,58,62),(3,54,62),(4,46,62),(5,30,62),(6,5,69)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN false b4_R b4_T (0xffffffffffffffff0000000000000000,10,[1, 2, 3, 4, 5, 0]) := mkSlice (w:=64) b4_B b3_B b3_L (by decide +kernel)
def b4_Z : List SliceD := [(0xffffffffffffffff0000000000000000,10,[1, 2, 3, 4, 5, 0])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN false b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut false b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x222222222222222000000000000000000000000000000000000000000000000040000002222222204000000000000000000000000000000000000000000000004000000000022220400000000000000000000000000000000000000000000000400000000000022040000000000000000000000000000000000000000000000040000000000000204000000000000000000000000000000000000000000000004000000000000008c888888888888888000000000000000000000000000000002aaaaaaaaaaaaaa84888888888888888))
theorem b4_W : TabsP false b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D10 : List StD := ([
([a0,c0,c5,c6,c7,b0,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D9 : List StD := []
theorem b4_I9 : LevelN false b4_T 9 b4_D9 := by intro s h; cases h
theorem b4_C10x0:lv false b4_T b4_t 9 b4_D9 b4_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I10 : LevelN false b4_T 10 b4_D10 := levelStep b4_B b4_W b4_I9 (chunks 24 b4_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C10x0
  ))
theorem b4_L : LowN false b4_R b4_T 11 := lowSearch b4_B b4_I10 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b4_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b4_T
theorem graph_proper : proper graph := (baseOK_ok b4_B).prop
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
  have b := baseOK_ok b4_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b4_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b4_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (311925503010860258140018688806967871624 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [16, 12]⟩]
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
  exact excludes b4_L k (lt_of_le_of_lt (hk.trans le) small) run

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

end PEqualNP.Outside.L_meta_114521

theorem PEqualNP.Outside.L_meta_114521 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311925503010860258140018688806967871624 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311925503010860258140018688806967871624 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro t ⟨C, hfan, hsize, heval⟩
  have hb := PEqualNP.Outside.L_meta_114521.lower C.gates C.output hfan heval
  have hsz : C.size = C.gates.length := rfl
  refine ⟨⟨PEqualNP.Outside.L_meta_114521.wg, 17⟩, ?_, ?_, fun x => PEqualNP.Outside.L_meta_114521.weval x⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_114521.wg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hw : PEqualNP.CircuitLowerBounds.Circuit.size ⟨PEqualNP.Outside.L_meta_114521.wg, 17⟩ = 11 := rfl
    omega
