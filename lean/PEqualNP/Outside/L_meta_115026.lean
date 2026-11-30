import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115026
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
  bif Nat.blt i 139 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 140 then (match t.seps[i-139]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 155 then (match t.kws[i-140]? with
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
  | i::l,c => bif Nat.blt i 139 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 140 then (match t.seps[i-139]? with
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
    cases h1 : Nat.blt i 139
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 140
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-139]? with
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
      cases h1 : Nat.blt i 139
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 140
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 155
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-140]? with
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
          cases hg : t.seps[i-139]? with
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
    (fun i _ ih c => bi (Nat.blt i 139)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 140)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 139))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 139)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 140)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 139))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 139 = i - 139 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-139]? <;> rfl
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
  bi (Nat.blt i 155) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 155
  · have g : ¬ i < 155 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 139 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 140 = false := by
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
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c6:=0xff00ff00ff00ff00ff00ff00ff00ff00
def a0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def d0:=0xffffffffffffffff0000000000000000
def d7:=oA b0 c0
def e3:=oO b0 c0
def e5:=oD b0 c0
def e4:=oD c0 b0
def d9:=oA c5 c0
def e6:=oO c5 c0
def e7:=oD c5 c0
def f3:=oD c0 c5
def d3:=oA c5 b0
def f5:=oO c5 b0
def h9:=oD c5 b0
def i0:=oD b0 c5
def f8:=oA c6 c0
def d8:=oO c6 c0
def d4:=oD c6 c0
def f4:=oD c0 c6
def f9:=oA c6 b0
def e0:=oO c6 b0
def f6:=oD c6 b0
def i3:=oD b0 c6
def g0:=oA c6 c5
def g4:=oO c6 c5
def c9:=oD c6 c5
def f2:=oD c5 c6
def g8:=oA a0 c0
def e8:=oO a0 c0
def i4:=oD a0 c0
def j6:=oD c0 a0
def h7:=oA a0 b0
def e9:=oO a0 b0
def i5:=oD a0 b0
def j7:=oD b0 a0
def h8:=oA a0 c5
def g9:=oO a0 c5
def d6:=oD a0 c5
def j8:=oD c5 a0
def c8:=oA a0 c6
def d5:=oO a0 c6
def d2:=oD a0 c6
def d1:=oD c6 a0
def v9:=oO c7 c0
def B7:=oD c7 c0
def a3G:=oD c0 c7
def w7:=oO c7 b0
def B8:=oD c7 b0
def a3H:=oD b0 c7
def g7:=oO c7 c5
def a3I:=oD c5 c7
def i6:=oA c7 c6
def g5:=oO c7 c6
def u4:=oD c7 c6
def i9:=oD c6 c7
def i7:=oA c7 a0
def f7:=oO c7 a0
def u5:=oD c7 a0
def j0:=oD a0 c7
def n8:=oO d0 c0
def C7:=oA d7 c5
def A7:=oO d7 c5
def a3L:=oD d7 c5
def J8:=oD c5 d7
def E0:=oA d7 c6
def a3M:=oO d7 c6
def a3N:=oD d7 c6
def J9:=oD c6 d7
def a3O:=oA d7 a0
def E1:=oO d7 a0
def S9:=oD d7 a0
def a3P:=oD a0 d7
def z5:=oO d7 c7
def I1:=oO d7 d0
def A8:=oA e3 c5
def E2:=oO e3 c5
def K0:=oD e3 c5
def a3Q:=oD c5 e3
def D9:=oA e3 c6
def E3:=oO e3 c6
def K1:=oD e3 c6
def a3R:=oD c6 e3
def E4:=oA e3 a0
def a3S:=oO e3 a0
def a3T:=oD e3 a0
def T0:=oD a0 e3
def u3:=oD e3 d7
def a40:=oA e5 c5
def o6:=oO e5 c5
def a41:=oD e5 c5
def l7:=oD c5 e5
def a42:=oA e5 c6
def o8:=oO e5 c6
def a43:=oD e5 c6
def o9:=oD c6 e5
def a44:=oA e5 a0
def T3:=oO e5 a0
def a45:=oD e5 a0
def T4:=oD a0 e5
def a3U:=oA e4 c5
def l6:=oO e4 c5
def a3V:=oD e4 c5
def n9:=oD c5 e4
def a3W:=oA e4 c6
def o0:=oO e4 c6
def a3X:=oD e4 c6
def o5:=oD c6 e4
def a3Y:=oA e4 a0
def T1:=oO e4 a0
def a3Z:=oD e4 a0
def T2:=oD a0 e4
def A9:=oO d9 b0
def K2:=oD b0 d9
def E5:=oA d9 c6
def a46:=oO d9 c6
def a47:=oD d9 c6
def G2:=oD c6 d9
def a48:=oA d9 a0
def E6:=oO d9 a0
def T5:=oD d9 a0
def a49:=oD a0 d9
def z6:=oO d9 c7
def I2:=oO d9 d0
def K8:=oO d9 d7
def a5z:=oD e3 d9
def s1:=oO d9 e4
def B0:=oA e6 b0
def K3:=oD e6 b0
def K4:=oA e6 c6
def E7:=oO e6 c6
def G3:=oD e6 c6
def a4a:=oD c6 e6
def E8:=oA e6 a0
def a4b:=oO e6 a0
def a4c:=oD e6 a0
def T6:=oD a0 e6
def a5t:=oD e6 d7
def K7:=oA e6 e3
def s4:=oD e6 e5
def u8:=oD e6 d9
def p5:=oO e7 b0
def l9:=oD b0 e7
def a4h:=oA e7 c6
def p6:=oO e7 c6
def a4i:=oD e7 c6
def p7:=oD c6 e7
def a4j:=oA e7 a0
def T9:=oO e7 a0
def a4k:=oD e7 a0
def U0:=oD a0 e7
def s0:=oD e3 e7
def G9:=oO e7 e5
def l8:=oO f3 b0
def p0:=oD b0 f3
def a4d:=oA f3 c6
def p3:=oO f3 c6
def a4e:=oD f3 c6
def p4:=oD c6 f3
def a4f:=oA f3 a0
def T7:=oO f3 a0
def a4g:=oD f3 a0
def T8:=oD a0 f3
def s5:=oO f3 d7
def G7:=oO f3 e4
def E9:=oA d3 c6
def a4t:=oO d3 c6
def a4u:=oD d3 c6
def G8:=oD c6 d3
def a4v:=oA d3 a0
def F0:=oO d3 a0
def U8:=oD d3 a0
def a4w:=oD a0 d3
def b3b:=oO d3 c7
def a5C:=oD e3 d3
def a6E:=oD e6 d3
def a4x:=oA f5 c6
def F1:=oO f5 c6
def H0:=oD f5 c6
def a4y:=oD c6 f5
def H1:=oA f5 a0
def a4z:=oO f5 a0
def a4A:=oD f5 a0
def U9:=oD a0 f5
def a5w:=oD f5 d7
def a6z:=oD f5 d9
def D0:=oD f5 d3
def a4F:=oA h9 c6
def s6:=oO h9 c6
def a4G:=oD h9 c6
def s7:=oD c6 h9
def a4H:=oA h9 a0
def V2:=oO h9 a0
def a4I:=oD h9 a0
def V3:=oD a0 h9
def a4B:=oA i0 c6
def s2:=oO i0 c6
def a4C:=oD i0 c6
def s3:=oD c6 i0
def a4D:=oA i0 a0
def V0:=oO i0 a0
def a4E:=oD i0 a0
def V1:=oD a0 i0
def M9:=oO f8 b0
def K5:=oD b0 f8
def N0:=oO f8 c5
def G4:=oD c5 f8
def a4l:=oA f8 a0
def G5:=oO f8 a0
def U1:=oD f8 a0
def a4m:=oD a0 f8
def a4N:=oO f8 d7
def a5A:=oD e3 f8
def s9:=oO f8 e4
def a52:=oO f8 d9
def a6C:=oD e6 f8
def q7:=oO f8 f3
def M7:=oA d8 b0
def K6:=oD d8 b0
def M8:=oA d8 c5
def G6:=oD d8 c5
def D2:=oA d8 a0
def I3:=oO d8 a0
def F2:=oD d8 a0
def I4:=oD a0 d8
def I5:=oA d8 c7
def a0q:=oO d8 c7
def a0r:=oD d8 c7
def a0s:=oD c7 d8
def a5u:=oD d8 d7
def a4J:=oA d8 e3
def j9:=oD d8 e5
def a6x:=oD d8 d9
def a4Y:=oA d8 e6
def r0:=oD d8 e7
def u9:=oD d8 f8
def j3:=oO d4 b0
def q2:=oD b0 d4
def q3:=oO d4 c5
def q4:=oD c5 d4
def N1:=oA d4 a0
def F3:=oO d4 a0
def N2:=oD d4 a0
def F4:=oD a0 d4
def a0t:=oA d4 c7
def N3:=oO d4 c7
def a0u:=oD d4 c7
def N4:=oD c7 d4
def s8:=oD e3 d4
def H5:=oO d4 e5
def q6:=oD e6 d4
def H9:=oO d4 e7
def p8:=oO f4 b0
def p9:=oD b0 f4
def q0:=oO f4 c5
def q1:=oD c5 f4
def a4n:=oA f4 a0
def U2:=oO f4 a0
def a4o:=oD f4 a0
def U3:=oD a0 f4
def t8:=oO f4 d7
def H2:=oO f4 e4
def r5:=oO f4 d9
def H7:=oO f4 f3
def a4K:=oO f9 c5
def H3:=oD c5 f9
def a4L:=oA f9 a0
def H4:=oO f9 a0
def V4:=oD f9 a0
def a4M:=oD a0 f9
def a5D:=oD e3 f9
def a53:=oO f9 d3
def a00:=oD f5 f9
def q9:=oO f9 i0
def a7s:=oD d8 f9
def a4O:=oA e0 c5
def H6:=oD e0 c5
def D3:=oA e0 a0
def I7:=oO e0 a0
def F7:=oD e0 a0
def I8:=oD a0 e0
def I9:=oA e0 c7
def a0D:=oO e0 c7
def a0E:=oD e0 c7
def a0F:=oD c7 e0
def a5x:=oD e0 d7
def Z7:=oD e0 d3
def a4Z:=oA e0 f5
def r6:=oD e0 h9
def a7o:=oD e0 f8
def D1:=oD e0 f9
def t9:=oO f6 c5
def u2:=oD c5 f6
def O2:=oA f6 a0
def F8:=oO f6 a0
def O3:=oD f6 a0
def F9:=oD a0 f6
def a0G:=oA f6 c7
def O4:=oO f6 c7
def a0H:=oD f6 c7
def O5:=oD c7 f6
def q8:=oD f5 f6
def L0:=oO f6 h9
def t0:=oO i3 c5
def t7:=oD c5 i3
def a4P:=oA i3 a0
def V5:=oO i3 a0
def a4Q:=oD i3 a0
def V6:=oD a0 i3
def r7:=oO i3 d3
def K9:=oO i3 i0
def a50:=oA g0 a0
def H8:=oO g0 a0
def V8:=oD g0 a0
def a51:=oD a0 g0
def a6G:=oD e6 g0
def a01:=oD f5 g0
def a7u:=oD d8 g0
def a0b:=oD e0 g0
def I0:=oA g4 a0
def a54:=oO g4 a0
def a55:=oD g4 a0
def V9:=oD a0 g4
def a6A:=oD g4 d9
def Z8:=oD g4 d3
def a7p:=oD g4 f8
def a09:=oD g4 f9
def v0:=oD g4 g0
def G0:=oA c9 a0
def W3:=oO c9 a0
def a58:=oD c9 a0
def z8:=oD a0 c9
def D4:=oO c9 c7
def J4:=oD c9 c7
def a56:=oA f2 a0
def W0:=oO f2 a0
def a57:=oD f2 a0
def W2:=oD a0 f2
def k0:=oO g8 b0
def x6:=oD b0 g8
def m0:=oO g8 c5
def y2:=oD c5 g8
def m5:=oO g8 c6
def y3:=oD c6 g8
def a0n:=oO g8 c7
def b38:=oO g8 d0
def k4:=oO g8 d7
def a5B:=oO g8 e5
def V7:=oO g8 e4
def k8:=oO g8 d9
def a6D:=oO g8 e7
def W4:=oO g8 f3
def n5:=oO g8 f8
def a7r:=oO g8 d4
def B9:=oO g8 f4
def k1:=oA e8 b0
def x7:=oD e8 b0
def m6:=oA e8 c5
def x8:=oD e8 c5
def k2:=oA e8 c6
def w4:=oD e8 c6
def F5:=oA e8 c7
def N5:=oO e8 c7
def a0v:=oD e8 c7
def a0w:=oD c7 e8
def k3:=oA e8 e3
def A0:=oD e8 e5
def a5v:=oD e8 e4
def k7:=oA e8 e6
def W6:=oD e8 e7
def a6y:=oD e8 f3
def l0:=oA e8 d8
def v1:=oD e8 d4
def a7n:=oD e8 f4
def r8:=oD e8 g8
def z9:=oO i4 b0
def a4r:=oD b0 i4
def U7:=oO i4 c5
def a4s:=oD c5 i4
def F6:=oO i4 c6
def I6:=oD c6 i4
def a0x:=oA i4 c7
def N6:=oO i4 c7
def a0y:=oD i4 c7
def N7:=oD c7 i4
def a4R:=oD e3 i4
def y0:=oO i4 e5
def a59:=oD e6 i4
def y9:=oO i4 e7
def v6:=oD d8 i4
def x4:=oO i4 d4
def a4p:=oO j6 b0
def U4:=oD b0 j6
def S7:=oO j6 c5
def U5:=oD c5 j6
def a4q:=oO j6 c6
def U6:=oD c6 j6
def a4V:=oO j6 d7
def x9:=oO j6 e4
def a5d:=oO j6 d9
def y6:=oO j6 f3
def D7:=oO j6 f8
def z2:=oO j6 f4
def m7:=oO h7 c5
def y4:=oD c5 h7
def q5:=oO h7 c6
def y5:=oD c6 h7
def b3c:=oO h7 c7
def a5E:=oO h7 e4
def k9:=oO h7 d3
def a8s:=oO h7 h9
def a5b:=oO h7 i0
def n6:=oO h7 f9
def a9c:=oO h7 f6
def D6:=oO h7 i3
def k5:=oA e9 c5
def y1:=oD e9 c5
def k6:=oA e9 c6
def w5:=oD e9 c6
def J0:=oA e9 c7
def a0I:=oO e9 c7
def a0J:=oD e9 c7
def a0K:=oD c7 e9
def a5y:=oD e9 e5
def m8:=oA e9 f5
def a5e:=oD e9 h9
def a8p:=oD e9 i0
def l4:=oA e9 e0
def v8:=oD e9 f6
def a99:=oD e9 i3
def r9:=oD e9 h7
def a4W:=oO i5 c5
def a4X:=oD c5 i5
def J1:=oO i5 c6
def J2:=oD c6 i5
def a0L:=oA i5 c7
def O6:=oO i5 c7
def a0M:=oD i5 c7
def O7:=oD c7 i5
def a5a:=oD f5 i5
def z0:=oO i5 h9
def v7:=oD e0 i5
def x5:=oO i5 f6
def S8:=oO j7 c5
def a4S:=oD c5 j7
def a4T:=oO j7 c6
def a4U:=oD c6 j7
def a5f:=oO j7 d3
def y7:=oO j7 i0
def D8:=oO j7 f9
def z3:=oO j7 i3
def m9:=oO h8 c6
def y8:=oD c6 h8
def b3f:=oO h8 c7
def a6H:=oO h8 f3
def a8t:=oO h8 i0
def n7:=oO h8 g0
def b08:=oO h8 c9
def W8:=oO h8 f2
def n0:=oA g9 c6
def z1:=oD g9 c6
def a6B:=oD g9 e7
def a8q:=oD g9 h9
def n4:=oA g9 g4
def B2:=oD g9 c9
def b05:=oD g9 f2
def l5:=oD g9 h8
def W7:=oO d6 c6
def A1:=oD c6 d6
def D5:=oO d6 c7
def J6:=oD d6 c7
def C0:=oD g4 d6
def w6:=oO d6 c9
def a5c:=oO j8 c6
def W5:=oD c6 j8
def a5g:=oO j8 g0
def z4:=oO j8 f2
def a0R:=oA c8 c7
def A4:=oO c8 c7
def P2:=oD c8 c7
def P3:=oD c7 c8
def a7w:=oO c8 f4
def a9e:=oO c8 i3
def b09:=oO c8 f2
def G1:=oA d5 c7
def a0S:=oO d5 c7
def a0T:=oD d5 c7
def P4:=oD c7 d5
def a7q:=oD d5 d4
def a9a:=oD d5 f6
def a2g:=oD d5 g0
def R1:=oD d5 c9
def a2q:=oD d5 h8
def a2p:=oD d5 d6
def g6:=oD d5 c8
def a0W:=oA d2 c7
def P7:=oO d2 c7
def a0X:=oD d2 c7
def P8:=oD c7 d2
def a0U:=oA d1 c7
def P5:=oO d1 c7
def a0V:=oD d1 c7
def P6:=oD c7 d1
def b39:=oA v9 b0
def N8:=oD v9 b0
def b3a:=oA v9 c5
def N9:=oA v9 c6
def a0z:=oD v9 c6
def B1:=oA v9 a0
def a0A:=oD v9 a0
def v2:=oA v9 d8
def a18:=oD v9 d4
def v4:=oA v9 e8
def a1e:=oD v9 i4
def O0:=oO B7 c6
def a0B:=oD c6 B7
def O1:=oO B7 a0
def a0C:=oD a0 B7
def O8:=oO B7 e5
def a0Y:=oD d8 B7
def w8:=oO B7 d4
def a1b:=oD e8 B7
def x2:=oO B7 i4
def C1:=oO a3G f4
def C5:=oO a3G j6
def b3d:=oA w7 c0
def b3e:=oA w7 c5
def J3:=oA w7 c6
def a0N:=oD w7 c6
def O9:=oA w7 a0
def a0O:=oD w7 a0
def v3:=oA w7 e0
def a19:=oD w7 f6
def v5:=oA w7 e9
def a1f:=oD w7 i5
def P0:=oO B8 c6
def a0P:=oD c6 B8
def P1:=oO B8 a0
def a0Q:=oD a0 B8
def a0Z:=oD e0 B8
def w9:=oO B8 f6
def a1c:=oD e9 B8
def x3:=oO B8 i5
def C2:=oO a3H i3
def C6:=oO a3H j7
def b3g:=oA g7 c0
def b3h:=oA g7 b0
def A2:=oA g7 c6
def A3:=oA g7 a0
def A5:=oA g7 g4
def J5:=oD g7 c9
def A6:=oA g7 g9
def J7:=oD g7 d6
def a2w:=oA g7 c8
def R6:=oA g7 d5
def a2y:=oD g7 d2
def a2x:=oD g7 d1
def u6:=oO i6 a0
def w0:=oD a0 i6
def a2r:=oO i6 d6
def a2Y:=oD d6 i6
def j5:=oO i6 c8
def a2L:=oO i6 d2
def Q1:=oO i6 d1
def a2z:=oD g7 i6
def a2A:=oO i6 a3I
def C3:=oA g5 c0
def C4:=oA g5 b0
def B3:=oD g5 c5
def j4:=oA g5 a0
def w1:=oD g5 a0
def a2i:=oD g5 g0
def a2h:=oD g5 c9
def a2Z:=oA g5 d6
def a2s:=oD g5 d6
def u7:=oA g5 d5
def Q2:=oD g5 d2
def a2J:=oD g5 d1
def j1:=oD g5 i6
def Q0:=oO u4 a0
def a1a:=oD a0 u4
def a2t:=oO u4 d6
def a1d:=oD d5 u4
def w3:=oO u4 d2
def a17:=oO i9 a0
def P9:=oD a0 i9
def a2n:=oD i9 d6
def a1g:=oO i9 c8
def w2:=oO i9 d1
def a2j:=oO i7 c9
def a38:=oD c9 i7
def a2M:=oO i7 d1
def a2C:=oD g7 i7
def a2D:=oO i7 a3I
def B4:=oA f7 c0
def B5:=oA f7 b0
def b3i:=oA f7 c5
def B6:=oD f7 c5
def a39:=oA f7 c9
def a2k:=oD f7 c9
def a2v:=oD f7 h8
def a2u:=oD f7 d6
def a2K:=oD f7 d2
def j2:=oD f7 i7
def a2l:=oO u5 c9
def a2e:=oD j0 c9
def C8:=oA n8 b0
def C9:=oA n8 c5
def i8:=oA n8 c6
def b3o:=oA n8 d3
def a0o:=oA n8 f5
def b3t:=oA n8 f9
def b3v:=oA n8 g0
def b3p:=oA n8 e9
def b3r:=oA n8 g9
def b3q:=oA n8 w7
def b3s:=oA n8 g7
def b3j:=oO C7 c7
def b1p:=oD e3 C7
def b1q:=oD e6 C7
def Z4:=oO C7 f4
def X8:=oO C7 i3
def X0:=oO C7 f2
def Z5:=oO C7 g8
def X9:=oO C7 h7
def X1:=oO C7 h8
def b3C:=oA A7 e3
def a5k:=oD A7 c9
def a5n:=oA A7 g9
def a5h:=oO a3L c6
def a5i:=oD c6 a3L
def a5m:=oD g4 a3L
def a5r:=oO a3L d6
def a5j:=oO J8 c6
def W9:=oD c6 J8
def b1r:=oD e3 J8
def a5l:=oO J8 g0
def a5o:=oO J8 j8
def b1s:=oD e3 E0
def a06:=oO E0 f3
def Y6:=oO E0 i0
def b1t:=oD d8 E0
def a07:=oO E0 g8
def Y7:=oO E0 h7
def X2:=oO E0 c8
def a5p:=oA a3M d5
def a5s:=oO a3N d2
def b1u:=oD e3 J9
def a5q:=oO J9 d1
def b1v:=oA E1 e3
def b1w:=oD e3 S9
def a9E:=oO S9 f3
def a7W:=oO S9 i0
def a9I:=oO S9 f4
def a80:=oO S9 i3
def a0p:=oO z5 d9
def b3A:=oO z5 g8
def b3k:=oA I1 c5
def a5K:=oO A8 f2
def a5N:=oO A8 h8
def b1x:=oD E2 d7
def b1A:=oD E2 d9
def a02:=oD E2 d4
def Y2:=oD E2 f6
def X4:=oD E2 c9
def a03:=oA E2 e8
def Y3:=oA E2 e9
def X5:=oA E2 g9
def L1:=oD E2 a3L
def X3:=oO K0 c6
def a5F:=oD c6 K0
def a5J:=oD g4 K0
def a5O:=oO K0 d6
def a5G:=oO a3Q c6
def a5H:=oD c6 a3Q
def a5I:=oO a3Q g0
def a5L:=oO a3Q j8
def L3:=oO a3Q C7
def b3z:=oA D9 e6
def a3K:=oA D9 e8
def a3J:=oA D9 e9
def a5P:=oO D9 c8
def b3D:=oA D9 n8
def b1y:=oD E3 d7
def a0c:=oD E3 e7
def Z0:=oD E3 h9
def b1B:=oD E3 f8
def a0d:=oA E3 e8
def a1K:=oD E3 i4
def Z1:=oA E3 e9
def a1h:=oD E3 i5
def X6:=oA E3 d5
def a1M:=oA E3 v9
def a1j:=oA E3 w7
def L2:=oD E3 a3N
def a5Q:=oO K1 d2
def a5M:=oO a3R d1
def L4:=oO a3R E0
def a1W:=oD a3S d4
def a1t:=oD a3S f6
def a1X:=oA a3S v9
def a1u:=oA a3S w7
def b1z:=oO T0 d7
def a9Q:=oO T0 e7
def a88:=oO T0 h9
def a9U:=oO T0 d4
def a8c:=oO T0 f6
def a67:=oO a40 c6
def a68:=oD c6 a40
def a8i:=oD d8 a40
def a8n:=oO a40 i4
def b2w:=oD E2 a40
def b1F:=oD o6 e4
def a0a:=oO o6 d4
def b1O:=oD o6 f6
def a7f:=oO o6 i3
def a6b:=oA o6 g4
def a6d:=oD o6 c9
def a9M:=oD e8 o6
def a7R:=oO o6 h7
def b1P:=oA o6 e9
def a6f:=oA o6 g9
def a6j:=oD o6 d6
def L7:=oD o6 J8
def a69:=oO a41 c6
def a6a:=oD c6 a41
def a6I:=oO a41 f9
def a6L:=oO a41 j7
def b1C:=oO l7 e4
def a9b:=oD l7 d4
def b1Q:=oO l7 f4
def Y5:=oD l7 i3
def a6e:=oO l7 g0
def a6c:=oO l7 f2
def b1R:=oO l7 g8
def a9L:=oA l7 e8
def a7S:=oD l7 h7
def a6k:=oO l7 h8
def a6g:=oO l7 j8
def a92:=oD e6 a42
def a97:=oO a42 i4
def b2I:=oD E3 a42
def b1L:=oD o8 e4
def Z9:=oO o8 e7
def b1S:=oD o8 h9
def a6n:=oO o8 i0
def a9O:=oD e8 o8
def a7T:=oO o8 h7
def b1T:=oA o8 e9
def a6h:=oA o8 d5
def a6l:=oD o8 d2
def M1:=oD o8 J9
def a7v:=oO a43 d3
def a7x:=oO a43 j7
def b1I:=oO o9 e4
def a8r:=oD o9 e7
def b1U:=oO o9 f3
def X7:=oD o9 i0
def b1V:=oO o9 g8
def a9N:=oA o9 e8
def a7U:=oD o9 h7
def a6m:=oO o9 c8
def a6i:=oO o9 d1
def a87:=oO a44 d3
def a8b:=oO a44 f9
def b2p:=oO a44 S9
def b2P:=oD T3 E4
def a9D:=oD e6 a45
def a9H:=oD d8 a45
def a5R:=oO a3U c6
def a5S:=oD c6 a3U
def a6q:=oD e0 a3U
def a6v:=oO a3U i5
def L5:=oD E2 a3U
def b1D:=oD l6 d4
def a91:=oO l6 f4
def Y9:=oO l6 f6
def a5V:=oA l6 g4
def a5X:=oD l6 c9
def a9z:=oO l6 g8
def b1E:=oA l6 e8
def a84:=oD e9 l6
def a5Z:=oA l6 g9
def a63:=oD l6 d6
def b2y:=oD l6 J8
def a5T:=oO a3V c6
def a5U:=oD c6 a3V
def a8u:=oO a3V f8
def a8x:=oO a3V j6
def a05:=oD n9 f4
def a7t:=oD n9 f6
def b1G:=oO n9 i3
def a5Y:=oO n9 g0
def a5W:=oO n9 f2
def a9A:=oD n9 g8
def b1H:=oO n9 h7
def a83:=oA n9 e9
def a64:=oO n9 h8
def a60:=oO n9 j8
def a7g:=oD f5 a3W
def a7l:=oO a3W i5
def L9:=oD E3 a3W
def b1J:=oD o0 e7
def a8f:=oO o0 f3
def Y1:=oO o0 h9
def a9B:=oO o0 g8
def b1K:=oA o0 e8
def a86:=oD e9 o0
def a61:=oA o0 d5
def a65:=oD o0 d2
def b2K:=oD o0 J9
def a9d:=oO a3X d9
def a9f:=oO a3X j6
def Z3:=oD o5 f3
def a6F:=oD o5 h9
def b1M:=oO o5 i0
def a9C:=oD o5 g8
def b1N:=oO o5 h7
def a85:=oA o5 e9
def a66:=oO o5 c8
def a62:=oO o5 d1
def a9P:=oO a3Y d9
def a9T:=oO a3Y f8
def b2O:=oO a3Y S9
def b2q:=oD T1 E4
def a7V:=oD f5 a3Z
def a7Z:=oD e0 a3Z
def a6o:=oD A9 f6
def a6r:=oA A9 e9
def a6p:=oO K2 f9
def a6s:=oO K2 j7
def a0g:=oO E5 e4
def b1W:=oD e6 E5
def b1X:=oD d8 E5
def b1Y:=oD g4 E5
def a0h:=oO E5 g8
def Y8:=oO E5 h8
def Y0:=oO E5 c8
def a6t:=oA a46 d5
def a6w:=oO a47 d2
def b1Z:=oD e6 G2
def a6u:=oO G2 d1
def b20:=oA E6 e6
def b0B:=oO T5 e4
def b21:=oD e6 T5
def b0F:=oO T5 f4
def a82:=oO T5 f2
def b3B:=oO z6 g8
def b3l:=oA I2 b0
def a8w:=oO K8 f4
def a8z:=oO K8 g8
def a8G:=oO s1 f8
def a8E:=oO s1 f4
def a8M:=oO s1 g8
def a8I:=oO s1 j6
def a6K:=oO B0 i3
def a6N:=oO B0 h7
def a6J:=oD e0 K3
def a6O:=oO K3 i5
def a6P:=oO K4 c8
def b3E:=oA K4 n8
def a0k:=oD E7 e5
def b22:=oD E7 d9
def b24:=oD E7 f8
def b25:=oD E7 g0
def a0l:=oA E7 e8
def Z2:=oA E7 g9
def Y4:=oA E7 d5
def L6:=oD E7 a47
def a6Q:=oO G3 d2
def Q7:=oD e8 a4a
def a6M:=oO a4a d1
def Q9:=oO a4a B7
def L8:=oO a4a E5
def b0N:=oO T6 e5
def b23:=oO T6 d9
def R2:=oD d8 T6
def b0R:=oO T6 d4
def a8e:=oO T6 c9
def R4:=oO T6 B7
def a8g:=oD K7 d4
def a8j:=oA K7 e8
def a8P:=oA s4 d8
def a8R:=oD s4 d4
def a8T:=oA s4 e8
def a8X:=oD s4 i4
def a0j:=oO p5 d4
def a73:=oA p5 e0
def a75:=oD p5 f6
def b0J:=oD e8 p5
def a77:=oA p5 e9
def a7b:=oD p5 i5
def b06:=oD l9 d4
def b2d:=oO l9 f4
def a76:=oO l9 f9
def a74:=oO l9 i3
def b2e:=oO l9 g8
def b0I:=oA l9 e8
def a7c:=oO l9 h7
def a78:=oO l9 j7
def a9Y:=oD e3 a4h
def b03:=oO a4h i4
def M3:=oD E7 a4h
def b2a:=oD p6 f3
def b2f:=oD p6 i0
def b0L:=oD e8 p6
def a7X:=oO p6 h8
def b2g:=oA p6 g9
def a79:=oA p6 d5
def a7d:=oD p6 d2
def M2:=oD p6 G2
def a7y:=oO a4i j8
def b28:=oO p7 f3
def b2h:=oO p7 g8
def b0K:=oA p7 e8
def a7Y:=oD p7 h8
def a7e:=oO p7 c8
def a7a:=oO p7 d1
def a8d:=oO a4j g0
def b2W:=oD T9 E8
def b0A:=oD e3 a4k
def b0E:=oD d8 a4k
def a8D:=oA s0 d8
def a8F:=oD s0 d4
def a8H:=oA s0 e8
def a8L:=oD s0 i4
def a8v:=oD d8 G9
def a8A:=oO G9 i4
def b26:=oD l8 d4
def a9X:=oO l8 f4
def a6R:=oA l8 e0
def a6T:=oD l8 f6
def b0w:=oO l8 g8
def b27:=oA l8 e8
def a6V:=oA l8 e9
def a6Z:=oD l8 i5
def a0f:=oD p0 f4
def a6U:=oO p0 f9
def a6S:=oO p0 i3
def b0x:=oD p0 g8
def a70:=oO p0 h7
def a6W:=oO p0 j7
def a7m:=oO a4d d6
def M0:=oD E7 a4d
def b0y:=oO p3 g8
def b29:=oA p3 e8
def a8a:=oD g9 p3
def a6X:=oA p3 d5
def a71:=oD p3 d2
def M5:=oD p3 G2
def b07:=oO a4e d7
def b0a:=oO a4e j6
def b2b:=oO p4 h9
def b0z:=oD p4 g8
def b2c:=oO p4 h8
def a89:=oA p4 g9
def a72:=oO p4 c8
def a6Y:=oO p4 d1
def b0M:=oO a4f d7
def b0Q:=oO a4f f8
def b2V:=oO a4f T5
def a81:=oD g4 a4g
def a8S:=oO s5 f8
def a8Q:=oO s5 f4
def a8Y:=oO s5 g8
def a8U:=oO s5 j6
def a8h:=oO G7 f8
def a8k:=oO G7 j6
def b2t:=oD g4 E9
def a0i:=oO E9 h7
def a08:=oO E9 h8
def Z6:=oO E9 c8
def a8l:=oA a4t d5
def a8o:=oO a4u d2
def b2u:=oD f5 G8
def a8m:=oO G8 d1
def b2v:=oA F0 f5
def b0H:=oO U8 i3
def a9K:=oO U8 f2
def a8B:=oO a4x c8
def b2A:=oD F1 g0
def a0m:=oA F1 e9
def a0e:=oA F1 g9
def a04:=oA F1 d5
def b37:=oD F1 E9
def b2x:=oD F1 a4u
def a8C:=oO H0 d2
def Q8:=oD e9 a4y
def a8y:=oO a4y d1
def R0:=oO a4y B8
def b2z:=oO a4y E9
def R3:=oD e0 U9
def b0T:=oO U9 f6
def a9W:=oO U9 c9
def R5:=oO U9 B8
def b04:=oO a4F i5
def M4:=oD F1 a4F
def b2D:=oD s6 i0
def b0P:=oD e9 s6
def a9F:=oO s6 h8
def b2F:=oA s6 g9
def a8V:=oA s6 d5
def a8Z:=oD s6 d2
def b2L:=oD s6 G8
def a9g:=oO a4G j8
def b2B:=oO s7 i0
def b2G:=oO s7 h7
def b0O:=oA s7 e9
def a9G:=oD s7 h8
def a90:=oO s7 c8
def a8W:=oO s7 d1
def a9V:=oO a4H g0
def b2Q:=oO a4H U8
def b2Y:=oD V2 H1
def b0G:=oD e0 a4I
def a98:=oO a4B d6
def b2J:=oD F1 a4B
def b0C:=oO s2 h7
def b2C:=oA s2 e9
def a9S:=oD g9 s2
def a8J:=oA s2 d5
def a8N:=oD s2 d2
def M6:=oD s2 G8
def b0b:=oO a4C j7
def b0D:=oD s3 h7
def b2E:=oO s3 h8
def a9R:=oA s3 g9
def a8O:=oO s3 c8
def a8K:=oO s3 d1
def b0S:=oO a4D f9
def b2X:=oO a4D U8
def b2R:=oD V0 H1
def a9J:=oD g4 a4E
def a7h:=oA M9 e9
def a7i:=oO K5 j7
def a7j:=oA N0 g9
def a7k:=oO G4 j8
def b2i:=oA G5 d8
def b0Z:=oO U1 e4
def b1a:=oO U1 f3
def b2j:=oD d8 U1
def a9h:=oO a4N g8
def a9q:=oO s9 g8
def a9m:=oO s9 j6
def b0c:=oO a52 g8
def b0l:=oO q7 g8
def b0h:=oO q7 j6
def a7z:=oO M7 h7
def a1i:=oD e9 K6
def a7A:=oO K6 i5
def a1m:=oO K6 B8
def a7B:=oO M8 h8
def a7C:=oO G6 d6
def a1n:=oO D2 i7
def S2:=oD I3 e5
def a3h:=oD I3 c8
def S3:=oA I3 v9
def a1v:=oA I3 g5
def a1k:=oA I3 f7
def a1o:=oO F2 u5
def b1i:=oO I4 e5
def b1m:=oO I4 e7
def b2k:=oO I4 f8
def a1l:=oO I4 j0
def a34:=oO a0s e5
def a35:=oO a0s i4
def a1J:=oO a0s d2
def a93:=oA a4J e8
def Q5:=oA j9 e8
def Q6:=oD j9 i4
def a1S:=oA j9 v9
def a1V:=oD j9 B7
def a9Z:=oA a4Y e8
def R7:=oO a4Y i6
def b0o:=oA r0 e8
def b0s:=oD r0 i4
def b1e:=oD e8 j3
def S1:=oO j3 i4
def Q3:=oA j3 e9
def Q4:=oD j3 i5
def a33:=oD v9 j3
def a1p:=oA j3 w7
def a1s:=oD j3 B8
def b2n:=oO q2 g8
def b1d:=oA q2 e8
def a7O:=oO q2 h7
def a7L:=oO q2 j7
def b1g:=oD e8 q3
def a7M:=oA q3 g9
def a7P:=oD q3 d6
def b2o:=oO q4 g8
def b1f:=oA q4 e8
def a7Q:=oO q4 h8
def a7N:=oO q4 j8
def a2H:=oO N1 B7
def b2r:=oO N1 U1
def S5:=oD I3 N1
def a1q:=oA F3 f7
def b32:=oD F3 D2
def b0Y:=oD e3 N2
def b19:=oD e6 N2
def a1w:=oO N2 i9
def a1r:=oO F4 j0
def a1I:=oO a0t c8
def a3r:=oD N3 I5
def a31:=oD e8 a0u
def a9l:=oA s8 e8
def a9p:=oD s8 i4
def a27:=oD g5 s8
def a1L:=oD e8 H5
def a9i:=oO H5 i4
def a1P:=oO H5 B7
def b0g:=oA q6 e8
def b0k:=oD q6 i4
def b0d:=oO H9 i4
def b0U:=oO p8 g8
def b2l:=oA p8 e8
def a7D:=oA p8 e9
def a7H:=oD p8 i5
def a1E:=oD g5 p8
def b0V:=oD p9 g8
def a7I:=oO p9 h7
def a7E:=oO p9 j7
def b0W:=oO q0 g8
def b2m:=oA q0 e8
def a7F:=oA q0 g9
def a7J:=oD q0 d6
def b0X:=oD q1 g8
def a7K:=oO q1 h8
def a7G:=oO q1 j8
def b1h:=oO a4n d7
def b1l:=oO a4n d9
def b31:=oO a4n U1
def a1G:=oD g5 U2
def a3m:=oD U2 a4m
def b2s:=oD U2 D2
def a1F:=oA U3 g5
def a9w:=oO t8 g8
def a9t:=oO t8 j6
def a94:=oO H2 j6
def b0t:=oO r5 g8
def b0p:=oO r5 j6
def b00:=oO H7 j6
def a95:=oA a4K g9
def a96:=oO H3 j8
def b2H:=oA H4 e0
def b1c:=oO V4 i0
def b0e:=oO a53 h7
def b0n:=oO q9 h7
def b0j:=oO q9 j7
def a9j:=oO a4O h8
def a9k:=oO H6 d6
def a1Q:=oO D3 i7
def a3i:=oD I7 c8
def S4:=oA I7 w7
def a1Y:=oA I7 g5
def a1N:=oA I7 f7
def a1R:=oO F7 u5
def b1o:=oO I8 h9
def a1O:=oO I8 j0
def a36:=oO a0F i5
def a2c:=oO a0F d2
def b01:=oA a4Z e9
def R8:=oO a4Z i6
def b0q:=oA r6 e9
def b0u:=oD r6 i5
def b1k:=oD e9 t9
def a9u:=oA t9 g9
def a9x:=oD t9 d6
def b2N:=oO u2 h7
def b1j:=oA u2 e9
def a9y:=oO u2 h8
def a9v:=oO u2 j8
def a2I:=oO O2 B8
def S6:=oD I7 O2
def a1T:=oA F8 f7
def b34:=oD F8 D3
def b1b:=oD f5 O3
def a1Z:=oO O3 i9
def a1U:=oO F9 j0
def a2b:=oO a0G c8
def a3t:=oD O4 I9
def a32:=oD e9 a0H
def b0i:=oA q8 e9
def b0m:=oD q8 i5
def b0f:=oO L0 i5
def b17:=oO t0 h7
def b2M:=oA t0 e9
def a9n:=oA t0 g9
def a9r:=oD t0 d6
def b18:=oD t7 h7
def a9s:=oO t7 h8
def a9o:=oO t7 j8
def b1n:=oO a4P d3
def b33:=oO a4P V4
def a29:=oD g5 V5
def a3n:=oD V5 a4M
def a28:=oA V6 g5
def b0v:=oO r7 h7
def b0r:=oO r7 j7
def b02:=oO K9 j7
def b2S:=oA H8 g4
def b2T:=oD g4 V8
def a2B:=oD a51 i6
def b2U:=oO V9 g0
def a3j:=oD d5 G0
def a2o:=oO G0 i6
def a2f:=oO G0 i7
def b2Z:=oO G0 V8
def a3o:=oD a54 G0
def b36:=oD W3 I0
def a2d:=oO z8 c7
def a3x:=oD D4 i6
def a2E:=oO J4 d1
def b35:=oO a56 V8
def b30:=oD W0 I0
def b3m:=oA b38 b0
def b3n:=oA b38 c5
def a1x:=oO x7 B8
def a1y:=oO k2 i6
def a1z:=oO w4 u4
def a3e:=oO a0w e5
def a3f:=oO a0w d4
def a23:=oA A0 v9
def a26:=oD A0 B7
def R9:=oO k7 i7
def a2F:=oA l0 v9
def a2T:=oA v1 v9
def a2V:=oD v1 B7
def a3d:=oD v9 z9
def a1A:=oA z9 w7
def a1D:=oD z9 B8
def a1B:=oA F6 g5
def a1C:=oO I6 i9
def a3z:=oD N6 F5
def a3b:=oD d8 a0y
def a2a:=oD f7 a4R
def a20:=oO y0 B7
def a2P:=oA v6 v9
def a2R:=oD v6 B7
def a2N:=oO x4 B7
def a1H:=oD f7 a4p
def a21:=oO k6 i6
def a22:=oO w5 u4
def a3g:=oO a0K f6
def S0:=oO m8 i7
def a2G:=oA l4 w7
def a2U:=oA v8 w7
def a2W:=oD v8 B8
def a24:=oA J1 g5
def a25:=oO J2 i9
def a3B:=oD O6 J0
def a3c:=oD e0 a0M
def a2Q:=oA v7 w7
def a2S:=oD v7 B8
def a2O:=oO x5 B8
def a3a:=oO B2 u4
def a2m:=oO A1 c7
def a3F:=oD D5 i7
def a30:=oO C0 u5
def a37:=oA w6 g5
def a2X:=oA w6 f7
def a3k:=oA A4 d5
def a3l:=oD d5 P2
def a3p:=oO P4 c8
def a3v:=oO a0W P2
def a3E:=oD P7 G1
def a3D:=oO a0U P2
def a3w:=oD P5 G1
def a3q:=oA C1 g5
def a3y:=oA C5 f7
def a3s:=oA C2 g5
def a3A:=oA C6 f7
def a3u:=oD g5 A5
def a3C:=oD f7 A6
def b3u:=oO i8 b0
def b3w:=oO i8 c5
def b3x:=oO i8 a0
def b3y:=oO i8 c7
def b3F:=oO b3t a0
def b3G:=oO b3t c7
def b3K:=oO b3t d3
def b3L:=oO b3t h7
def b3I:=oO b3v a0
def b3J:=oO b3v c7
def b3H:=oO b3v d3
def b3M:=oO b3v h8
def b3N:=0xcccccccccc00cc00cccccccc88008800
def b3O:=0xf0f0f0f0f000f000f0f0f0f0a000a000
def b0_T : Nat := 0xfffe8000fffe8000fffe8000fffe8000
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,1,17)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ffe00007ffe00007ffe00007ffe000000000000000000000000000000000000017e8000017e8000017e8000017e8000000000000000000000000000000000000016800000168000001680000016800000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028000))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [155]
def b0_P : List Nat := []
noncomputable def b0_D6 : List StD := ([
([c0,b0,c5,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([j6,c0,b0,c5,c6,a0],0x1000000000000000),
([j7,c0,b0,c5,c6,a0],0x1000000000000000),
([j8,c0,b0,c5,c6,a0],0x1000000000000000),
([d1,c0,b0,c5,c6,a0],0x1000000000000000),
([f4,c0,b0,c5,c6,a0],0x1000000000000000),
([i3,c0,b0,c5,c6,a0],0x1000000000000000),
([f2,c0,b0,c5,c6,a0],0x1000000000000000),
([d2,c0,b0,c5,c6,a0],0x1000000000000000),
([f3,c0,b0,c5,c6,a0],0x1000000000000000),
([i0,c0,b0,c5,c6,a0],0x1000000000000000),
([c9,c0,b0,c5,c6,a0],0x1000000000000000),
([d6,c0,b0,c5,c6,a0],0x1000000000000000),
([e4,c0,b0,c5,c6,a0],0x1000000000000000),
([h9,c0,b0,c5,c6,a0],0x1000000000000000),
([f6,c0,b0,c5,c6,a0],0x1000000000000000),
([i5,c0,b0,c5,c6,a0],0x1000000000000000),
([e5,c0,b0,c5,c6,a0],0x1000000000000000),
([e7,c0,b0,c5,c6,a0],0x1000000000000000),
([d4,c0,b0,c5,c6,a0],0x1000000000000000),
([i4,c0,b0,c5,c6,a0],0x1000000000000000),
([d7,c0,b0,c5,c6,a0],0x1000000000000000),
([d9,c0,b0,c5,c6,a0],0x1000000000000000),
([f8,c0,b0,c5,c6,a0],0x1000000000000000),
([g8,c0,b0,c5,c6,a0],0x1000000000000000),
([c0,d3,b0,c5,c6,a0],0x1000000000000000),
([c0,f9,b0,c5,c6,a0],0x1000000000000000),
([c0,h7,b0,c5,c6,a0],0x1000000000000000),
([c0,b0,e3,c5,c6,a0],0x1000000000000000),
([c0,b0,g0,c5,c6,a0],0x1000000000000000),
([c0,b0,h8,c5,c6,a0],0x1000000000000000),
([c0,b0,c5,e6,c6,a0],0x1000000000000000),
([c0,b0,c5,f5,c6,a0],0x1000000000000000),
([c0,b0,c5,c8,c6,a0],0x1000000000000000),
([c0,b0,c5,c6,d8,a0],0x1000000000000000),
([c0,b0,c5,c6,e0,a0],0x1000000000000000),
([c0,b0,c5,c6,g4,a0],0x1000000000000000),
([c0,b0,c5,c6,a0,e8],0x1000000000000000),
([c0,b0,c5,c6,a0,e9],0x1000000000000000),
([c0,b0,c5,c6,a0,g9],0x1000000000000000),
([c0,b0,c5,c6,a0,d5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([d1,d2,c0,b0,c5],0x10000000000),
([j8,d6,c0,b0,c6],0x10000000000),
([j7,i5,c0,c5,c6],0x10000000000),
([j6,i4,b0,c5,c6],0x10000000000),
([f2,c9,c0,b0,a0],0x10000000000),
([i3,f6,c0,c5,a0],0x10000000000),
([f4,d4,b0,c5,a0],0x10000000000),
([w4,c0,b0,c5,a0],0x10000000000),
([w5,c0,b0,c5,a0],0x10000000000),
([z1,c0,b0,c5,a0],0x10000000000),
([y8,c0,b0,c5,a0],0x10000000000),
([y5,c0,b0,c5,a0],0x10000000000),
([y3,c0,b0,c5,a0],0x10000000000),
([c0,p7,b0,c5,a0],0x10000000000),
([c0,o9,b0,c5,a0],0x10000000000),
([c0,b0,s7,c5,a0],0x10000000000),
([c0,b0,o5,c5,a0],0x10000000000),
([c0,b0,c5,s3,a0],0x10000000000),
([c0,b0,c5,p4,a0],0x10000000000),
([c0,b0,c5,k2,a0],0x10000000000),
([c0,b0,c5,k6,a0],0x10000000000),
([c0,b0,c5,n0,a0],0x10000000000),
([i0,h9,c0,c6,a0],0x10000000000),
([f3,e7,b0,c6,a0],0x10000000000),
([z4,c0,b0,c6,a0],0x10000000000),
([x8,c0,b0,c6,a0],0x10000000000),
([y1,c0,b0,c6,a0],0x10000000000),
([w6,c0,b0,c6,a0],0x10000000000),
([y4,c0,b0,c6,a0],0x10000000000),
([y2,c0,b0,c6,a0],0x10000000000),
([q4,c0,b0,c6,a0],0x10000000000),
([c0,l7,b0,c6,a0],0x10000000000),
([c0,u2,b0,c6,a0],0x10000000000),
([c0,b0,n9,c6,a0],0x10000000000),
([c0,b0,t7,c6,a0],0x10000000000),
([c0,b0,q1,c6,a0],0x10000000000),
([c0,b0,m6,c6,a0],0x10000000000),
([c0,b0,k5,c6,a0],0x10000000000),
([e4,e5,c5,c6,a0],0x10000000000),
([z3,c0,c5,c6,a0],0x10000000000),
([y7,c0,c5,c6,a0],0x10000000000),
([x7,c0,c5,c6,a0],0x10000000000),
([z0,c0,c5,c6,a0],0x10000000000),
([x5,c0,c5,c6,a0],0x10000000000),
([x6,c0,c5,c6,a0],0x10000000000),
([q2,c0,c5,c6,a0],0x10000000000),
([l9,c0,c5,c6,a0],0x10000000000),
([c0,b0,n7,c6,a0],0x10000000000),
([c0,r7,c5,c6,a0],0x10000000000),
([c0,p0,c5,c6,a0],0x10000000000),
([c0,q9,c5,c6,a0],0x10000000000),
([c0,p9,c5,c6,a0],0x10000000000),
([c0,k1,c5,c6,a0],0x10000000000),
([c0,k9,c5,c6,a0],0x10000000000),
([z2,b0,c5,c6,a0],0x10000000000),
([y6,b0,c5,c6,a0],0x10000000000),
([x9,b0,c5,c6,a0],0x10000000000),
([y0,b0,c5,c6,a0],0x10000000000),
([y9,b0,c5,c6,a0],0x10000000000),
([x4,b0,c5,c6,a0],0x10000000000),
([t8,b0,c5,c6,a0],0x10000000000),
([s5,b0,c5,c6,a0],0x10000000000),
([c0,n6,c5,c6,a0],0x10000000000),
([r5,b0,c5,c6,a0],0x10000000000),
([s1,b0,c5,c6,a0],0x10000000000),
([q7,b0,c5,c6,a0],0x10000000000),
([s9,b0,c5,c6,a0],0x10000000000),
([k4,b0,c5,c6,a0],0x10000000000),
([k8,b0,c5,c6,a0],0x10000000000),
([n5,b0,c5,c6,a0],0x10000000000),
([s8,b0,c5,c6,a0],0x10000000000),
([q6,b0,c5,c6,a0],0x10000000000),
([s0,b0,c5,c6,a0],0x10000000000),
([r0,b0,c5,c6,a0],0x10000000000),
([s4,b0,c5,c6,a0],0x10000000000),
([j9,b0,c5,c6,a0],0x10000000000),
([c0,p8,c5,c6,a0],0x10000000000),
([c0,q8,c5,c6,a0],0x10000000000),
([c0,l8,c5,c6,a0],0x10000000000),
([c0,r6,c5,c6,a0],0x10000000000),
([c0,p5,c5,c6,a0],0x10000000000),
([c0,j3,c5,c6,a0],0x10000000000),
([b0,k3,c5,c6,a0],0x10000000000),
([c0,k0,c5,c6,a0],0x10000000000),
([d7,e3,c5,c6,a0],0x10000000000),
([c0,b0,q0,c6,a0],0x10000000000),
([c0,b0,t0,c6,a0],0x10000000000),
([c0,b0,l6,c6,a0],0x10000000000),
([c0,b0,t9,c6,a0],0x10000000000),
([c0,b0,o6,c6,a0],0x10000000000),
([c0,b0,q3,c6,a0],0x10000000000),
([b0,c5,k7,c6,a0],0x10000000000),
([c0,b0,m0,c6,a0],0x10000000000),
([d9,b0,e6,c6,a0],0x10000000000),
([c0,c5,m8,c6,a0],0x10000000000),
([c0,b0,m7,c6,a0],0x10000000000),
([c0,d3,f5,c6,a0],0x10000000000),
([c0,b0,c5,p3,a0],0x10000000000),
([c0,b0,c5,s2,a0],0x10000000000),
([c0,b0,c5,o0,a0],0x10000000000),
([c0,b0,c5,s6,a0],0x10000000000),
([c0,b0,c5,o8,a0],0x10000000000),
([c0,b0,c5,p6,a0],0x10000000000),
([b0,c5,c6,l0,a0],0x10000000000),
([c0,b0,c5,m5,a0],0x10000000000),
([f8,b0,c5,d8,a0],0x10000000000),
([c0,c5,c6,l4,a0],0x10000000000),
([c0,b0,c5,q5,a0],0x10000000000),
([c0,f9,c5,e0,a0],0x10000000000),
([c0,b0,c6,n4,a0],0x10000000000),
([c0,b0,c5,m9,a0],0x10000000000),
([c0,b0,g0,g4,a0],0x10000000000),
([g8,b0,c5,c6,e8],0x10000000000),
([c0,h7,c5,c6,e9],0x10000000000),
([c0,b0,h8,c6,g9],0x10000000000),
([c0,b0,c5,c8,d5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([g6,c0,b0,c5],0x1000000),
([l5,c0,b0,c6],0x1000000),
([r9,c0,c5,c6],0x1000000),
([r8,b0,c5,c6],0x1000000),
([v0,c0,b0,a0],0x1000000),
([D1,c0,c5,a0],0x1000000),
([u9,b0,c5,a0],0x1000000),
([D0,c0,c6,a0],0x1000000),
([u8,b0,c6,a0],0x1000000),
([u3,c5,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
theorem b0_C4x1:lv true b0_T b0_t 3 b0_D3 b0_D4 1:=lF (by decide +kernel)
theorem b0_C4x2:lv true b0_T b0_t 3 b0_D3 b0_D4 2:=lF (by decide +kernel)
theorem b0_C4x3:lv true b0_T b0_t 3 b0_D3 b0_D4 3:=lF (by decide +kernel)
theorem b0_C4x4:lv true b0_T b0_t 3 b0_D3 b0_D4 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  ))
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
theorem b0_C5x1:lv true b0_T b0_t 4 b0_D4 b0_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  ))
theorem b0_C6x0:lv true b0_T b0_t 5 b0_D5 b0_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 24 b0_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  ))
theorem b0_L : LowN true b0_R b0_T 7 := lowSearch b0_B b0_I6 (by decide +kernel)
def b1_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [155]
def b1_P : List Nat := []
noncomputable def b1_D4 : List StD := ([
([c0,b0,c5,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([f4,b0,c5,c6],0x1000000),
([e5,b0,c5,c6],0x1000000),
([e7,b0,c5,c6],0x1000000),
([d7,b0,c5,c6],0x1000000),
([d9,b0,c5,c6],0x1000000),
([b0,c5,c6,d8],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D2 : List StD := ([
([l7,b0,c6],0x1000),
([b0,M8,c6],0x1000),
([l9,c5,c6],0x1000),
([M7,c5,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D1 : List StD := []
theorem b1_I1 : LevelN true b1_T 1 b1_D1 := by intro s h; cases h
theorem b1_C2x0:lv true b1_T b1_t 1 b1_D1 b1_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := levelStep b1_B b1_W b1_I1 (chunks 24 b1_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C2x0
  ))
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
def b2_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [155]
def b2_P : List Nat := []
noncomputable def b2_D4 : List StD := ([
([c0,b0,c5,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D3 : List StD := ([
([f3,b0,c5,c6],0x1000000),
([e4,b0,c5,c6],0x1000000),
([d4,b0,c5,c6],0x1000000),
([f8,b0,c5,c6],0x1000000),
([b0,e3,c5,c6],0x1000000),
([b0,c5,e6,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D2 : List StD := ([
([l8,c5,c6],0x1000),
([M9,c5,c6],0x1000),
([b0,l6,c6],0x1000),
([b0,N0,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D1 : List StD := []
theorem b2_I1 : LevelN true b2_T 1 b2_D1 := by intro s h; cases h
theorem b2_C2x0:lv true b2_T b2_t 1 b2_D1 b2_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := levelStep b2_B b2_W b2_I1 (chunks 24 b2_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C2x0
  ))
theorem b2_C3x0:lv true b2_T b2_t 2 b2_D2 b2_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 24 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_L : LowN true b2_R b2_T 5 := lowSearch b2_B b2_I4 (by decide +kernel)
def b3_T : Nat := 0xffffffeef8000000ffffffeef8000000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,24,28),(3,19,27),(4,11,27),(5,1,33)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x1111111111111111,5,[2, 3, 4, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x5050505050505050,5,[1, 3, 4, 5]) := mkSlice (w:=4) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S3 : SliceN true b3_R b3_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]),(0x1111111111111111,5,[2, 3, 4, 5]),(0x5050505050505050,5,[1, 3, 4, 5]),(0x3030303030303030,5,[0, 3, 4, 5])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,b3_S3,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,2,3)]),(0,[(2,2,4)]),(0,[(2,3,4)]),(0,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(3,0,4)]),(0,[(3,1,4)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,1,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(2,[(1,0,1)]),(0,[(3,0,2),(1,1,5)]),(0,[(3,0,2),(1,3,5)]),(0,[(3,0,2),(2,3,5)]),(2,[(1,0,2)]),(0,[(3,0,3),(1,1,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(2,2,5)]),(2,[(3,0,3)]),(0,[(1,0,4),(3,1,5)]),(0,[(1,0,4),(0,2,5)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(0,3,5)]),(0,[(1,0,4),(3,3,5)]),(3,[(1,0,1)]),(0,[(3,1,2),(1,0,5)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,1,2),(2,3,5)]),(3,[(1,0,2)]),(0,[(3,1,3),(1,0,5)]),(0,[(3,1,3),(1,2,5)]),(0,[(3,1,3),(2,2,5)]),(3,[(3,0,3)]),(0,[(1,1,4),(3,0,5)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(3,2,5)]),(0,[(1,1,4),(0,3,5)]),(0,[(1,1,4),(3,3,5)]),(0,[(0,2,3),(1,2,3)]),(0,[(2,2,3),(1,0,5)]),(0,[(2,2,3),(2,0,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(2,2,3),(2,1,5)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,2,3),(1,0,5)]),(0,[(3,2,3),(2,0,5)]),(0,[(3,2,3),(1,1,5)]),(0,[(3,2,3),(2,1,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(2,1,5)]),(0,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(1,2,4)]),(0,[(1,2,4),(0,0,5)]),(0,[(1,2,4),(3,0,5)]),(0,[(1,2,4),(0,1,5)]),(0,[(1,2,4),(3,1,5)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,4),(3,3,5)]),(0,[(2,2,4),(3,2,4)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(1,3,4)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(3,0,5)]),(0,[(1,3,4),(0,1,5)]),(0,[(1,3,4),(3,1,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(3,2,5)]),(0,[(2,3,4),(3,3,4)])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(8,0)],0x10000000ff00000010000000000000000000000000000000000000000007ffffee0000000007ffffee0000000000000000000000000000000000000000001107eef8000000001107eef80000000000000000000000000000000000000000001106f800000000001106f8000000000000000000000000000000000000000000010078000000000001007800000000000000000000000000000000000000000000441800000000000044180000000000000000000000000000000000000000000022080000000000002208000000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,155]
def b3_P : List Nat := [59,64,73,74,75,80,81,82,87,88,89,94,95,96,60,62,65,67,69,71,77,79,83,85,91,93,12,14,17,19,22,23,24,25,26,27,28,29,30,31,32,35,36,39,40,45,46,49,50,53,54,13,15,16,18,20,21,33,34,37,38,41,42,43,44,47,48,51,52,55,56,57,58,61,63,66,68,70,72,76,78,84,86,90,92]
noncomputable def b3_D8 : List StD := ([
([c0,b0,c5,c6,a0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D7 : List StD := ([
([c9,c0,b0,c6,a0,c7],0x1000000000000000),
([d6,c0,b0,c6,a0,c7],0x1000000000000000),
([c0,b0,c6,a0,c7,g7],0x1000000000000000),
([i9,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([j0,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,a0,c7],0x100004804804800000000000004800),
([u5,c0,b0,c5,c6,a0,c7],0x100004f04f04f00000000000004f00),
([d2,c0,b0,c5,c6,a0,c7],0x100004904904900000000000004900),
([u4,c0,b0,c5,c6,a0,c7],0x100004c04c04c00000000000004c00),
([f6,c0,b0,c5,c6,a0,c7],0x100006f06f06f000000000000000),
([i5,c0,b0,c5,c6,a0,c7],0x1000078078078000000000000000),
([B8,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d4,c0,b0,c5,c6,a0,c7],0x100006c06c06c000000000000000),
([i4,c0,b0,c5,c6,a0,c7],0x100006d06d06d000000000000000),
([B7,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c8,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,i6,c6,a0,c7],0x100000004a04a04a04a00000000000),
([c0,b0,c5,c6,d8,a0,c7],0x100000003b03b03b03b00000000000),
([c0,b0,c5,c6,e0,a0,c7],0x100000003d03d03d03d00000000000),
([c0,b0,c5,c6,i7,a0,c7],0x100000004d04d04d04d00000000000),
([c0,b0,c5,c6,a0,e8,c7],0x100000003c03c03c03c00000000000),
([c0,b0,c5,c6,a0,e9,c7],0x100000003e03e03e03e00000000000),
([c0,b0,c5,c6,a0,d5,c7],0x100000003f03f03f03f00000000000),
([c0,b0,c5,c6,a0,c7,v9],0x1000000006e06e06e00000000000),
([c0,b0,c5,c6,a0,c7,w7],0x1000000007907907900000000000),
([c0,b0,c5,c6,a0,c7,g5],0x100000004b04b04b04b00000000000),
([c0,b0,c5,c6,a0,c7,f7],0x100000004e04e04e04e00000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([j0,u5,c0,b0,c5,c6],0x101e00000001e00001e000),
([i9,u4,c0,b0,c5,a0],0x1018000000018000018000),
([d1,d2,c0,b0,c5,c7],0x1020000000200002000),
([w1,c0,b0,c5,c6,c7],0x1007070000000000700),
([w0,c0,b0,c5,c6,c7],0x1004040000000000400),
([w2,c0,b0,c5,a0,c7],0x1001a01a00000000001a00),
([w3,c0,b0,c5,a0,c7],0x1001d01d00000000001d00),
([c0,b0,c5,c6,j4,c7],0x1000060606000000000),
([c0,b0,A1,c6,a0,c7],0x1000000000000000),
([N8,c0,c5,c6,a0,c7],0x100005d5c05d5c05c5d000000000),
([w9,c0,c5,c6,a0,c7],0x100002e02e02e000000000),
([x3,c0,c5,c6,a0,c7],0x100003a03a03a000000000),
([c0,b0,c5,j5,a0,c7],0x100001c01c01c000000000),
([O8,b0,c5,c6,a0,c7],0x100006b6a06b6a06a6b000000000),
([w8,b0,c5,c6,a0,c7],0x100002d02d02d000000000),
([x2,b0,c5,c6,a0,c7],0x1000039039039000000000),
([v6,b0,c5,c6,a0,c7],0x100001f01f01f000000000),
([v1,b0,c5,c6,a0,c7],0x1000029029029000000000),
([j9,b0,c5,c6,a0,c7],0x100005f5e05f5e05e5f000000000),
([A0,b0,c5,c6,a0,c7],0x1000069680696806869000000000),
([c0,v7,c5,c6,a0,c7],0x1000028028028000000000),
([c0,v8,c5,c6,a0,c7],0x100002a02a02a000000000),
([c0,j3,c5,c6,a0,c7],0x1000059580595805859000000000),
([c0,z9,c5,c6,a0,c7],0x100005b5a05b5a05a5b000000000),
([c0,b0,z8,c6,a0,c7],0x1000000000000000),
([c0,b0,A2,c6,a0,c7],0x1000000000000000),
([b0,c5,c6,v2,a0,c7],0x100000002b02b002b00000),
([c0,c5,c6,v3,a0,c7],0x100000002c02c002c00000),
([c0,b0,c6,A3,a0,c7],0x1000000000000000),
([b0,c5,c6,a0,v4,c7],0x100000002f002f02f00000),
([c0,c5,c6,a0,v5,c7],0x1000000038003803800000),
([c0,b0,c5,c8,d5,c7],0x1000010101000000000),
([c0,b0,c5,c6,u6,c7],0x1000030303000000000),
([c0,b0,c5,a0,u7,c7],0x1000019019019000000000),
([c0,b0,c6,a0,c7,D4],0x1000000000000000),
([c0,b0,c6,a0,c7,D5],0x1000000000000000),
([c0,b0,c5,i6,a0,g5],0x1000050505000000000),
([c0,b0,c5,c6,i7,f7],0x100001b01b01b000000000),
([j0,u5,c0,b0,c5,c6,a0],0x1001e0000000000000000000),
([i9,u4,c0,b0,c5,c6,a0],0x100018000000000000000000),
([u4,c0,b0,c5,i6,c6,a0],0x1000000000000000000000),
([u5,c0,b0,c5,c6,i7,a0],0x1000000000000000000000),
([j0,u5,c0,b0,c5,c6,c7],0x1001e0000000000000000000),
([d1,u5,c0,b0,c5,c6,c7],0x1000000000000000000000),
([j0,d2,c0,b0,c5,c6,c7],0x1000000000000000000000),
([d1,d2,c0,b0,c5,c6,c7],0x10002000000000000000000),
([j0,i5,c0,b0,c5,c6,c7],0x1000000000000000000000),
([d1,i5,c0,b0,c5,c6,c7],0x1000000000000000000000),
([j0,i4,c0,b0,c5,c6,c7],0x1000000000000000000000),
([d1,i4,c0,b0,c5,c6,c7],0x1000000000000000000000),
([u5,c0,b0,c5,c8,c6,c7],0x1000000000000000000000),
([d2,c0,b0,c5,c8,c6,c7],0x1000000000000000000000),
([i5,c0,b0,c5,c8,c6,c7],0x1000000000000000000000),
([i4,c0,b0,c5,c8,c6,c7],0x1000000000000000000000),
([w0,c0,b0,c5,i6,c6,c7],0x10000004000000000000000),
([i9,d1,c0,b0,c5,a0,c7],0x1000000000000000000000),
([d1,d2,c0,b0,c5,a0,c7],0x10002000000000000000000),
([i9,u4,c0,b0,c5,a0,c7],0x100180000000000000000000),
([d2,u4,c0,b0,c5,a0,c7],0x1000000000000000000000),
([i9,f6,c0,b0,c5,a0,c7],0x1000000000000000000000),
([d2,f6,c0,b0,c5,a0,c7],0x1000000000000000000000),
([i9,d4,c0,b0,c5,a0,c7],0x1000000000000000000000),
([d2,d4,c0,b0,c5,a0,c7],0x1000000000000000000000),
([j0,c0,b0,c5,c6,i7,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,i7,c7],0x1000000000000000000000),
([c0,b0,c5,c8,c6,i7,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c8,a0,c7],0x1000000000000000000000),
([u4,c0,b0,c5,c8,a0,c7],0x1000000000000000000000),
([f6,c0,b0,c5,c8,a0,c7],0x1000000000000000000000),
([d4,c0,b0,c5,c8,a0,c7],0x1000000000000000000000),
([J4,i9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([J6,j0,c0,b0,c6,a0,c7],0x1000000000000000000000),
([i9,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([j0,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([d1,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([u5,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([d2,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([u4,c9,c0,b0,c6,a0,c7],0x1000000000000000000000),
([i9,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([j0,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([d1,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([u5,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([d2,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([u4,d6,c0,b0,c6,a0,c7],0x1000000000000000000000),
([i9,c0,b0,c5,i6,a0,c7],0x1000000000000000000000),
([d2,c0,b0,c5,i6,a0,c7],0x1000000000000000000000),
([f6,B8,c0,c5,c6,a0,c7],0x1000000000000000000000),
([i5,B8,c0,c5,c6,a0,c7],0x1000000000000000000000),
([d2,c0,D8,c5,c6,a0,c7],0x1000000000000000000019d00),
([d1,c0,D6,c5,c6,a0,c7],0x1000000000000000000019b00),
([d4,B7,b0,c5,c6,a0,c7],0x1000000000000000000000),
([i4,B7,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d2,D7,b0,c5,c6,a0,c7],0x1000000000000000000019c00),
([d1,B9,b0,c5,c6,a0,c7],0x1000000000000000000019a00),
([a0V,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0X,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0H,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0M,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0u,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0y,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([P2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0r,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0E,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0v,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0J,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0T,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([P4,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([O3,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0K,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([N2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0w,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0U,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([w2,c0,b0,c5,c6,a0,c7],0x10000001a000000000000000),
([F2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([F7,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([u5,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0A,c0,b0,c5,c6,a0,c7],0x1000001890000000000000000),
([a0O,c0,b0,c5,c6,a0,c7],0x1000001990000000000000000),
([w1,c0,b0,c5,c6,a0,c7],0x10000070000000000000000),
([I8,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0F,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([I4,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0s,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0W,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([w0,c0,b0,c5,c6,a0,c7],0x10000040000000000000000),
([w4,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([w5,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([u4,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0z,c0,b0,c5,c6,a0,c7],0x10000007f000000000000000),
([a0N,c0,b0,c5,c6,a0,c7],0x100000018f000000000000000),
([w3,c0,b0,c5,c6,a0,c7],0x10000001d000000000000000),
([P3,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([O2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0G,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0L,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([x5,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([w9,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([x3,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([N1,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0t,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0x,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([x4,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([w8,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([x2,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([a0B,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([I6,c0,b0,c5,c6,a0,c7],0x10000007d000000000000000),
([a0C,c0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,a0Y,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,a1b,b0,c5,c6,a0,c7],0x1000000000000000000000),
([d1,v6,b0,c5,c6,a0,c7],0x100000000000000000001f00),
([c0,v6,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,N7,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,a1e,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,F4,b0,c5,c6,a0,c7],0x1000007b0000000000000000),
([d2,v1,b0,c5,c6,a0,c7],0x100000000000000000002900),
([c0,v1,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,N4,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,a18,b0,c5,c6,a0,c7],0x1000000000000000000000),
([f6,j9,b0,c5,c6,a0,c7],0x1000000000000000000000),
([i5,A0,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,a0P,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,J2,b0,c5,c6,a0,c7],0x100000018d000000000000000),
([c0,a0Q,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,a0Z,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,a1c,c5,c6,a0,c7],0x1000000000000000000000),
([d1,c0,v7,c5,c6,a0,c7],0x100000000000000000002800),
([c0,b0,v7,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,O7,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,a1f,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,F9,c5,c6,a0,c7],0x10000018b0000000000000000),
([d2,c0,v8,c5,c6,a0,c7],0x100000000000000000002a00),
([c0,b0,v8,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,O5,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,a19,c5,c6,a0,c7],0x1000000000000000000000),
([d4,c0,j3,c5,c6,a0,c7],0x1000000000000000000000),
([i4,c0,z9,c5,c6,a0,c7],0x1000000000000000000000),
([d1,c0,b0,C0,c6,a0,c7],0x1000000000000000000000),
([u5,c0,b0,J7,c6,a0,c7],0x1000000000000000000000),
([d2,c0,b0,B2,c6,a0,c7],0x1000000000000000000000),
([u4,c0,b0,J5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c8,i6,a0,c7],0x1000000000000000000000),
([G0,c0,b0,c8,c6,a0,c7],0x1000000000000000000000),
([c9,c0,b0,c8,c6,a0,c7],0x1000000000000000000000),
([d6,c0,b0,c8,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,a0R,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,a1g,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,a1a,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,k2,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,k6,c6,a0,c7],0x1000000000000000000000),
([c9,c0,b0,i6,c6,a0,c7],0x1000000000000000000000),
([d6,c0,b0,i6,c6,a0,c7],0x1000000000000000000000),
([C2,c0,c5,i6,c6,a0,c7],0x1000000000019f00000000000),
([C1,b0,c5,i6,c6,a0,c7],0x1000000000019e00000000000),
([c0,b0,c5,i6,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,Q1,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,N9,c6,a0,c7],0x10000000007e000000000000),
([c0,b0,c5,J3,c6,a0,c7],0x100000000018e000000000000),
([c0,b0,c5,j5,c6,a0,c7],0x10000000001c000000000000),
([c0,b0,c5,c6,a1d,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,P8,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,Q2,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,J1,a0,c7],0x1000000000018c00000000000),
([c0,b0,c5,c6,P0,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,F6,a0,c7],0x100000000007c00000000000),
([c0,b0,c5,c6,O0,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,D2,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,l0,a0,c7],0x1000000000000000000000),
([i9,c0,b0,c5,d8,a0,c7],0x1000000000000000000000),
([d2,c0,b0,c5,d8,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,I5,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,v2,a0,c7],0x1000000000000000000000),
([b0,c5,i6,c6,v2,a0,c7],0x10000000000000002b000000),
([c0,b0,c5,c8,d8,a0,c7],0x1000000000000000000000),
([d4,b0,c5,c6,d8,a0,c7],0x1000000000000000000000),
([i4,b0,c5,c6,d8,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,D3,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,l4,a0,c7],0x1000000000000000000000),
([i9,c0,b0,c5,e0,a0,c7],0x1000000000000000000000),
([d2,c0,b0,c5,e0,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,I9,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,v3,a0,c7],0x1000000000000000000000),
([c0,c5,i6,c6,v3,a0,c7],0x10000000000000002c000000),
([c0,b0,c5,c8,e0,a0,c7],0x1000000000000000000000),
([f6,c0,c5,c6,e0,a0,c7],0x1000000000000000000000),
([i5,c0,c5,c6,e0,a0,c7],0x1000000000000000000000),
([c0,b0,i6,c6,A5,a0,c7],0x1000000000000000000000),
([w2,c0,b0,c5,i7,a0,c7],0x10000001a000000000000000),
([c9,c0,b0,c6,i7,a0,c7],0x1000000000000000000000),
([d6,c0,b0,c6,i7,a0,c7],0x1000000000000000000000),
([C6,c0,c5,c6,i7,a0,c7],0x10000000001ab000000000000),
([C5,b0,c5,c6,i7,a0,c7],0x10000000001aa000000000000),
([c0,b0,c5,c6,i7,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,P9,a0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,B1,a0,c7],0x1000000001880000000000000),
([c0,b0,c5,c6,O9,a0,c7],0x1000000001980000000000000),
([c0,b0,c5,c6,j4,a0,c7],0x10000000060000000000000),
([c0,b0,c5,c6,a0,a17,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,P6,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,Q0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,F8,c7],0x100000000018a000000000000),
([c0,b0,c5,c6,a0,P1,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,F3,c7],0x10000000007a000000000000),
([c0,b0,c5,c6,a0,O1,c7],0x1000000000000000000000),
([j0,c0,b0,c5,c6,e8,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,e8,c7],0x1000000000000000000000),
([c0,b0,c5,c8,c6,e8,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,F5,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,v4,c7],0x1000000000000000000000),
([b0,c5,c6,i7,a0,v4,c7],0x1000000000000002f0000000),
([d4,b0,c5,c6,a0,e8,c7],0x1000000000000000000000),
([i4,b0,c5,c6,a0,e8,c7],0x1000000000000000000000),
([j0,c0,b0,c5,c6,e9,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,e9,c7],0x1000000000000000000000),
([c0,b0,c5,c8,c6,e9,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,J0,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,v5,c7],0x1000000000000000000000),
([c0,c5,c6,i7,a0,v5,c7],0x100000000000000380000000),
([f6,c0,c5,c6,a0,e9,c7],0x1000000000000000000000),
([i5,c0,c5,c6,a0,e9,c7],0x1000000000000000000000),
([c0,b0,c6,i7,a0,A6,c7],0x1000000000000000000000),
([j0,c0,b0,c5,c6,d5,c7],0x1000000000000000000000),
([d1,c0,b0,c5,c6,d5,c7],0x1000000000000000000000),
([c0,b0,c5,i6,c6,u6,c7],0x10000000000300000000000),
([c0,b0,c5,c8,c6,d5,c7],0x10000000001000000000000),
([c0,b0,c5,c6,a0,G1,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,u7,c7],0x100000000001900000000000),
([c0,b0,c5,i7,a0,u7,c7],0x100000000001900000000000),
([i9,c0,b0,c5,a0,d5,c7],0x1000000000000000000000),
([d2,c0,b0,c5,a0,d5,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,u6,c7],0x10000000003000000000000),
([c0,b0,c5,c8,a0,d5,c7],0x10000000001000000000000),
([c9,c0,b0,c6,a0,d5,c7],0x1000000000000000000000),
([d6,c0,b0,c6,a0,d5,c7],0x1000000000000000000000),
([w6,c0,b0,c6,a0,d5,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,d5,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,I3,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,I7,c7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,P5],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,P7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,O4],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,O6],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,N3],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,N6],0x1000000000000000000000),
([N8,c0,c5,c6,a0,c7,v9],0x1000000000000000000000),
([B7,b0,c5,c6,a0,c7,v9],0x1000000000000000000000),
([b0,c5,c6,d8,a0,c7,v9],0x1000000000000000000000),
([b0,c5,c6,a0,e8,c7,v9],0x1000000000000000000000),
([B8,c0,c5,c6,a0,c7,w7],0x1000000000000000000000),
([O8,b0,c5,c6,a0,c7,w7],0x1000000000000000000000),
([c0,c5,c6,e0,a0,c7,w7],0x1000000000000000000000),
([c0,c5,c6,a0,e9,c7,w7],0x1000000000000000000000),
([i9,c0,b0,c5,c6,a0,g5],0x1000000000000000000000),
([c0,b0,c5,i6,c6,a0,g5],0x10000000005000000000000),
([j0,c0,b0,c5,c6,a0,f7],0x1000000000000000000000),
([c0,b0,c5,c6,i7,a0,f7],0x1000000001b0000000000000),
([i9,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([j0,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([d1,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([u5,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([d2,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([u4,c0,b0,c6,a0,c7,g7],0x1000000000000000000000),
([c0,b0,c8,c6,a0,c7,g7],0x1000000000000000000000),
([c0,b0,i6,c6,a0,c7,g7],0x1000000000000000000000),
([c0,b0,c6,i7,a0,c7,g7],0x1000000000000000000000),
([c0,b0,c6,a0,d5,c7,g7],0x1000000000000000000000),
([w1,c0,b0,c5,c6,c7,g5],0x10000700000000000000000),
([c0,b0,c5,c6,a0,c7,A4],0x1000000000000000000000),
([d1,c0,b0,c5,a0,c7,g5],0x1000000000000000000000),
([u4,c0,b0,c5,a0,c7,g5],0x1000000000000000000000),
([f6,c0,b0,c5,a0,c7,g5],0x1000000000000000000000),
([d4,c0,b0,c5,a0,c7,g5],0x1000000000000000000000),
([c0,b0,c5,c6,j4,c7,g5],0x10000000600000000000000),
([c9,c0,b0,c6,a0,c7,g5],0x1000000000000000000000),
([d6,c0,b0,c6,a0,c7,g5],0x1000000000000000000000),
([B3,c0,b0,c6,a0,c7,g5],0x1000000000000000000000),
([c0,b0,c5,i6,a0,c7,g5],0x10000000050000000000000),
([w9,c0,c5,c6,a0,c7,g5],0x100000002e00000000000000),
([w8,b0,c5,c6,a0,c7,g5],0x100000002d00000000000000),
([c0,C4,c5,c6,a0,c7,g5],0x100000001a900000000000000),
([C3,b0,c5,c6,a0,c7,g5],0x100000001a800000000000000),
([c0,b0,c5,c6,a0,c7,g5],0x1000000000000000000000),
([c0,b0,c5,d8,a0,c7,g5],0x1000000000000000000000),
([c0,b0,c5,e0,a0,c7,g5],0x1000000000000000000000),
([c0,b0,c5,a0,d5,c7,g5],0x1000000000000000000000),
([c0,b0,c6,a0,c7,g7,g5],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,a0q],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,a0D],0x1000000000000000000000),
([u5,c0,b0,c5,c6,c7,f7],0x1000000000000000000000),
([d2,c0,b0,c5,c6,c7,f7],0x1000000000000000000000),
([i5,c0,b0,c5,c6,c7,f7],0x1000000000000000000000),
([i4,c0,b0,c5,c6,c7,f7],0x1000000000000000000000),
([w3,c0,b0,c5,a0,c7,f7],0x100001d00000000000000000),
([c0,b0,c5,c6,i7,c7,f7],0x1000000001b0000000000000),
([c9,c0,b0,c6,a0,c7,f7],0x1000000000000000000000),
([d6,c0,b0,c6,a0,c7,f7],0x1000000000000000000000),
([B6,c0,b0,c6,a0,c7,f7],0x1000000000000000000000),
([x3,c0,c5,c6,a0,c7,f7],0x100000003a00000000000000),
([c0,b0,c5,j5,a0,c7,f7],0x100000001c00000000000000),
([x2,b0,c5,c6,a0,c7,f7],0x100000003900000000000000),
([c0,B5,c5,c6,a0,c7,f7],0x100000001ad00000000000000),
([B4,b0,c5,c6,a0,c7,f7],0x100000001ac00000000000000),
([c0,b0,c5,c6,a0,c7,f7],0x1000000000000000000000),
([c0,b0,c5,c6,e8,c7,f7],0x1000000000000000000000),
([c0,b0,c5,c6,e9,c7,f7],0x1000000000000000000000),
([c0,b0,c5,c6,d5,c7,f7],0x1000000000000000000000),
([c0,b0,c6,a0,c7,g7,f7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,N5],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,a0I],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,a0S],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([j2,c0,b0,c5,c6],0x10000000000),
([j1,c0,b0,c5,a0],0x10000000000),
([g6,c0,b0,c5,c7],0x10000000000),
([J6,j0,u5,c0,b0,c6],0x1000000000000000),
([j0,u5,c9,c0,b0,c6],0x1000000000000000),
([j0,u5,d6,c0,b0,c6],0x1000000000000000),
([j0,u5,c0,b0,c5,c6],0x1000000000000000),
([j0,j2,c0,b0,c5,c6],0x1000000000000000),
([u5,j2,c0,b0,c5,c6],0x1000000000000000),
([j0,c0,N7,b0,c5,c6],0x1000000000000000),
([j0,c0,b0,O7,c5,c6],0x1000000000000000),
([j0,u5,c0,b0,J7,c6],0x1000000000000000),
([j0,c0,b0,c5,c6,P8],0x1000000000000000),
([J4,i9,u4,c0,b0,a0],0x1000000000000000),
([i9,u4,c9,c0,b0,a0],0x1000000000000000),
([i9,u4,d6,c0,b0,a0],0x1000000000000000),
([i9,u4,c0,b0,c5,a0],0x1000000000000000),
([i9,j1,c0,b0,c5,a0],0x1000000000000000),
([u4,j1,c0,b0,c5,a0],0x1000000000000000),
([i9,c0,N4,b0,c5,a0],0x1000000000000000),
([i9,c0,b0,O5,c5,a0],0x1000000000000000),
([i9,u4,c0,b0,J5,a0],0x1000000000000000),
([j2,c0,b0,c5,c6,i7],0x1000000000000000),
([j1,c0,b0,c5,i6,a0],0x1000000000000000),
([j2,c0,b0,c5,c6,a0],0x1000000000000000),
([j1,c0,b0,c5,c6,a0],0x1000000000000000),
([i9,c0,b0,c5,a0,P6],0x1000000000000000),
([d1,d2,c9,c0,b0,c7],0x1000000000000000),
([d1,d2,d6,c0,b0,c7],0x1000000000000000),
([d1,d2,c0,D8,c5,c7],0x1000000000000000),
([d1,d2,c0,D6,c5,c7],0x1000000000000000),
([d1,d2,D7,b0,c5,c7],0x1000000000000000),
([d1,d2,B9,b0,c5,c7],0x1000000000000000),
([d1,d2,c0,b0,c5,c7],0x1000000000000000),
([F2,d2,c0,b0,c5,c7],0x1000000000000000),
([F7,d2,c0,b0,c5,c7],0x1000000000000000),
([d1,w4,c0,b0,c5,c7],0x1000000000000000),
([d1,w5,c0,b0,c5,c7],0x1000000000000000),
([d1,g6,c0,b0,c5,c7],0x1000000000000000),
([d2,g6,c0,b0,c5,c7],0x1000000000000000),
([d1,d2,v6,b0,c5,c7],0x1000000000000000),
([d1,d2,v1,b0,c5,c7],0x1000000000000000),
([d1,d2,c0,v7,c5,c7],0x1000000000000000),
([d1,d2,c0,v8,c5,c7],0x1000000000000000),
([d1,d2,c0,b0,C0,c7],0x1000000000000000),
([d1,d2,c0,b0,B2,c7],0x1000000000000000),
([P4,c0,b0,c5,c8,c7],0x1000000000000000),
([g6,c0,b0,c5,c8,c7],0x1000000000000000),
([x5,c0,b0,c5,c8,c7],0x1000000000000000),
([x4,c0,b0,c5,c8,c7],0x1000000000000000),
([a2Y,w0,c0,b0,c6,c7],0x1000000000000000),
([w1,c9,c0,b0,c6,c7],0x1000000000000000),
([w0,c9,c0,b0,c6,c7],0x1000000000000000),
([w1,d6,c0,b0,c6,c7],0x1000000000000000),
([w0,d6,c0,b0,c6,c7],0x1000000000000000),
([w1,B3,c0,b0,c6,c7],0x1000000000000000),
([d2,c0,b0,c5,Q1,c7],0x1000000000000000),
([C2,w0,c0,c5,c6,c7],0x1000000000000000),
([F7,i5,c0,c5,c6,c7],0x1000000000000000),
([w1,w9,c0,c5,c6,c7],0x1000000000000000),
([u5,c0,b0,c5,j5,c7],0x1000000000000000),
([d2,c0,b0,c5,j5,c7],0x1000000000000000),
([i5,c0,b0,c5,j5,c7],0x1000000000000000),
([i4,c0,b0,c5,j5,c7],0x1000000000000000),
([C1,w0,b0,c5,c6,c7],0x1000000000000000),
([F2,i4,b0,c5,c6,c7],0x1000000000000000),
([w1,w8,b0,c5,c6,c7],0x1000000000000000),
([w1,c0,C4,c5,c6,c7],0x1000000000000000),
([w1,C3,b0,c5,c6,c7],0x1000000000000000),
([a29,c0,b0,c5,c6,c7],0x1000000000000000),
([a1G,c0,b0,c5,c6,c7],0x1000000000000000),
([w1,c0,b0,c5,c6,c7],0x1000000000000000),
([a1o,c0,b0,c5,c6,c7],0x1000000000000000),
([a1R,c0,b0,c5,c6,c7],0x1000000000000000),
([j2,c0,b0,c5,c6,c7],0x1000000000000000),
([a1O,c0,b0,c5,c6,c7],0x1000000000000000),
([a1l,c0,b0,c5,c6,c7],0x1000000000000000),
([w0,c0,b0,c5,c6,c7],0x1000000000000000),
([g6,c0,b0,c5,c6,c7],0x1000000000000000),
([c0,a1r,b0,c5,c6,c7],0x1000000000000000),
([j0,v1,b0,c5,c6,c7],0x1000000000000000),
([d1,v1,b0,c5,c6,c7],0x1000000000000000),
([j0,A0,b0,c5,c6,c7],0x1000000000000000),
([d1,A0,b0,c5,c6,c7],0x1000000000000000),
([c0,b0,a1U,c5,c6,c7],0x1000000000000000),
([j0,c0,v8,c5,c6,c7],0x1000000000000000),
([d1,c0,v8,c5,c6,c7],0x1000000000000000),
([j0,c0,z9,c5,c6,c7],0x1000000000000000),
([d1,c0,z9,c5,c6,c7],0x1000000000000000),
([w1,c0,b0,a30,c6,c7],0x1000000000000000),
([j0,c0,b0,z8,c6,c7],0x1000000000000000),
([d1,c0,b0,z8,c6,c7],0x1000000000000000),
([u5,c0,b0,c5,c6,P5],0x1000000000000000),
([v1,b0,c5,c8,c6,c7],0x1000000000000000),
([A0,b0,c5,c8,c6,c7],0x1000000000000000),
([c0,v8,c5,c8,c6,c7],0x1000000000000000),
([c0,z9,c5,c8,c6,c7],0x1000000000000000),
([c0,b0,z8,c8,c6,c7],0x1000000000000000),
([d1,c0,b0,c5,Q2,c7],0x1000000000000000),
([c0,b0,c5,c6,a2K,c7],0x1000000000000000),
([j0,u5,c0,b0,c6,g7],0x1000000000000000),
([w1,c0,b0,c5,i6,g5],0x1000000000000000),
([w0,c0,b0,c5,i6,g5],0x1000000000000000),
([j2,c0,b0,c5,c6,f7],0x1000000000000000),
([c0,b0,c5,c6,a28,c7],0x1000000000000000),
([c0,b0,c5,c8,J1,c7],0x1000000000000000),
([c0,b0,c5,c6,a1F,c7],0x1000000000000000),
([c0,b0,c5,c8,F6,c7],0x1000000000000000),
([w0,b0,c5,c6,v2,c7],0x1000000000000000),
([i4,b0,c5,c8,d8,c7],0x1000000000000000),
([w0,c0,c5,c6,v3,c7],0x1000000000000000),
([i5,c0,c5,c8,e0,c7],0x1000000000000000),
([w0,c0,b0,c6,A5,c7],0x1000000000000000),
([a38,w2,c0,b0,a0,c7],0x1000000000000000),
([w2,c9,c0,b0,a0,c7],0x1000000000000000),
([w3,c9,c0,b0,a0,c7],0x1000000000000000),
([w2,d6,c0,b0,a0,c7],0x1000000000000000),
([w3,d6,c0,b0,a0,c7],0x1000000000000000),
([w3,B6,c0,b0,a0,c7],0x1000000000000000),
([i9,c0,b0,A1,a0,c7],0x1000000000000000),
([d2,c0,b0,A1,a0,c7],0x1000000000000000),
([d1,c0,b0,c5,P9,c7],0x1000000000000000),
([d1,c0,b0,c5,j4,c7],0x1000000000000000),
([u4,c0,b0,c5,j4,c7],0x1000000000000000),
([f6,c0,b0,c5,j4,c7],0x1000000000000000),
([d4,c0,b0,c5,j4,c7],0x1000000000000000),
([C6,w2,c0,c5,a0,c7],0x1000000000000000),
([w5,f6,c0,c5,a0,c7],0x1000000000000000),
([w3,x3,c0,c5,a0,c7],0x1000000000000000),
([C5,w2,b0,c5,a0,c7],0x1000000000000000),
([w4,d4,b0,c5,a0,c7],0x1000000000000000),
([w3,x2,b0,c5,a0,c7],0x1000000000000000),
([a1Z,c0,b0,c5,a0,c7],0x1000000000000000),
([a1w,c0,b0,c5,a0,c7],0x1000000000000000),
([w2,c0,b0,c5,a0,c7],0x1000000000000000),
([w3,c0,B5,c5,a0,c7],0x1000000000000000),
([a2c,c0,b0,c5,a0,c7],0x1000000000000000),
([a1J,c0,b0,c5,a0,c7],0x1000000000000000),
([w3,B4,b0,c5,a0,c7],0x1000000000000000),
([w3,c0,b0,c5,a0,c7],0x1000000000000000),
([a1z,c0,b0,c5,a0,c7],0x1000000000000000),
([a22,c0,b0,c5,a0,c7],0x1000000000000000),
([j1,c0,b0,c5,a0,c7],0x1000000000000000),
([g6,c0,b0,c5,a0,c7],0x1000000000000000),
([a1C,c0,b0,c5,a0,c7],0x1000000000000000),
([i9,v6,b0,c5,a0,c7],0x1000000000000000),
([d2,v6,b0,c5,a0,c7],0x1000000000000000),
([i9,j9,b0,c5,a0,c7],0x1000000000000000),
([d2,j9,b0,c5,a0,c7],0x1000000000000000),
([c0,a25,b0,c5,a0,c7],0x1000000000000000),
([i9,c0,v7,c5,a0,c7],0x1000000000000000),
([d2,c0,v7,c5,a0,c7],0x1000000000000000),
([i9,c0,j3,c5,a0,c7],0x1000000000000000),
([d2,c0,j3,c5,a0,c7],0x1000000000000000),
([w3,c0,b0,a3a,a0,c7],0x1000000000000000),
([c0,b0,c5,j5,i7,c7],0x1000000000000000),
([c0,b0,A1,c8,a0,c7],0x1000000000000000),
([v6,b0,c5,c8,a0,c7],0x1000000000000000),
([j9,b0,c5,c8,a0,c7],0x1000000000000000),
([c0,v7,c5,c8,a0,c7],0x1000000000000000),
([c0,j3,c5,c8,a0,c7],0x1000000000000000),
([j0,c0,b0,c6,A3,c7],0x1000000000000000),
([d1,c0,b0,c6,A3,c7],0x1000000000000000),
([c0,b0,c8,c6,A3,c7],0x1000000000000000),
([c0,b0,c5,a2b,a0,c7],0x1000000000000000),
([c0,b0,c5,a1I,a0,c7],0x1000000000000000),
([c9,c0,b0,c6,j4,c7],0x1000000000000000),
([a2Z,c0,b0,c6,j4,c7],0x1000000000000000),
([d6,c0,b0,c6,j4,c7],0x1000000000000000),
([B3,c0,b0,c6,j4,c7],0x1000000000000000),
([c0,b0,c5,i6,j4,c7],0x1000000000000000),
([w9,c0,c5,c6,j4,c7],0x1000000000000000),
([w8,b0,c5,c6,j4,c7],0x1000000000000000),
([c0,C4,c5,c6,j4,c7],0x1000000000000000),
([C3,b0,c5,c6,j4,c7],0x1000000000000000),
([c0,b0,c5,c6,j4,c7],0x1000000000000000),
([c0,b0,c5,c6,a1n,c7],0x1000000000000000),
([c9,w9,c0,c6,a0,c7],0x1000000000000000),
([c9,x3,c0,c6,a0,c7],0x1000000000000000),
([d6,w9,c0,c6,a0,c7],0x1000000000000000),
([d6,x3,c0,c6,a0,c7],0x1000000000000000),
([B3,w9,c0,c6,a0,c7],0x1000000000000000),
([B6,x3,c0,c6,a0,c7],0x1000000000000000),
([c0,b0,c5,c6,a1Q,c7],0x1000000000000000),
([i9,c0,b0,A2,a0,c7],0x1000000000000000),
([d2,c0,b0,A2,a0,c7],0x1000000000000000),
([c9,w8,b0,c6,a0,c7],0x1000000000000000),
([c9,x2,b0,c6,a0,c7],0x1000000000000000),
([d6,w8,b0,c6,a0,c7],0x1000000000000000),
([d6,x2,b0,c6,a0,c7],0x1000000000000000),
([B3,w8,b0,c6,a0,c7],0x1000000000000000),
([B6,x2,b0,c6,a0,c7],0x1000000000000000),
([a39,c0,b0,j5,a0,c7],0x1000000000000000),
([c9,c0,b0,j5,a0,c7],0x1000000000000000),
([d6,c0,b0,j5,a0,c7],0x1000000000000000),
([B6,c0,b0,j5,a0,c7],0x1000000000000000),
([a2n,c0,b0,c6,a0,c7],0x1000000000000000),
([a2e,c0,b0,c6,a0,c7],0x1000000000000000),
([a2E,c0,b0,c6,a0,c7],0x1000000000000000),
([a2C,c0,b0,c6,a0,c7],0x1000000000000000),
([a2B,c0,b0,c6,a0,c7],0x1000000000000000),
([a2z,c0,b0,c6,a0,c7],0x1000000000000000),
([a2l,c0,b0,c6,a0,c7],0x1000000000000000),
([a2q,c0,b0,c6,a0,c7],0x1000000000000000),
([a2v,c0,b0,c6,a0,c7],0x1000000000000000),
([a2t,c0,b0,c6,a0,c7],0x1000000000000000),
([a2g,c0,b0,c6,a0,c7],0x1000000000000000),
([a2i,c0,b0,c6,a0,c7],0x1000000000000000),
([c9,v6,b0,c6,a0,c7],0x1000000000000000),
([d6,v6,b0,c6,a0,c7],0x1000000000000000),
([c9,v1,b0,c6,a0,c7],0x1000000000000000),
([d6,v1,b0,c6,a0,c7],0x1000000000000000),
([c9,c0,v7,c6,a0,c7],0x1000000000000000),
([d6,c0,v7,c6,a0,c7],0x1000000000000000),
([c9,c0,v8,c6,a0,c7],0x1000000000000000),
([d6,c0,v8,c6,a0,c7],0x1000000000000000),
([w9,w8,c5,c6,a0,c7],0x1000000000000000),
([x3,x2,c5,c6,a0,c7],0x1000000000000000),
([x3,c0,c5,j5,a0,c7],0x1000000000000000),
([a3d,c0,c5,c6,a0,c7],0x1000000000000000),
([a33,c0,c5,c6,a0,c7],0x1000000000000000),
([a3g,c0,c5,c6,a0,c7],0x1000000000000000),
([a1E,c0,c5,c6,a0,c7],0x1000000000000000),
([a36,c0,c5,c6,a0,c7],0x1000000000000000),
([a1H,c0,c5,c6,a0,c7],0x1000000000000000),
([w9,C3,c5,c6,a0,c7],0x1000000000000000),
([x3,B4,c5,c6,a0,c7],0x1000000000000000),
([a2I,c0,c5,c6,a0,c7],0x1000000000000000),
([w9,c0,c5,c6,a0,c7],0x1000000000000000),
([a1m,c0,c5,c6,a0,c7],0x1000000000000000),
([x3,c0,c5,c6,a0,c7],0x1000000000000000),
([a1x,c0,c5,c6,a0,c7],0x1000000000000000),
([a2O,c0,c5,c6,a0,c7],0x1000000000000000),
([x2,b0,c5,j5,a0,c7],0x1000000000000000),
([c0,B5,c5,j5,a0,c7],0x1000000000000000),
([B4,b0,c5,j5,a0,c7],0x1000000000000000),
([c0,b0,c5,j5,a0,c7],0x1000000000000000),
([v1,D8,c5,c6,a0,c7],0x1000000000000000),
([c0,b0,c5,a1y,a0,c7],0x1000000000000000),
([c0,b0,c5,a21,a0,c7],0x1000000000000000),
([v6,D6,c5,c6,a0,c7],0x1000000000000000),
([a3e,b0,c5,c6,a0,c7],0x1000000000000000),
([a34,b0,c5,c6,a0,c7],0x1000000000000000),
([a3f,b0,c5,c6,a0,c7],0x1000000000000000),
([a27,b0,c5,c6,a0,c7],0x1000000000000000),
([a35,b0,c5,c6,a0,c7],0x1000000000000000),
([a2a,b0,c5,c6,a0,c7],0x1000000000000000),
([w8,C4,c5,c6,a0,c7],0x1000000000000000),
([x2,B5,c5,c6,a0,c7],0x1000000000000000),
([a2H,b0,c5,c6,a0,c7],0x1000000000000000),
([w8,b0,c5,c6,a0,c7],0x1000000000000000),
([a1P,b0,c5,c6,a0,c7],0x1000000000000000),
([x2,b0,c5,c6,a0,c7],0x1000000000000000),
([a20,b0,c5,c6,a0,c7],0x1000000000000000),
([a2N,b0,c5,c6,a0,c7],0x1000000000000000),
([a2R,b0,c5,c6,a0,c7],0x1000000000000000),
([a2V,b0,c5,c6,a0,c7],0x1000000000000000),
([a1V,b0,c5,c6,a0,c7],0x1000000000000000),
([a26,b0,c5,c6,a0,c7],0x1000000000000000),
([c0,a2S,c5,c6,a0,c7],0x1000000000000000),
([c0,a2W,c5,c6,a0,c7],0x1000000000000000),
([Q6,b0,c5,c6,a0,c7],0x1000000000000000),
([a2P,b0,c5,c6,a0,c7],0x1000000000000000),
([v6,b0,c5,c6,a0,c7],0x1000000000000000),
([a1K,b0,c5,c6,a0,c7],0x1000000000000000),
([c0,a1s,c5,c6,a0,c7],0x1000000000000000),
([c0,a1D,c5,c6,a0,c7],0x1000000000000000),
([a1L,b0,c5,c6,a0,c7],0x1000000000000000),
([a2T,b0,c5,c6,a0,c7],0x1000000000000000),
([v1,b0,c5,c6,a0,c7],0x1000000000000000),
([a1W,b0,c5,c6,a0,c7],0x1000000000000000),
([Q5,b0,c5,c6,a0,c7],0x1000000000000000),
([a1S,b0,c5,c6,a0,c7],0x1000000000000000),
([a23,b0,c5,c6,a0,c7],0x1000000000000000),
([S2,b0,c5,c6,a0,c7],0x1000000000000000),
([c0,Q4,c5,c6,a0,c7],0x1000000000000000),
([B9,v7,c5,c6,a0,c7],0x1000000000000000),
([c0,a2Q,c5,c6,a0,c7],0x1000000000000000),
([c0,v7,c5,c6,a0,c7],0x1000000000000000),
([v6,v7,c5,c6,a0,c7],0x1000000000000000),
([c0,a1h,c5,c6,a0,c7],0x1000000000000000),
([c0,a1i,c5,c6,a0,c7],0x1000000000000000),
([D7,v8,c5,c6,a0,c7],0x1000000000000000),
([c0,a2U,c5,c6,a0,c7],0x1000000000000000),
([c0,v8,c5,c6,a0,c7],0x1000000000000000),
([v1,v8,c5,c6,a0,c7],0x1000000000000000),
([c0,a1t,c5,c6,a0,c7],0x1000000000000000),
([c0,Q3,c5,c6,a0,c7],0x1000000000000000),
([c0,a1p,c5,c6,a0,c7],0x1000000000000000),
([c0,a1A,c5,c6,a0,c7],0x1000000000000000),
([c0,S1,c5,c6,a0,c7],0x1000000000000000),
([c0,b0,a2p,c6,a0,c7],0x1000000000000000),
([v6,b0,C0,c6,a0,c7],0x1000000000000000),
([c0,v7,C0,c6,a0,c7],0x1000000000000000),
([c0,b0,a2s,c6,a0,c7],0x1000000000000000),
([c0,b0,a2u,c6,a0,c7],0x1000000000000000),
([c0,b0,R1,c6,a0,c7],0x1000000000000000),
([v1,b0,B2,c6,a0,c7],0x1000000000000000),
([c0,v8,B2,c6,a0,c7],0x1000000000000000),
([c0,b0,a2h,c6,a0,c7],0x1000000000000000),
([c0,b0,a2k,c6,a0,c7],0x1000000000000000),
([b0,A1,R2,c6,a0,c7],0x1000000000000000),
([b0,z8,Q7,c6,a0,c7],0x1000000000000000),
([c0,A1,R3,c6,a0,c7],0x1000000000000000),
([c0,z8,Q8,c6,a0,c7],0x1000000000000000),
([c0,b0,c8,A2,a0,c7],0x1000000000000000),
([c0,b0,a2w,c6,a0,c7],0x1000000000000000),
([c0,b0,a2o,c6,a0,c7],0x1000000000000000),
([c0,b0,a2A,c6,a0,c7],0x1000000000000000),
([c0,b0,c6,a2y,a0,c7],0x1000000000000000),
([c0,b0,c6,a2r,a0,c7],0x1000000000000000),
([c0,b0,c5,a24,a0,c7],0x1000000000000000),
([f6,c0,c5,P0,a0,c7],0x1000000000000000),
([c0,b0,c5,a1B,a0,c7],0x1000000000000000),
([d4,b0,c5,O0,a0,c7],0x1000000000000000),
([b0,c5,c6,a2F,a0,c7],0x1000000000000000),
([c0,b0,c5,d8,j4,c7],0x1000000000000000),
([i9,b0,c5,v2,a0,c7],0x1000000000000000),
([d2,b0,c5,v2,a0,c7],0x1000000000000000),
([I6,b0,c5,d8,a0,c7],0x1000000000000000),
([b0,c5,c8,v2,a0,c7],0x1000000000000000),
([c9,b0,c6,v2,a0,c7],0x1000000000000000),
([d6,b0,c6,v2,a0,c7],0x1000000000000000),
([C2,c5,c6,v2,a0,c7],0x1000000000000000),
([b0,c5,c6,v2,a0,c7],0x1000000000000000),
([b0,c5,c6,a3b,a0,c7],0x1000000000000000),
([b0,A2,c6,R7,a0,c7],0x1000000000000000),
([b0,c5,N9,d8,a0,c7],0x1000000000000000),
([c0,c5,c6,a2G,a0,c7],0x1000000000000000),
([c0,b0,c5,e0,j4,c7],0x1000000000000000),
([i9,c0,c5,v3,a0,c7],0x1000000000000000),
([d2,c0,c5,v3,a0,c7],0x1000000000000000),
([c0,J2,c5,e0,a0,c7],0x1000000000000000),
([c0,c5,c8,v3,a0,c7],0x1000000000000000),
([c9,c0,c6,v3,a0,c7],0x1000000000000000),
([d6,c0,c6,v3,a0,c7],0x1000000000000000),
([C1,c5,c6,v3,a0,c7],0x1000000000000000),
([c0,c5,c6,v3,a0,c7],0x1000000000000000),
([c0,c5,c6,a3c,a0,c7],0x1000000000000000),
([c0,A2,c6,R8,a0,c7],0x1000000000000000),
([c0,c5,J3,e0,a0,c7],0x1000000000000000),
([c5,c6,v2,v3,a0,c7],0x1000000000000000),
([b0,c5,c6,a1M,a0,c7],0x1000000000000000),
([c0,c5,c6,a1j,a0,c7],0x1000000000000000),
([b0,c6,v2,A5,a0,c7],0x1000000000000000),
([c0,c6,v3,A5,a0,c7],0x1000000000000000),
([c0,b0,c6,a2f,a0,c7],0x1000000000000000),
([c0,b0,c6,a2D,a0,c7],0x1000000000000000),
([d2,c0,b0,c5,Q0,c7],0x1000000000000000),
([c0,b0,c6,a0,a2x,c7],0x1000000000000000),
([c0,b0,c5,a0,a2J,c7],0x1000000000000000),
([u4,c0,b0,c5,a0,P7],0x1000000000000000),
([c0,b0,c6,a0,a2j,c7],0x1000000000000000),
([c0,b0,c5,c8,F8,c7],0x1000000000000000),
([c0,b0,c5,c6,a1T,c7],0x1000000000000000),
([i5,c0,c5,c6,P1,c7],0x1000000000000000),
([c0,b0,c5,c8,F3,c7],0x1000000000000000),
([c0,b0,c5,c6,a1q,c7],0x1000000000000000),
([i4,b0,c5,c6,O1,c7],0x1000000000000000),
([j0,b0,c5,c6,v4,c7],0x1000000000000000),
([d1,b0,c5,c6,v4,c7],0x1000000000000000),
([b0,c5,c8,c6,v4,c7],0x1000000000000000),
([d4,b0,c5,c8,e8,c7],0x1000000000000000),
([c0,b0,c5,j5,e8,c7],0x1000000000000000),
([F4,b0,c5,c6,e8,c7],0x1000000000000000),
([w2,b0,c5,a0,v4,c7],0x1000000000000000),
([c9,b0,c6,a0,v4,c7],0x1000000000000000),
([d6,b0,c6,a0,v4,c7],0x1000000000000000),
([C6,c5,c6,a0,v4,c7],0x1000000000000000),
([b0,c5,c6,a0,v4,c7],0x1000000000000000),
([b0,c5,c6,a0,a31,c7],0x1000000000000000),
([b0,c6,A3,a0,R9,c7],0x1000000000000000),
([b0,c5,c6,B1,e8,c7],0x1000000000000000),
([j0,c0,c5,c6,v5,c7],0x1000000000000000),
([d1,c0,c5,c6,v5,c7],0x1000000000000000),
([c0,c5,c8,c6,v5,c7],0x1000000000000000),
([f6,c0,c5,c8,e9,c7],0x1000000000000000),
([c0,b0,c5,j5,e9,c7],0x1000000000000000),
([c0,F9,c5,c6,e9,c7],0x1000000000000000),
([w2,c0,c5,a0,v5,c7],0x1000000000000000),
([c9,c0,c6,a0,v5,c7],0x1000000000000000),
([d6,c0,c6,a0,v5,c7],0x1000000000000000),
([C5,c5,c6,a0,v5,c7],0x1000000000000000),
([c0,c5,c6,a0,v5,c7],0x1000000000000000),
([c0,c5,c6,a0,a32,c7],0x1000000000000000),
([c5,c6,a0,v4,v5,c7],0x1000000000000000),
([c0,c6,A3,a0,S0,c7],0x1000000000000000),
([c0,c5,c6,O9,e9,c7],0x1000000000000000),
([i9,c0,b0,c6,a0,D4],0x1000000000000000),
([c0,b0,i6,c6,a0,D4],0x1000000000000000),
([j0,c0,b0,c6,a0,D5],0x1000000000000000),
([c0,b0,c6,i7,a0,D5],0x1000000000000000),
([b0,c5,c6,a0,a1X,c7],0x1000000000000000),
([c0,c5,c6,a0,a1u,c7],0x1000000000000000),
([w2,c0,b0,a0,A6,c7],0x1000000000000000),
([b0,c6,a0,v4,A6,c7],0x1000000000000000),
([c0,c6,a0,v5,A6,c7],0x1000000000000000),
([j0,c0,b0,c5,u7,c7],0x1000000000000000),
([d1,c0,b0,c5,u7,c7],0x1000000000000000),
([i9,c0,b0,c5,u6,c7],0x1000000000000000),
([d2,c0,b0,c5,u6,c7],0x1000000000000000),
([P2,c0,b0,c5,d5,c7],0x1000000000000000),
([g6,c0,b0,c5,d5,c7],0x1000000000000000),
([c0,b0,c5,c8,G1,c7],0x1000000000000000),
([c0,b0,c5,c6,a2M,c7],0x1000000000000000),
([c0,b0,c5,c8,u7,c7],0x1000000000000000),
([G0,c0,b0,c8,d5,c7],0x1000000000000000),
([c9,c0,b0,c8,d5,c7],0x1000000000000000),
([d6,c0,b0,c8,d5,c7],0x1000000000000000),
([w6,c0,b0,c8,d5,c7],0x1000000000000000),
([c0,b0,c5,c8,u6,c7],0x1000000000000000),
([c0,b0,c5,c8,d5,c7],0x1000000000000000),
([c9,c0,b0,c6,u6,c7],0x1000000000000000),
([d6,c0,b0,c6,u6,c7],0x1000000000000000),
([a2X,c0,b0,c6,u6,c7],0x1000000000000000),
([C2,c0,c5,c6,u6,c7],0x1000000000000000),
([c0,b0,c5,j5,u6,c7],0x1000000000000000),
([C1,b0,c5,c6,u6,c7],0x1000000000000000),
([c0,b0,c5,c6,u6,c7],0x1000000000000000),
([c0,b0,c5,j5,d5,c7],0x1000000000000000),
([b0,c5,c6,v2,u6,c7],0x1000000000000000),
([c0,c5,c6,v3,u6,c7],0x1000000000000000),
([c0,b0,c5,a0,a2L,c7],0x1000000000000000),
([c0,b0,c6,A5,u6,c7],0x1000000000000000),
([c0,b0,c6,a0,R6,c7],0x1000000000000000),
([c9,c0,b0,a0,u7,c7],0x1000000000000000),
([d6,c0,b0,a0,u7,c7],0x1000000000000000),
([a37,c0,b0,a0,u7,c7],0x1000000000000000),
([c0,b0,c5,j4,u7,c7],0x1000000000000000),
([C6,c0,c5,a0,u7,c7],0x1000000000000000),
([C5,b0,c5,a0,u7,c7],0x1000000000000000),
([c0,b0,c5,a0,u7,c7],0x1000000000000000),
([c0,b0,c5,j4,d5,c7],0x1000000000000000),
([b0,c5,a0,v4,u7,c7],0x1000000000000000),
([c0,c5,a0,v5,u7,c7],0x1000000000000000),
([c0,b0,a0,A6,u7,c7],0x1000000000000000),
([c0,b0,c5,c8,I3,c7],0x1000000000000000),
([c0,b0,c5,c6,a1k,c7],0x1000000000000000),
([b0,c5,c6,a0,S3,c7],0x1000000000000000),
([c0,b0,c5,a0,a1v,c7],0x1000000000000000),
([c0,b0,c5,c8,I7,c7],0x1000000000000000),
([c0,b0,c5,c6,a1N,c7],0x1000000000000000),
([c0,c5,c6,a0,S4,c7],0x1000000000000000),
([c0,b0,c5,a0,a1Y,c7],0x1000000000000000),
([R0,c0,c6,a0,c7,D4],0x1000000000000000),
([Q9,b0,c6,a0,c7,D4],0x1000000000000000),
([R5,c0,c6,a0,c7,D5],0x1000000000000000),
([R4,b0,c6,a0,c7,D5],0x1000000000000000),
([B8,c0,c5,c6,a0,O4],0x1000000000000000),
([B8,c0,c5,c6,a0,O6],0x1000000000000000),
([B7,b0,c5,c6,a0,N3],0x1000000000000000),
([B7,b0,c5,c6,a0,N6],0x1000000000000000),
([b0,c5,c6,I5,a0,v9],0x1000000000000000),
([b0,c5,c6,a0,F5,v9],0x1000000000000000),
([c0,c5,c6,I9,a0,w7],0x1000000000000000),
([c0,c5,c6,a0,J0,w7],0x1000000000000000),
([i9,u4,c0,b0,a0,g7],0x1000000000000000),
([P3,c0,b0,c6,a0,g7],0x1000000000000000),
([j1,c0,b0,c5,a0,g5],0x1000000000000000),
([c0,b0,c5,c6,i7,A4],0x1000000000000000),
([c0,b0,c5,i6,a0,A4],0x1000000000000000),
([c0,b0,c5,i6,j4,g5],0x1000000000000000),
([c9,c0,b0,i6,a0,g5],0x1000000000000000),
([d6,c0,b0,i6,a0,g5],0x1000000000000000),
([B3,c0,b0,i6,a0,g5],0x1000000000000000),
([C2,c0,c5,i6,a0,g5],0x1000000000000000),
([w9,c0,c5,i6,a0,g5],0x1000000000000000),
([C1,b0,c5,i6,a0,g5],0x1000000000000000),
([w8,b0,c5,i6,a0,g5],0x1000000000000000),
([c0,C4,c5,i6,a0,g5],0x1000000000000000),
([C3,b0,c5,i6,a0,g5],0x1000000000000000),
([c0,b0,c5,i6,a0,g5],0x1000000000000000),
([c0,b0,c5,I5,a0,g5],0x1000000000000000),
([b0,c5,i6,v2,a0,g5],0x1000000000000000),
([c0,b0,c5,I9,a0,g5],0x1000000000000000),
([c0,c5,i6,v3,a0,g5],0x1000000000000000),
([c0,b0,i6,A5,a0,g5],0x1000000000000000),
([w2,c0,b0,c5,i7,f7],0x1000000000000000),
([w3,c0,b0,c5,i7,f7],0x1000000000000000),
([c9,c0,b0,c6,i7,f7],0x1000000000000000),
([d6,c0,b0,c6,i7,f7],0x1000000000000000),
([B6,c0,b0,c6,i7,f7],0x1000000000000000),
([C6,c0,c5,c6,i7,f7],0x1000000000000000),
([x3,c0,c5,c6,i7,f7],0x1000000000000000),
([c0,b0,c5,j5,i7,f7],0x1000000000000000),
([C5,b0,c5,c6,i7,f7],0x1000000000000000),
([x2,b0,c5,c6,i7,f7],0x1000000000000000),
([c0,B5,c5,c6,i7,f7],0x1000000000000000),
([B4,b0,c5,c6,i7,f7],0x1000000000000000),
([c0,b0,c5,c6,i7,f7],0x1000000000000000),
([c0,b0,c6,a0,c7,a2m],0x1000000000000000),
([d1,d2,c0,b0,c7,g7],0x1000000000000000),
([w1,c0,b0,c6,c7,g7],0x1000000000000000),
([w0,c0,b0,c6,c7,g7],0x1000000000000000),
([w2,c0,b0,a0,c7,g7],0x1000000000000000),
([w3,c0,b0,a0,c7,g7],0x1000000000000000),
([c0,b0,c6,j4,c7,g7],0x1000000000000000),
([w9,c0,c6,a0,c7,g7],0x1000000000000000),
([x3,c0,c6,a0,c7,g7],0x1000000000000000),
([w8,b0,c6,a0,c7,g7],0x1000000000000000),
([x2,b0,c6,a0,c7,g7],0x1000000000000000),
([c0,b0,j5,a0,c7,g7],0x1000000000000000),
([v6,b0,c6,a0,c7,g7],0x1000000000000000),
([v1,b0,c6,a0,c7,g7],0x1000000000000000),
([c0,v7,c6,a0,c7,g7],0x1000000000000000),
([c0,v8,c6,a0,c7,g7],0x1000000000000000),
([b0,c6,v2,a0,c7,g7],0x1000000000000000),
([c0,c6,v3,a0,c7,g7],0x1000000000000000),
([b0,c6,a0,v4,c7,g7],0x1000000000000000),
([c0,c6,a0,v5,c7,g7],0x1000000000000000),
([c0,b0,c8,d5,c7,g7],0x1000000000000000),
([c0,b0,c6,u6,c7,g7],0x1000000000000000),
([c0,b0,a0,u7,c7,g7],0x1000000000000000),
([c0,b0,c6,a0,c7,a2d],0x1000000000000000),
([c0,b0,c5,c6,F5,f7],0x1000000000000000),
([b0,c5,c6,i7,v4,f7],0x1000000000000000),
([c0,b0,c5,c6,J0,f7],0x1000000000000000),
([c0,c5,c6,i7,v5,f7],0x1000000000000000),
([c0,b0,c5,i6,u6,g5],0x1000000000000000),
([c0,b0,c5,a0,G1,g5],0x1000000000000000),
([c0,b0,c5,d5,c7,A4],0x1000000000000000),
([c0,b0,c6,a0,g7,A4],0x1000000000000000),
([c0,b0,A1,a0,c7,g5],0x1000000000000000),
([v6,b0,c5,a0,c7,g5],0x1000000000000000),
([j9,b0,c5,a0,c7,g5],0x1000000000000000),
([c0,v7,c5,a0,c7,g5],0x1000000000000000),
([c0,j3,c5,a0,c7,g5],0x1000000000000000),
([c0,b0,A2,a0,c7,g5],0x1000000000000000),
([b0,c5,v2,a0,c7,g5],0x1000000000000000),
([c0,c5,v3,a0,c7,g5],0x1000000000000000),
([c0,b0,c5,u6,c7,g5],0x1000000000000000),
([c0,b0,i6,a0,g7,g5],0x1000000000000000),
([c0,b0,c6,i7,A6,f7],0x1000000000000000),
([c0,b0,c5,c6,G1,f7],0x1000000000000000),
([c0,b0,c5,i7,u7,f7],0x1000000000000000),
([v1,b0,c5,c6,c7,f7],0x1000000000000000),
([A0,b0,c5,c6,c7,f7],0x1000000000000000),
([c0,v8,c5,c6,c7,f7],0x1000000000000000),
([c0,z9,c5,c6,c7,f7],0x1000000000000000),
([c0,b0,z8,c6,c7,f7],0x1000000000000000),
([c0,b0,c6,A3,c7,f7],0x1000000000000000),
([b0,c5,c6,v4,c7,f7],0x1000000000000000),
([c0,c5,c6,v5,c7,f7],0x1000000000000000),
([c0,b0,c5,u7,c7,f7],0x1000000000000000),
([c0,b0,c6,i7,g7,f7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([a3E,j2,c0,b0,c5],0x10000000000),
([a3D,j2,c0,b0,c5],0x10000000000),
([w2,j2,c0,b0,c5],0x10000000000),
([j2,w3,c0,b0,c5],0x10000000000),
([a3w,j1,c0,b0,c5],0x10000000000),
([w1,j1,c0,b0,c5],0x10000000000),
([a3v,j1,c0,b0,c5],0x10000000000),
([w0,j1,c0,b0,c5],0x10000000000),
([j0,a3F,c0,b0,c6],0x10000000000),
([J6,j2,c0,b0,c6],0x10000000000),
([a3C,j2,c0,b0,c6],0x10000000000),
([j2,c9,c0,b0,c6],0x10000000000),
([j2,d6,c0,b0,c6],0x10000000000),
([j2,B6,c0,b0,c6],0x10000000000),
([a3B,j2,c0,c5,c6],0x10000000000),
([a3A,j2,c0,c5,c6],0x10000000000),
([C6,j2,c0,c5,c6],0x10000000000),
([j2,x3,c0,c5,c6],0x10000000000),
([j2,c0,b0,c5,j5],0x10000000000),
([a3z,j2,b0,c5,c6],0x10000000000),
([a3y,j2,b0,c5,c6],0x10000000000),
([C5,j2,b0,c5,c6],0x10000000000),
([j2,x2,b0,c5,c6],0x10000000000),
([j2,c0,B5,c5,c6],0x10000000000),
([j2,B4,b0,c5,c6],0x10000000000),
([j2,c0,b0,J7,c6],0x10000000000),
([i9,a3x,c0,b0,a0],0x10000000000),
([J4,j1,c0,b0,a0],0x10000000000),
([a3u,j1,c0,b0,a0],0x10000000000),
([j1,c9,c0,b0,a0],0x10000000000),
([j1,d6,c0,b0,a0],0x10000000000),
([j1,B3,c0,b0,a0],0x10000000000),
([j1,c0,b0,c5,j4],0x10000000000),
([a3t,j1,c0,c5,a0],0x10000000000),
([a3s,j1,c0,c5,a0],0x10000000000),
([C2,j1,c0,c5,a0],0x10000000000),
([j1,w9,c0,c5,a0],0x10000000000),
([a3r,j1,b0,c5,a0],0x10000000000),
([a3q,j1,b0,c5,a0],0x10000000000),
([C1,j1,b0,c5,a0],0x10000000000),
([j1,w8,b0,c5,a0],0x10000000000),
([j1,c0,C4,c5,a0],0x10000000000),
([j1,C3,b0,c5,a0],0x10000000000),
([j1,c0,b0,J5,a0],0x10000000000),
([j1,b0,c5,v2,a0],0x10000000000),
([j1,c0,c5,v3,a0],0x10000000000),
([j1,c0,b0,A5,a0],0x10000000000),
([j2,b0,c5,c6,v4],0x10000000000),
([j2,c0,c5,c6,v5],0x10000000000),
([j2,c0,b0,c6,A6],0x10000000000),
([g6,G0,c0,b0,c7],0x10000000000),
([g6,c9,c0,b0,c7],0x10000000000),
([g6,d6,c0,b0,c7],0x10000000000),
([g6,w6,c0,b0,c7],0x10000000000),
([j2,c0,b0,c5,u7],0x10000000000),
([j1,c0,b0,c5,u6],0x10000000000),
([g6,c0,a3n,c5,c7],0x10000000000),
([g6,c0,D8,c5,c7],0x10000000000),
([g6,c0,D6,c5,c7],0x10000000000),
([g6,a3m,b0,c5,c7],0x10000000000),
([g6,D7,b0,c5,c7],0x10000000000),
([g6,B9,b0,c5,c7],0x10000000000),
([a3h,c0,b0,c5,c7],0x10000000000),
([a3i,c0,b0,c5,c7],0x10000000000),
([g6,v6,b0,c5,c7],0x10000000000),
([g6,v1,b0,c5,c7],0x10000000000),
([g6,S5,b0,c5,c7],0x10000000000),
([g6,c0,v7,c5,c7],0x10000000000),
([g6,c0,v8,c5,c7],0x10000000000),
([g6,c0,S6,c5,c7],0x10000000000),
([g6,c0,b0,C0,c7],0x10000000000),
([g6,c0,b0,B2,c7],0x10000000000),
([g6,c0,b0,a3o,c7],0x10000000000),
([S5,b0,c5,c8,c7],0x10000000000),
([S2,b0,c5,c8,c7],0x10000000000),
([c0,S6,c5,c8,c7],0x10000000000),
([c0,S1,c5,c8,c7],0x10000000000),
([c0,b0,a3j,c8,c7],0x10000000000),
([c0,b0,c5,a3p,c7],0x10000000000),
([v1,b0,c5,j5,c7],0x10000000000),
([A0,b0,c5,j5,c7],0x10000000000),
([c0,v8,c5,j5,c7],0x10000000000),
([c0,z9,c5,j5,c7],0x10000000000),
([c0,b0,z8,j5,c7],0x10000000000),
([j2,c0,b0,c6,g7],0x10000000000),
([c0,b0,A1,j4,c7],0x10000000000),
([v6,b0,c5,j4,c7],0x10000000000),
([j9,b0,c5,j4,c7],0x10000000000),
([c0,v7,c5,j4,c7],0x10000000000),
([c0,j3,c5,j4,c7],0x10000000000),
([c0,b0,j5,A3,c7],0x10000000000),
([c0,b0,A2,j4,c7],0x10000000000),
([R0,Q9,c6,a0,c7],0x10000000000),
([R5,R4,c6,a0,c7],0x10000000000),
([R2,R3,c6,a0,c7],0x10000000000),
([Q7,Q8,c6,a0,c7],0x10000000000),
([b0,c5,v2,j4,c7],0x10000000000),
([c0,c5,v3,j4,c7],0x10000000000),
([c6,R7,R8,a0,c7],0x10000000000),
([b0,c5,j5,v4,c7],0x10000000000),
([c0,c5,j5,v5,c7],0x10000000000),
([c6,a0,R9,S0,c7],0x10000000000),
([c0,b0,c5,a3l,c7],0x10000000000),
([c0,b0,c5,a3k,c7],0x10000000000),
([c0,b0,c8,R6,c7],0x10000000000),
([b0,c5,c8,S3,c7],0x10000000000),
([c0,c5,c8,S4,c7],0x10000000000),
([j1,c0,b0,a0,g7],0x10000000000),
([c0,b0,c6,A3,A4],0x10000000000),
([c0,b0,A2,a0,A4],0x10000000000),
([g6,c0,b0,c7,g7],0x10000000000),
([c0,b0,A5,u6,g5],0x10000000000),
([c0,b0,d5,g7,A4],0x10000000000),
([c0,b0,u6,g7,g5],0x10000000000),
([c0,b0,A6,u7,f7],0x10000000000),
([c0,b0,u7,g7,f7],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
theorem b3_C4x1:lv true b3_T b3_t 3 b3_D3 b3_D4 1:=lF (by decide +kernel)
theorem b3_C4x2:lv true b3_T b3_t 3 b3_D3 b3_D4 2:=lF (by decide +kernel)
theorem b3_C4x3:lv true b3_T b3_t 3 b3_D3 b3_D4 3:=lF (by decide +kernel)
theorem b3_C4x4:lv true b3_T b3_t 3 b3_D3 b3_D4 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  · exact b3_C4x1
  · exact b3_C4x2
  · exact b3_C4x3
  · exact b3_C4x4
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
theorem b3_C5x1:lv true b3_T b3_t 4 b3_D4 b3_D5 1:=lF (by decide +kernel)
theorem b3_C5x2:lv true b3_T b3_t 4 b3_D4 b3_D5 2:=lF (by decide +kernel)
theorem b3_C5x3:lv true b3_T b3_t 4 b3_D4 b3_D5 3:=lF (by decide +kernel)
theorem b3_C5x4:lv true b3_T b3_t 4 b3_D4 b3_D5 4:=lF (by decide +kernel)
theorem b3_C5x5:lv true b3_T b3_t 4 b3_D4 b3_D5 5:=lF (by decide +kernel)
theorem b3_C5x6:lv true b3_T b3_t 4 b3_D4 b3_D5 6:=lF (by decide +kernel)
theorem b3_C5x7:lv true b3_T b3_t 4 b3_D4 b3_D5 7:=lF (by decide +kernel)
theorem b3_C5x8:lv true b3_T b3_t 4 b3_D4 b3_D5 8:=lF (by decide +kernel)
theorem b3_C5x9:lv true b3_T b3_t 4 b3_D4 b3_D5 9:=lF (by decide +kernel)
theorem b3_C5x10:lv true b3_T b3_t 4 b3_D4 b3_D5 10:=lF (by decide +kernel)
theorem b3_C5x11:lv true b3_T b3_t 4 b3_D4 b3_D5 11:=lF (by decide +kernel)
theorem b3_C5x12:lv true b3_T b3_t 4 b3_D4 b3_D5 12:=lF (by decide +kernel)
theorem b3_C5x13:lv true b3_T b3_t 4 b3_D4 b3_D5 13:=lF (by decide +kernel)
theorem b3_C5x14:lv true b3_T b3_t 4 b3_D4 b3_D5 14:=lF (by decide +kernel)
theorem b3_C5x15:lv true b3_T b3_t 4 b3_D4 b3_D5 15:=lF (by decide +kernel)
theorem b3_C5x16:lv true b3_T b3_t 4 b3_D4 b3_D5 16:=lF (by decide +kernel)
theorem b3_C5x17:lv true b3_T b3_t 4 b3_D4 b3_D5 17:=lF (by decide +kernel)
theorem b3_C5x18:lv true b3_T b3_t 4 b3_D4 b3_D5 18:=lF (by decide +kernel)
theorem b3_C5x19:lv true b3_T b3_t 4 b3_D4 b3_D5 19:=lF (by decide +kernel)
theorem b3_C5x20:lv true b3_T b3_t 4 b3_D4 b3_D5 20:=lF (by decide +kernel)
theorem b3_C5x21:lv true b3_T b3_t 4 b3_D4 b3_D5 21:=lF (by decide +kernel)
theorem b3_C5x22:lv true b3_T b3_t 4 b3_D4 b3_D5 22:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 23 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  · exact b3_C5x1
  · exact b3_C5x2
  · exact b3_C5x3
  · exact b3_C5x4
  · exact b3_C5x5
  · exact b3_C5x6
  · exact b3_C5x7
  · exact b3_C5x8
  · exact b3_C5x9
  · exact b3_C5x10
  · exact b3_C5x11
  · exact b3_C5x12
  · exact b3_C5x13
  · exact b3_C5x14
  · exact b3_C5x15
  · exact b3_C5x16
  · exact b3_C5x17
  · exact b3_C5x18
  · exact b3_C5x19
  · exact b3_C5x20
  · exact b3_C5x21
  · exact b3_C5x22
  ))
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
theorem b3_C6x1:lv true b3_T b3_t 5 b3_D5 b3_D6 1:=lF (by decide +kernel)
theorem b3_C6x2:lv true b3_T b3_t 5 b3_D5 b3_D6 2:=lF (by decide +kernel)
theorem b3_C6x3:lv true b3_T b3_t 5 b3_D5 b3_D6 3:=lF (by decide +kernel)
theorem b3_C6x4:lv true b3_T b3_t 5 b3_D5 b3_D6 4:=lF (by decide +kernel)
theorem b3_C6x5:lv true b3_T b3_t 5 b3_D5 b3_D6 5:=lF (by decide +kernel)
theorem b3_C6x6:lv true b3_T b3_t 5 b3_D5 b3_D6 6:=lF (by decide +kernel)
theorem b3_C6x7:lv true b3_T b3_t 5 b3_D5 b3_D6 7:=lF (by decide +kernel)
theorem b3_C6x8:lv true b3_T b3_t 5 b3_D5 b3_D6 8:=lF (by decide +kernel)
theorem b3_C6x9:lv true b3_T b3_t 5 b3_D5 b3_D6 9:=lF (by decide +kernel)
theorem b3_C6x10:lv true b3_T b3_t 5 b3_D5 b3_D6 10:=lF (by decide +kernel)
theorem b3_C6x11:lv true b3_T b3_t 5 b3_D5 b3_D6 11:=lF (by decide +kernel)
theorem b3_C6x12:lv true b3_T b3_t 5 b3_D5 b3_D6 12:=lF (by decide +kernel)
theorem b3_C6x13:lv true b3_T b3_t 5 b3_D5 b3_D6 13:=lF (by decide +kernel)
theorem b3_C6x14:lv true b3_T b3_t 5 b3_D5 b3_D6 14:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 15 (by omega) (by decide +kernel) (by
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
  ))
theorem b3_C7x0:lv true b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
theorem b3_C7x1:lv true b3_T b3_t 6 b3_D6 b3_D7 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  · exact b3_C7x1
  ))
theorem b3_C8x0:lv true b3_T b3_t 7 b3_D7 b3_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I8 : LevelN true b3_T 8 b3_D8 := levelStep b3_B b3_W b3_I7 (chunks 24 b3_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C8x0
  ))
theorem b3_L : LowN true b3_R b3_T 9 := lowSearch b3_B b3_I8 (by decide +kernel)
def b4_T : Nat := 0xeaeaea00eaaae800eaeaaa00aaaaa800
def b4_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,1,17),(5,9,41),(6,14,78)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 5, 6, 1, 2, 0]) := mkSlice (w:=8) b4_B b3_B b3_L (by decide +kernel)
def b4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 5, 6, 1, 2, 0])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x400040004000000000000000000000000000000000000000000000000000004002000000400040400200000000000000000000000000000000000000000000ea000002aa000040ea000002aa0000000000000000000000000000000000000000ea004002e8000040aa000002a8000000000000000000000000000000000040404a004000680040400a00000028000000000000000000000000000000000040404200400048004040020000000800000000000000000000000000000000002a2a2a002aaa28002a2aaa00aaaaa800))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D9 : List StD := ([
([c0,b0,c5,c6,a0,c7,d0],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D8 : List StD := []
theorem b4_I8 : LevelN true b4_T 8 b4_D8 := by intro s h; cases h
theorem b4_C9x0:lv true b4_T b4_t 8 b4_D8 b4_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I9 : LevelN true b4_T 9 b4_D9 := levelStep b4_B b4_W b4_I8 (chunks 24 b4_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C9x0
  ))
theorem b4_L : LowN true b4_R b4_T 10 := lowSearch b4_B b4_I9 (by decide +kernel)
def b5_T : Nat := 0xffffff00e0a0c000ffffff00e0a0c000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x1f5f3f00000000001f5f3f00000000000000000000000000000000000000000000ff1f0020a0000000ff1f0020a00000000000000000000000000000000000000000ff004020c0000000ff004020c0000000000000000000000000000000000000000f00e0a0c00000000f00e0a0c00000000000000000000000000000000000000003006020c000000003006020c000000000000000000000000000000000000000010020a040000000010020a04000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [155]
def b5_P : List Nat := []
noncomputable def b5_D6 : List StD := ([
([c0,b0,c5,c6,a0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([a3I,c0,b0,c6,a0,c7],0x1000000000000000),
([a3H,c0,c5,c6,a0,c7],0x1000000000000000),
([h9,c0,c5,c6,a0,c7],0x1000000000000000),
([f6,c0,c5,c6,a0,c7],0x1000000000000000),
([c0,d3,c5,c6,a0,c7],0x1000000000000000),
([c0,f9,c5,c6,a0,c7],0x1000000000000000),
([a3G,b0,c5,c6,a0,c7],0x1000000000000000),
([e7,b0,c5,c6,a0,c7],0x1000000000000000),
([i4,b0,c5,c6,a0,c7],0x1000000000000000),
([d9,b0,c5,c6,a0,c7],0x1000000000000000),
([g8,b0,c5,c6,a0,c7],0x1000000000000000),
([b0,c5,c6,a0,c7,v9],0x1000000000000000),
([c0,c5,c6,a0,c7,w7],0x1000000000000000),
([c0,b0,c6,a0,c7,g7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([b0,c5,c6,B1,c7],0x10000000000),
([d9,d3,c6,a0,c7],0x10000000000),
([c0,c5,J3,a0,c7],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b6_R : List Nat := [0, 1, 2]
def b6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D3 : List StD := ([
([c0,b0,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D2 : List StD := []
theorem b6_I2 : LevelN true b6_T 2 b6_D2 := by intro s h; cases h
theorem b6_C3x0:lv true b6_T b6_t 2 b6_D2 b6_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := levelStep b6_B b6_W b6_I2 (chunks 24 b6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C3x0
  ))
theorem b6_L : LowN true b6_R b6_T 4 := lowSearch b6_B b6_I3 (by decide +kernel)
def b7_T : Nat := 0xfef08800fef08800fef08800fef08800
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0xf000f00,4,[0, 1, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x76f0000076f0000076f0000076f00000000000000000000000000000000000000e7088000e7088000e7088000e7088000000000000000000000000000000000010f0080010f0080010f0080010f0080000000000000000000000000000000000043088000430880004308800043088000000000000000000000000000000000002108800021088000210880002108800))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,155]
def b7_P : List Nat := []
noncomputable def b7_D6 : List StD := ([
([c0,b0,c5,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([d6,c0,b0,c6,a0],0x10000000000),
([j6,c0,b0,c5,c6,a0],0x1000000000000000),
([j7,c0,b0,c5,c6,a0],0x1000000000000000),
([e4,c0,b0,c5,c6,a0],0x1000000000000000),
([i5,c0,b0,c5,c6,a0],0x1000000000000000),
([e5,c0,b0,c5,c6,a0],0x1000000000000000),
([i4,c0,b0,c5,c6,a0],0x1000000000000000),
([d7,c0,b0,c5,c6,a0],0x1000000000000000),
([g8,c0,b0,c5,c6,a0],0x1000000000000000),
([c0,h7,b0,c5,c6,a0],0x1000000000000000),
([c0,b0,e3,c5,c6,a0],0x1000000000000000),
([c0,b0,c5,c6,a0,e8],0x1000000000000000),
([c0,b0,c5,c6,a0,e9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([j7,i5,c0,c5,c6],0x10000000000),
([j6,i4,b0,c5,c6],0x10000000000),
([c0,b0,D9,c5,a0],0x10000000000),
([c0,b0,c5,k2,a0],0x10000000000),
([c0,b0,c5,k6,a0],0x10000000000),
([x8,c0,b0,c6,a0],0x10000000000),
([y1,c0,b0,c6,a0],0x10000000000),
([e4,e5,c5,c6,a0],0x10000000000),
([x7,c0,c5,c6,a0],0x10000000000),
([x6,c0,c5,c6,a0],0x10000000000),
([c0,k1,c5,c6,a0],0x10000000000),
([x9,b0,c5,c6,a0],0x10000000000),
([y0,b0,c5,c6,a0],0x10000000000),
([k4,b0,c5,c6,a0],0x10000000000),
([b0,k3,c5,c6,a0],0x10000000000),
([c0,k0,c5,c6,a0],0x10000000000),
([d7,e3,c5,c6,a0],0x10000000000),
([c0,b0,S7,c6,a0],0x10000000000),
([c0,b0,S8,c6,a0],0x10000000000),
([g8,b0,c5,c6,e8],0x10000000000),
([c0,h7,c5,c6,e9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D3 : List StD := ([
([r9,c0,c5,c6],0x1000000),
([r8,b0,c5,c6],0x1000000),
([b0,a3K,c5,a0],0x1000000),
([c0,a3J,c5,a0],0x1000000),
([d7,D9,c5,a0],0x1000000),
([u3,c5,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D2 : List StD := []
theorem b7_I2 : LevelN true b7_T 2 b7_D2 := by intro s h; cases h
theorem b7_C3x0:lv true b7_T b7_t 2 b7_D2 b7_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := levelStep b7_B b7_W b7_I2 (chunks 24 b7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C3x0
  ))
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
theorem b7_L : LowN true b7_R b7_T 7 := lowSearch b7_B b7_I6 (by decide +kernel)
def b8_T : Nat := 0xfffffc0080008000fffffc0080008000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,32,48),(5,10,42)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 3, 5]) := mkSlice (w:=1) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 3, 5])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x7fff7c00000000007fff7c00000000000000000000000000000000000000000003ff7c000000000003ff7c0000000000000000000000000000000000000000000003fc00800080000003fc00800080000000000000000000000000000000000000003c008000800000003c00800080000000000000000000000000000000000000000c008000800000000c00800080000000000000000000000000000000000000000400800080000000040080008000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D7 : List StD := ([
([c0,b0,c5,c6,a0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D6 : List StD := []
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := by intro s h; cases h
theorem b8_C7x0:lv true b8_T b8_t 6 b8_D6 b8_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 24 b8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  ))
theorem b8_L : LowN true b8_R b8_T 8 := lowSearch b8_B b8_I7 (by decide +kernel)
def b9_T : Nat := 0xfffe8000fffe8000fffe8000fffe8000
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,1,17)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
def b9_Z : List SliceD := []
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  intro s h; cases h
def b9_C : List (Nat × List (Nat × Nat × Nat)) := []
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,13),(0,11),(0,7),(0,10),(0,6)],0x5e8000005e8000005e8000005e80000000000000000000000000000000000005fe800005fe800005fe800005fe80000000000000000000000000000000000000be800000be800000be800000be8000000000000000000000000000000000000bfe80000bfe80000bfe80000bfe8000000000000000000000000000000000002ffe80002ffe80002ffe80002ffe8000000000000000000000000000000000007ffe00007ffe00007ffe00007ffe000000000000000000000000000000000000017e8000017e8000017e8000017e8000000000000000000000000000000000000016800000168000001680000016800000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [155]
def b9_P : List Nat := []
noncomputable def b9_D7 : List StD := ([
([c0,b0,c5,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D6 : List StD := ([
([j6,c0,b0,c5,c6,a0],0x1000000000000000),
([j7,c0,b0,c5,c6,a0],0x1000000000000000),
([j8,c0,b0,c5,c6,a0],0x1000000000000000),
([d1,c0,b0,c5,c6,a0],0x1000000000000000),
([f4,c0,b0,c5,c6,a0],0x1000000000000000),
([i3,c0,b0,c5,c6,a0],0x1000000000000000),
([f2,c0,b0,c5,c6,a0],0x1000000000000000),
([d2,c0,b0,c5,c6,a0],0x1000000000000000),
([f3,c0,b0,c5,c6,a0],0x1000000000000000),
([i0,c0,b0,c5,c6,a0],0x1000000000000000),
([c9,c0,b0,c5,c6,a0],0x1000000000000000),
([d6,c0,b0,c5,c6,a0],0x1000000000000000),
([e4,c0,b0,c5,c6,a0],0x1000000000000000),
([h9,c0,b0,c5,c6,a0],0x1000000000000000),
([f6,c0,b0,c5,c6,a0],0x1000000000000000),
([i5,c0,b0,c5,c6,a0],0x1000000000000000),
([e5,c0,b0,c5,c6,a0],0x1000000000000000),
([e7,c0,b0,c5,c6,a0],0x1000000000000000),
([d4,c0,b0,c5,c6,a0],0x1000000000000000),
([i4,c0,b0,c5,c6,a0],0x1000000000000000),
([d7,c0,b0,c5,c6,a0],0x1000000000000000),
([d9,c0,b0,c5,c6,a0],0x1000000000000000),
([f8,c0,b0,c5,c6,a0],0x1000000000000000),
([g8,c0,b0,c5,c6,a0],0x1000000000000000),
([c0,d3,b0,c5,c6,a0],0x1000000000000000),
([c0,f9,b0,c5,c6,a0],0x1000000000000000),
([c0,h7,b0,c5,c6,a0],0x1000000000000000),
([c0,b0,e3,c5,c6,a0],0x1000000000000000),
([c0,b0,g0,c5,c6,a0],0x1000000000000000),
([c0,b0,h8,c5,c6,a0],0x1000000000000000),
([c0,b0,c5,e6,c6,a0],0x1000000000000000),
([c0,b0,c5,f5,c6,a0],0x1000000000000000),
([c0,b0,c5,c8,c6,a0],0x1000000000000000),
([c0,b0,c5,c6,d8,a0],0x1000000000000000),
([c0,b0,c5,c6,e0,a0],0x1000000000000000),
([c0,b0,c5,c6,g4,a0],0x1000000000000000),
([c0,b0,c5,c6,a0,e8],0x1000000000000000),
([c0,b0,c5,c6,a0,e9],0x1000000000000000),
([c0,b0,c5,c6,a0,g9],0x1000000000000000),
([c0,b0,c5,c6,a0,d5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([d1,d2,c0,b0,c5],0x10000000000),
([j8,d6,c0,b0,c6],0x10000000000),
([j7,i5,c0,c5,c6],0x10000000000),
([j6,i4,b0,c5,c6],0x10000000000),
([f2,c9,c0,b0,a0],0x10000000000),
([f4,d4,b0,c5,a0],0x10000000000),
([w4,c0,b0,c5,a0],0x10000000000),
([w5,c0,b0,c5,a0],0x10000000000),
([z1,c0,b0,c5,a0],0x10000000000),
([y8,c0,b0,c5,a0],0x10000000000),
([y5,c0,b0,c5,a0],0x10000000000),
([y3,c0,b0,c5,a0],0x10000000000),
([c0,p7,b0,c5,a0],0x10000000000),
([c0,o9,b0,c5,a0],0x10000000000),
([c0,b0,s7,c5,a0],0x10000000000),
([c0,b0,o5,c5,a0],0x10000000000),
([c0,b0,c5,s3,a0],0x10000000000),
([c0,b0,c5,p4,a0],0x10000000000),
([c0,b0,c5,k2,a0],0x10000000000),
([c0,b0,c5,k6,a0],0x10000000000),
([c0,b0,c5,n0,a0],0x10000000000),
([f3,e7,b0,c6,a0],0x10000000000),
([z4,c0,b0,c6,a0],0x10000000000),
([x8,c0,b0,c6,a0],0x10000000000),
([y1,c0,b0,c6,a0],0x10000000000),
([w6,c0,b0,c6,a0],0x10000000000),
([y4,c0,b0,c6,a0],0x10000000000),
([y2,c0,b0,c6,a0],0x10000000000),
([q4,c0,b0,c6,a0],0x10000000000),
([c0,l7,b0,c6,a0],0x10000000000),
([c0,u2,b0,c6,a0],0x10000000000),
([c0,b0,n9,c6,a0],0x10000000000),
([c0,b0,t7,c6,a0],0x10000000000),
([c0,b0,q1,c6,a0],0x10000000000),
([c0,b0,m6,c6,a0],0x10000000000),
([c0,b0,k5,c6,a0],0x10000000000),
([e4,e5,c5,c6,a0],0x10000000000),
([z3,c0,c5,c6,a0],0x10000000000),
([y7,c0,c5,c6,a0],0x10000000000),
([x7,c0,c5,c6,a0],0x10000000000),
([z0,c0,c5,c6,a0],0x10000000000),
([x5,c0,c5,c6,a0],0x10000000000),
([x6,c0,c5,c6,a0],0x10000000000),
([q2,c0,c5,c6,a0],0x10000000000),
([l9,c0,c5,c6,a0],0x10000000000),
([c0,b0,n7,c6,a0],0x10000000000),
([c0,r7,c5,c6,a0],0x10000000000),
([c0,p0,c5,c6,a0],0x10000000000),
([c0,q9,c5,c6,a0],0x10000000000),
([c0,p9,c5,c6,a0],0x10000000000),
([c0,k1,c5,c6,a0],0x10000000000),
([c0,k9,c5,c6,a0],0x10000000000),
([z2,b0,c5,c6,a0],0x10000000000),
([y6,b0,c5,c6,a0],0x10000000000),
([x9,b0,c5,c6,a0],0x10000000000),
([y0,b0,c5,c6,a0],0x10000000000),
([y9,b0,c5,c6,a0],0x10000000000),
([x4,b0,c5,c6,a0],0x10000000000),
([t8,b0,c5,c6,a0],0x10000000000),
([s5,b0,c5,c6,a0],0x10000000000),
([c0,n6,c5,c6,a0],0x10000000000),
([r5,b0,c5,c6,a0],0x10000000000),
([s1,b0,c5,c6,a0],0x10000000000),
([q7,b0,c5,c6,a0],0x10000000000),
([s9,b0,c5,c6,a0],0x10000000000),
([k4,b0,c5,c6,a0],0x10000000000),
([k8,b0,c5,c6,a0],0x10000000000),
([n5,b0,c5,c6,a0],0x10000000000),
([s8,b0,c5,c6,a0],0x10000000000),
([q6,b0,c5,c6,a0],0x10000000000),
([s0,b0,c5,c6,a0],0x10000000000),
([r0,b0,c5,c6,a0],0x10000000000),
([s4,b0,c5,c6,a0],0x10000000000),
([j9,b0,c5,c6,a0],0x10000000000),
([c0,p8,c5,c6,a0],0x10000000000),
([c0,q8,c5,c6,a0],0x10000000000),
([c0,l8,c5,c6,a0],0x10000000000),
([c0,r6,c5,c6,a0],0x10000000000),
([c0,p5,c5,c6,a0],0x10000000000),
([c0,j3,c5,c6,a0],0x10000000000),
([b0,k3,c5,c6,a0],0x10000000000),
([c0,k0,c5,c6,a0],0x10000000000),
([d7,e3,c5,c6,a0],0x10000000000),
([c0,b0,q0,c6,a0],0x10000000000),
([c0,b0,t0,c6,a0],0x10000000000),
([c0,b0,l6,c6,a0],0x10000000000),
([c0,b0,t9,c6,a0],0x10000000000),
([c0,b0,o6,c6,a0],0x10000000000),
([c0,b0,q3,c6,a0],0x10000000000),
([b0,c5,k7,c6,a0],0x10000000000),
([c0,b0,m0,c6,a0],0x10000000000),
([d9,b0,e6,c6,a0],0x10000000000),
([c0,c5,m8,c6,a0],0x10000000000),
([c0,b0,m7,c6,a0],0x10000000000),
([c0,d3,f5,c6,a0],0x10000000000),
([c0,b0,c5,p3,a0],0x10000000000),
([c0,b0,c5,s2,a0],0x10000000000),
([c0,b0,c5,o0,a0],0x10000000000),
([c0,b0,c5,s6,a0],0x10000000000),
([c0,b0,c5,o8,a0],0x10000000000),
([c0,b0,c5,p6,a0],0x10000000000),
([b0,c5,c6,l0,a0],0x10000000000),
([c0,b0,c5,m5,a0],0x10000000000),
([f8,b0,c5,d8,a0],0x10000000000),
([c0,c5,c6,l4,a0],0x10000000000),
([c0,b0,c5,q5,a0],0x10000000000),
([c0,f9,c5,e0,a0],0x10000000000),
([c0,b0,c6,n4,a0],0x10000000000),
([c0,b0,c5,m9,a0],0x10000000000),
([c0,b0,g0,g4,a0],0x10000000000),
([g8,b0,c5,c6,e8],0x10000000000),
([c0,h7,c5,c6,e9],0x10000000000),
([c0,b0,h8,c6,g9],0x10000000000),
([c0,b0,c5,c8,d5],0x10000000000),
([d1,d2,c0,b0,c5,c6],0x1000000000000000),
([j8,d6,c0,b0,c5,c6],0x1000000000000000),
([j7,i5,c0,b0,c5,c6],0x1000000000000000),
([j6,i4,c0,b0,c5,c6],0x1000000000000000),
([i4,g8,c0,b0,c5,c6],0x1000000000000000),
([i5,c0,h7,b0,c5,c6],0x1000000000000000),
([d6,c0,b0,h8,c5,c6],0x1000000000000000),
([d2,c0,b0,c5,c8,c6],0x1000000000000000),
([d1,d2,c0,b0,c5,a0],0x1000000000000000),
([f4,d2,c0,b0,c5,a0],0x1000000000000000),
([i3,d2,c0,b0,c5,a0],0x1000000000000000),
([f2,d2,c0,b0,c5,a0],0x1000000000000000),
([d1,c9,c0,b0,c5,a0],0x1000000000000000),
([f4,c9,c0,b0,c5,a0],0x1000000000000000),
([i3,c9,c0,b0,c5,a0],0x1000000000000000),
([f2,c9,c0,b0,c5,a0],0x1000000000000000),
([d1,f6,c0,b0,c5,a0],0x1000000000000000),
([f4,f6,c0,b0,c5,a0],0x1000000000000000),
([i3,f6,c0,b0,c5,a0],0x1000000000000000),
([f2,f6,c0,b0,c5,a0],0x1000000000000000),
([d1,d4,c0,b0,c5,a0],0x1000000000000000),
([f4,d4,c0,b0,c5,a0],0x1000000000000000),
([i3,d4,c0,b0,c5,a0],0x1000000000000000),
([f2,d4,c0,b0,c5,a0],0x1000000000000000),
([d2,f8,c0,b0,c5,a0],0x1000000000000000),
([c9,f8,c0,b0,c5,a0],0x1000000000000000),
([f6,f8,c0,b0,c5,a0],0x1000000000000000),
([d4,f8,c0,b0,c5,a0],0x1000000000000000),
([y3,g8,c0,b0,c5,a0],0x1000000000000000),
([e7,c0,p7,b0,c5,a0],0x1000000000000000),
([e5,c0,o9,b0,c5,a0],0x1000000000000000),
([d2,c0,f9,b0,c5,a0],0x1000000000000000),
([c9,c0,f9,b0,c5,a0],0x1000000000000000),
([f6,c0,f9,b0,c5,a0],0x1000000000000000),
([d4,c0,f9,b0,c5,a0],0x1000000000000000),
([y5,c0,h7,b0,c5,a0],0x1000000000000000),
([h9,c0,b0,s7,c5,a0],0x1000000000000000),
([e4,c0,b0,o5,c5,a0],0x1000000000000000),
([d2,c0,b0,g0,c5,a0],0x1000000000000000),
([c9,c0,b0,g0,c5,a0],0x1000000000000000),
([f6,c0,b0,g0,c5,a0],0x1000000000000000),
([d4,c0,b0,g0,c5,a0],0x1000000000000000),
([y8,c0,b0,h8,c5,a0],0x1000000000000000),
([i0,c0,b0,c5,s3,a0],0x1000000000000000),
([f3,c0,b0,c5,p4,a0],0x1000000000000000),
([d1,c0,b0,c5,c8,a0],0x1000000000000000),
([f4,c0,b0,c5,c8,a0],0x1000000000000000),
([i3,c0,b0,c5,c8,a0],0x1000000000000000),
([f2,c0,b0,c5,c8,a0],0x1000000000000000),
([f8,c0,b0,c5,c8,a0],0x1000000000000000),
([c0,f9,b0,c5,c8,a0],0x1000000000000000),
([c0,b0,g0,c5,c8,a0],0x1000000000000000),
([j8,f2,c0,b0,c6,a0],0x1000000000000000),
([f2,f3,c0,b0,c6,a0],0x1000000000000000),
([f2,i0,c0,b0,c6,a0],0x1000000000000000),
([f2,c9,c0,b0,c6,a0],0x1000000000000000),
([j8,d6,c0,b0,c6,a0],0x1000000000000000),
([f3,d6,c0,b0,c6,a0],0x1000000000000000),
([i0,d6,c0,b0,c6,a0],0x1000000000000000),
([c9,d6,c0,b0,c6,a0],0x1000000000000000),
([j8,h9,c0,b0,c6,a0],0x1000000000000000),
([f3,h9,c0,b0,c6,a0],0x1000000000000000),
([i0,h9,c0,b0,c6,a0],0x1000000000000000),
([c9,h9,c0,b0,c6,a0],0x1000000000000000),
([j8,e7,c0,b0,c6,a0],0x1000000000000000),
([f3,e7,c0,b0,c6,a0],0x1000000000000000),
([i0,e7,c0,b0,c6,a0],0x1000000000000000),
([c9,e7,c0,b0,c6,a0],0x1000000000000000),
([f2,d9,c0,b0,c6,a0],0x1000000000000000),
([d6,d9,c0,b0,c6,a0],0x1000000000000000),
([h9,d9,c0,b0,c6,a0],0x1000000000000000),
([e7,d9,c0,b0,c6,a0],0x1000000000000000),
([d4,q4,c0,b0,c6,a0],0x1000000000000000),
([y2,g8,c0,b0,c6,a0],0x1000000000000000),
([e5,c0,l7,b0,c6,a0],0x1000000000000000),
([f2,c0,d3,b0,c6,a0],0x1000000000000000),
([d6,c0,d3,b0,c6,a0],0x1000000000000000),
([h9,c0,d3,b0,c6,a0],0x1000000000000000),
([e7,c0,d3,b0,c6,a0],0x1000000000000000),
([f6,c0,u2,b0,c6,a0],0x1000000000000000),
([y4,c0,h7,b0,c6,a0],0x1000000000000000),
([e4,c0,b0,n9,c6,a0],0x1000000000000000),
([f2,c0,b0,g0,c6,a0],0x1000000000000000),
([d6,c0,b0,g0,c6,a0],0x1000000000000000),
([h9,c0,b0,g0,c6,a0],0x1000000000000000),
([e7,c0,b0,g0,c6,a0],0x1000000000000000),
([i3,c0,b0,t7,c6,a0],0x1000000000000000),
([f4,c0,b0,q1,c6,a0],0x1000000000000000),
([j8,c0,b0,h8,c6,a0],0x1000000000000000),
([f3,c0,b0,h8,c6,a0],0x1000000000000000),
([i0,c0,b0,h8,c6,a0],0x1000000000000000),
([c9,c0,b0,h8,c6,a0],0x1000000000000000),
([d9,c0,b0,h8,c6,a0],0x1000000000000000),
([c0,d3,b0,h8,c6,a0],0x1000000000000000),
([c0,b0,g0,h8,c6,a0],0x1000000000000000),
([j7,i3,c0,c5,c6,a0],0x1000000000000000),
([j7,i0,c0,c5,c6,a0],0x1000000000000000),
([i3,e4,c0,c5,c6,a0],0x1000000000000000),
([i0,e4,c0,c5,c6,a0],0x1000000000000000),
([i3,h9,c0,c5,c6,a0],0x1000000000000000),
([i0,h9,c0,c5,c6,a0],0x1000000000000000),
([i3,f6,c0,c5,c6,a0],0x1000000000000000),
([i0,f6,c0,c5,c6,a0],0x1000000000000000),
([j7,i5,c0,c5,c6,a0],0x1000000000000000),
([e4,i5,c0,c5,c6,a0],0x1000000000000000),
([h9,i5,c0,c5,c6,a0],0x1000000000000000),
([f6,i5,c0,c5,c6,a0],0x1000000000000000),
([j7,e5,c0,c5,c6,a0],0x1000000000000000),
([e4,e5,c0,c5,c6,a0],0x1000000000000000),
([h9,e5,c0,c5,c6,a0],0x1000000000000000),
([f6,e5,c0,c5,c6,a0],0x1000000000000000),
([i3,d7,c0,c5,c6,a0],0x1000000000000000),
([i0,d7,c0,c5,c6,a0],0x1000000000000000),
([i5,d7,c0,c5,c6,a0],0x1000000000000000),
([e5,d7,c0,c5,c6,a0],0x1000000000000000),
([d4,q2,c0,c5,c6,a0],0x1000000000000000),
([e7,l9,c0,c5,c6,a0],0x1000000000000000),
([x6,g8,c0,c5,c6,a0],0x1000000000000000),
([i3,c0,d3,c5,c6,a0],0x1000000000000000),
([i0,c0,d3,c5,c6,a0],0x1000000000000000),
([i5,c0,d3,c5,c6,a0],0x1000000000000000),
([e5,c0,d3,c5,c6,a0],0x1000000000000000),
([c9,c0,r7,c5,c6,a0],0x1000000000000000),
([f3,c0,p0,c5,c6,a0],0x1000000000000000),
([i3,c0,f9,c5,c6,a0],0x1000000000000000),
([i0,c0,f9,c5,c6,a0],0x1000000000000000),
([i5,c0,f9,c5,c6,a0],0x1000000000000000),
([e5,c0,f9,c5,c6,a0],0x1000000000000000),
([f2,c0,q9,c5,c6,a0],0x1000000000000000),
([f4,c0,p9,c5,c6,a0],0x1000000000000000),
([j7,c0,h7,c5,c6,a0],0x1000000000000000),
([e4,c0,h7,c5,c6,a0],0x1000000000000000),
([h9,c0,h7,c5,c6,a0],0x1000000000000000),
([f6,c0,h7,c5,c6,a0],0x1000000000000000),
([d7,c0,h7,c5,c6,a0],0x1000000000000000),
([c0,d3,h7,c5,c6,a0],0x1000000000000000),
([c0,f9,h7,c5,c6,a0],0x1000000000000000),
([j6,f4,b0,c5,c6,a0],0x1000000000000000),
([j6,f3,b0,c5,c6,a0],0x1000000000000000),
([j6,e4,b0,c5,c6,a0],0x1000000000000000),
([f4,e5,b0,c5,c6,a0],0x1000000000000000),
([f3,e5,b0,c5,c6,a0],0x1000000000000000),
([e4,e5,b0,c5,c6,a0],0x1000000000000000),
([f4,e7,b0,c5,c6,a0],0x1000000000000000),
([f3,e7,b0,c5,c6,a0],0x1000000000000000),
([e4,e7,b0,c5,c6,a0],0x1000000000000000),
([f4,d4,b0,c5,c6,a0],0x1000000000000000),
([f3,d4,b0,c5,c6,a0],0x1000000000000000),
([e4,d4,b0,c5,c6,a0],0x1000000000000000),
([j6,i4,b0,c5,c6,a0],0x1000000000000000),
([e5,i4,b0,c5,c6,a0],0x1000000000000000),
([e7,i4,b0,c5,c6,a0],0x1000000000000000),
([d4,i4,b0,c5,c6,a0],0x1000000000000000),
([f4,d7,b0,c5,c6,a0],0x1000000000000000),
([f3,d7,b0,c5,c6,a0],0x1000000000000000),
([e4,d7,b0,c5,c6,a0],0x1000000000000000),
([i4,d7,b0,c5,c6,a0],0x1000000000000000),
([f6,t8,b0,c5,c6,a0],0x1000000000000000),
([h9,s5,b0,c5,c6,a0],0x1000000000000000),
([f4,d9,b0,c5,c6,a0],0x1000000000000000),
([f3,d9,b0,c5,c6,a0],0x1000000000000000),
([e4,d9,b0,c5,c6,a0],0x1000000000000000),
([i4,d9,b0,c5,c6,a0],0x1000000000000000),
([c9,r5,b0,c5,c6,a0],0x1000000000000000),
([i0,s1,b0,c5,c6,a0],0x1000000000000000),
([f4,f8,b0,c5,c6,a0],0x1000000000000000),
([f3,f8,b0,c5,c6,a0],0x1000000000000000),
([e4,f8,b0,c5,c6,a0],0x1000000000000000),
([i4,f8,b0,c5,c6,a0],0x1000000000000000),
([f2,q7,b0,c5,c6,a0],0x1000000000000000),
([i3,s9,b0,c5,c6,a0],0x1000000000000000),
([j6,g8,b0,c5,c6,a0],0x1000000000000000),
([e5,g8,b0,c5,c6,a0],0x1000000000000000),
([e7,g8,b0,c5,c6,a0],0x1000000000000000),
([d4,g8,b0,c5,c6,a0],0x1000000000000000),
([d7,g8,b0,c5,c6,a0],0x1000000000000000),
([d9,g8,b0,c5,c6,a0],0x1000000000000000),
([f8,g8,b0,c5,c6,a0],0x1000000000000000),
([a4o,c0,b0,c5,c6,a0],0x1000000000000000),
([a4Q,c0,b0,c5,c6,a0],0x1000000000000000),
([a57,c0,b0,c5,c6,a0],0x1000000000000000),
([a4g,c0,b0,c5,c6,a0],0x1000000000000000),
([a4E,c0,b0,c5,c6,a0],0x1000000000000000),
([a58,c0,b0,c5,c6,a0],0x1000000000000000),
([a3Z,c0,b0,c5,c6,a0],0x1000000000000000),
([a4I,c0,b0,c5,c6,a0],0x1000000000000000),
([O3,c0,b0,c5,c6,a0],0x1000000000000000),
([a45,c0,b0,c5,c6,a0],0x1000000000000000),
([a4k,c0,b0,c5,c6,a0],0x1000000000000000),
([N2,c0,b0,c5,c6,a0],0x1000000000000000),
([S9,c0,b0,c5,c6,a0],0x1000000000000000),
([T5,c0,b0,c5,c6,a0],0x1000000000000000),
([U1,c0,b0,c5,c6,a0],0x1000000000000000),
([j6,c0,b0,c5,c6,a0],0x1000000000000000),
([U8,c0,b0,c5,c6,a0],0x1000000000000000),
([V4,c0,b0,c5,c6,a0],0x1000000000000000),
([j7,c0,b0,c5,c6,a0],0x1000000000000000),
([a3T,c0,b0,c5,c6,a0],0x1000000000000000),
([V8,c0,b0,c5,c6,a0],0x1000000000000000),
([j8,c0,b0,c5,c6,a0],0x1000000000000000),
([a4c,c0,b0,c5,c6,a0],0x1000000000000000),
([a4A,c0,b0,c5,c6,a0],0x1000000000000000),
([d1,c0,b0,c5,c6,a0],0x1000000000000000),
([F2,c0,b0,c5,c6,a0],0x1000000000000000),
([F7,c0,b0,c5,c6,a0],0x1000000000000000),
([a55,c0,b0,c5,c6,a0],0x1000000000000000),
([a4e,c0,b0,c5,c6,a0],0x1000000000000000),
([a4C,c0,b0,c5,c6,a0],0x1000000000000000),
([V9,c0,b0,c5,c6,a0],0x1000000000000000),
([a3X,c0,b0,c5,c6,a0],0x1000000000000000),
([a4G,c0,b0,c5,c6,a0],0x1000000000000000),
([I8,c0,b0,c5,c6,a0],0x1000000000000000),
([a43,c0,b0,c5,c6,a0],0x1000000000000000),
([a4i,c0,b0,c5,c6,a0],0x1000000000000000),
([I4,c0,b0,c5,c6,a0],0x1000000000000000),
([a3N,c0,b0,c5,c6,a0],0x1000000000000000),
([a47,c0,b0,c5,c6,a0],0x1000000000000000),
([a4n,c0,b0,c5,c6,a0],0x1000000000000000),
([f4,c0,b0,c5,c6,a0],0x1000000000000000),
([z2,c0,b0,c5,c6,a0],0x1000000000000000),
([a4u,c0,b0,c5,c6,a0],0x1000000000000000),
([a4P,c0,b0,c5,c6,a0],0x1000000000000000),
([i3,c0,b0,c5,c6,a0],0x1000000000000000),
([z3,c0,b0,c5,c6,a0],0x1000000000000000),
([K1,c0,b0,c5,c6,a0],0x1000000000000000),
([a56,c0,b0,c5,c6,a0],0x1000000000000000),
([f2,c0,b0,c5,c6,a0],0x1000000000000000),
([z4,c0,b0,c5,c6,a0],0x1000000000000000),
([G3,c0,b0,c5,c6,a0],0x1000000000000000),
([H0,c0,b0,c5,c6,a0],0x1000000000000000),
([d2,c0,b0,c5,c6,a0],0x1000000000000000),
([w4,c0,b0,c5,c6,a0],0x1000000000000000),
([w5,c0,b0,c5,c6,a0],0x1000000000000000),
([z1,c0,b0,c5,c6,a0],0x1000000000000000),
([a3V,c0,b0,c5,c6,a0],0x1000000000000000),
([a4y,c0,b0,c5,c6,a0],0x1000000000000000),
([U9,c0,b0,c5,c6,a0],0x1000000000000000),
([a41,c0,b0,c5,c6,a0],0x1000000000000000),
([a4a,c0,b0,c5,c6,a0],0x1000000000000000),
([T6,c0,b0,c5,c6,a0],0x1000000000000000),
([a3L,c0,b0,c5,c6,a0],0x1000000000000000),
([a4d,c0,b0,c5,c6,a0],0x1000000000000000),
([a4f,c0,b0,c5,c6,a0],0x1000000000000000),
([f3,c0,b0,c5,c6,a0],0x1000000000000000),
([y6,c0,b0,c5,c6,a0],0x1000000000000000),
([H7,c0,b0,c5,c6,a0],0x1000000000000000),
([a4B,c0,b0,c5,c6,a0],0x1000000000000000),
([a4D,c0,b0,c5,c6,a0],0x1000000000000000),
([i0,c0,b0,c5,c6,a0],0x1000000000000000),
([y7,c0,b0,c5,c6,a0],0x1000000000000000),
([K9,c0,b0,c5,c6,a0],0x1000000000000000),
([K0,c0,b0,c5,c6,a0],0x1000000000000000),
([G0,c0,b0,c5,c6,a0],0x1000000000000000),
([c9,c0,b0,c5,c6,a0],0x1000000000000000),
([y8,c0,b0,c5,c6,a0],0x1000000000000000),
([G6,c0,b0,c5,c6,a0],0x1000000000000000),
([H6,c0,b0,c5,c6,a0],0x1000000000000000),
([d6,c0,b0,c5,c6,a0],0x1000000000000000),
([x8,c0,b0,c5,c6,a0],0x1000000000000000),
([y1,c0,b0,c5,c6,a0],0x1000000000000000),
([w6,c0,b0,c5,c6,a0],0x1000000000000000),
([a51,c0,b0,c5,c6,a0],0x1000000000000000),
([a3Q,c0,b0,c5,c6,a0],0x1000000000000000),
([a3R,c0,b0,c5,c6,a0],0x1000000000000000),
([T0,c0,b0,c5,c6,a0],0x1000000000000000),
([a3U,c0,b0,c5,c6,a0],0x1000000000000000),
([a3W,c0,b0,c5,c6,a0],0x1000000000000000),
([a3Y,c0,b0,c5,c6,a0],0x1000000000000000),
([e4,c0,b0,c5,c6,a0],0x1000000000000000),
([x9,c0,b0,c5,c6,a0],0x1000000000000000),
([H2,c0,b0,c5,c6,a0],0x1000000000000000),
([G7,c0,b0,c5,c6,a0],0x1000000000000000),
([a4F,c0,b0,c5,c6,a0],0x1000000000000000),
([a4H,c0,b0,c5,c6,a0],0x1000000000000000),
([h9,c0,b0,c5,c6,a0],0x1000000000000000),
([y4,c0,b0,c5,c6,a0],0x1000000000000000),
([H3,c0,b0,c5,c6,a0],0x1000000000000000),
([K3,c0,b0,c5,c6,a0],0x1000000000000000),
([O2,c0,b0,c5,c6,a0],0x1000000000000000),
([f6,c0,b0,c5,c6,a0],0x1000000000000000),
([y5,c0,b0,c5,c6,a0],0x1000000000000000),
([K6,c0,b0,c5,c6,a0],0x1000000000000000),
([L0,c0,b0,c5,c6,a0],0x1000000000000000),
([i5,c0,b0,c5,c6,a0],0x1000000000000000),
([x7,c0,b0,c5,c6,a0],0x1000000000000000),
([z0,c0,b0,c5,c6,a0],0x1000000000000000),
([x5,c0,b0,c5,c6,a0],0x1000000000000000),
([a4M,c0,b0,c5,c6,a0],0x1000000000000000),
([G8,c0,b0,c5,c6,a0],0x1000000000000000),
([a4w,c0,b0,c5,c6,a0],0x1000000000000000),
([a40,c0,b0,c5,c6,a0],0x1000000000000000),
([a42,c0,b0,c5,c6,a0],0x1000000000000000),
([a44,c0,b0,c5,c6,a0],0x1000000000000000),
([e5,c0,b0,c5,c6,a0],0x1000000000000000),
([x6,c0,b0,c5,c6,a0],0x1000000000000000),
([K5,c0,b0,c5,c6,a0],0x1000000000000000),
([K2,c0,b0,c5,c6,a0],0x1000000000000000),
([a4h,c0,b0,c5,c6,a0],0x1000000000000000),
([a4j,c0,b0,c5,c6,a0],0x1000000000000000),
([e7,c0,b0,c5,c6,a0],0x1000000000000000),
([y2,c0,b0,c5,c6,a0],0x1000000000000000),
([G4,c0,b0,c5,c6,a0],0x1000000000000000),
([G9,c0,b0,c5,c6,a0],0x1000000000000000),
([N1,c0,b0,c5,c6,a0],0x1000000000000000),
([d4,c0,b0,c5,c6,a0],0x1000000000000000),
([y3,c0,b0,c5,c6,a0],0x1000000000000000),
([H5,c0,b0,c5,c6,a0],0x1000000000000000),
([H9,c0,b0,c5,c6,a0],0x1000000000000000),
([i4,c0,b0,c5,c6,a0],0x1000000000000000),
([y0,c0,b0,c5,c6,a0],0x1000000000000000),
([y9,c0,b0,c5,c6,a0],0x1000000000000000),
([x4,c0,b0,c5,c6,a0],0x1000000000000000),
([a4m,c0,b0,c5,c6,a0],0x1000000000000000),
([G2,c0,b0,c5,c6,a0],0x1000000000000000),
([a49,c0,b0,c5,c6,a0],0x1000000000000000),
([J8,c0,b0,c5,c6,a0],0x1000000000000000),
([J9,c0,b0,c5,c6,a0],0x1000000000000000),
([a3P,c0,b0,c5,c6,a0],0x1000000000000000),
([C7,c0,b0,c5,c6,a0],0x1000000000000000),
([E0,c0,b0,c5,c6,a0],0x1000000000000000),
([a3O,c0,b0,c5,c6,a0],0x1000000000000000),
([d7,c0,b0,c5,c6,a0],0x1000000000000000),
([a4V,c0,b0,c5,c6,a0],0x1000000000000000),
([a4r,c0,b0,c5,c6,a0],0x1000000000000000),
([t8,c0,b0,c5,c6,a0],0x1000000000000000),
([q2,c0,b0,c5,c6,a0],0x1000000000000000),
([s5,c0,b0,c5,c6,a0],0x1000000000000000),
([l9,c0,b0,c5,c6,a0],0x1000000000000000),
([E5,c0,b0,c5,c6,a0],0x1000000000000000),
([a48,c0,b0,c5,c6,a0],0x1000000000000000),
([d9,c0,b0,c5,c6,a0],0x1000000000000000),
([a5d,c0,b0,c5,c6,a0],0x1000000000000000),
([a4s,c0,b0,c5,c6,a0],0x1000000000000000),
([r5,c0,b0,c5,c6,a0],0x1000000000000000),
([q4,c0,b0,c5,c6,a0],0x1000000000000000),
([s1,c0,b0,c5,c6,a0],0x1000000000000000),
([K8,c0,b0,c5,c6,a0],0x1000000000000000),
([a4l,c0,b0,c5,c6,a0],0x1000000000000000),
([f8,c0,b0,c5,c6,a0],0x1000000000000000),
([D7,c0,b0,c5,c6,a0],0x1000000000000000),
([I6,c0,b0,c5,c6,a0],0x1000000000000000),
([q7,c0,b0,c5,c6,a0],0x1000000000000000),
([s9,c0,b0,c5,c6,a0],0x1000000000000000),
([a4N,c0,b0,c5,c6,a0],0x1000000000000000),
([a52,c0,b0,c5,c6,a0],0x1000000000000000),
([g8,c0,b0,c5,c6,a0],0x1000000000000000),
([B9,c0,b0,c5,c6,a0],0x1000000000000000),
([W4,c0,b0,c5,c6,a0],0x1000000000000000),
([V7,c0,b0,c5,c6,a0],0x1000000000000000),
([k4,c0,b0,c5,c6,a0],0x1000000000000000),
([k8,c0,b0,c5,c6,a0],0x1000000000000000),
([n5,c0,b0,c5,c6,a0],0x1000000000000000),
([c0,a4R,b0,c5,c6,a0],0x1000000000000000),
([c0,a59,b0,c5,c6,a0],0x1000000000000000),
([c0,v6,b0,c5,c6,a0],0x1000000000000000),
([i3,s8,b0,c5,c6,a0],0x1000000000000000),
([c0,s8,b0,c5,c6,a0],0x1000000000000000),
([f2,q6,b0,c5,c6,a0],0x1000000000000000),
([c0,q6,b0,c5,c6,a0],0x1000000000000000),
([c0,F4,b0,c5,c6,a0],0x1000000000000000),
([c0,v1,b0,c5,c6,a0],0x1000000000000000),
([i0,s0,b0,c5,c6,a0],0x1000000000000000),
([c0,s0,b0,c5,c6,a0],0x1000000000000000),
([c0,p7,b0,c5,c6,a0],0x1000000000000000),
([c9,r0,b0,c5,c6,a0],0x1000000000000000),
([c0,r0,b0,c5,c6,a0],0x1000000000000000),
([c0,U0,b0,c5,c6,a0],0x1000000000000000),
([c0,W6,b0,c5,c6,a0],0x1000000000000000),
([c0,l7,b0,c5,c6,a0],0x1000000000000000),
([h9,s4,b0,c5,c6,a0],0x1000000000000000),
([c0,s4,b0,c5,c6,a0],0x1000000000000000),
([c0,o9,b0,c5,c6,a0],0x1000000000000000),
([f6,j9,b0,c5,c6,a0],0x1000000000000000),
([c0,j9,b0,c5,c6,a0],0x1000000000000000),
([c0,T4,b0,c5,c6,a0],0x1000000000000000),
([c0,A0,b0,c5,c6,a0],0x1000000000000000),
([c0,E9,b0,c5,c6,a0],0x1000000000000000),
([c0,a4v,b0,c5,c6,a0],0x1000000000000000),
([c0,d3,b0,c5,c6,a0],0x1000000000000000),
([c0,a5f,b0,c5,c6,a0],0x1000000000000000),
([c0,a4X,b0,c5,c6,a0],0x1000000000000000),
([c0,r7,b0,c5,c6,a0],0x1000000000000000),
([c0,u2,b0,c5,c6,a0],0x1000000000000000),
([c0,p0,b0,c5,c6,a0],0x1000000000000000),
([c0,B0,b0,c5,c6,a0],0x1000000000000000),
([c0,a4L,b0,c5,c6,a0],0x1000000000000000),
([c0,f9,b0,c5,c6,a0],0x1000000000000000),
([c0,D8,b0,c5,c6,a0],0x1000000000000000),
([c0,J2,b0,c5,c6,a0],0x1000000000000000),
([c0,q9,b0,c5,c6,a0],0x1000000000000000),
([c0,p9,b0,c5,c6,a0],0x1000000000000000),
([c0,M7,b0,c5,c6,a0],0x1000000000000000),
([c0,a53,b0,c5,c6,a0],0x1000000000000000),
([x9,h7,b0,c5,c6,a0],0x1000000000000000),
([c0,h7,b0,c5,c6,a0],0x1000000000000000),
([c0,D6,b0,c5,c6,a0],0x1000000000000000),
([c0,a5b,b0,c5,c6,a0],0x1000000000000000),
([c0,U4,b0,c5,c6,a0],0x1000000000000000),
([c0,k1,b0,c5,c6,a0],0x1000000000000000),
([c0,k9,b0,c5,c6,a0],0x1000000000000000),
([c0,n6,b0,c5,c6,a0],0x1000000000000000),
([c0,b0,a4p,c5,c6,a0],0x1000000000000000),
([c0,b0,a5a,c5,c6,a0],0x1000000000000000),
([c0,b0,v7,c5,c6,a0],0x1000000000000000),
([f4,c0,p8,c5,c6,a0],0x1000000000000000),
([c0,b0,p8,c5,c6,a0],0x1000000000000000),
([f2,c0,q8,c5,c6,a0],0x1000000000000000),
([c0,b0,q8,c5,c6,a0],0x1000000000000000),
([c0,b0,F9,c5,c6,a0],0x1000000000000000),
([c0,b0,v8,c5,c6,a0],0x1000000000000000),
([f3,c0,l8,c5,c6,a0],0x1000000000000000),
([c0,b0,l8,c5,c6,a0],0x1000000000000000),
([c0,b0,s7,c5,c6,a0],0x1000000000000000),
([c9,c0,r6,c5,c6,a0],0x1000000000000000),
([c0,b0,r6,c5,c6,a0],0x1000000000000000),
([c0,b0,V3,c5,c6,a0],0x1000000000000000),
([c0,b0,a5e,c5,c6,a0],0x1000000000000000),
([c0,b0,n9,c5,c6,a0],0x1000000000000000),
([e7,c0,p5,c5,c6,a0],0x1000000000000000),
([c0,b0,p5,c5,c6,a0],0x1000000000000000),
([c0,b0,o5,c5,c6,a0],0x1000000000000000),
([d4,c0,j3,c5,c6,a0],0x1000000000000000),
([c0,b0,j3,c5,c6,a0],0x1000000000000000),
([c0,b0,T2,c5,c6,a0],0x1000000000000000),
([c0,b0,z9,c5,c6,a0],0x1000000000000000),
([c0,b0,A8,c5,c6,a0],0x1000000000000000),
([c0,b0,K7,c5,c6,a0],0x1000000000000000),
([c0,b0,A9,c5,c6,a0],0x1000000000000000),
([c0,b0,D9,c5,c6,a0],0x1000000000000000),
([c0,b0,a4J,c5,c6,a0],0x1000000000000000),
([c0,b0,M9,c5,c6,a0],0x1000000000000000),
([c0,b0,E4,c5,c6,a0],0x1000000000000000),
([c0,b0,k3,c5,c6,a0],0x1000000000000000),
([h7,b0,k3,c5,c6,a0],0x1000000000000000),
([g8,c0,k0,c5,c6,a0],0x1000000000000000),
([c0,b0,k0,c5,c6,a0],0x1000000000000000),
([j7,c0,e3,c5,c6,a0],0x1000000000000000),
([e4,c0,e3,c5,c6,a0],0x1000000000000000),
([h9,c0,e3,c5,c6,a0],0x1000000000000000),
([f6,c0,e3,c5,c6,a0],0x1000000000000000),
([d7,c0,e3,c5,c6,a0],0x1000000000000000),
([c0,d3,e3,c5,c6,a0],0x1000000000000000),
([c0,f9,e3,c5,c6,a0],0x1000000000000000),
([j6,b0,e3,c5,c6,a0],0x1000000000000000),
([e5,b0,e3,c5,c6,a0],0x1000000000000000),
([e7,b0,e3,c5,c6,a0],0x1000000000000000),
([d4,b0,e3,c5,c6,a0],0x1000000000000000),
([d7,b0,e3,c5,c6,a0],0x1000000000000000),
([d9,b0,e3,c5,c6,a0],0x1000000000000000),
([f8,b0,e3,c5,c6,a0],0x1000000000000000),
([c0,b0,e3,c5,c6,a0],0x1000000000000000),
([c0,b0,a50,c5,c6,a0],0x1000000000000000),
([c0,b0,g0,c5,c6,a0],0x1000000000000000),
([c0,b0,a5g,c5,c6,a0],0x1000000000000000),
([c0,b0,A1,c5,c6,a0],0x1000000000000000),
([c0,b0,t7,c5,c6,a0],0x1000000000000000),
([c0,b0,q1,c5,c6,a0],0x1000000000000000),
([c0,b0,M8,c5,c6,a0],0x1000000000000000),
([c0,b0,a4O,c5,c6,a0],0x1000000000000000),
([y7,c0,h8,c5,c6,a0],0x1000000000000000),
([y6,b0,h8,c5,c6,a0],0x1000000000000000),
([c0,b0,h8,c5,c6,a0],0x1000000000000000),
([c0,b0,W8,c5,c6,a0],0x1000000000000000),
([c0,b0,a4S,c5,c6,a0],0x1000000000000000),
([c0,b0,U5,c5,c6,a0],0x1000000000000000),
([c0,b0,m6,c5,c6,a0],0x1000000000000000),
([c0,b0,k5,c5,c6,a0],0x1000000000000000),
([c0,b0,n7,c5,c6,a0],0x1000000000000000),
([c0,b0,c5,S7,c6,a0],0x1000000000000000),
([c0,b0,c5,S8,c6,a0],0x1000000000000000),
([c0,b0,c5,C0,c6,a0],0x1000000000000000),
([f4,c0,b0,q0,c6,a0],0x1000000000000000),
([c0,b0,c5,q0,c6,a0],0x1000000000000000),
([i3,c0,b0,t0,c6,a0],0x1000000000000000),
([c0,b0,c5,t0,c6,a0],0x1000000000000000),
([c0,b0,c5,z8,c6,a0],0x1000000000000000),
([c0,b0,c5,B2,c6,a0],0x1000000000000000),
([e4,c0,b0,l6,c6,a0],0x1000000000000000),
([c0,b0,c5,l6,c6,a0],0x1000000000000000),
([c0,b0,c5,s3,c6,a0],0x1000000000000000),
([f6,c0,b0,t9,c6,a0],0x1000000000000000),
([c0,b0,c5,t9,c6,a0],0x1000000000000000),
([c0,b0,c5,V1,c6,a0],0x1000000000000000),
([c0,b0,c5,a4W,c6,a0],0x1000000000000000),
([e5,c0,b0,o6,c6,a0],0x1000000000000000),
([c0,b0,c5,o6,c6,a0],0x1000000000000000),
([c0,b0,c5,p4,c6,a0],0x1000000000000000),
([d4,c0,b0,q3,c6,a0],0x1000000000000000),
([c0,b0,c5,q3,c6,a0],0x1000000000000000),
([c0,b0,c5,T8,c6,a0],0x1000000000000000),
([c0,b0,c5,U7,c6,a0],0x1000000000000000),
([c0,b0,c5,A7,c6,a0],0x1000000000000000),
([c0,b0,c5,K4,c6,a0],0x1000000000000000),
([c0,b0,c5,a4Y,c6,a0],0x1000000000000000),
([c0,b0,c5,N0,c6,a0],0x1000000000000000),
([c0,b0,c5,E8,c6,a0],0x1000000000000000),
([c0,b0,c5,k7,c6,a0],0x1000000000000000),
([b0,h8,c5,k7,c6,a0],0x1000000000000000),
([g8,c0,b0,m0,c6,a0],0x1000000000000000),
([c0,b0,c5,m0,c6,a0],0x1000000000000000),
([j8,c0,b0,e6,c6,a0],0x1000000000000000),
([f3,c0,b0,e6,c6,a0],0x1000000000000000),
([i0,c0,b0,e6,c6,a0],0x1000000000000000),
([c9,c0,b0,e6,c6,a0],0x1000000000000000),
([d9,c0,b0,e6,c6,a0],0x1000000000000000),
([c0,d3,b0,e6,c6,a0],0x1000000000000000),
([c0,b0,g0,e6,c6,a0],0x1000000000000000),
([j6,b0,c5,e6,c6,a0],0x1000000000000000),
([e5,b0,c5,e6,c6,a0],0x1000000000000000),
([e7,b0,c5,e6,c6,a0],0x1000000000000000),
([d4,b0,c5,e6,c6,a0],0x1000000000000000),
([d7,b0,c5,e6,c6,a0],0x1000000000000000),
([d9,b0,c5,e6,c6,a0],0x1000000000000000),
([f8,b0,c5,e6,c6,a0],0x1000000000000000),
([c0,b0,c5,e6,c6,a0],0x1000000000000000),
([c0,b0,c5,a4x,c6,a0],0x1000000000000000),
([c0,b0,c5,a4Z,c6,a0],0x1000000000000000),
([c0,b0,c5,a4K,c6,a0],0x1000000000000000),
([c0,b0,c5,H1,c6,a0],0x1000000000000000),
([c0,b0,c5,m8,c6,a0],0x1000000000000000),
([c0,h8,c5,m8,c6,a0],0x1000000000000000),
([c0,h7,b0,m7,c6,a0],0x1000000000000000),
([c0,b0,c5,m7,c6,a0],0x1000000000000000),
([j8,c0,b0,f5,c6,a0],0x1000000000000000),
([f3,c0,b0,f5,c6,a0],0x1000000000000000),
([i0,c0,b0,f5,c6,a0],0x1000000000000000),
([c9,c0,b0,f5,c6,a0],0x1000000000000000),
([d9,c0,b0,f5,c6,a0],0x1000000000000000),
([c0,d3,b0,f5,c6,a0],0x1000000000000000),
([c0,b0,g0,f5,c6,a0],0x1000000000000000),
([j7,c0,c5,f5,c6,a0],0x1000000000000000),
([e4,c0,c5,f5,c6,a0],0x1000000000000000),
([h9,c0,c5,f5,c6,a0],0x1000000000000000),
([f6,c0,c5,f5,c6,a0],0x1000000000000000),
([d7,c0,c5,f5,c6,a0],0x1000000000000000),
([c0,d3,c5,f5,c6,a0],0x1000000000000000),
([c0,f9,c5,f5,c6,a0],0x1000000000000000),
([c0,b0,c5,f5,c6,a0],0x1000000000000000),
([c0,b0,c5,E2,c6,a0],0x1000000000000000),
([z4,c0,b0,c8,c6,a0],0x1000000000000000),
([z3,c0,c5,c8,c6,a0],0x1000000000000000),
([z2,b0,c5,c8,c6,a0],0x1000000000000000),
([c0,b0,c5,c8,c6,a0],0x1000000000000000),
([c0,b0,c5,W5,c6,a0],0x1000000000000000),
([c0,b0,c5,a4U,c6,a0],0x1000000000000000),
([c0,b0,c5,U6,c6,a0],0x1000000000000000),
([c0,b0,c5,k2,c6,a0],0x1000000000000000),
([c0,b0,c5,k6,c6,a0],0x1000000000000000),
([c0,b0,c5,n0,c6,a0],0x1000000000000000),
([c0,b0,c5,c6,a4q,a0],0x1000000000000000),
([c0,b0,c5,c6,a4T,a0],0x1000000000000000),
([c0,b0,c5,c6,a5c,a0],0x1000000000000000),
([f3,c0,b0,c5,p3,a0],0x1000000000000000),
([c0,b0,c5,c6,p3,a0],0x1000000000000000),
([i0,c0,b0,c5,s2,a0],0x1000000000000000),
([c0,b0,c5,c6,s2,a0],0x1000000000000000),
([c0,b0,c5,c6,W2,a0],0x1000000000000000),
([c0,b0,c5,c6,W7,a0],0x1000000000000000),
([e4,c0,b0,c5,o0,a0],0x1000000000000000),
([c0,b0,c5,c6,o0,a0],0x1000000000000000),
([h9,c0,b0,c5,s6,a0],0x1000000000000000),
([c0,b0,c5,c6,s6,a0],0x1000000000000000),
([c0,b0,c5,c6,V6,a0],0x1000000000000000),
([c0,b0,c5,c6,J1,a0],0x1000000000000000),
([e5,c0,b0,c5,o8,a0],0x1000000000000000),
([c0,b0,c5,c6,o8,a0],0x1000000000000000),
([e7,c0,b0,c5,p6,a0],0x1000000000000000),
([c0,b0,c5,c6,p6,a0],0x1000000000000000),
([c0,b0,c5,c6,U3,a0],0x1000000000000000),
([c0,b0,c5,c6,F6,a0],0x1000000000000000),
([c0,b0,c5,c6,a3M,a0],0x1000000000000000),
([c0,b0,c5,c6,a46,a0],0x1000000000000000),
([c0,b0,c5,c6,D2,a0],0x1000000000000000),
([c0,b0,c5,c6,l0,a0],0x1000000000000000),
([b0,c5,c8,c6,l0,a0],0x1000000000000000),
([g8,c0,b0,c5,m5,a0],0x1000000000000000),
([d1,c0,b0,c5,d8,a0],0x1000000000000000),
([f4,c0,b0,c5,d8,a0],0x1000000000000000),
([i3,c0,b0,c5,d8,a0],0x1000000000000000),
([f2,c0,b0,c5,d8,a0],0x1000000000000000),
([f8,c0,b0,c5,d8,a0],0x1000000000000000),
([c0,f9,b0,c5,d8,a0],0x1000000000000000),
([c0,b0,g0,c5,d8,a0],0x1000000000000000),
([c0,b0,c5,c6,m5,a0],0x1000000000000000),
([j6,b0,c5,c6,d8,a0],0x1000000000000000),
([e5,b0,c5,c6,d8,a0],0x1000000000000000),
([e7,b0,c5,c6,d8,a0],0x1000000000000000),
([d4,b0,c5,c6,d8,a0],0x1000000000000000),
([d7,b0,c5,c6,d8,a0],0x1000000000000000),
([d9,b0,c5,c6,d8,a0],0x1000000000000000),
([f8,b0,c5,c6,d8,a0],0x1000000000000000),
([c0,b0,c5,c6,d8,a0],0x1000000000000000),
([c0,b0,c5,c6,a4t,a0],0x1000000000000000),
([c0,b0,c5,c6,D3,a0],0x1000000000000000),
([c0,b0,c5,c6,l4,a0],0x1000000000000000),
([c0,c5,c8,c6,l4,a0],0x1000000000000000),
([c0,h7,b0,c5,q5,a0],0x1000000000000000),
([d1,c0,b0,c5,e0,a0],0x1000000000000000),
([f4,c0,b0,c5,e0,a0],0x1000000000000000),
([i3,c0,b0,c5,e0,a0],0x1000000000000000),
([f2,c0,b0,c5,e0,a0],0x1000000000000000),
([f8,c0,b0,c5,e0,a0],0x1000000000000000),
([c0,f9,b0,c5,e0,a0],0x1000000000000000),
([c0,b0,g0,c5,e0,a0],0x1000000000000000),
([c0,b0,c5,c6,q5,a0],0x1000000000000000),
([j7,c0,c5,c6,e0,a0],0x1000000000000000),
([e4,c0,c5,c6,e0,a0],0x1000000000000000),
([h9,c0,c5,c6,e0,a0],0x1000000000000000),
([f6,c0,c5,c6,e0,a0],0x1000000000000000),
([d7,c0,c5,c6,e0,a0],0x1000000000000000),
([c0,d3,c5,c6,e0,a0],0x1000000000000000),
([c0,f9,c5,c6,e0,a0],0x1000000000000000),
([c0,b0,c5,c6,e0,a0],0x1000000000000000),
([c0,b0,c5,c6,E3,a0],0x1000000000000000),
([c0,b0,c5,c6,I0,a0],0x1000000000000000),
([c0,b0,c5,c6,n4,a0],0x1000000000000000),
([c0,b0,c8,c6,n4,a0],0x1000000000000000),
([c0,b0,h8,c5,m9,a0],0x1000000000000000),
([c0,b0,c5,c6,m9,a0],0x1000000000000000),
([d1,c0,b0,c5,g4,a0],0x1000000000000000),
([f4,c0,b0,c5,g4,a0],0x1000000000000000),
([i3,c0,b0,c5,g4,a0],0x1000000000000000),
([f2,c0,b0,c5,g4,a0],0x1000000000000000),
([f8,c0,b0,c5,g4,a0],0x1000000000000000),
([c0,f9,b0,c5,g4,a0],0x1000000000000000),
([c0,b0,g0,c5,g4,a0],0x1000000000000000),
([j8,c0,b0,c6,g4,a0],0x1000000000000000),
([f3,c0,b0,c6,g4,a0],0x1000000000000000),
([i0,c0,b0,c6,g4,a0],0x1000000000000000),
([c9,c0,b0,c6,g4,a0],0x1000000000000000),
([d9,c0,b0,c6,g4,a0],0x1000000000000000),
([c0,d3,b0,c6,g4,a0],0x1000000000000000),
([c0,b0,g0,c6,g4,a0],0x1000000000000000),
([c0,b0,c5,c6,g4,a0],0x1000000000000000),
([c0,b0,c5,c6,E7,a0],0x1000000000000000),
([c0,b0,c5,c6,F1,a0],0x1000000000000000),
([c0,b0,c5,c6,a0,U2],0x1000000000000000),
([c0,b0,c5,c6,a0,V5],0x1000000000000000),
([c0,b0,c5,c6,a0,W0],0x1000000000000000),
([c0,b0,c5,c6,a0,T7],0x1000000000000000),
([c0,b0,c5,c6,a0,V0],0x1000000000000000),
([c0,b0,c5,c6,a0,W3],0x1000000000000000),
([c0,b0,c5,c6,a0,T1],0x1000000000000000),
([c0,b0,c5,c6,a0,V2],0x1000000000000000),
([c0,b0,c5,c6,a0,F8],0x1000000000000000),
([c0,b0,c5,c6,a0,T3],0x1000000000000000),
([c0,b0,c5,c6,a0,T9],0x1000000000000000),
([c0,b0,c5,c6,a0,F3],0x1000000000000000),
([c0,b0,c5,c6,a0,E1],0x1000000000000000),
([c0,b0,c5,c6,a0,E6],0x1000000000000000),
([c0,b0,c5,c6,a0,G5],0x1000000000000000),
([j6,c0,b0,c5,c6,e8],0x1000000000000000),
([g8,c0,b0,c5,c6,e8],0x1000000000000000),
([w4,c0,b0,c5,a0,e8],0x1000000000000000),
([c0,b0,c5,k2,a0,e8],0x1000000000000000),
([x8,c0,b0,c6,a0,e8],0x1000000000000000),
([c0,b0,m6,c6,a0,e8],0x1000000000000000),
([x7,c0,c5,c6,a0,e8],0x1000000000000000),
([c0,k1,c5,c6,a0,e8],0x1000000000000000),
([f4,b0,c5,c6,a0,e8],0x1000000000000000),
([f3,b0,c5,c6,a0,e8],0x1000000000000000),
([e4,b0,c5,c6,a0,e8],0x1000000000000000),
([i4,b0,c5,c6,a0,e8],0x1000000000000000),
([g8,b0,c5,c6,a0,e8],0x1000000000000000),
([c0,b0,c5,c6,a0,e8],0x1000000000000000),
([b0,e3,c5,c6,a0,e8],0x1000000000000000),
([b0,c5,e6,c6,a0,e8],0x1000000000000000),
([b0,c5,c6,d8,a0,e8],0x1000000000000000),
([c0,b0,c5,c6,a0,F0],0x1000000000000000),
([c0,b0,c5,c6,a0,H4],0x1000000000000000),
([j7,c0,b0,c5,c6,e9],0x1000000000000000),
([c0,h7,b0,c5,c6,e9],0x1000000000000000),
([w5,c0,b0,c5,a0,e9],0x1000000000000000),
([c0,b0,c5,k6,a0,e9],0x1000000000000000),
([y1,c0,b0,c6,a0,e9],0x1000000000000000),
([c0,b0,k5,c6,a0,e9],0x1000000000000000),
([i3,c0,c5,c6,a0,e9],0x1000000000000000),
([i0,c0,c5,c6,a0,e9],0x1000000000000000),
([i5,c0,c5,c6,a0,e9],0x1000000000000000),
([e5,c0,c5,c6,a0,e9],0x1000000000000000),
([c0,h7,c5,c6,a0,e9],0x1000000000000000),
([y0,b0,c5,c6,a0,e9],0x1000000000000000),
([k4,b0,c5,c6,a0,e9],0x1000000000000000),
([c0,b0,c5,c6,a0,e9],0x1000000000000000),
([c0,e3,c5,c6,a0,e9],0x1000000000000000),
([c0,c5,f5,c6,a0,e9],0x1000000000000000),
([c0,c5,c6,e0,a0,e9],0x1000000000000000),
([c0,b0,c5,c6,a0,a3S],0x1000000000000000),
([c0,b0,c5,c6,a0,H8],0x1000000000000000),
([j8,c0,b0,c5,c6,g9],0x1000000000000000),
([c0,b0,h8,c5,c6,g9],0x1000000000000000),
([z1,c0,b0,c5,a0,g9],0x1000000000000000),
([c0,b0,c5,n0,a0,g9],0x1000000000000000),
([f2,c0,b0,c6,a0,g9],0x1000000000000000),
([d6,c0,b0,c6,a0,g9],0x1000000000000000),
([h9,c0,b0,c6,a0,g9],0x1000000000000000),
([e7,c0,b0,c6,a0,g9],0x1000000000000000),
([c0,b0,h8,c6,a0,g9],0x1000000000000000),
([z0,c0,c5,c6,a0,g9],0x1000000000000000),
([c0,k9,c5,c6,a0,g9],0x1000000000000000),
([y9,b0,c5,c6,a0,g9],0x1000000000000000),
([k8,b0,c5,c6,a0,g9],0x1000000000000000),
([c0,b0,c5,c6,a0,g9],0x1000000000000000),
([c0,b0,e6,c6,a0,g9],0x1000000000000000),
([c0,b0,f5,c6,a0,g9],0x1000000000000000),
([c0,b0,c6,g4,a0,g9],0x1000000000000000),
([c0,b0,c5,c6,a0,a4b],0x1000000000000000),
([c0,b0,c5,c6,a0,a4z],0x1000000000000000),
([d1,c0,b0,c5,c6,d5],0x1000000000000000),
([c0,b0,c5,c8,c6,d5],0x1000000000000000),
([d2,c0,b0,c5,a0,d5],0x1000000000000000),
([c9,c0,b0,c5,a0,d5],0x1000000000000000),
([f6,c0,b0,c5,a0,d5],0x1000000000000000),
([d4,c0,b0,c5,a0,d5],0x1000000000000000),
([c0,b0,c5,c8,a0,d5],0x1000000000000000),
([w6,c0,b0,c6,a0,d5],0x1000000000000000),
([x5,c0,c5,c6,a0,d5],0x1000000000000000),
([c0,b0,n7,c6,a0,d5],0x1000000000000000),
([x4,b0,c5,c6,a0,d5],0x1000000000000000),
([c0,n6,c5,c6,a0,d5],0x1000000000000000),
([n5,b0,c5,c6,a0,d5],0x1000000000000000),
([c0,b0,c5,c6,a0,d5],0x1000000000000000),
([c0,b0,c5,d8,a0,d5],0x1000000000000000),
([c0,b0,c5,e0,a0,d5],0x1000000000000000),
([c0,b0,c5,g4,a0,d5],0x1000000000000000),
([c0,b0,c5,c6,a0,I3],0x1000000000000000),
([c0,b0,c5,c6,a0,I7],0x1000000000000000),
([c0,b0,c5,c6,a0,a54],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D4 : List StD := ([
([g6,c0,b0,c5],0x1000000),
([l5,c0,b0,c6],0x1000000),
([r9,c0,c5,c6],0x1000000),
([r8,b0,c5,c6],0x1000000),
([v0,c0,b0,a0],0x1000000),
([u9,b0,c5,a0],0x1000000),
([u8,b0,c6,a0],0x1000000),
([u3,c5,c6,a0],0x1000000),
([d1,d2,c0,b0,c5],0x10000000000),
([d1,g6,c0,b0,c5],0x10000000000),
([d2,g6,c0,b0,c5],0x10000000000),
([d1,c0,F4,b0,c5],0x10000000000),
([d1,c0,b0,F9,c5],0x10000000000),
([d1,c0,b0,c5,z8],0x10000000000),
([g6,c0,b0,c5,c8],0x10000000000),
([j8,d6,c0,b0,c6],0x10000000000),
([j8,l5,c0,b0,c6],0x10000000000),
([d6,l5,c0,b0,c6],0x10000000000),
([j8,c0,U0,b0,c6],0x10000000000),
([j8,c0,b0,V3,c6],0x10000000000),
([l5,c0,b0,h8,c6],0x10000000000),
([j7,i5,c0,c5,c6],0x10000000000),
([j7,r9,c0,c5,c6],0x10000000000),
([i5,r9,c0,c5,c6],0x10000000000),
([j7,c0,T4,c5,c6],0x10000000000),
([r9,c0,h7,c5,c6],0x10000000000),
([j6,i4,b0,c5,c6],0x10000000000),
([j6,r8,b0,c5,c6],0x10000000000),
([i4,r8,b0,c5,c6],0x10000000000),
([r8,g8,b0,c5,c6],0x10000000000),
([g6,c0,b0,c5,c6],0x10000000000),
([l5,c0,b0,c5,c6],0x10000000000),
([r9,c0,b0,c5,c6],0x10000000000),
([r8,c0,b0,c5,c6],0x10000000000),
([j6,b0,T2,c5,c6],0x10000000000),
([j7,c0,c5,V1,c6],0x10000000000),
([j6,b0,c5,T8,c6],0x10000000000),
([j8,c0,b0,c6,W2],0x10000000000),
([j7,c0,c5,c6,V6],0x10000000000),
([j6,b0,c5,c6,U3],0x10000000000),
([i3,c9,h9,c0,a0],0x10000000000),
([f2,i0,f6,c0,a0],0x10000000000),
([f2,c9,c0,r7,a0],0x10000000000),
([f2,c9,c0,q9,a0],0x10000000000),
([f2,c9,r5,b0,a0],0x10000000000),
([f4,d4,q4,b0,a0],0x10000000000),
([f2,c9,q7,b0,a0],0x10000000000),
([f2,c9,c0,b0,a0],0x10000000000),
([G3,c9,c0,b0,a0],0x10000000000),
([H0,c9,c0,b0,a0],0x10000000000),
([f2,G6,c0,b0,a0],0x10000000000),
([f2,H6,c0,b0,a0],0x10000000000),
([w4,x8,c0,b0,a0],0x10000000000),
([w5,y1,c0,b0,a0],0x10000000000),
([f2,v0,c0,b0,a0],0x10000000000),
([c9,v0,c0,b0,a0],0x10000000000),
([c9,H3,c0,b0,a0],0x10000000000),
([y4,y5,c0,b0,a0],0x10000000000),
([f2,G8,c0,b0,a0],0x10000000000),
([c9,G4,c0,b0,a0],0x10000000000),
([y2,y3,c0,b0,a0],0x10000000000),
([f2,G2,c0,b0,a0],0x10000000000),
([f2,c9,q6,b0,a0],0x10000000000),
([f3,e7,p7,b0,a0],0x10000000000),
([f2,c9,r0,b0,a0],0x10000000000),
([c0,l7,o9,b0,a0],0x10000000000),
([f2,c9,c0,q8,a0],0x10000000000),
([f2,c9,c0,r6,a0],0x10000000000),
([c0,b0,n9,o5,a0],0x10000000000),
([V9,c0,b0,g0,a0],0x10000000000),
([v0,c0,b0,g0,a0],0x10000000000),
([L0,c0,b0,g0,a0],0x10000000000),
([H9,c0,b0,g0,a0],0x10000000000),
([d2,c0,b0,t7,a0],0x10000000000),
([c9,c0,b0,t7,a0],0x10000000000),
([f6,c0,b0,t7,a0],0x10000000000),
([d4,c0,b0,t7,a0],0x10000000000),
([f4,d4,b0,q1,a0],0x10000000000),
([d2,c0,b0,q1,a0],0x10000000000),
([c9,c0,b0,q1,a0],0x10000000000),
([f6,c0,b0,q1,a0],0x10000000000),
([d4,c0,b0,q1,a0],0x10000000000),
([c9,c0,b0,W8,a0],0x10000000000),
([w4,c0,b0,m6,a0],0x10000000000),
([w5,c0,b0,k5,a0],0x10000000000),
([f4,d4,q2,c5,a0],0x10000000000),
([y7,y8,c0,c5,a0],0x10000000000),
([w4,x7,c0,c5,a0],0x10000000000),
([z1,z0,c0,c5,a0],0x10000000000),
([x6,y3,c0,c5,a0],0x10000000000),
([l9,c0,p7,c5,a0],0x10000000000),
([e4,e5,o9,c5,a0],0x10000000000),
([d2,c0,b0,n7,a0],0x10000000000),
([c9,c0,b0,n7,a0],0x10000000000),
([f6,c0,b0,n7,a0],0x10000000000),
([d4,c0,b0,n7,a0],0x10000000000),
([I8,c0,f9,c5,a0],0x10000000000),
([H6,c0,f9,c5,a0],0x10000000000),
([D1,c0,f9,c5,a0],0x10000000000),
([H5,c0,f9,c5,a0],0x10000000000),
([d2,c0,q9,c5,a0],0x10000000000),
([c9,c0,q9,c5,a0],0x10000000000),
([f6,c0,q9,c5,a0],0x10000000000),
([d4,c0,q9,c5,a0],0x10000000000),
([f4,d4,p9,c5,a0],0x10000000000),
([d2,c0,p9,c5,a0],0x10000000000),
([c9,c0,p9,c5,a0],0x10000000000),
([f6,c0,p9,c5,a0],0x10000000000),
([d4,c0,p9,c5,a0],0x10000000000),
([w4,c0,k1,c5,a0],0x10000000000),
([z1,c0,k9,c5,a0],0x10000000000),
([y6,y8,b0,c5,a0],0x10000000000),
([x9,y5,b0,c5,a0],0x10000000000),
([f4,d4,b0,c5,a0],0x10000000000),
([K1,d4,b0,c5,a0],0x10000000000),
([G3,d4,b0,c5,a0],0x10000000000),
([H7,d4,b0,c5,a0],0x10000000000),
([H2,d4,b0,c5,a0],0x10000000000),
([f4,H5,b0,c5,a0],0x10000000000),
([f4,H9,b0,c5,a0],0x10000000000),
([w5,y0,b0,c5,a0],0x10000000000),
([z1,y9,b0,c5,a0],0x10000000000),
([f4,u9,b0,c5,a0],0x10000000000),
([d4,u9,b0,c5,a0],0x10000000000),
([f4,G2,b0,c5,a0],0x10000000000),
([f4,J9,b0,c5,a0],0x10000000000),
([d2,c0,n6,c5,a0],0x10000000000),
([c9,c0,n6,c5,a0],0x10000000000),
([f6,c0,n6,c5,a0],0x10000000000),
([d4,c0,n6,c5,a0],0x10000000000),
([I4,f8,b0,c5,a0],0x10000000000),
([G6,f8,b0,c5,a0],0x10000000000),
([K6,f8,b0,c5,a0],0x10000000000),
([u9,f8,b0,c5,a0],0x10000000000),
([d2,q7,b0,c5,a0],0x10000000000),
([c9,q7,b0,c5,a0],0x10000000000),
([f6,q7,b0,c5,a0],0x10000000000),
([d4,q7,b0,c5,a0],0x10000000000),
([d2,s9,b0,c5,a0],0x10000000000),
([c9,s9,b0,c5,a0],0x10000000000),
([f6,s9,b0,c5,a0],0x10000000000),
([d4,s9,b0,c5,a0],0x10000000000),
([d4,B9,b0,c5,a0],0x10000000000),
([w5,k4,b0,c5,a0],0x10000000000),
([z1,k8,b0,c5,a0],0x10000000000),
([d2,n5,b0,c5,a0],0x10000000000),
([b0L,c0,b0,c5,a0],0x10000000000),
([a9O,c0,b0,c5,a0],0x10000000000),
([b0P,c0,b0,c5,a0],0x10000000000),
([a86,c0,b0,c5,a0],0x10000000000),
([a9S,c0,b0,c5,a0],0x10000000000),
([a8a,c0,b0,c5,a0],0x10000000000),
([a5s,c0,b0,c5,a0],0x10000000000),
([a6w,c0,b0,c5,a0],0x10000000000),
([w4,c0,b0,c5,a0],0x10000000000),
([a8o,c0,b0,c5,a0],0x10000000000),
([w5,c0,b0,c5,a0],0x10000000000),
([a5Q,c0,b0,c5,a0],0x10000000000),
([z1,c0,b0,c5,a0],0x10000000000),
([a6Q,c0,b0,c5,a0],0x10000000000),
([a8C,c0,b0,c5,a0],0x10000000000),
([g6,c0,b0,c5,a0],0x10000000000),
([a8y,c0,b0,c5,a0],0x10000000000),
([c9,n5,b0,c5,a0],0x10000000000),
([a6M,c0,b0,c5,a0],0x10000000000),
([a7Y,c0,b0,c5,a0],0x10000000000),
([a9G,c0,b0,c5,a0],0x10000000000),
([y8,c0,b0,c5,a0],0x10000000000),
([a7u,c0,b0,c5,a0],0x10000000000),
([a0b,c0,b0,c5,a0],0x10000000000),
([v0,c0,b0,c5,a0],0x10000000000),
([a5M,c0,b0,c5,a0],0x10000000000),
([f6,n5,b0,c5,a0],0x10000000000),
([a7U,c0,b0,c5,a0],0x10000000000),
([b0D,c0,b0,c5,a0],0x10000000000),
([y5,c0,b0,c5,a0],0x10000000000),
([a7s,c0,b0,c5,a0],0x10000000000),
([D1,c0,b0,c5,a0],0x10000000000),
([a09,c0,b0,c5,a0],0x10000000000),
([a8m,c0,b0,c5,a0],0x10000000000),
([d4,n5,b0,c5,a0],0x10000000000),
([a9C,c0,b0,c5,a0],0x10000000000),
([b0z,c0,b0,c5,a0],0x10000000000),
([y3,c0,b0,c5,a0],0x10000000000),
([u9,c0,b0,c5,a0],0x10000000000),
([a7o,c0,b0,c5,a0],0x10000000000),
([a7p,c0,b0,c5,a0],0x10000000000),
([a6u,c0,b0,c5,a0],0x10000000000),
([a5q,c0,b0,c5,a0],0x10000000000),
([W9,c0,b0,c5,a0],0x10000000000),
([f4,v1,b0,c5,a0],0x10000000000),
([c0,a7q,b0,c5,a0],0x10000000000),
([c0,a8r,b0,c5,a0],0x10000000000),
([f4,p7,b0,c5,a0],0x10000000000),
([f3,p7,b0,c5,a0],0x10000000000),
([e4,p7,b0,c5,a0],0x10000000000),
([i4,p7,b0,c5,a0],0x10000000000),
([c0,b0K,b0,c5,a0],0x10000000000),
([g8,p7,b0,c5,a0],0x10000000000),
([c0,p7,b0,c5,a0],0x10000000000),
([c0,a7a,b0,c5,a0],0x10000000000),
([d1,r0,b0,c5,a0],0x10000000000),
([f4,r0,b0,c5,a0],0x10000000000),
([i3,r0,b0,c5,a0],0x10000000000),
([f2,r0,b0,c5,a0],0x10000000000),
([f8,r0,b0,c5,a0],0x10000000000),
([p7,r0,b0,c5,a0],0x10000000000),
([c0,X7,b0,c5,a0],0x10000000000),
([c0,a9N,b0,c5,a0],0x10000000000),
([f4,o9,b0,c5,a0],0x10000000000),
([f3,o9,b0,c5,a0],0x10000000000),
([e4,o9,b0,c5,a0],0x10000000000),
([i4,o9,b0,c5,a0],0x10000000000),
([g8,o9,b0,c5,a0],0x10000000000),
([c0,o9,b0,c5,a0],0x10000000000),
([c0,a6i,b0,c5,a0],0x10000000000),
([d1,j9,b0,c5,a0],0x10000000000),
([f4,j9,b0,c5,a0],0x10000000000),
([i3,j9,b0,c5,a0],0x10000000000),
([f2,j9,b0,c5,a0],0x10000000000),
([f8,j9,b0,c5,a0],0x10000000000),
([o9,j9,b0,c5,a0],0x10000000000),
([c0,a68,b0,c5,a0],0x10000000000),
([r0,f9,b0,c5,a0],0x10000000000),
([j9,f9,b0,c5,a0],0x10000000000),
([f4,d4,p8,c5,a0],0x10000000000),
([c0,b0,a9a,c5,a0],0x10000000000),
([c0,b0,a6F,c5,a0],0x10000000000),
([c0,b0,b0O,c5,a0],0x10000000000),
([i3,c0,s7,c5,a0],0x10000000000),
([i0,c0,s7,c5,a0],0x10000000000),
([i5,c0,s7,c5,a0],0x10000000000),
([e5,c0,s7,c5,a0],0x10000000000),
([c0,h7,s7,c5,a0],0x10000000000),
([s5,b0,s7,c5,a0],0x10000000000),
([c0,b0,s7,c5,a0],0x10000000000),
([s4,b0,s7,c5,a0],0x10000000000),
([c0,b0,a8W,c5,a0],0x10000000000),
([d1,c0,r6,c5,a0],0x10000000000),
([f4,c0,r6,c5,a0],0x10000000000),
([i3,c0,r6,c5,a0],0x10000000000),
([f2,c0,r6,c5,a0],0x10000000000),
([f8,c0,r6,c5,a0],0x10000000000),
([c0,f9,r6,c5,a0],0x10000000000),
([c0,s7,r6,c5,a0],0x10000000000),
([c0,b0,Z3,c5,a0],0x10000000000),
([c0,p7,p5,c5,a0],0x10000000000),
([c0,b0,a85,c5,a0],0x10000000000),
([e4,e5,o5,c5,a0],0x10000000000),
([i3,c0,o5,c5,a0],0x10000000000),
([i0,c0,o5,c5,a0],0x10000000000),
([i5,c0,o5,c5,a0],0x10000000000),
([e5,c0,o5,c5,a0],0x10000000000),
([c0,h7,o5,c5,a0],0x10000000000),
([c0,b0,o5,c5,a0],0x10000000000),
([c0,b0,a62,c5,a0],0x10000000000),
([f4,d4,j3,c5,a0],0x10000000000),
([d1,c0,j3,c5,a0],0x10000000000),
([f4,c0,j3,c5,a0],0x10000000000),
([i3,c0,j3,c5,a0],0x10000000000),
([f2,c0,j3,c5,a0],0x10000000000),
([f8,c0,j3,c5,a0],0x10000000000),
([c0,f9,j3,c5,a0],0x10000000000),
([c0,o5,j3,c5,a0],0x10000000000),
([c0,b0,a5S,c5,a0],0x10000000000),
([y5,b0,k3,c5,a0],0x10000000000),
([y3,c0,k0,c5,a0],0x10000000000),
([f6,f8,e3,c5,a0],0x10000000000),
([d4,f9,e3,c5,a0],0x10000000000),
([p7,b0,e3,c5,a0],0x10000000000),
([o9,b0,e3,c5,a0],0x10000000000),
([c0,s7,e3,c5,a0],0x10000000000),
([c0,o5,e3,c5,a0],0x10000000000),
([c0,b0,a5H,c5,a0],0x10000000000),
([r0,b0,g0,c5,a0],0x10000000000),
([j9,b0,g0,c5,a0],0x10000000000),
([c0,r6,g0,c5,a0],0x10000000000),
([c0,j3,g0,c5,a0],0x10000000000),
([f4,d4,b0,q0,a0],0x10000000000),
([f2,c0,b0,B2,a0],0x10000000000),
([c0,b0,c5,R1,a0],0x10000000000),
([c0,b0,c5,a5F,a0],0x10000000000),
([c0,b0,o5,l6,a0],0x10000000000),
([c0,b0,c5,a9R,a0],0x10000000000),
([f2,c0,b0,s3,a0],0x10000000000),
([d6,c0,b0,s3,a0],0x10000000000),
([h9,c0,b0,s3,a0],0x10000000000),
([e7,c0,b0,s3,a0],0x10000000000),
([c0,b0,h8,s3,a0],0x10000000000),
([s1,b0,c5,s3,a0],0x10000000000),
([c0,b0,c5,s3,a0],0x10000000000),
([s0,b0,c5,s3,a0],0x10000000000),
([c0,b0,c5,a8K,a0],0x10000000000),
([d1,c0,b0,t9,a0],0x10000000000),
([f4,c0,b0,t9,a0],0x10000000000),
([i3,c0,b0,t9,a0],0x10000000000),
([f2,c0,b0,t9,a0],0x10000000000),
([f8,c0,b0,t9,a0],0x10000000000),
([c0,f9,b0,t9,a0],0x10000000000),
([c0,b0,g0,t9,a0],0x10000000000),
([c0,b0,s3,t9,a0],0x10000000000),
([c0,o9,b0,o6,a0],0x10000000000),
([c0,b0,c5,a89,a0],0x10000000000),
([f3,e7,b0,p4,a0],0x10000000000),
([f2,c0,b0,p4,a0],0x10000000000),
([d6,c0,b0,p4,a0],0x10000000000),
([h9,c0,b0,p4,a0],0x10000000000),
([e7,c0,b0,p4,a0],0x10000000000),
([c0,b0,h8,p4,a0],0x10000000000),
([c0,p0,c5,p4,a0],0x10000000000),
([c0,b0,c5,p4,a0],0x10000000000),
([c0,l8,c5,p4,a0],0x10000000000),
([c0,b0,c5,a6Y,a0],0x10000000000),
([f4,d4,b0,q3,a0],0x10000000000),
([d1,c0,b0,q3,a0],0x10000000000),
([f4,c0,b0,q3,a0],0x10000000000),
([i3,c0,b0,q3,a0],0x10000000000),
([f2,c0,b0,q3,a0],0x10000000000),
([f8,c0,b0,q3,a0],0x10000000000),
([c0,f9,b0,q3,a0],0x10000000000),
([c0,b0,g0,q3,a0],0x10000000000),
([c0,b0,p4,q3,a0],0x10000000000),
([c0,b0,c5,a5i,a0],0x10000000000),
([y8,b0,c5,k7,a0],0x10000000000),
([y3,c0,b0,m0,a0],0x10000000000),
([c9,f8,b0,e6,a0],0x10000000000),
([d4,b0,g0,e6,a0],0x10000000000),
([p7,b0,c5,e6,a0],0x10000000000),
([o9,b0,c5,e6,a0],0x10000000000),
([c0,b0,s3,e6,a0],0x10000000000),
([c0,b0,p4,e6,a0],0x10000000000),
([c0,b0,c5,a6a,a0],0x10000000000),
([d2,c0,b0,c5,U2],0x10000000000),
([y8,c0,c5,m8,a0],0x10000000000),
([y5,c0,b0,m7,a0],0x10000000000),
([c9,c0,f9,f5,a0],0x10000000000),
([f6,c0,g0,f5,a0],0x10000000000),
([c0,s7,c5,f5,a0],0x10000000000),
([c0,o5,c5,f5,a0],0x10000000000),
([c0,b0,s3,f5,a0],0x10000000000),
([c0,b0,p4,f5,a0],0x10000000000),
([c0,b0,c5,a5U,a0],0x10000000000),
([d2,c0,b0,c5,V5],0x10000000000),
([c0,b0,t7,c8,a0],0x10000000000),
([c0,b0,q1,c8,a0],0x10000000000),
([c0,b0,n7,c8,a0],0x10000000000),
([c0,q9,c5,c8,a0],0x10000000000),
([c0,p9,c5,c8,a0],0x10000000000),
([c0,n6,c5,c8,a0],0x10000000000),
([q7,b0,c5,c8,a0],0x10000000000),
([s9,b0,c5,c8,a0],0x10000000000),
([n5,b0,c5,c8,a0],0x10000000000),
([f2,c0,b0,W5,a0],0x10000000000),
([f4,b0,c5,U6,a0],0x10000000000),
([c0,b0,c5,X2,a0],0x10000000000),
([c0,b0,c5,Y0,a0],0x10000000000),
([x8,c0,b0,k2,a0],0x10000000000),
([c0,b0,m6,k2,a0],0x10000000000),
([x7,c0,c5,k2,a0],0x10000000000),
([c0,k1,c5,k2,a0],0x10000000000),
([f4,b0,c5,k2,a0],0x10000000000),
([f3,b0,c5,k2,a0],0x10000000000),
([e4,b0,c5,k2,a0],0x10000000000),
([i4,b0,c5,k2,a0],0x10000000000),
([g8,b0,c5,k2,a0],0x10000000000),
([c0,b0,c5,k2,a0],0x10000000000),
([b0,e3,c5,k2,a0],0x10000000000),
([b0,c5,e6,k2,a0],0x10000000000),
([c0,b0,c5,a7e,a0],0x10000000000),
([c0,b0,c5,a6m,a0],0x10000000000),
([c0,b0,c5,Z6,a0],0x10000000000),
([y1,c0,b0,k6,a0],0x10000000000),
([c0,b0,k5,k6,a0],0x10000000000),
([i3,c0,c5,k6,a0],0x10000000000),
([i0,c0,c5,k6,a0],0x10000000000),
([i5,c0,c5,k6,a0],0x10000000000),
([e5,c0,c5,k6,a0],0x10000000000),
([c0,h7,c5,k6,a0],0x10000000000),
([y0,b0,c5,k6,a0],0x10000000000),
([k4,b0,c5,k6,a0],0x10000000000),
([c0,b0,c5,k6,a0],0x10000000000),
([c0,e3,c5,k6,a0],0x10000000000),
([c0,c5,f5,k6,a0],0x10000000000),
([c0,b0,c5,a90,a0],0x10000000000),
([c0,b0,c5,a66,a0],0x10000000000),
([f2,c0,b0,n0,a0],0x10000000000),
([d6,c0,b0,n0,a0],0x10000000000),
([h9,c0,b0,n0,a0],0x10000000000),
([e7,c0,b0,n0,a0],0x10000000000),
([c0,b0,c5,a5P,a0],0x10000000000),
([c0,b0,h8,n0,a0],0x10000000000),
([z0,c0,c5,n0,a0],0x10000000000),
([c0,k9,c5,n0,a0],0x10000000000),
([y9,b0,c5,n0,a0],0x10000000000),
([k8,b0,c5,n0,a0],0x10000000000),
([c0,b0,c5,n0,a0],0x10000000000),
([c0,b0,e6,n0,a0],0x10000000000),
([c0,b0,f5,n0,a0],0x10000000000),
([c0,b0,c5,a8O,a0],0x10000000000),
([c0,b0,c5,a72,a0],0x10000000000),
([f3,e7,l9,c6,a0],0x10000000000),
([c0,b0,c5,a6P,a0],0x10000000000),
([z3,z4,c0,c6,a0],0x10000000000),
([x8,x7,c0,c6,a0],0x10000000000),
([w6,x5,c0,c6,a0],0x10000000000),
([x6,y2,c0,c6,a0],0x10000000000),
([q2,q4,c0,c6,a0],0x10000000000),
([e4,e5,l7,c6,a0],0x10000000000),
([H0,c0,d3,c6,a0],0x10000000000),
([U9,c0,d3,c6,a0],0x10000000000),
([D0,c0,d3,c6,a0],0x10000000000),
([G9,c0,d3,c6,a0],0x10000000000),
([f2,c0,r7,c6,a0],0x10000000000),
([d6,c0,r7,c6,a0],0x10000000000),
([h9,c0,r7,c6,a0],0x10000000000),
([e7,c0,r7,c6,a0],0x10000000000),
([i3,c0,u2,c6,a0],0x10000000000),
([i0,c0,u2,c6,a0],0x10000000000),
([i5,c0,u2,c6,a0],0x10000000000),
([e5,c0,u2,c6,a0],0x10000000000),
([c0,b0,c5,a8B,a0],0x10000000000),
([f3,e7,p0,c6,a0],0x10000000000),
([f2,c0,p0,c6,a0],0x10000000000),
([d6,c0,p0,c6,a0],0x10000000000),
([h9,c0,p0,c6,a0],0x10000000000),
([e7,c0,p0,c6,a0],0x10000000000),
([c0,u2,h7,c6,a0],0x10000000000),
([x8,c0,k1,c6,a0],0x10000000000),
([f2,c0,k9,c6,a0],0x10000000000),
([d6,c0,k9,c6,a0],0x10000000000),
([h9,c0,k9,c6,a0],0x10000000000),
([e7,c0,k9,c6,a0],0x10000000000),
([z2,z4,b0,c6,a0],0x10000000000),
([x9,y4,b0,c6,a0],0x10000000000),
([f3,e7,b0,c6,a0],0x10000000000),
([H7,e7,b0,c6,a0],0x10000000000),
([K0,e7,b0,c6,a0],0x10000000000),
([G6,e7,b0,c6,a0],0x10000000000),
([G7,e7,b0,c6,a0],0x10000000000),
([f3,G4,b0,c6,a0],0x10000000000),
([f3,G9,b0,c6,a0],0x10000000000),
([f3,H9,b0,c6,a0],0x10000000000),
([y1,y0,b0,c6,a0],0x10000000000),
([w6,x4,b0,c6,a0],0x10000000000),
([f3,u8,b0,c6,a0],0x10000000000),
([e7,u8,b0,c6,a0],0x10000000000),
([f3,J8,b0,c6,a0],0x10000000000),
([w6,c0,n6,c6,a0],0x10000000000),
([G3,d9,b0,c6,a0],0x10000000000),
([T6,d9,b0,c6,a0],0x10000000000),
([K3,d9,b0,c6,a0],0x10000000000),
([u8,d9,b0,c6,a0],0x10000000000),
([f2,r5,b0,c6,a0],0x10000000000),
([d6,r5,b0,c6,a0],0x10000000000),
([h9,r5,b0,c6,a0],0x10000000000),
([e7,r5,b0,c6,a0],0x10000000000),
([f4,q4,b0,c6,a0],0x10000000000),
([f3,q4,b0,c6,a0],0x10000000000),
([e4,q4,b0,c6,a0],0x10000000000),
([i4,q4,b0,c6,a0],0x10000000000),
([f2,s1,b0,c6,a0],0x10000000000),
([d6,s1,b0,c6,a0],0x10000000000),
([h9,s1,b0,c6,a0],0x10000000000),
([e7,s1,b0,c6,a0],0x10000000000),
([q4,g8,b0,c6,a0],0x10000000000),
([e7,W4,b0,c6,a0],0x10000000000),
([y1,k4,b0,c6,a0],0x10000000000),
([f2,k8,b0,c6,a0],0x10000000000),
([d6,k8,b0,c6,a0],0x10000000000),
([h9,k8,b0,c6,a0],0x10000000000),
([e7,k8,b0,c6,a0],0x10000000000),
([a9g,c0,b0,c6,a0],0x10000000000),
([a7y,c0,b0,c6,a0],0x10000000000),
([a82,c0,b0,c6,a0],0x10000000000),
([a9K,c0,b0,c6,a0],0x10000000000),
([z4,c0,b0,c6,a0],0x10000000000),
([w6,n5,b0,c6,a0],0x10000000000),
([b1g,c0,b0,c6,a0],0x10000000000),
([a6G,c0,b0,c6,a0],0x10000000000),
([a9M,c0,b0,c6,a0],0x10000000000),
([b1k,c0,b0,c6,a0],0x10000000000),
([a01,c0,b0,c6,a0],0x10000000000),
([a84,c0,b0,c6,a0],0x10000000000),
([a9W,c0,b0,c6,a0],0x10000000000),
([a8e,c0,b0,c6,a0],0x10000000000),
([a5r,c0,b0,c6,a0],0x10000000000),
([a7m,c0,b0,c6,a0],0x10000000000),
([x8,c0,b0,c6,a0],0x10000000000),
([a98,c0,b0,c6,a0],0x10000000000),
([y1,c0,b0,c6,a0],0x10000000000),
([a5O,c0,b0,c6,a0],0x10000000000),
([w6,c0,b0,c6,a0],0x10000000000),
([a7C,c0,b0,c6,a0],0x10000000000),
([a9k,c0,b0,c6,a0],0x10000000000),
([l5,c0,b0,c6,a0],0x10000000000),
([v0,c0,b0,c6,a0],0x10000000000),
([a5L,c0,b0,c6,a0],0x10000000000),
([a7S,c0,b0,c6,a0],0x10000000000),
([b18,c0,b0,c6,a0],0x10000000000),
([y4,c0,b0,c6,a0],0x10000000000),
([a96,c0,b0,c6,a0],0x10000000000),
([a6E,c0,b0,c6,a0],0x10000000000),
([D0,c0,b0,c6,a0],0x10000000000),
([Z8,c0,b0,c6,a0],0x10000000000),
([a9A,c0,b0,c6,a0],0x10000000000),
([b0X,c0,b0,c6,a0],0x10000000000),
([y2,c0,b0,c6,a0],0x10000000000),
([a7k,c0,b0,c6,a0],0x10000000000),
([u8,c0,b0,c6,a0],0x10000000000),
([a6z,c0,b0,c6,a0],0x10000000000),
([a6A,c0,b0,c6,a0],0x10000000000),
([a5o,c0,b0,c6,a0],0x10000000000),
([X0,c0,b0,c6,a0],0x10000000000),
([a9b,c0,b0,c6,a0],0x10000000000),
([b1f,c0,b0,c6,a0],0x10000000000),
([q4,c0,b0,c6,a0],0x10000000000),
([a7N,c0,b0,c6,a0],0x10000000000),
([j8,q6,b0,c6,a0],0x10000000000),
([f3,q6,b0,c6,a0],0x10000000000),
([i0,q6,b0,c6,a0],0x10000000000),
([c9,q6,b0,c6,a0],0x10000000000),
([d9,q6,b0,c6,a0],0x10000000000),
([q4,q6,b0,c6,a0],0x10000000000),
([f3,W6,b0,c6,a0],0x10000000000),
([c0,a6B,b0,c6,a0],0x10000000000),
([c0,Y5,b0,c6,a0],0x10000000000),
([c0,a9L,b0,c6,a0],0x10000000000),
([f4,l7,b0,c6,a0],0x10000000000),
([f3,l7,b0,c6,a0],0x10000000000),
([e4,l7,b0,c6,a0],0x10000000000),
([i4,l7,b0,c6,a0],0x10000000000),
([g8,l7,b0,c6,a0],0x10000000000),
([c0,l7,b0,c6,a0],0x10000000000),
([c0,a6g,b0,c6,a0],0x10000000000),
([c0,a6c,b0,c6,a0],0x10000000000),
([j8,s4,b0,c6,a0],0x10000000000),
([f3,s4,b0,c6,a0],0x10000000000),
([i0,s4,b0,c6,a0],0x10000000000),
([c9,s4,b0,c6,a0],0x10000000000),
([d9,s4,b0,c6,a0],0x10000000000),
([l7,s4,b0,c6,a0],0x10000000000),
([q6,d3,b0,c6,a0],0x10000000000),
([s4,d3,b0,c6,a0],0x10000000000),
([c0,a7t,b0,c6,a0],0x10000000000),
([t8,u2,b0,c6,a0],0x10000000000),
([c0,b1j,b0,c6,a0],0x10000000000),
([c0,u2,b0,c6,a0],0x10000000000),
([j9,u2,b0,c6,a0],0x10000000000),
([c0,a9v,b0,c6,a0],0x10000000000),
([j8,c0,q8,c6,a0],0x10000000000),
([f3,c0,q8,c6,a0],0x10000000000),
([i0,c0,q8,c6,a0],0x10000000000),
([c9,c0,q8,c6,a0],0x10000000000),
([d9,c0,q8,c6,a0],0x10000000000),
([c0,d3,q8,c6,a0],0x10000000000),
([c0,u2,q8,c6,a0],0x10000000000),
([f3,e7,l8,c6,a0],0x10000000000),
([c0,b0,a8q,c6,a0],0x10000000000),
([c0,b0,a05,c6,a0],0x10000000000),
([c0,b0,a83,c6,a0],0x10000000000),
([e4,e5,n9,c6,a0],0x10000000000),
([i3,c0,n9,c6,a0],0x10000000000),
([i0,c0,n9,c6,a0],0x10000000000),
([i5,c0,n9,c6,a0],0x10000000000),
([e5,c0,n9,c6,a0],0x10000000000),
([c0,h7,n9,c6,a0],0x10000000000),
([c0,b0,n9,c6,a0],0x10000000000),
([c0,b0,a60,c6,a0],0x10000000000),
([c0,b0,a5W,c6,a0],0x10000000000),
([f3,e7,p5,c6,a0],0x10000000000),
([j8,c0,p5,c6,a0],0x10000000000),
([f3,c0,p5,c6,a0],0x10000000000),
([i0,c0,p5,c6,a0],0x10000000000),
([c9,c0,p5,c6,a0],0x10000000000),
([d9,c0,p5,c6,a0],0x10000000000),
([c0,d3,p5,c6,a0],0x10000000000),
([c0,n9,p5,c6,a0],0x10000000000),
([q4,c0,j3,c6,a0],0x10000000000),
([c0,b0,a5K,c6,a0],0x10000000000),
([y4,b0,k3,c6,a0],0x10000000000),
([y2,c0,k0,c6,a0],0x10000000000),
([h9,d9,e3,c6,a0],0x10000000000),
([e7,d3,e3,c6,a0],0x10000000000),
([c0,u2,e3,c6,a0],0x10000000000),
([q4,b0,e3,c6,a0],0x10000000000),
([l7,b0,e3,c6,a0],0x10000000000),
([c0,n9,e3,c6,a0],0x10000000000),
([q6,b0,g0,c6,a0],0x10000000000),
([s4,b0,g0,c6,a0],0x10000000000),
([c0,q8,g0,c6,a0],0x10000000000),
([c0,p5,g0,c6,a0],0x10000000000),
([c0,b0,a5I,c6,a0],0x10000000000),
([c0,b0,a9V,c6,a0],0x10000000000),
([s9,b0,t7,c6,a0],0x10000000000),
([c0,b0,t7,c6,a0],0x10000000000),
([s8,b0,t7,c6,a0],0x10000000000),
([c0,b0,a9o,c6,a0],0x10000000000),
([c0,b0,a8d,c6,a0],0x10000000000),
([c0,p9,q1,c6,a0],0x10000000000),
([c0,b0,q1,c6,a0],0x10000000000),
([c0,p8,q1,c6,a0],0x10000000000),
([c0,b0,a7G,c6,a0],0x10000000000),
([c0,b0,a5l,c6,a0],0x10000000000),
([c0,b0,a6e,c6,a0],0x10000000000),
([c0,b0,a5Y,c6,a0],0x10000000000),
([c0,r7,h8,c6,a0],0x10000000000),
([c0,p0,h8,c6,a0],0x10000000000),
([c0,k9,h8,c6,a0],0x10000000000),
([r5,b0,h8,c6,a0],0x10000000000),
([s1,b0,h8,c6,a0],0x10000000000),
([k8,b0,h8,c6,a0],0x10000000000),
([f3,b0,U5,c6,a0],0x10000000000),
([c0,b0,X1,c6,a0],0x10000000000),
([x7,c0,m6,c6,a0],0x10000000000),
([c0,b0,Y8,c6,a0],0x10000000000),
([c0,k1,m6,c6,a0],0x10000000000),
([f4,b0,m6,c6,a0],0x10000000000),
([f3,b0,m6,c6,a0],0x10000000000),
([e4,b0,m6,c6,a0],0x10000000000),
([i4,b0,m6,c6,a0],0x10000000000),
([g8,b0,m6,c6,a0],0x10000000000),
([c0,b0,m6,c6,a0],0x10000000000),
([c0,b0,a7Q,c6,a0],0x10000000000),
([b0,e3,m6,c6,a0],0x10000000000),
([c0,b0,a6k,c6,a0],0x10000000000),
([i3,c0,k5,c6,a0],0x10000000000),
([i0,c0,k5,c6,a0],0x10000000000),
([i5,c0,k5,c6,a0],0x10000000000),
([e5,c0,k5,c6,a0],0x10000000000),
([c0,b0,a08,c6,a0],0x10000000000),
([c0,h7,k5,c6,a0],0x10000000000),
([y0,b0,k5,c6,a0],0x10000000000),
([k4,b0,k5,c6,a0],0x10000000000),
([c0,b0,k5,c6,a0],0x10000000000),
([c0,b0,a9y,c6,a0],0x10000000000),
([c0,e3,k5,c6,a0],0x10000000000),
([c0,b0,a64,c6,a0],0x10000000000),
([c0,b0,a5N,c6,a0],0x10000000000),
([z2,z3,c5,c6,a0],0x10000000000),
([y6,y7,c5,c6,a0],0x10000000000),
([e4,e5,c5,c6,a0],0x10000000000),
([H2,e5,c5,c6,a0],0x10000000000),
([G7,e5,c5,c6,a0],0x10000000000),
([K3,e5,c5,c6,a0],0x10000000000),
([K6,e5,c5,c6,a0],0x10000000000),
([e4,K5,c5,c6,a0],0x10000000000),
([e4,K2,c5,c6,a0],0x10000000000),
([e4,G9,c5,c6,a0],0x10000000000),
([e4,H5,c5,c6,a0],0x10000000000),
([z0,y9,c5,c6,a0],0x10000000000),
([x5,x4,c5,c6,a0],0x10000000000),
([e4,u3,c5,c6,a0],0x10000000000),
([e5,u3,c5,c6,a0],0x10000000000),
([K1,d7,c5,c6,a0],0x10000000000),
([K0,d7,c5,c6,a0],0x10000000000),
([T0,d7,c5,c6,a0],0x10000000000),
([u3,d7,c5,c6,a0],0x10000000000),
([i3,t8,c5,c6,a0],0x10000000000),
([i0,t8,c5,c6,a0],0x10000000000),
([i5,t8,c5,c6,a0],0x10000000000),
([e5,t8,c5,c6,a0],0x10000000000),
([f4,q2,c5,c6,a0],0x10000000000),
([f3,q2,c5,c6,a0],0x10000000000),
([e4,q2,c5,c6,a0],0x10000000000),
([i4,q2,c5,c6,a0],0x10000000000),
([i3,s5,c5,c6,a0],0x10000000000),
([i0,s5,c5,c6,a0],0x10000000000),
([i5,s5,c5,c6,a0],0x10000000000),
([e5,s5,c5,c6,a0],0x10000000000),
([f4,l9,c5,c6,a0],0x10000000000),
([f3,l9,c5,c6,a0],0x10000000000),
([e4,l9,c5,c6,a0],0x10000000000),
([i4,l9,c5,c6,a0],0x10000000000),
([x5,c0,n7,c6,a0],0x10000000000),
([q2,g8,c5,c6,a0],0x10000000000),
([l9,g8,c5,c6,a0],0x10000000000),
([e5,V7,c5,c6,a0],0x10000000000),
([i3,k4,c5,c6,a0],0x10000000000),
([i0,k4,c5,c6,a0],0x10000000000),
([i5,k4,c5,c6,a0],0x10000000000),
([e5,k4,c5,c6,a0],0x10000000000),
([z0,k8,c5,c6,a0],0x10000000000),
([b0b,c0,c5,c6,a0],0x10000000000),
([a7x,c0,c5,c6,a0],0x10000000000),
([a80,c0,c5,c6,a0],0x10000000000),
([b0H,c0,c5,c6,a0],0x10000000000),
([z3,c0,c5,c6,a0],0x10000000000),
([a6L,c0,c5,c6,a0],0x10000000000),
([a7W,c0,c5,c6,a0],0x10000000000),
([b1c,c0,c5,c6,a0],0x10000000000),
([y7,c0,c5,c6,a0],0x10000000000),
([b02,c0,c5,c6,a0],0x10000000000),
([b1e,c0,c5,c6,a0],0x10000000000),
([a5D,c0,c5,c6,a0],0x10000000000),
([b0J,c0,c5,c6,a0],0x10000000000),
([x5,n5,c5,c6,a0],0x10000000000),
([a5C,c0,c5,c6,a0],0x10000000000),
([b1o,c0,c5,c6,a0],0x10000000000),
([a00,c0,c5,c6,a0],0x10000000000),
([a88,c0,c5,c6,a0],0x10000000000),
([b0T,c0,c5,c6,a0],0x10000000000),
([a8c,c0,c5,c6,a0],0x10000000000),
([a6v,c0,c5,c6,a0],0x10000000000),
([a7l,c0,c5,c6,a0],0x10000000000),
([x7,c0,c5,c6,a0],0x10000000000),
([b04,c0,c5,c6,a0],0x10000000000),
([z0,c0,c5,c6,a0],0x10000000000),
([a6O,c0,c5,c6,a0],0x10000000000),
([x5,c0,c5,c6,a0],0x10000000000),
([a7A,c0,c5,c6,a0],0x10000000000),
([b0f,c0,c5,c6,a0],0x10000000000),
([r9,c0,c5,c6,a0],0x10000000000),
([D1,c0,c5,c6,a0],0x10000000000),
([D0,c0,c5,c6,a0],0x10000000000),
([Z7,c0,c5,c6,a0],0x10000000000),
([b0x,c0,c5,c6,a0],0x10000000000),
([b0V,c0,c5,c6,a0],0x10000000000),
([x6,c0,c5,c6,a0],0x10000000000),
([a7i,c0,c5,c6,a0],0x10000000000),
([a6s,c0,c5,c6,a0],0x10000000000),
([u3,c0,c5,c6,a0],0x10000000000),
([a5w,c0,c5,c6,a0],0x10000000000),
([a5x,c0,c5,c6,a0],0x10000000000),
([X8,c0,c5,c6,a0],0x10000000000),
([b06,c0,c5,c6,a0],0x10000000000),
([b1d,c0,c5,c6,a0],0x10000000000),
([q2,c0,c5,c6,a0],0x10000000000),
([a7L,c0,c5,c6,a0],0x10000000000),
([Y6,c0,c5,c6,a0],0x10000000000),
([b0I,c0,c5,c6,a0],0x10000000000),
([l9,c0,c5,c6,a0],0x10000000000),
([a78,c0,c5,c6,a0],0x10000000000),
([a74,c0,c5,c6,a0],0x10000000000),
([j7,s8,c5,c6,a0],0x10000000000),
([e4,s8,c5,c6,a0],0x10000000000),
([h9,s8,c5,c6,a0],0x10000000000),
([f6,s8,c5,c6,a0],0x10000000000),
([d7,s8,c5,c6,a0],0x10000000000),
([q2,s8,c5,c6,a0],0x10000000000),
([j7,s0,c5,c6,a0],0x10000000000),
([e4,s0,c5,c6,a0],0x10000000000),
([h9,s0,c5,c6,a0],0x10000000000),
([f6,s0,c5,c6,a0],0x10000000000),
([d7,s0,c5,c6,a0],0x10000000000),
([l9,s0,c5,c6,a0],0x10000000000),
([c0,a5y,c5,c6,a0],0x10000000000),
([e4,A0,c5,c6,a0],0x10000000000),
([x4,b0,n7,c6,a0],0x10000000000),
([c0,n6,n7,c6,a0],0x10000000000),
([n5,b0,n7,c6,a0],0x10000000000),
([c0,b0,n7,c6,a0],0x10000000000),
([s8,d3,c5,c6,a0],0x10000000000),
([s0,d3,c5,c6,a0],0x10000000000),
([c0,a7v,c5,c6,a0],0x10000000000),
([r5,r7,c5,c6,a0],0x10000000000),
([c0,b1n,c5,c6,a0],0x10000000000),
([c0,r7,c5,c6,a0],0x10000000000),
([r0,r7,c5,c6,a0],0x10000000000),
([c0,b0r,c5,c6,a0],0x10000000000),
([c0,b0,a9s,c6,a0],0x10000000000),
([c0,b0,a7K,c6,a0],0x10000000000),
([c0,a0f,c5,c6,a0],0x10000000000),
([c0,a87,c5,c6,a0],0x10000000000),
([c0,p0,c5,c6,a0],0x10000000000),
([c0,a6W,c5,c6,a0],0x10000000000),
([c0,a6S,c5,c6,a0],0x10000000000),
([c0,b0,a7B,c6,a0],0x10000000000),
([c0,a6K,c5,c6,a0],0x10000000000),
([c0,b0,a9j,c6,a0],0x10000000000),
([s8,f9,c5,c6,a0],0x10000000000),
([s0,f9,c5,c6,a0],0x10000000000),
([c0,a6I,c5,c6,a0],0x10000000000),
([c0,b0S,c5,c6,a0],0x10000000000),
([q7,q9,c5,c6,a0],0x10000000000),
([c0,q9,c5,c6,a0],0x10000000000),
([q6,q9,c5,c6,a0],0x10000000000),
([c0,b0j,c5,c6,a0],0x10000000000),
([c0,a8b,c5,c6,a0],0x10000000000),
([c0,p9,c5,c6,a0],0x10000000000),
([c0,a7E,c5,c6,a0],0x10000000000),
([c0,a6p,c5,c6,a0],0x10000000000),
([c0,a76,c5,c6,a0],0x10000000000),
([c0,a6U,c5,c6,a0],0x10000000000),
([t8,h7,c5,c6,a0],0x10000000000),
([s5,h7,c5,c6,a0],0x10000000000),
([k4,h7,c5,c6,a0],0x10000000000),
([e4,U4,c5,c6,a0],0x10000000000),
([f4,k1,c5,c6,a0],0x10000000000),
([f3,k1,c5,c6,a0],0x10000000000),
([e4,k1,c5,c6,a0],0x10000000000),
([c0,X9,c5,c6,a0],0x10000000000),
([i4,k1,c5,c6,a0],0x10000000000),
([c0,Y7,c5,c6,a0],0x10000000000),
([g8,k1,c5,c6,a0],0x10000000000),
([c0,k1,c5,c6,a0],0x10000000000),
([c0,a7O,c5,c6,a0],0x10000000000),
([c0,a7c,c5,c6,a0],0x10000000000),
([y9,k9,c5,c6,a0],0x10000000000),
([c0,a0i,c5,c6,a0],0x10000000000),
([k8,k9,c5,c6,a0],0x10000000000),
([c0,k9,c5,c6,a0],0x10000000000),
([c0,b0v,c5,c6,a0],0x10000000000),
([b0a,b0,c5,c6,a0],0x10000000000),
([a9f,b0,c5,c6,a0],0x10000000000),
([a9I,b0,c5,c6,a0],0x10000000000),
([b0F,b0,c5,c6,a0],0x10000000000),
([z2,b0,c5,c6,a0],0x10000000000),
([a8x,b0,c5,c6,a0],0x10000000000),
([a9E,b0,c5,c6,a0],0x10000000000),
([b1a,b0,c5,c6,a0],0x10000000000),
([y6,b0,c5,c6,a0],0x10000000000),
([b00,b0,c5,c6,a0],0x10000000000),
([b0B,b0,c5,c6,a0],0x10000000000),
([b0Z,b0,c5,c6,a0],0x10000000000),
([x9,b0,c5,c6,a0],0x10000000000),
([a94,b0,c5,c6,a0],0x10000000000),
([a8k,b0,c5,c6,a0],0x10000000000),
([c0,a70,c5,c6,a0],0x10000000000),
([b1i,b0,c5,c6,a0],0x10000000000),
([a5A,b0,c5,c6,a0],0x10000000000),
([b0N,b0,c5,c6,a0],0x10000000000),
([x4,n6,c5,c6,a0],0x10000000000),
([a5z,b0,c5,c6,a0],0x10000000000),
([b1m,b0,c5,c6,a0],0x10000000000),
([a6C,b0,c5,c6,a0],0x10000000000),
([a9Q,b0,c5,c6,a0],0x10000000000),
([b0R,b0,c5,c6,a0],0x10000000000),
([a9U,b0,c5,c6,a0],0x10000000000),
([a8n,b0,c5,c6,a0],0x10000000000),
([a97,b0,c5,c6,a0],0x10000000000),
([y0,b0,c5,c6,a0],0x10000000000),
([b03,b0,c5,c6,a0],0x10000000000),
([y9,b0,c5,c6,a0],0x10000000000),
([a8A,b0,c5,c6,a0],0x10000000000),
([x4,b0,c5,c6,a0],0x10000000000),
([a9i,b0,c5,c6,a0],0x10000000000),
([b0d,b0,c5,c6,a0],0x10000000000),
([r8,b0,c5,c6,a0],0x10000000000),
([u9,b0,c5,c6,a0],0x10000000000),
([u8,b0,c5,c6,a0],0x10000000000),
([a6x,b0,c5,c6,a0],0x10000000000),
([u3,b0,c5,c6,a0],0x10000000000),
([c0,a6N,c5,c6,a0],0x10000000000),
([a5t,b0,c5,c6,a0],0x10000000000),
([a5u,b0,c5,c6,a0],0x10000000000),
([Z4,b0,c5,c6,a0],0x10000000000),
([b07,b0,c5,c6,a0],0x10000000000),
([b1h,b0,c5,c6,a0],0x10000000000),
([t8,b0,c5,c6,a0],0x10000000000),
([a9t,b0,c5,c6,a0],0x10000000000),
([a06,b0,c5,c6,a0],0x10000000000),
([b0M,b0,c5,c6,a0],0x10000000000),
([s5,b0,c5,c6,a0],0x10000000000),
([a8U,b0,c5,c6,a0],0x10000000000),
([a8Q,b0,c5,c6,a0],0x10000000000),
([n5,n6,c5,c6,a0],0x10000000000),
([c0,n6,c5,c6,a0],0x10000000000),
([c0,b0n,c5,c6,a0],0x10000000000),
([a9d,b0,c5,c6,a0],0x10000000000),
([b1l,b0,c5,c6,a0],0x10000000000),
([r5,b0,c5,c6,a0],0x10000000000),
([b0p,b0,c5,c6,a0],0x10000000000),
([a0g,b0,c5,c6,a0],0x10000000000),
([c0,a7I,c5,c6,a0],0x10000000000),
([a9P,b0,c5,c6,a0],0x10000000000),
([s1,b0,c5,c6,a0],0x10000000000),
([a8I,b0,c5,c6,a0],0x10000000000),
([a8E,b0,c5,c6,a0],0x10000000000),
([c0,a7z,c5,c6,a0],0x10000000000),
([a8w,b0,c5,c6,a0],0x10000000000),
([c0,b0e,c5,c6,a0],0x10000000000),
([a8u,b0,c5,c6,a0],0x10000000000),
([b0Q,b0,c5,c6,a0],0x10000000000),
([q7,b0,c5,c6,a0],0x10000000000),
([b0h,b0,c5,c6,a0],0x10000000000),
([a9T,b0,c5,c6,a0],0x10000000000),
([s9,b0,c5,c6,a0],0x10000000000),
([a9m,b0,c5,c6,a0],0x10000000000),
([a8h,b0,c5,c6,a0],0x10000000000),
([a8S,b0,c5,c6,a0],0x10000000000),
([a8G,b0,c5,c6,a0],0x10000000000),
([Z5,b0,c5,c6,a0],0x10000000000),
([a07,b0,c5,c6,a0],0x10000000000),
([k4,b0,c5,c6,a0],0x10000000000),
([a9w,b0,c5,c6,a0],0x10000000000),
([a8Y,b0,c5,c6,a0],0x10000000000),
([a0h,b0,c5,c6,a0],0x10000000000),
([k8,b0,c5,c6,a0],0x10000000000),
([b0t,b0,c5,c6,a0],0x10000000000),
([a8M,b0,c5,c6,a0],0x10000000000),
([a8z,b0,c5,c6,a0],0x10000000000),
([n5,b0,c5,c6,a0],0x10000000000),
([b0l,b0,c5,c6,a0],0x10000000000),
([a9q,b0,c5,c6,a0],0x10000000000),
([a9h,b0,c5,c6,a0],0x10000000000),
([b0c,b0,c5,c6,a0],0x10000000000),
([c0,b0,c5,c6,a0],0x10000000000),
([a9p,b0,c5,c6,a0],0x10000000000),
([b0k,b0,c5,c6,a0],0x10000000000),
([a8L,b0,c5,c6,a0],0x10000000000),
([b0s,b0,c5,c6,a0],0x10000000000),
([a8X,b0,c5,c6,a0],0x10000000000),
([Q6,b0,c5,c6,a0],0x10000000000),
([a8F,b0,c5,c6,a0],0x10000000000),
([a8R,b0,c5,c6,a0],0x10000000000),
([a8g,b0,c5,c6,a0],0x10000000000),
([a9l,b0,c5,c6,a0],0x10000000000),
([s8,b0,c5,c6,a0],0x10000000000),
([b0g,b0,c5,c6,a0],0x10000000000),
([q6,b0,c5,c6,a0],0x10000000000),
([a02,b0,c5,c6,a0],0x10000000000),
([a8v,b0,c5,c6,a0],0x10000000000),
([c0,a7H,c5,c6,a0],0x10000000000),
([c0,b0m,c5,c6,a0],0x10000000000),
([a8D,b0,c5,c6,a0],0x10000000000),
([a8H,b0,c5,c6,a0],0x10000000000),
([s0,b0,c5,c6,a0],0x10000000000),
([a9Y,b0,c5,c6,a0],0x10000000000),
([b0o,b0,c5,c6,a0],0x10000000000),
([r0,b0,c5,c6,a0],0x10000000000),
([a0c,b0,c5,c6,a0],0x10000000000),
([a8P,b0,c5,c6,a0],0x10000000000),
([a8T,b0,c5,c6,a0],0x10000000000),
([s4,b0,c5,c6,a0],0x10000000000),
([a92,b0,c5,c6,a0],0x10000000000),
([Q5,b0,c5,c6,a0],0x10000000000),
([j9,b0,c5,c6,a0],0x10000000000),
([a0k,b0,c5,c6,a0],0x10000000000),
([a8i,b0,c5,c6,a0],0x10000000000),
([c0,a6Z,c5,c6,a0],0x10000000000),
([c0,b0u,c5,c6,a0],0x10000000000),
([c0,a7b,c5,c6,a0],0x10000000000),
([c0,Q4,c5,c6,a0],0x10000000000),
([c0,a6T,c5,c6,a0],0x10000000000),
([c0,a75,c5,c6,a0],0x10000000000),
([c0,a6o,c5,c6,a0],0x10000000000),
([j6,p8,c5,c6,a0],0x10000000000),
([e5,p8,c5,c6,a0],0x10000000000),
([e7,p8,c5,c6,a0],0x10000000000),
([d4,p8,c5,c6,a0],0x10000000000),
([d7,p8,c5,c6,a0],0x10000000000),
([t8,p8,c5,c6,a0],0x10000000000),
([d9,p8,c5,c6,a0],0x10000000000),
([c0,a7D,c5,c6,a0],0x10000000000),
([f8,p8,c5,c6,a0],0x10000000000),
([c0,p8,c5,c6,a0],0x10000000000),
([c0,b0i,c5,c6,a0],0x10000000000),
([q7,q8,c5,c6,a0],0x10000000000),
([c0,q8,c5,c6,a0],0x10000000000),
([q6,q8,c5,c6,a0],0x10000000000),
([c0,Y2,c5,c6,a0],0x10000000000),
([c0,b0,a7J,c6,a0],0x10000000000),
([c0,b0,a9r,c6,a0],0x10000000000),
([c0,a6J,c5,c6,a0],0x10000000000),
([c0,a6R,c5,c6,a0],0x10000000000),
([j6,l8,c5,c6,a0],0x10000000000),
([e5,l8,c5,c6,a0],0x10000000000),
([e7,l8,c5,c6,a0],0x10000000000),
([d4,l8,c5,c6,a0],0x10000000000),
([d7,l8,c5,c6,a0],0x10000000000),
([s5,l8,c5,c6,a0],0x10000000000),
([c0,a6V,c5,c6,a0],0x10000000000),
([d9,l8,c5,c6,a0],0x10000000000),
([f8,l8,c5,c6,a0],0x10000000000),
([c0,l8,c5,c6,a0],0x10000000000),
([c0,a9X,c5,c6,a0],0x10000000000),
([c0,b0q,c5,c6,a0],0x10000000000),
([r5,r6,c5,c6,a0],0x10000000000),
([c0,r6,c5,c6,a0],0x10000000000),
([r0,r6,c5,c6,a0],0x10000000000),
([c0,Z0,c5,c6,a0],0x10000000000),
([c0,a73,c5,c6,a0],0x10000000000),
([c0,a77,c5,c6,a0],0x10000000000),
([c0,p5,c5,c6,a0],0x10000000000),
([c0,a7g,c5,c6,a0],0x10000000000),
([c0,Q3,c5,c6,a0],0x10000000000),
([c0,j3,c5,c6,a0],0x10000000000),
([c0,a0j,c5,c6,a0],0x10000000000),
([b0,a5v,c5,c6,a0],0x10000000000),
([e5,z9,c5,c6,a0],0x10000000000),
([c0,a6q,c5,c6,a0],0x10000000000),
([b0,a8j,c5,c6,a0],0x10000000000),
([c0,b0,a63,c6,a0],0x10000000000),
([c0,a6r,c5,c6,a0],0x10000000000),
([b0,a93,c5,c6,a0],0x10000000000),
([c0,a7h,c5,c6,a0],0x10000000000),
([d7,E4,c5,c6,a0],0x10000000000),
([c0,a5E,c5,c6,a0],0x10000000000),
([b0,a5B,c5,c6,a0],0x10000000000),
([j7,k3,c5,c6,a0],0x10000000000),
([e4,k3,c5,c6,a0],0x10000000000),
([h9,k3,c5,c6,a0],0x10000000000),
([f6,k3,c5,c6,a0],0x10000000000),
([d7,k3,c5,c6,a0],0x10000000000),
([d3,k3,c5,c6,a0],0x10000000000),
([f9,k3,c5,c6,a0],0x10000000000),
([k1,k3,c5,c6,a0],0x10000000000),
([b0,k3,c5,c6,a0],0x10000000000),
([b0,b0Y,c5,c6,a0],0x10000000000),
([b0,b0A,c5,c6,a0],0x10000000000),
([j6,k0,c5,c6,a0],0x10000000000),
([e5,k0,c5,c6,a0],0x10000000000),
([e7,k0,c5,c6,a0],0x10000000000),
([d4,k0,c5,c6,a0],0x10000000000),
([d7,k0,c5,c6,a0],0x10000000000),
([d9,k0,c5,c6,a0],0x10000000000),
([f8,k0,c5,c6,a0],0x10000000000),
([k4,k0,c5,c6,a0],0x10000000000),
([c0,k0,c5,c6,a0],0x10000000000),
([c0,b0U,c5,c6,a0],0x10000000000),
([c0,b0w,c5,c6,a0],0x10000000000),
([S9,e3,c5,c6,a0],0x10000000000),
([u3,e3,c5,c6,a0],0x10000000000),
([J8,e3,c5,c6,a0],0x10000000000),
([J9,e3,c5,c6,a0],0x10000000000),
([C7,e3,c5,c6,a0],0x10000000000),
([E0,e3,c5,c6,a0],0x10000000000),
([d7,e3,c5,c6,a0],0x10000000000),
([t8,e3,c5,c6,a0],0x10000000000),
([q2,e3,c5,c6,a0],0x10000000000),
([s5,e3,c5,c6,a0],0x10000000000),
([l9,e3,c5,c6,a0],0x10000000000),
([k4,e3,c5,c6,a0],0x10000000000),
([k1,e3,c5,c6,a0],0x10000000000),
([c0,b0,a9x,c6,a0],0x10000000000),
([c0,b0,a6j,c6,a0],0x10000000000),
([c0,b0,a7P,c6,a0],0x10000000000),
([c0,b0,a5X,c6,a0],0x10000000000),
([c0,b0,a6d,c6,a0],0x10000000000),
([c0,b0,a5k,c6,a0],0x10000000000),
([c0,b0,a7F,c6,a0],0x10000000000),
([c0,p9,q0,c6,a0],0x10000000000),
([j6,b0,q0,c6,a0],0x10000000000),
([e5,b0,q0,c6,a0],0x10000000000),
([e7,b0,q0,c6,a0],0x10000000000),
([d4,b0,q0,c6,a0],0x10000000000),
([d7,b0,q0,c6,a0],0x10000000000),
([d9,b0,q0,c6,a0],0x10000000000),
([r5,b0,q0,c6,a0],0x10000000000),
([f8,b0,q0,c6,a0],0x10000000000),
([c0,b0,q0,c6,a0],0x10000000000),
([c0,p8,q0,c6,a0],0x10000000000),
([j7,c0,t0,c6,a0],0x10000000000),
([e4,c0,t0,c6,a0],0x10000000000),
([h9,c0,t0,c6,a0],0x10000000000),
([f6,c0,t0,c6,a0],0x10000000000),
([d7,c0,t0,c6,a0],0x10000000000),
([c0,d3,t0,c6,a0],0x10000000000),
([c0,r7,t0,c6,a0],0x10000000000),
([c0,f9,t0,c6,a0],0x10000000000),
([c0,b0,a9n,c6,a0],0x10000000000),
([s9,b0,t0,c6,a0],0x10000000000),
([c0,b0,t0,c6,a0],0x10000000000),
([s8,b0,t0,c6,a0],0x10000000000),
([c0,b0,X4,c6,a0],0x10000000000),
([c0,b0,c5,a71,a0],0x10000000000),
([c0,b0,c5,a8N,a0],0x10000000000),
([c0,b0,a5J,c6,a0],0x10000000000),
([c0,b0,a5V,c6,a0],0x10000000000),
([e4,e5,l6,c6,a0],0x10000000000),
([c0,b0,a5Z,c6,a0],0x10000000000),
([j6,b0,l6,c6,a0],0x10000000000),
([e5,b0,l6,c6,a0],0x10000000000),
([e7,b0,l6,c6,a0],0x10000000000),
([d4,b0,l6,c6,a0],0x10000000000),
([d7,b0,l6,c6,a0],0x10000000000),
([d9,b0,l6,c6,a0],0x10000000000),
([s1,b0,l6,c6,a0],0x10000000000),
([f8,b0,l6,c6,a0],0x10000000000),
([c0,b0,l6,c6,a0],0x10000000000),
([c0,b0,c5,a65,a0],0x10000000000),
([c0,b0,a91,c6,a0],0x10000000000),
([c0,b0,c5,a8Z,a0],0x10000000000),
([c0,b0,a9u,c6,a0],0x10000000000),
([t8,b0,t9,c6,a0],0x10000000000),
([c0,b0,t9,c6,a0],0x10000000000),
([j9,b0,t9,c6,a0],0x10000000000),
([c0,b0,Y9,c6,a0],0x10000000000),
([c0,c5,a8p,c6,a0],0x10000000000),
([c0,b0,a6b,c6,a0],0x10000000000),
([e4,e5,o6,c6,a0],0x10000000000),
([c0,b0,a6f,c6,a0],0x10000000000),
([j7,c0,o6,c6,a0],0x10000000000),
([e4,c0,o6,c6,a0],0x10000000000),
([h9,c0,o6,c6,a0],0x10000000000),
([f6,c0,o6,c6,a0],0x10000000000),
([d7,c0,o6,c6,a0],0x10000000000),
([c0,d3,o6,c6,a0],0x10000000000),
([c0,p0,o6,c6,a0],0x10000000000),
([c0,f9,o6,c6,a0],0x10000000000),
([c0,b0,o6,c6,a0],0x10000000000),
([c0,b0,a7f,c6,a0],0x10000000000),
([c0,b0,c5,a6l,a0],0x10000000000),
([c0,b0,c5,a7d,a0],0x10000000000),
([c0,b0,a7M,c6,a0],0x10000000000),
([q2,c0,q3,c6,a0],0x10000000000),
([c0,b0,q3,c6,a0],0x10000000000),
([c0,j3,q3,c6,a0],0x10000000000),
([c0,b0,a0a,c6,a0],0x10000000000),
([b0,c5,a6y,c6,a0],0x10000000000),
([e7,b0,U7,c6,a0],0x10000000000),
([c0,b0,a5m,c6,a0],0x10000000000),
([c0,b0,a5n,c6,a0],0x10000000000),
([b0,c5,a9Z,c6,a0],0x10000000000),
([c0,b0,a7j,c6,a0],0x10000000000),
([d9,b0,E8,c6,a0],0x10000000000),
([c0,b0,a6H,c6,a0],0x10000000000),
([b0,c5,a6D,c6,a0],0x10000000000),
([j8,b0,k7,c6,a0],0x10000000000),
([f3,b0,k7,c6,a0],0x10000000000),
([i0,b0,k7,c6,a0],0x10000000000),
([c9,b0,k7,c6,a0],0x10000000000),
([d9,b0,k7,c6,a0],0x10000000000),
([d3,b0,k7,c6,a0],0x10000000000),
([b0,g0,k7,c6,a0],0x10000000000),
([b0,m6,k7,c6,a0],0x10000000000),
([y7,c5,k7,c6,a0],0x10000000000),
([b0,c5,k7,c6,a0],0x10000000000),
([b0,c5,b19,c6,a0],0x10000000000),
([b0,c5,a9D,c6,a0],0x10000000000),
([x6,c0,m0,c6,a0],0x10000000000),
([j6,b0,m0,c6,a0],0x10000000000),
([e5,b0,m0,c6,a0],0x10000000000),
([e7,b0,m0,c6,a0],0x10000000000),
([d4,b0,m0,c6,a0],0x10000000000),
([d7,b0,m0,c6,a0],0x10000000000),
([d9,b0,m0,c6,a0],0x10000000000),
([f8,b0,m0,c6,a0],0x10000000000),
([k8,b0,m0,c6,a0],0x10000000000),
([c0,b0,m0,c6,a0],0x10000000000),
([c0,b0,b0W,c6,a0],0x10000000000),
([c0,b0,a9z,c6,a0],0x10000000000),
([c0,k0,m0,c6,a0],0x10000000000),
([i0,d7,e6,c6,a0],0x10000000000),
([e5,d3,e6,c6,a0],0x10000000000),
([c0,r7,e6,c6,a0],0x10000000000),
([c0,p0,e6,c6,a0],0x10000000000),
([c0,k9,e6,c6,a0],0x10000000000),
([T5,b0,e6,c6,a0],0x10000000000),
([K2,b0,e6,c6,a0],0x10000000000),
([u8,b0,e6,c6,a0],0x10000000000),
([G2,b0,e6,c6,a0],0x10000000000),
([C7,b0,e6,c6,a0],0x10000000000),
([E5,b0,e6,c6,a0],0x10000000000),
([d9,b0,e6,c6,a0],0x10000000000),
([r5,b0,e6,c6,a0],0x10000000000),
([q4,b0,e6,c6,a0],0x10000000000),
([s1,b0,e6,c6,a0],0x10000000000),
([k8,b0,e6,c6,a0],0x10000000000),
([l7,b0,e6,c6,a0],0x10000000000),
([b0,m6,e6,c6,a0],0x10000000000),
([q2,c5,e6,c6,a0],0x10000000000),
([l9,c5,e6,c6,a0],0x10000000000),
([k1,c5,e6,c6,a0],0x10000000000),
([c0,c5,b01,c6,a0],0x10000000000),
([c0,b0,a95,c6,a0],0x10000000000),
([c0,d3,H1,c6,a0],0x10000000000),
([c0,b0,a8t,c6,a0],0x10000000000),
([c0,c5,a8s,c6,a0],0x10000000000),
([j8,c0,m8,c6,a0],0x10000000000),
([f3,c0,m8,c6,a0],0x10000000000),
([i0,c0,m8,c6,a0],0x10000000000),
([c9,c0,m8,c6,a0],0x10000000000),
([d9,c0,m8,c6,a0],0x10000000000),
([c0,d3,m8,c6,a0],0x10000000000),
([c0,g0,m8,c6,a0],0x10000000000),
([c0,k5,m8,c6,a0],0x10000000000),
([y6,c5,m8,c6,a0],0x10000000000),
([c0,c5,m8,c6,a0],0x10000000000),
([c0,c5,b1b,c6,a0],0x10000000000),
([c5,k7,m8,c6,a0],0x10000000000),
([c0,c5,a7V,c6,a0],0x10000000000),
([j7,c0,m7,c6,a0],0x10000000000),
([e4,c0,m7,c6,a0],0x10000000000),
([h9,c0,m7,c6,a0],0x10000000000),
([f6,c0,m7,c6,a0],0x10000000000),
([d7,c0,m7,c6,a0],0x10000000000),
([c0,d3,m7,c6,a0],0x10000000000),
([c0,f9,m7,c6,a0],0x10000000000),
([c0,k9,m7,c6,a0],0x10000000000),
([x9,b0,m7,c6,a0],0x10000000000),
([c0,b0,m7,c6,a0],0x10000000000),
([c0,b0,b17,c6,a0],0x10000000000),
([b0,k3,m7,c6,a0],0x10000000000),
([c0,b0,a7R,c6,a0],0x10000000000),
([f3,d7,f5,c6,a0],0x10000000000),
([e4,d9,f5,c6,a0],0x10000000000),
([U8,c0,f5,c6,a0],0x10000000000),
([G7,c0,f5,c6,a0],0x10000000000),
([D0,c0,f5,c6,a0],0x10000000000),
([G8,c0,f5,c6,a0],0x10000000000),
([C7,c0,f5,c6,a0],0x10000000000),
([c0,E9,f5,c6,a0],0x10000000000),
([c0,d3,f5,c6,a0],0x10000000000),
([c0,r7,f5,c6,a0],0x10000000000),
([c0,u2,f5,c6,a0],0x10000000000),
([c0,p0,f5,c6,a0],0x10000000000),
([c0,k9,f5,c6,a0],0x10000000000),
([r5,b0,f5,c6,a0],0x10000000000),
([s1,b0,f5,c6,a0],0x10000000000),
([k8,b0,f5,c6,a0],0x10000000000),
([c0,n9,f5,c6,a0],0x10000000000),
([c0,k5,f5,c6,a0],0x10000000000),
([t8,c5,f5,c6,a0],0x10000000000),
([s5,c5,f5,c6,a0],0x10000000000),
([k4,c5,f5,c6,a0],0x10000000000),
([b0,c5,a03,c6,a0],0x10000000000),
([c0,c5,Y3,c6,a0],0x10000000000),
([c0,b0,X5,c6,a0],0x10000000000),
([c0,d3,E2,c6,a0],0x10000000000),
([d9,b0,E2,c6,a0],0x10000000000),
([d7,c5,E2,c6,a0],0x10000000000),
([c0,b0,c5,a5T,a0],0x10000000000),
([c0,b0,c5,a69,a0],0x10000000000),
([c0,b0,c5,a5h,a0],0x10000000000),
([f3,e7,b0,p3,a0],0x10000000000),
([c0,b0,c5,a6X,a0],0x10000000000),
([c0,p0,c5,p3,a0],0x10000000000),
([j6,b0,c5,p3,a0],0x10000000000),
([e5,b0,c5,p3,a0],0x10000000000),
([e7,b0,c5,p3,a0],0x10000000000),
([d4,b0,c5,p3,a0],0x10000000000),
([d7,b0,c5,p3,a0],0x10000000000),
([d9,b0,c5,p3,a0],0x10000000000),
([f8,b0,c5,p3,a0],0x10000000000),
([q7,b0,c5,p3,a0],0x10000000000),
([c0,b0,c5,p3,a0],0x10000000000),
([c0,l8,c5,p3,a0],0x10000000000),
([c0,b0,c5,a8J,a0],0x10000000000),
([j7,c0,c5,s2,a0],0x10000000000),
([e4,c0,c5,s2,a0],0x10000000000),
([h9,c0,c5,s2,a0],0x10000000000),
([f6,c0,c5,s2,a0],0x10000000000),
([d7,c0,c5,s2,a0],0x10000000000),
([c0,d3,c5,s2,a0],0x10000000000),
([c0,f9,c5,s2,a0],0x10000000000),
([c0,q9,c5,s2,a0],0x10000000000),
([s1,b0,c5,s2,a0],0x10000000000),
([c0,b0,c5,s2,a0],0x10000000000),
([s0,b0,c5,s2,a0],0x10000000000),
([c0,b0,c5,X3,a0],0x10000000000),
([c0,b0,c6,b05,a0],0x10000000000),
([c9,c0,b0,W7,a0],0x10000000000),
([c0,b0,c5,a5G,a0],0x10000000000),
([c0,b0,c5,a5R,a0],0x10000000000),
([c0,b0,n9,o0,a0],0x10000000000),
([c0,b0,c5,a61,a0],0x10000000000),
([e4,e5,c5,o0,a0],0x10000000000),
([j6,b0,c5,o0,a0],0x10000000000),
([e5,b0,c5,o0,a0],0x10000000000),
([e7,b0,c5,o0,a0],0x10000000000),
([d4,b0,c5,o0,a0],0x10000000000),
([d7,b0,c5,o0,a0],0x10000000000),
([d9,b0,c5,o0,a0],0x10000000000),
([f8,b0,c5,o0,a0],0x10000000000),
([s9,b0,c5,o0,a0],0x10000000000),
([c0,b0,c5,o0,a0],0x10000000000),
([c0,b0,l6,o0,a0],0x10000000000),
([c0,b0,c5,a8f,a0],0x10000000000),
([j8,c0,b0,s6,a0],0x10000000000),
([f3,c0,b0,s6,a0],0x10000000000),
([i0,c0,b0,s6,a0],0x10000000000),
([c9,c0,b0,s6,a0],0x10000000000),
([d9,c0,b0,s6,a0],0x10000000000),
([c0,d3,b0,s6,a0],0x10000000000),
([c0,b0,c5,a8V,a0],0x10000000000),
([c0,b0,g0,s6,a0],0x10000000000),
([c0,b0,t7,s6,a0],0x10000000000),
([s5,b0,c5,s6,a0],0x10000000000),
([c0,b0,c5,s6,a0],0x10000000000),
([s4,b0,c5,s6,a0],0x10000000000),
([c0,b0,c5,Y1,a0],0x10000000000),
([c0,c5,c6,a99,a0],0x10000000000),
([d2,c0,b0,c5,W0],0x10000000000),
([c0,b0,c5,a67,a0],0x10000000000),
([c0,l7,b0,o8,a0],0x10000000000),
([c0,b0,c5,a6h,a0],0x10000000000),
([e4,e5,c5,o8,a0],0x10000000000),
([j7,c0,c5,o8,a0],0x10000000000),
([e4,c0,c5,o8,a0],0x10000000000),
([h9,c0,c5,o8,a0],0x10000000000),
([f6,c0,c5,o8,a0],0x10000000000),
([d7,c0,c5,o8,a0],0x10000000000),
([c0,d3,c5,o8,a0],0x10000000000),
([c0,f9,c5,o8,a0],0x10000000000),
([c0,p9,c5,o8,a0],0x10000000000),
([c0,b0,c5,o8,a0],0x10000000000),
([c0,b0,o6,o8,a0],0x10000000000),
([c0,b0,c5,a6n,a0],0x10000000000),
([f3,e7,b0,p6,a0],0x10000000000),
([j8,c0,b0,p6,a0],0x10000000000),
([f3,c0,b0,p6,a0],0x10000000000),
([i0,c0,b0,p6,a0],0x10000000000),
([c9,c0,b0,p6,a0],0x10000000000),
([d9,c0,b0,p6,a0],0x10000000000),
([c0,d3,b0,p6,a0],0x10000000000),
([c0,b0,c5,a79,a0],0x10000000000),
([c0,b0,g0,p6,a0],0x10000000000),
([c0,b0,q1,p6,a0],0x10000000000),
([l9,c0,c5,p6,a0],0x10000000000),
([c0,b0,c5,p6,a0],0x10000000000),
([c0,p5,c5,p6,a0],0x10000000000),
([c0,b0,c5,Z9,a0],0x10000000000),
([b0,c5,c6,a7n,a0],0x10000000000),
([d4,b0,c5,F6,a0],0x10000000000),
([c0,b0,c5,a5j,a0],0x10000000000),
([c0,b0,c5,a5p,a0],0x10000000000),
([c0,b0,c5,a6t,a0],0x10000000000),
([f8,b0,c5,D2,a0],0x10000000000),
([c0,b0,c5,a7w,a0],0x10000000000),
([b0,c5,c6,a7r,a0],0x10000000000),
([d1,b0,c5,l0,a0],0x10000000000),
([f4,b0,c5,l0,a0],0x10000000000),
([i3,b0,c5,l0,a0],0x10000000000),
([f2,b0,c5,l0,a0],0x10000000000),
([f8,b0,c5,l0,a0],0x10000000000),
([f9,b0,c5,l0,a0],0x10000000000),
([b0,g0,c5,l0,a0],0x10000000000),
([b0,c5,k2,l0,a0],0x10000000000),
([z4,b0,c6,l0,a0],0x10000000000),
([z3,c5,c6,l0,a0],0x10000000000),
([b0,c5,c6,l0,a0],0x10000000000),
([b0,c5,c6,b0E,a0],0x10000000000),
([b0,c5,c6,a9H,a0],0x10000000000),
([y2,c0,b0,m5,a0],0x10000000000),
([f2,d9,b0,d8,a0],0x10000000000),
([x6,c0,c5,m5,a0],0x10000000000),
([j6,b0,c5,m5,a0],0x10000000000),
([e5,b0,c5,m5,a0],0x10000000000),
([e7,b0,c5,m5,a0],0x10000000000),
([d4,b0,c5,m5,a0],0x10000000000),
([d7,b0,c5,m5,a0],0x10000000000),
([d9,b0,c5,m5,a0],0x10000000000),
([f8,b0,c5,m5,a0],0x10000000000),
([n5,b0,c5,m5,a0],0x10000000000),
([c0,b0,c5,m5,a0],0x10000000000),
([c0,k0,c5,m5,a0],0x10000000000),
([c0,b0,c5,b0y,a0],0x10000000000),
([c0,b0,c5,a9B,a0],0x10000000000),
([e7,b0,g0,d8,a0],0x10000000000),
([c0,b0,t7,d8,a0],0x10000000000),
([c0,b0,q1,d8,a0],0x10000000000),
([c0,b0,m0,m5,a0],0x10000000000),
([i3,d7,c5,d8,a0],0x10000000000),
([c0,b0,n7,d8,a0],0x10000000000),
([e5,f9,c5,d8,a0],0x10000000000),
([c0,q9,c5,d8,a0],0x10000000000),
([c0,p9,c5,d8,a0],0x10000000000),
([U1,b0,c5,d8,a0],0x10000000000),
([K5,b0,c5,d8,a0],0x10000000000),
([G4,b0,c5,d8,a0],0x10000000000),
([u9,b0,c5,d8,a0],0x10000000000),
([E0,b0,c5,d8,a0],0x10000000000),
([c0,n6,c5,d8,a0],0x10000000000),
([E5,b0,c5,d8,a0],0x10000000000),
([f8,b0,c5,d8,a0],0x10000000000),
([q7,b0,c5,d8,a0],0x10000000000),
([s9,b0,c5,d8,a0],0x10000000000),
([n5,b0,c5,d8,a0],0x10000000000),
([p7,b0,c5,d8,a0],0x10000000000),
([o9,b0,c5,d8,a0],0x10000000000),
([b0,c5,k2,d8,a0],0x10000000000),
([q4,b0,c6,d8,a0],0x10000000000),
([l7,b0,c6,d8,a0],0x10000000000),
([b0,m6,c6,d8,a0],0x10000000000),
([q2,c5,c6,d8,a0],0x10000000000),
([l9,c5,c6,d8,a0],0x10000000000),
([k1,c5,c6,d8,a0],0x10000000000),
([c0,b0,c5,a8l,a0],0x10000000000),
([c0,f9,c5,D3,a0],0x10000000000),
([c0,b0,c5,a9e,a0],0x10000000000),
([c0,c5,c6,a9c,a0],0x10000000000),
([d1,c0,c5,l4,a0],0x10000000000),
([f4,c0,c5,l4,a0],0x10000000000),
([i3,c0,c5,l4,a0],0x10000000000),
([f2,c0,c5,l4,a0],0x10000000000),
([f8,c0,c5,l4,a0],0x10000000000),
([c0,f9,c5,l4,a0],0x10000000000),
([c0,g0,c5,l4,a0],0x10000000000),
([c0,c5,k6,l4,a0],0x10000000000),
([z4,c0,c6,l4,a0],0x10000000000),
([z2,c5,c6,l4,a0],0x10000000000),
([c0,c5,c6,l4,a0],0x10000000000),
([c5,c6,l0,l4,a0],0x10000000000),
([c0,c5,c6,b0G,a0],0x10000000000),
([c0,c5,c6,a7Z,a0],0x10000000000),
([y4,c0,b0,q5,a0],0x10000000000),
([f2,c0,d3,e0,a0],0x10000000000),
([j7,c0,c5,q5,a0],0x10000000000),
([e4,c0,c5,q5,a0],0x10000000000),
([h9,c0,c5,q5,a0],0x10000000000),
([f6,c0,c5,q5,a0],0x10000000000),
([d7,c0,c5,q5,a0],0x10000000000),
([c0,d3,c5,q5,a0],0x10000000000),
([c0,f9,c5,q5,a0],0x10000000000),
([x9,b0,c5,q5,a0],0x10000000000),
([c0,n6,c5,q5,a0],0x10000000000),
([c0,b0,c5,q5,a0],0x10000000000),
([b0,k3,c5,q5,a0],0x10000000000),
([c0,b0,c5,b0C,a0],0x10000000000),
([c0,b0,c5,a7T,a0],0x10000000000),
([h9,c0,g0,e0,a0],0x10000000000),
([c0,b0,t7,e0,a0],0x10000000000),
([c0,b0,q1,e0,a0],0x10000000000),
([c0,b0,m7,q5,a0],0x10000000000),
([f4,d7,c5,e0,a0],0x10000000000),
([e4,f8,c5,e0,a0],0x10000000000),
([V4,c0,c5,e0,a0],0x10000000000),
([H2,c0,c5,e0,a0],0x10000000000),
([H3,c0,c5,e0,a0],0x10000000000),
([D1,c0,c5,e0,a0],0x10000000000),
([E0,c0,c5,e0,a0],0x10000000000),
([c0,b0,n7,e0,a0],0x10000000000),
([c0,E9,c5,e0,a0],0x10000000000),
([c0,f9,c5,e0,a0],0x10000000000),
([c0,q9,c5,e0,a0],0x10000000000),
([c0,p9,c5,e0,a0],0x10000000000),
([c0,n6,c5,e0,a0],0x10000000000),
([q7,b0,c5,e0,a0],0x10000000000),
([s9,b0,c5,e0,a0],0x10000000000),
([n5,b0,c5,e0,a0],0x10000000000),
([c0,s7,c5,e0,a0],0x10000000000),
([c0,o5,c5,e0,a0],0x10000000000),
([c0,c5,k6,e0,a0],0x10000000000),
([c0,u2,c6,e0,a0],0x10000000000),
([c0,n9,c6,e0,a0],0x10000000000),
([c0,k5,c6,e0,a0],0x10000000000),
([t8,c5,c6,e0,a0],0x10000000000),
([s5,c5,c6,e0,a0],0x10000000000),
([k4,c5,c6,e0,a0],0x10000000000),
([b0,c5,c6,a0d,a0],0x10000000000),
([c0,c5,c6,Z1,a0],0x10000000000),
([c0,b0,c5,X6,a0],0x10000000000),
([c0,f9,c5,E3,a0],0x10000000000),
([f8,b0,c5,E3,a0],0x10000000000),
([d7,c5,c6,E3,a0],0x10000000000),
([c0,b0,g0,I0,a0],0x10000000000),
([c0,b0,c5,b09,a0],0x10000000000),
([c0,b0,c6,b08,a0],0x10000000000),
([d1,c0,b0,n4,a0],0x10000000000),
([f4,c0,b0,n4,a0],0x10000000000),
([i3,c0,b0,n4,a0],0x10000000000),
([f2,c0,b0,n4,a0],0x10000000000),
([f8,c0,b0,n4,a0],0x10000000000),
([c0,f9,b0,n4,a0],0x10000000000),
([c0,b0,g0,n4,a0],0x10000000000),
([c0,b0,n0,n4,a0],0x10000000000),
([z3,c0,c6,n4,a0],0x10000000000),
([z2,b0,c6,n4,a0],0x10000000000),
([c0,b0,c6,n4,a0],0x10000000000),
([b0,c6,l0,n4,a0],0x10000000000),
([c0,c6,l4,n4,a0],0x10000000000),
([c0,b0,c6,a9J,a0],0x10000000000),
([c0,b0,c6,a81,a0],0x10000000000),
([j8,c0,b0,m9,a0],0x10000000000),
([f3,c0,b0,m9,a0],0x10000000000),
([i0,c0,b0,m9,a0],0x10000000000),
([c9,c0,b0,m9,a0],0x10000000000),
([d9,c0,b0,m9,a0],0x10000000000),
([c0,d3,b0,m9,a0],0x10000000000),
([i3,c0,d3,g4,a0],0x10000000000),
([i0,c0,f9,g4,a0],0x10000000000),
([f4,d9,b0,g4,a0],0x10000000000),
([f3,f8,b0,g4,a0],0x10000000000),
([V8,c0,b0,g4,a0],0x10000000000),
([H7,c0,b0,g4,a0],0x10000000000),
([K9,c0,b0,g4,a0],0x10000000000),
([v0,c0,b0,g4,a0],0x10000000000),
([E5,c0,b0,g4,a0],0x10000000000),
([c0,E9,b0,g4,a0],0x10000000000),
([c0,b0,g0,m9,a0],0x10000000000),
([y7,c0,c5,m9,a0],0x10000000000),
([c0,b0,n7,m9,a0],0x10000000000),
([y6,b0,c5,m9,a0],0x10000000000),
([c0,b0,c5,m9,a0],0x10000000000),
([c0,b0,c5,a9F,a0],0x10000000000),
([c0,b0,c5,a7X,a0],0x10000000000),
([b0,c5,k7,m9,a0],0x10000000000),
([c0,c5,m8,m9,a0],0x10000000000),
([c0,b0,g0,g4,a0],0x10000000000),
([c0,b0,t7,g4,a0],0x10000000000),
([c0,b0,q1,g4,a0],0x10000000000),
([c0,b0,n7,g4,a0],0x10000000000),
([c0,q9,c5,g4,a0],0x10000000000),
([c0,p9,c5,g4,a0],0x10000000000),
([c0,n6,c5,g4,a0],0x10000000000),
([q7,b0,c5,g4,a0],0x10000000000),
([s9,b0,c5,g4,a0],0x10000000000),
([n5,b0,c5,g4,a0],0x10000000000),
([c0,b0,s3,g4,a0],0x10000000000),
([c0,b0,p4,g4,a0],0x10000000000),
([c0,b0,n0,g4,a0],0x10000000000),
([c0,r7,c6,g4,a0],0x10000000000),
([c0,p0,c6,g4,a0],0x10000000000),
([c0,k9,c6,g4,a0],0x10000000000),
([r5,b0,c6,g4,a0],0x10000000000),
([s1,b0,c6,g4,a0],0x10000000000),
([k8,b0,c6,g4,a0],0x10000000000),
([b0,c5,c6,a0l,a0],0x10000000000),
([c0,b0,c6,Z2,a0],0x10000000000),
([c0,b0,c5,Y4,a0],0x10000000000),
([c0,b0,g0,E7,a0],0x10000000000),
([f8,b0,c5,E7,a0],0x10000000000),
([d9,b0,c6,E7,a0],0x10000000000),
([c0,c5,c6,a0m,a0],0x10000000000),
([c0,b0,c6,a0e,a0],0x10000000000),
([c0,b0,c5,a04,a0],0x10000000000),
([c0,b0,g0,F1,a0],0x10000000000),
([c0,f9,c5,F1,a0],0x10000000000),
([c0,d3,c6,F1,a0],0x10000000000),
([d6,c0,b0,c6,T7],0x10000000000),
([d6,c0,b0,c6,V0],0x10000000000),
([d6,c0,b0,c6,W3],0x10000000000),
([i5,c0,c5,c6,T1],0x10000000000),
([i5,c0,c5,c6,V2],0x10000000000),
([i5,c0,c5,c6,F8],0x10000000000),
([i4,b0,c5,c6,T3],0x10000000000),
([i4,b0,c5,c6,T9],0x10000000000),
([i4,b0,c5,c6,F3],0x10000000000),
([c0,h7,c5,c6,E1],0x10000000000),
([g8,b0,c5,c6,E1],0x10000000000),
([e3,c5,c6,a0,E1],0x10000000000),
([c0,b0,h8,c6,E6],0x10000000000),
([g8,b0,c5,c6,E6],0x10000000000),
([b0,e6,c6,a0,E6],0x10000000000),
([w4,g8,b0,c5,e8],0x10000000000),
([y3,g8,b0,c5,e8],0x10000000000),
([c0,b0,c5,c8,G5],0x10000000000),
([g8,b0,c5,c6,G5],0x10000000000),
([b0,c5,d8,a0,G5],0x10000000000),
([g8,b0,c5,k2,e8],0x10000000000),
([x8,g8,b0,c6,e8],0x10000000000),
([y2,g8,b0,c6,e8],0x10000000000),
([g8,b0,m6,c6,e8],0x10000000000),
([x7,g8,c5,c6,e8],0x10000000000),
([x6,g8,c5,c6,e8],0x10000000000),
([g8,k1,c5,c6,e8],0x10000000000),
([r8,b0,c5,c6,e8],0x10000000000),
([g8,b0,c5,c6,e8],0x10000000000),
([b0,E4,c5,c6,e8],0x10000000000),
([g8,k0,c5,c6,e8],0x10000000000),
([b0,c5,E8,c6,e8],0x10000000000),
([g8,b0,m0,c6,e8],0x10000000000),
([b0,c5,c6,D2,e8],0x10000000000),
([g8,b0,c5,m5,e8],0x10000000000),
([p8,c5,c6,a0,e8],0x10000000000),
([l8,c5,c6,a0,e8],0x10000000000),
([k0,c5,c6,a0,e8],0x10000000000),
([b0,q0,c6,a0,e8],0x10000000000),
([b0,l6,c6,a0,e8],0x10000000000),
([b0,m0,c6,a0,e8],0x10000000000),
([b0,c5,p3,a0,e8],0x10000000000),
([b0,c5,o0,a0,e8],0x10000000000),
([b0,c5,m5,a0,e8],0x10000000000),
([c0,b0,h8,c6,F0],0x10000000000),
([c0,h7,c5,c6,F0],0x10000000000),
([c0,f5,c6,a0,F0],0x10000000000),
([w5,c0,h7,c5,e9],0x10000000000),
([y5,c0,h7,c5,e9],0x10000000000),
([c0,b0,c5,c8,H4],0x10000000000),
([c0,h7,c5,c6,H4],0x10000000000),
([c0,c5,e0,a0,H4],0x10000000000),
([c0,h7,c5,k6,e9],0x10000000000),
([y1,c0,h7,c6,e9],0x10000000000),
([y4,c0,h7,c6,e9],0x10000000000),
([c0,h7,k5,c6,e9],0x10000000000),
([r9,c0,c5,c6,e9],0x10000000000),
([x9,h7,c5,c6,e9],0x10000000000),
([y0,h7,c5,c6,e9],0x10000000000),
([k4,h7,c5,c6,e9],0x10000000000),
([c0,h7,c5,c6,e9],0x10000000000),
([c0,E4,c5,c6,e9],0x10000000000),
([h7,k3,c5,c6,e9],0x10000000000),
([c0,c5,H1,c6,e9],0x10000000000),
([c0,h7,m7,c6,e9],0x10000000000),
([c0,c5,c6,D3,e9],0x10000000000),
([c0,h7,c5,q5,e9],0x10000000000),
([s8,c5,c6,a0,e9],0x10000000000),
([s0,c5,c6,a0,e9],0x10000000000),
([k3,c5,c6,a0,e9],0x10000000000),
([c0,t0,c6,a0,e9],0x10000000000),
([c0,o6,c6,a0,e9],0x10000000000),
([c0,m7,c6,a0,e9],0x10000000000),
([c0,c5,s2,a0,e9],0x10000000000),
([c0,c5,o8,a0,e9],0x10000000000),
([c0,c5,q5,a0,e9],0x10000000000),
([c0,b0,c5,c8,H8],0x10000000000),
([c0,b0,h8,c6,H8],0x10000000000),
([z1,c0,b0,h8,g9],0x10000000000),
([y8,c0,b0,h8,g9],0x10000000000),
([c0,b0,g4,a0,H8],0x10000000000),
([c0,b0,h8,n0,g9],0x10000000000),
([l5,c0,b0,c6,g9],0x10000000000),
([y7,c0,h8,c6,g9],0x10000000000),
([z0,c0,h8,c6,g9],0x10000000000),
([c0,k9,h8,c6,g9],0x10000000000),
([y6,b0,h8,c6,g9],0x10000000000),
([y9,b0,h8,c6,g9],0x10000000000),
([k8,b0,h8,c6,g9],0x10000000000),
([c0,b0,h8,c6,g9],0x10000000000),
([c0,b0,E8,c6,g9],0x10000000000),
([b0,h8,k7,c6,g9],0x10000000000),
([c0,b0,H1,c6,g9],0x10000000000),
([c0,h8,m8,c6,g9],0x10000000000),
([c0,b0,c6,I0,g9],0x10000000000),
([c0,b0,h8,m9,g9],0x10000000000),
([q6,b0,c6,a0,g9],0x10000000000),
([s4,b0,c6,a0,g9],0x10000000000),
([c0,q8,c6,a0,g9],0x10000000000),
([c0,p5,c6,a0,g9],0x10000000000),
([b0,k7,c6,a0,g9],0x10000000000),
([c0,m8,c6,a0,g9],0x10000000000),
([c0,b0,s6,a0,g9],0x10000000000),
([c0,b0,p6,a0,g9],0x10000000000),
([c0,b0,m9,a0,g9],0x10000000000),
([g6,c0,b0,c5,d5],0x10000000000),
([z4,c0,b0,c8,d5],0x10000000000),
([w6,c0,b0,c8,d5],0x10000000000),
([z3,c0,c5,c8,d5],0x10000000000),
([x5,c0,c5,c8,d5],0x10000000000),
([c0,b0,n7,c8,d5],0x10000000000),
([z2,b0,c5,c8,d5],0x10000000000),
([x4,b0,c5,c8,d5],0x10000000000),
([c0,n6,c5,c8,d5],0x10000000000),
([n5,b0,c5,c8,d5],0x10000000000),
([c0,b0,c5,c8,d5],0x10000000000),
([c0,b0,c5,D2,d5],0x10000000000),
([b0,c5,c8,l0,d5],0x10000000000),
([c0,b0,c5,D3,d5],0x10000000000),
([c0,c5,c8,l4,d5],0x10000000000),
([c0,b0,c5,I0,d5],0x10000000000),
([c0,b0,c8,n4,d5],0x10000000000),
([r0,b0,c5,a0,d5],0x10000000000),
([j9,b0,c5,a0,d5],0x10000000000),
([c0,r6,c5,a0,d5],0x10000000000),
([c0,j3,c5,a0,d5],0x10000000000),
([c0,b0,t9,a0,d5],0x10000000000),
([c0,b0,q3,a0,d5],0x10000000000),
([b0,c5,l0,a0,d5],0x10000000000),
([c0,c5,l4,a0,d5],0x10000000000),
([c0,b0,n4,a0,d5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D3 : List StD := ([
([b36,g6,c0,b0],0x1000000),
([b35,g6,c0,b0],0x1000000),
([z4,g6,c0,b0],0x1000000),
([g6,w6,c0,b0],0x1000000),
([b30,l5,c0,b0],0x1000000),
([z1,l5,c0,b0],0x1000000),
([b2Z,l5,c0,b0],0x1000000),
([y8,l5,c0,b0],0x1000000),
([b34,g6,c0,c5],0x1000000),
([b33,g6,c0,c5],0x1000000),
([z3,g6,c0,c5],0x1000000),
([g6,x5,c0,c5],0x1000000),
([w5,r9,c0,c5],0x1000000),
([y5,r9,c0,c5],0x1000000),
([g6,c0,b0,n7],0x1000000),
([b32,g6,b0,c5],0x1000000),
([b31,g6,b0,c5],0x1000000),
([z2,g6,b0,c5],0x1000000),
([g6,x4,b0,c5],0x1000000),
([b2s,r8,b0,c5],0x1000000),
([w4,r8,b0,c5],0x1000000),
([b2r,r8,b0,c5],0x1000000),
([y3,r8,b0,c5],0x1000000),
([g6,c0,n6,c5],0x1000000),
([g6,n5,b0,c5],0x1000000),
([g6,c0,b0,c5],0x1000000),
([r8,b0,c5,k2],0x1000000),
([l5,c0,b0,n0],0x1000000),
([b2Y,l5,c0,c6],0x1000000),
([b2X,l5,c0,c6],0x1000000),
([y7,l5,c0,c6],0x1000000),
([l5,z0,c0,c6],0x1000000),
([b2R,r9,c0,c6],0x1000000),
([y1,r9,c0,c6],0x1000000),
([b2Q,r9,c0,c6],0x1000000),
([y4,r9,c0,c6],0x1000000),
([l5,c0,k9,c6],0x1000000),
([b2W,l5,b0,c6],0x1000000),
([b2V,l5,b0,c6],0x1000000),
([y6,l5,b0,c6],0x1000000),
([l5,y9,b0,c6],0x1000000),
([x8,r8,b0,c6],0x1000000),
([y2,r8,b0,c6],0x1000000),
([l5,k8,b0,c6],0x1000000),
([l5,c0,b0,c6],0x1000000),
([r9,c0,k5,c6],0x1000000),
([b2P,r9,c5,c6],0x1000000),
([b2O,r9,c5,c6],0x1000000),
([x9,r9,c5,c6],0x1000000),
([r9,y0,c5,c6],0x1000000),
([b2q,r8,c5,c6],0x1000000),
([x7,r8,c5,c6],0x1000000),
([b2p,r8,c5,c6],0x1000000),
([x6,r8,c5,c6],0x1000000),
([r9,k4,c5,c6],0x1000000),
([r9,c0,c5,c6],0x1000000),
([r8,k1,c5,c6],0x1000000),
([r8,b0,c5,c6],0x1000000),
([r9,k3,c5,c6],0x1000000),
([r8,k0,c5,c6],0x1000000),
([l5,b0,k7,c6],0x1000000),
([l5,c0,m8,c6],0x1000000),
([r9,c0,m7,c6],0x1000000),
([g6,b0,c5,l0],0x1000000),
([r8,b0,c5,m5],0x1000000),
([g6,c0,c5,l4],0x1000000),
([g6,c0,b0,n4],0x1000000),
([l5,c0,b0,m9],0x1000000),
([a0b,h9,c0,a0],0x1000000),
([H6,H3,c0,a0],0x1000000),
([c9,a00,c0,a0],0x1000000),
([a01,f6,c0,a0],0x1000000),
([K9,L0,c0,a0],0x1000000),
([i0,a09,c0,a0],0x1000000),
([H0,G8,c0,a0],0x1000000),
([f2,Z7,c0,a0],0x1000000),
([i3,Z8,c0,a0],0x1000000),
([v0,c0,M6,a0],0x1000000),
([v0,c0,r7,a0],0x1000000),
([f2,r0,r7,a0],0x1000000),
([v0,c0,q9,a0],0x1000000),
([c9,q6,q9,a0],0x1000000),
([v0,M5,b0,a0],0x1000000),
([u9,M2,b0,a0],0x1000000),
([v0,r5,b0,a0],0x1000000),
([u9,q4,b0,a0],0x1000000),
([u8,L8,b0,a0],0x1000000),
([v0,q7,b0,a0],0x1000000),
([v0,c0,b0,a0],0x1000000),
([b25,c0,b0,a0],0x1000000),
([b2A,c0,b0,a0],0x1000000),
([b2t,c0,b0,a0],0x1000000),
([b1Y,c0,b0,a0],0x1000000),
([v0,q6,b0,a0],0x1000000),
([u8,p7,b0,a0],0x1000000),
([v0,r0,b0,a0],0x1000000),
([v0,M3,b0,a0],0x1000000),
([c9,q7,q8,a0],0x1000000),
([v0,c0,q8,a0],0x1000000),
([f2,r5,r6,a0],0x1000000),
([v0,c0,r6,a0],0x1000000),
([v0,c0,M4,a0],0x1000000),
([f3,p7,p5,a0],0x1000000),
([f4,q4,j3,a0],0x1000000),
([M3,b0,g0,a0],0x1000000),
([a0k,b0,g0,a0],0x1000000),
([c0,M4,g0,a0],0x1000000),
([c0,a0j,g0,a0],0x1000000),
([c0,b0,b2U,a0],0x1000000),
([r0,b0,t7,a0],0x1000000),
([j9,b0,t7,a0],0x1000000),
([c0,r6,t7,a0],0x1000000),
([c0,j3,t7,a0],0x1000000),
([u9,b0,q1,a0],0x1000000),
([r0,b0,q1,a0],0x1000000),
([j9,b0,q1,a0],0x1000000),
([d4,p8,q1,a0],0x1000000),
([c0,r6,q1,a0],0x1000000),
([c0,j3,q1,a0],0x1000000),
([u9,M1,c5,a0],0x1000000),
([u9,q2,c5,a0],0x1000000),
([u3,L4,c5,a0],0x1000000),
([u3,o9,c5,a0],0x1000000),
([r0,b0,n7,a0],0x1000000),
([j9,b0,n7,a0],0x1000000),
([c0,r6,n7,a0],0x1000000),
([a0c,f9,c5,a0],0x1000000),
([b2I,f9,c5,a0],0x1000000),
([r0,q9,c5,a0],0x1000000),
([j9,q9,c5,a0],0x1000000),
([u9,p9,c5,a0],0x1000000),
([r0,p9,c5,a0],0x1000000),
([j9,p9,c5,a0],0x1000000),
([u9,b0,c5,a0],0x1000000),
([b1B,b0,c5,a0],0x1000000),
([b24,b0,c5,a0],0x1000000),
([b1X,b0,c5,a0],0x1000000),
([b1t,b0,c5,a0],0x1000000),
([r0,n6,c5,a0],0x1000000),
([b2k,b0,c5,a0],0x1000000),
([b28,b0,c5,a0],0x1000000),
([b1J,b0,c5,a0],0x1000000),
([j9,n6,c5,a0],0x1000000),
([b2h,b0,c5,a0],0x1000000),
([b1U,b0,c5,a0],0x1000000),
([b1I,b0,c5,a0],0x1000000),
([b1V,b0,c5,a0],0x1000000),
([u9,p8,c5,a0],0x1000000),
([p7,p8,c5,a0],0x1000000),
([o9,p8,c5,a0],0x1000000),
([p7,l8,c5,a0],0x1000000),
([o9,l8,c5,a0],0x1000000),
([s8,s7,c5,a0],0x1000000),
([s0,s7,c5,a0],0x1000000),
([c0,b2B,c5,a0],0x1000000),
([c0,b1S,c5,a0],0x1000000),
([c0,j3,n7,a0],0x1000000),
([c0,b2G,c5,a0],0x1000000),
([q7,r6,c5,a0],0x1000000),
([s9,r6,c5,a0],0x1000000),
([n5,r6,c5,a0],0x1000000),
([f8,Z0,c5,a0],0x1000000),
([u3,o5,c5,a0],0x1000000),
([s8,o5,c5,a0],0x1000000),
([s0,o5,c5,a0],0x1000000),
([c0,b1M,c5,a0],0x1000000),
([c0,b1L,c5,a0],0x1000000),
([u9,j3,c5,a0],0x1000000),
([c0,b1N,c5,a0],0x1000000),
([q7,j3,c5,a0],0x1000000),
([s9,j3,c5,a0],0x1000000),
([n5,j3,c5,a0],0x1000000),
([u9,L9,c5,a0],0x1000000),
([f8,L9,c5,a0],0x1000000),
([s7,k3,c5,a0],0x1000000),
([o5,k3,c5,a0],0x1000000),
([p7,k0,c5,a0],0x1000000),
([o9,k0,c5,a0],0x1000000),
([W9,e3,c5,a0],0x1000000),
([L4,e3,c5,a0],0x1000000),
([d4,p9,q0,a0],0x1000000),
([u9,b0,q0,a0],0x1000000),
([p7,b0,q0,a0],0x1000000),
([o9,b0,q0,a0],0x1000000),
([c0,s7,t0,a0],0x1000000),
([c0,o5,t0,a0],0x1000000),
([p7,b0,l6,a0],0x1000000),
([o9,b0,l6,a0],0x1000000),
([e5,o5,l6,a0],0x1000000),
([q6,b0,s3,a0],0x1000000),
([s4,b0,s3,a0],0x1000000),
([c0,q8,s3,a0],0x1000000),
([c0,p5,s3,a0],0x1000000),
([c0,b0,b2D,a0],0x1000000),
([c0,b0,b2f,a0],0x1000000),
([c0,b0,b2E,a0],0x1000000),
([c0,q9,t9,a0],0x1000000),
([c0,p9,t9,a0],0x1000000),
([c0,n6,t9,a0],0x1000000),
([q7,b0,t9,a0],0x1000000),
([s9,b0,t9,a0],0x1000000),
([n5,b0,t9,a0],0x1000000),
([f8,b0,Y9,a0],0x1000000),
([c0,f9,b2J,a0],0x1000000),
([e4,o9,o6,a0],0x1000000),
([c0,s7,o6,a0],0x1000000),
([c0,o5,o6,a0],0x1000000),
([u8,b0,p4,a0],0x1000000),
([q6,b0,p4,a0],0x1000000),
([s4,b0,p4,a0],0x1000000),
([c0,q8,p4,a0],0x1000000),
([e7,l8,p4,a0],0x1000000),
([c0,p5,p4,a0],0x1000000),
([c0,b0,b2b,a0],0x1000000),
([c0,b0,b2a,a0],0x1000000),
([f4,q2,q3,a0],0x1000000),
([c0,b0,b2c,a0],0x1000000),
([c0,q9,q3,a0],0x1000000),
([c0,p9,q3,a0],0x1000000),
([u9,b0,q3,a0],0x1000000),
([c0,n6,q3,a0],0x1000000),
([q7,b0,q3,a0],0x1000000),
([s9,b0,q3,a0],0x1000000),
([n5,b0,q3,a0],0x1000000),
([c0,f9,a0a,a0],0x1000000),
([u9,b0,M0,a0],0x1000000),
([f8,b0,M0,a0],0x1000000),
([b0,s3,k7,a0],0x1000000),
([b0,p4,k7,a0],0x1000000),
([p7,b0,m0,a0],0x1000000),
([o9,b0,m0,a0],0x1000000),
([L8,b0,e6,a0],0x1000000),
([X7,b0,e6,a0],0x1000000),
([c0,s3,m8,a0],0x1000000),
([c0,p4,m8,a0],0x1000000),
([c0,s7,m7,a0],0x1000000),
([c0,o5,m7,a0],0x1000000),
([c0,b2z,f5,a0],0x1000000),
([c0,Z3,f5,a0],0x1000000),
([e3,c5,X2,a0],0x1000000),
([b0,e6,Y0,a0],0x1000000),
([p8,c5,k2,a0],0x1000000),
([l8,c5,k2,a0],0x1000000),
([k0,c5,k2,a0],0x1000000),
([b0,q0,k2,a0],0x1000000),
([b0,l6,k2,a0],0x1000000),
([b0,m0,k2,a0],0x1000000),
([c0,f5,Z6,a0],0x1000000),
([s8,c5,k6,a0],0x1000000),
([s0,c5,k6,a0],0x1000000),
([k3,c5,k6,a0],0x1000000),
([c0,t0,k6,a0],0x1000000),
([c0,o6,k6,a0],0x1000000),
([c0,m7,k6,a0],0x1000000),
([q6,b0,n0,a0],0x1000000),
([s4,b0,n0,a0],0x1000000),
([c0,q8,n0,a0],0x1000000),
([c0,p5,n0,a0],0x1000000),
([b0,k7,n0,a0],0x1000000),
([c0,m8,n0,a0],0x1000000),
([u8,L7,c6,a0],0x1000000),
([u8,l9,c6,a0],0x1000000),
([u3,L3,c6,a0],0x1000000),
([u3,l7,c6,a0],0x1000000),
([a02,d3,c6,a0],0x1000000),
([b2w,d3,c6,a0],0x1000000),
([q6,r7,c6,a0],0x1000000),
([s4,r7,c6,a0],0x1000000),
([s8,u2,c6,a0],0x1000000),
([s0,u2,c6,a0],0x1000000),
([c0,b2u,c6,a0],0x1000000),
([u8,p0,c6,a0],0x1000000),
([q6,p0,c6,a0],0x1000000),
([s4,p0,c6,a0],0x1000000),
([c0,b1O,c6,a0],0x1000000),
([q6,k9,c6,a0],0x1000000),
([s4,k9,c6,a0],0x1000000),
([u8,b0,c6,a0],0x1000000),
([b1W,b0,c6,a0],0x1000000),
([b1A,b0,c6,a0],0x1000000),
([b22,b0,c6,a0],0x1000000),
([b1q,b0,c6,a0],0x1000000),
([b1Z,b0,c6,a0],0x1000000),
([b1D,b0,c6,a0],0x1000000),
([b23,b0,c6,a0],0x1000000),
([b2o,b0,c6,a0],0x1000000),
([b1Q,b0,c6,a0],0x1000000),
([b1C,b0,c6,a0],0x1000000),
([b1R,b0,c6,a0],0x1000000),
([q4,p8,c6,a0],0x1000000),
([l7,p8,c6,a0],0x1000000),
([c0,b2N,c6,a0],0x1000000),
([r5,q8,c6,a0],0x1000000),
([s1,q8,c6,a0],0x1000000),
([k8,q8,c6,a0],0x1000000),
([d9,Y2,c6,a0],0x1000000),
([u8,l8,c6,a0],0x1000000),
([q4,l8,c6,a0],0x1000000),
([l7,l8,c6,a0],0x1000000),
([u3,n9,c6,a0],0x1000000),
([s8,n9,c6,a0],0x1000000),
([s0,n9,c6,a0],0x1000000),
([c0,b1G,c6,a0],0x1000000),
([c0,b1F,c6,a0],0x1000000),
([c0,b1H,c6,a0],0x1000000),
([u8,p5,c6,a0],0x1000000),
([r5,p5,c6,a0],0x1000000),
([s1,p5,c6,a0],0x1000000),
([k8,p5,c6,a0],0x1000000),
([u8,L5,c6,a0],0x1000000),
([d9,L5,c6,a0],0x1000000),
([u2,k3,c6,a0],0x1000000),
([n9,k3,c6,a0],0x1000000),
([q4,k0,c6,a0],0x1000000),
([l7,k0,c6,a0],0x1000000),
([X0,e3,c6,a0],0x1000000),
([L3,e3,c6,a0],0x1000000),
([e3,X1,c6,a0],0x1000000),
([p8,m6,c6,a0],0x1000000),
([l8,m6,c6,a0],0x1000000),
([k0,m6,c6,a0],0x1000000),
([s8,k5,c6,a0],0x1000000),
([s0,k5,c6,a0],0x1000000),
([k3,k5,c6,a0],0x1000000),
([u3,c5,c6,a0],0x1000000),
([b1s,c5,c6,a0],0x1000000),
([b1p,c5,c6,a0],0x1000000),
([b1x,c5,c6,a0],0x1000000),
([b1y,c5,c6,a0],0x1000000),
([b1u,c5,c6,a0],0x1000000),
([b26,c5,c6,a0],0x1000000),
([b2d,c5,c6,a0],0x1000000),
([b1r,c5,c6,a0],0x1000000),
([b1z,c5,c6,a0],0x1000000),
([b2n,c5,c6,a0],0x1000000),
([b2e,c5,c6,a0],0x1000000),
([b2l,c5,c6,a0],0x1000000),
([b27,c5,c6,a0],0x1000000),
([b1w,c5,c6,a0],0x1000000),
([b1v,c5,c6,a0],0x1000000),
([b0,b2m,c6,a0],0x1000000),
([q2,q0,c6,a0],0x1000000),
([l9,q0,c6,a0],0x1000000),
([k1,q0,c6,a0],0x1000000),
([c0,b2M,c6,a0],0x1000000),
([t8,t0,c6,a0],0x1000000),
([s5,t0,c6,a0],0x1000000),
([k4,t0,c6,a0],0x1000000),
([d7,X4,c6,a0],0x1000000),
([b0,b1E,c6,a0],0x1000000),
([u3,l6,c6,a0],0x1000000),
([q2,l6,c6,a0],0x1000000),
([l9,l6,c6,a0],0x1000000),
([k1,l6,c6,a0],0x1000000),
([c0,b1P,c6,a0],0x1000000),
([u3,o6,c6,a0],0x1000000),
([t8,o6,c6,a0],0x1000000),
([s5,o6,c6,a0],0x1000000),
([k4,o6,c6,a0],0x1000000),
([u3,L1,c6,a0],0x1000000),
([d7,L1,c6,a0],0x1000000),
([b0,b21,c6,a0],0x1000000),
([b0,b20,c6,a0],0x1000000),
([r7,k7,c6,a0],0x1000000),
([p0,k7,c6,a0],0x1000000),
([k9,k7,c6,a0],0x1000000),
([q2,m0,c6,a0],0x1000000),
([l9,m0,c6,a0],0x1000000),
([k1,m0,c6,a0],0x1000000),
([X8,e6,c6,a0],0x1000000),
([L7,e6,c6,a0],0x1000000),
([X9,e6,c6,a0],0x1000000),
([c0,b2v,c6,a0],0x1000000),
([r5,m8,c6,a0],0x1000000),
([s1,m8,c6,a0],0x1000000),
([k8,m8,c6,a0],0x1000000),
([t8,m7,c6,a0],0x1000000),
([s5,m7,c6,a0],0x1000000),
([k4,m7,c6,a0],0x1000000),
([Z4,f5,c6,a0],0x1000000),
([b2y,f5,c6,a0],0x1000000),
([Z5,f5,c6,a0],0x1000000),
([d3,a03,c6,a0],0x1000000),
([d9,Y3,c6,a0],0x1000000),
([d7,X5,c6,a0],0x1000000),
([C7,E2,c6,a0],0x1000000),
([b0,c5,b29,a0],0x1000000),
([e7,p0,p3,a0],0x1000000),
([u8,b0,p3,a0],0x1000000),
([q4,b0,p3,a0],0x1000000),
([l7,b0,p3,a0],0x1000000),
([b0,m6,p3,a0],0x1000000),
([q2,c5,p3,a0],0x1000000),
([l9,c5,p3,a0],0x1000000),
([k1,c5,p3,a0],0x1000000),
([c0,c5,b2C,a0],0x1000000),
([c0,u2,s2,a0],0x1000000),
([c0,n9,s2,a0],0x1000000),
([c0,k5,s2,a0],0x1000000),
([t8,c5,s2,a0],0x1000000),
([s5,c5,s2,a0],0x1000000),
([k4,c5,s2,a0],0x1000000),
([d7,c5,X3,a0],0x1000000),
([b0,c5,b1K,a0],0x1000000),
([q4,b0,o0,a0],0x1000000),
([l7,b0,o0,a0],0x1000000),
([e5,n9,o0,a0],0x1000000),
([b0,m6,o0,a0],0x1000000),
([u3,c5,o0,a0],0x1000000),
([q2,c5,o0,a0],0x1000000),
([l9,c5,o0,a0],0x1000000),
([k1,c5,o0,a0],0x1000000),
([c0,b0,b2F,a0],0x1000000),
([c0,r7,s6,a0],0x1000000),
([c0,p0,s6,a0],0x1000000),
([c0,k9,s6,a0],0x1000000),
([r5,b0,s6,a0],0x1000000),
([s1,b0,s6,a0],0x1000000),
([k8,b0,s6,a0],0x1000000),
([d9,b0,Y1,a0],0x1000000),
([c0,d3,b2x,a0],0x1000000),
([c0,c5,b1T,a0],0x1000000),
([e4,l7,o8,a0],0x1000000),
([c0,u2,o8,a0],0x1000000),
([c0,n9,o8,a0],0x1000000),
([c0,k5,o8,a0],0x1000000),
([u3,c5,o8,a0],0x1000000),
([t8,c5,o8,a0],0x1000000),
([s5,c5,o8,a0],0x1000000),
([k4,c5,o8,a0],0x1000000),
([c0,b0,b2g,a0],0x1000000),
([f3,l9,p6,a0],0x1000000),
([c0,r7,p6,a0],0x1000000),
([c0,p0,p6,a0],0x1000000),
([c0,k9,p6,a0],0x1000000),
([u8,b0,p6,a0],0x1000000),
([r5,b0,p6,a0],0x1000000),
([s1,b0,p6,a0],0x1000000),
([k8,b0,p6,a0],0x1000000),
([c0,d3,Z9,a0],0x1000000),
([u8,b0,L6,a0],0x1000000),
([d9,b0,L6,a0],0x1000000),
([u3,c5,L2,a0],0x1000000),
([d7,c5,L2,a0],0x1000000),
([b0,c5,b2j,a0],0x1000000),
([b0,c5,b2i,a0],0x1000000),
([b0,t7,l0,a0],0x1000000),
([b0,q1,l0,a0],0x1000000),
([b0,n7,l0,a0],0x1000000),
([q9,c5,l0,a0],0x1000000),
([p9,c5,l0,a0],0x1000000),
([n6,c5,l0,a0],0x1000000),
([q4,b0,m5,a0],0x1000000),
([l7,b0,m5,a0],0x1000000),
([M2,b0,d8,a0],0x1000000),
([Y5,b0,d8,a0],0x1000000),
([b0,m6,m5,a0],0x1000000),
([q2,c5,m5,a0],0x1000000),
([l9,c5,m5,a0],0x1000000),
([k1,c5,m5,a0],0x1000000),
([b0,Y8,d8,a0],0x1000000),
([M1,c5,d8,a0],0x1000000),
([Y6,c5,d8,a0],0x1000000),
([Y7,c5,d8,a0],0x1000000),
([c0,c5,b2H,a0],0x1000000),
([c0,t7,l4,a0],0x1000000),
([c0,q1,l4,a0],0x1000000),
([c0,n7,l4,a0],0x1000000),
([q7,c5,l4,a0],0x1000000),
([s9,c5,l4,a0],0x1000000),
([n5,c5,l4,a0],0x1000000),
([c0,u2,q5,a0],0x1000000),
([c0,b2L,e0,a0],0x1000000),
([c0,n9,q5,a0],0x1000000),
([c0,a05,e0,a0],0x1000000),
([c0,k5,q5,a0],0x1000000),
([t8,c5,q5,a0],0x1000000),
([s5,c5,q5,a0],0x1000000),
([k4,c5,q5,a0],0x1000000),
([c0,a08,e0,a0],0x1000000),
([b2K,c5,e0,a0],0x1000000),
([a06,c5,e0,a0],0x1000000),
([a07,c5,e0,a0],0x1000000),
([f9,c5,a0d,a0],0x1000000),
([f8,c5,Z1,a0],0x1000000),
([d7,c5,X6,a0],0x1000000),
([E0,c5,E3,a0],0x1000000),
([c0,b0,b2T,a0],0x1000000),
([c0,b0,b2S,a0],0x1000000),
([c0,q9,n4,a0],0x1000000),
([c0,p9,n4,a0],0x1000000),
([c0,n6,n4,a0],0x1000000),
([q7,b0,n4,a0],0x1000000),
([s9,b0,n4,a0],0x1000000),
([n5,b0,n4,a0],0x1000000),
([c0,r7,m9,a0],0x1000000),
([c0,p0,m9,a0],0x1000000),
([c0,k9,m9,a0],0x1000000),
([r5,b0,m9,a0],0x1000000),
([s1,b0,m9,a0],0x1000000),
([k8,b0,m9,a0],0x1000000),
([c0,M6,g4,a0],0x1000000),
([c0,a0f,g4,a0],0x1000000),
([c0,a0i,g4,a0],0x1000000),
([M5,b0,g4,a0],0x1000000),
([a0g,b0,g4,a0],0x1000000),
([a0h,b0,g4,a0],0x1000000),
([b0,g0,a0l,a0],0x1000000),
([f8,b0,Z2,a0],0x1000000),
([d9,b0,Y4,a0],0x1000000),
([E5,b0,E7,a0],0x1000000),
([c0,g0,a0m,a0],0x1000000),
([c0,f9,a0e,a0],0x1000000),
([c0,d3,a04,a0],0x1000000),
([c0,E9,F1,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D2 : List StD := ([
([b37,c0,a0],0x1000),
([M3,M6,a0],0x1000),
([M5,M4,a0],0x1000),
([M2,L9,a0],0x1000),
([L8,L5,a0],0x1000),
([M1,M0,a0],0x1000),
([L4,L1,a0],0x1000),
([L7,L6,a0],0x1000),
([L3,L2,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D1 : List StD := []
theorem b9_I1 : LevelN true b9_T 1 b9_D1 := by intro s h; cases h
theorem b9_C2x0:lv true b9_T b9_t 1 b9_D1 b9_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I2 : LevelN true b9_T 2 b9_D2 := levelStep b9_B b9_W b9_I1 (chunks 24 b9_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C2x0
  ))
theorem b9_C3x0:lv true b9_T b9_t 2 b9_D2 b9_D3 0:=lF (by decide +kernel)
theorem b9_C3x1:lv true b9_T b9_t 2 b9_D2 b9_D3 1:=lF (by decide +kernel)
theorem b9_C3x2:lv true b9_T b9_t 2 b9_D2 b9_D3 2:=lF (by decide +kernel)
theorem b9_C3x3:lv true b9_T b9_t 2 b9_D2 b9_D3 3:=lF (by decide +kernel)
theorem b9_C3x4:lv true b9_T b9_t 2 b9_D2 b9_D3 4:=lF (by decide +kernel)
theorem b9_C3x5:lv true b9_T b9_t 2 b9_D2 b9_D3 5:=lF (by decide +kernel)
theorem b9_C3x6:lv true b9_T b9_t 2 b9_D2 b9_D3 6:=lF (by decide +kernel)
theorem b9_C3x7:lv true b9_T b9_t 2 b9_D2 b9_D3 7:=lF (by decide +kernel)
theorem b9_C3x8:lv true b9_T b9_t 2 b9_D2 b9_D3 8:=lF (by decide +kernel)
theorem b9_C3x9:lv true b9_T b9_t 2 b9_D2 b9_D3 9:=lF (by decide +kernel)
theorem b9_C3x10:lv true b9_T b9_t 2 b9_D2 b9_D3 10:=lF (by decide +kernel)
theorem b9_C3x11:lv true b9_T b9_t 2 b9_D2 b9_D3 11:=lF (by decide +kernel)
theorem b9_C3x12:lv true b9_T b9_t 2 b9_D2 b9_D3 12:=lF (by decide +kernel)
theorem b9_C3x13:lv true b9_T b9_t 2 b9_D2 b9_D3 13:=lF (by decide +kernel)
theorem b9_C3x14:lv true b9_T b9_t 2 b9_D2 b9_D3 14:=lF (by decide +kernel)
theorem b9_C3x15:lv true b9_T b9_t 2 b9_D2 b9_D3 15:=lF (by decide +kernel)
theorem b9_C3x16:lv true b9_T b9_t 2 b9_D2 b9_D3 16:=lF (by decide +kernel)
theorem b9_C3x17:lv true b9_T b9_t 2 b9_D2 b9_D3 17:=lF (by decide +kernel)
theorem b9_C3x18:lv true b9_T b9_t 2 b9_D2 b9_D3 18:=lF (by decide +kernel)
theorem b9_C3x19:lv true b9_T b9_t 2 b9_D2 b9_D3 19:=lF (by decide +kernel)
theorem b9_C3x20:lv true b9_T b9_t 2 b9_D2 b9_D3 20:=lF (by decide +kernel)
theorem b9_C3x21:lv true b9_T b9_t 2 b9_D2 b9_D3 21:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := levelStep b9_B b9_W b9_I2 (chunks 24 b9_D3 22 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C3x0
  · exact b9_C3x1
  · exact b9_C3x2
  · exact b9_C3x3
  · exact b9_C3x4
  · exact b9_C3x5
  · exact b9_C3x6
  · exact b9_C3x7
  · exact b9_C3x8
  · exact b9_C3x9
  · exact b9_C3x10
  · exact b9_C3x11
  · exact b9_C3x12
  · exact b9_C3x13
  · exact b9_C3x14
  · exact b9_C3x15
  · exact b9_C3x16
  · exact b9_C3x17
  · exact b9_C3x18
  · exact b9_C3x19
  · exact b9_C3x20
  · exact b9_C3x21
  ))
theorem b9_C4x0:lv true b9_T b9_t 3 b9_D3 b9_D4 0:=lF (by decide +kernel)
theorem b9_C4x1:lv true b9_T b9_t 3 b9_D3 b9_D4 1:=lF (by decide +kernel)
theorem b9_C4x2:lv true b9_T b9_t 3 b9_D3 b9_D4 2:=lF (by decide +kernel)
theorem b9_C4x3:lv true b9_T b9_t 3 b9_D3 b9_D4 3:=lF (by decide +kernel)
theorem b9_C4x4:lv true b9_T b9_t 3 b9_D3 b9_D4 4:=lF (by decide +kernel)
theorem b9_C4x5:lv true b9_T b9_t 3 b9_D3 b9_D4 5:=lF (by decide +kernel)
theorem b9_C4x6:lv true b9_T b9_t 3 b9_D3 b9_D4 6:=lF (by decide +kernel)
theorem b9_C4x7:lv true b9_T b9_t 3 b9_D3 b9_D4 7:=lF (by decide +kernel)
theorem b9_C4x8:lv true b9_T b9_t 3 b9_D3 b9_D4 8:=lF (by decide +kernel)
theorem b9_C4x9:lv true b9_T b9_t 3 b9_D3 b9_D4 9:=lF (by decide +kernel)
theorem b9_C4x10:lv true b9_T b9_t 3 b9_D3 b9_D4 10:=lF (by decide +kernel)
theorem b9_C4x11:lv true b9_T b9_t 3 b9_D3 b9_D4 11:=lF (by decide +kernel)
theorem b9_C4x12:lv true b9_T b9_t 3 b9_D3 b9_D4 12:=lF (by decide +kernel)
theorem b9_C4x13:lv true b9_T b9_t 3 b9_D3 b9_D4 13:=lF (by decide +kernel)
theorem b9_C4x14:lv true b9_T b9_t 3 b9_D3 b9_D4 14:=lF (by decide +kernel)
theorem b9_C4x15:lv true b9_T b9_t 3 b9_D3 b9_D4 15:=lF (by decide +kernel)
theorem b9_C4x16:lv true b9_T b9_t 3 b9_D3 b9_D4 16:=lF (by decide +kernel)
theorem b9_C4x17:lv true b9_T b9_t 3 b9_D3 b9_D4 17:=lF (by decide +kernel)
theorem b9_C4x18:lv true b9_T b9_t 3 b9_D3 b9_D4 18:=lF (by decide +kernel)
theorem b9_C4x19:lv true b9_T b9_t 3 b9_D3 b9_D4 19:=lF (by decide +kernel)
theorem b9_C4x20:lv true b9_T b9_t 3 b9_D3 b9_D4 20:=lF (by decide +kernel)
theorem b9_C4x21:lv true b9_T b9_t 3 b9_D3 b9_D4 21:=lF (by decide +kernel)
theorem b9_C4x22:lv true b9_T b9_t 3 b9_D3 b9_D4 22:=lF (by decide +kernel)
theorem b9_C4x23:lv true b9_T b9_t 3 b9_D3 b9_D4 23:=lF (by decide +kernel)
theorem b9_C4x24:lv true b9_T b9_t 3 b9_D3 b9_D4 24:=lF (by decide +kernel)
theorem b9_C4x25:lv true b9_T b9_t 3 b9_D3 b9_D4 25:=lF (by decide +kernel)
theorem b9_C4x26:lv true b9_T b9_t 3 b9_D3 b9_D4 26:=lF (by decide +kernel)
theorem b9_C4x27:lv true b9_T b9_t 3 b9_D3 b9_D4 27:=lF (by decide +kernel)
theorem b9_C4x28:lv true b9_T b9_t 3 b9_D3 b9_D4 28:=lF (by decide +kernel)
theorem b9_C4x29:lv true b9_T b9_t 3 b9_D3 b9_D4 29:=lF (by decide +kernel)
theorem b9_C4x30:lv true b9_T b9_t 3 b9_D3 b9_D4 30:=lF (by decide +kernel)
theorem b9_C4x31:lv true b9_T b9_t 3 b9_D3 b9_D4 31:=lF (by decide +kernel)
theorem b9_C4x32:lv true b9_T b9_t 3 b9_D3 b9_D4 32:=lF (by decide +kernel)
theorem b9_C4x33:lv true b9_T b9_t 3 b9_D3 b9_D4 33:=lF (by decide +kernel)
theorem b9_C4x34:lv true b9_T b9_t 3 b9_D3 b9_D4 34:=lF (by decide +kernel)
theorem b9_C4x35:lv true b9_T b9_t 3 b9_D3 b9_D4 35:=lF (by decide +kernel)
theorem b9_C4x36:lv true b9_T b9_t 3 b9_D3 b9_D4 36:=lF (by decide +kernel)
theorem b9_C4x37:lv true b9_T b9_t 3 b9_D3 b9_D4 37:=lF (by decide +kernel)
theorem b9_C4x38:lv true b9_T b9_t 3 b9_D3 b9_D4 38:=lF (by decide +kernel)
theorem b9_C4x39:lv true b9_T b9_t 3 b9_D3 b9_D4 39:=lF (by decide +kernel)
theorem b9_C4x40:lv true b9_T b9_t 3 b9_D3 b9_D4 40:=lF (by decide +kernel)
theorem b9_C4x41:lv true b9_T b9_t 3 b9_D3 b9_D4 41:=lF (by decide +kernel)
theorem b9_C4x42:lv true b9_T b9_t 3 b9_D3 b9_D4 42:=lF (by decide +kernel)
theorem b9_C4x43:lv true b9_T b9_t 3 b9_D3 b9_D4 43:=lF (by decide +kernel)
theorem b9_C4x44:lv true b9_T b9_t 3 b9_D3 b9_D4 44:=lF (by decide +kernel)
theorem b9_C4x45:lv true b9_T b9_t 3 b9_D3 b9_D4 45:=lF (by decide +kernel)
theorem b9_C4x46:lv true b9_T b9_t 3 b9_D3 b9_D4 46:=lF (by decide +kernel)
theorem b9_C4x47:lv true b9_T b9_t 3 b9_D3 b9_D4 47:=lF (by decide +kernel)
theorem b9_C4x48:lv true b9_T b9_t 3 b9_D3 b9_D4 48:=lF (by decide +kernel)
theorem b9_C4x49:lv true b9_T b9_t 3 b9_D3 b9_D4 49:=lF (by decide +kernel)
theorem b9_C4x50:lv true b9_T b9_t 3 b9_D3 b9_D4 50:=lF (by decide +kernel)
theorem b9_C4x51:lv true b9_T b9_t 3 b9_D3 b9_D4 51:=lF (by decide +kernel)
theorem b9_C4x52:lv true b9_T b9_t 3 b9_D3 b9_D4 52:=lF (by decide +kernel)
theorem b9_C4x53:lv true b9_T b9_t 3 b9_D3 b9_D4 53:=lF (by decide +kernel)
theorem b9_C4x54:lv true b9_T b9_t 3 b9_D3 b9_D4 54:=lF (by decide +kernel)
theorem b9_C4x55:lv true b9_T b9_t 3 b9_D3 b9_D4 55:=lF (by decide +kernel)
theorem b9_C4x56:lv true b9_T b9_t 3 b9_D3 b9_D4 56:=lF (by decide +kernel)
theorem b9_C4x57:lv true b9_T b9_t 3 b9_D3 b9_D4 57:=lF (by decide +kernel)
theorem b9_C4x58:lv true b9_T b9_t 3 b9_D3 b9_D4 58:=lF (by decide +kernel)
theorem b9_C4x59:lv true b9_T b9_t 3 b9_D3 b9_D4 59:=lF (by decide +kernel)
theorem b9_C4x60:lv true b9_T b9_t 3 b9_D3 b9_D4 60:=lF (by decide +kernel)
theorem b9_C4x61:lv true b9_T b9_t 3 b9_D3 b9_D4 61:=lF (by decide +kernel)
theorem b9_C4x62:lv true b9_T b9_t 3 b9_D3 b9_D4 62:=lF (by decide +kernel)
theorem b9_C4x63:lv true b9_T b9_t 3 b9_D3 b9_D4 63:=lF (by decide +kernel)
theorem b9_C4x64:lv true b9_T b9_t 3 b9_D3 b9_D4 64:=lF (by decide +kernel)
theorem b9_C4x65:lv true b9_T b9_t 3 b9_D3 b9_D4 65:=lF (by decide +kernel)
theorem b9_C4x66:lv true b9_T b9_t 3 b9_D3 b9_D4 66:=lF (by decide +kernel)
theorem b9_C4x67:lv true b9_T b9_t 3 b9_D3 b9_D4 67:=lF (by decide +kernel)
theorem b9_C4x68:lv true b9_T b9_t 3 b9_D3 b9_D4 68:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 24 b9_D4 69 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  · exact b9_C4x1
  · exact b9_C4x2
  · exact b9_C4x3
  · exact b9_C4x4
  · exact b9_C4x5
  · exact b9_C4x6
  · exact b9_C4x7
  · exact b9_C4x8
  · exact b9_C4x9
  · exact b9_C4x10
  · exact b9_C4x11
  · exact b9_C4x12
  · exact b9_C4x13
  · exact b9_C4x14
  · exact b9_C4x15
  · exact b9_C4x16
  · exact b9_C4x17
  · exact b9_C4x18
  · exact b9_C4x19
  · exact b9_C4x20
  · exact b9_C4x21
  · exact b9_C4x22
  · exact b9_C4x23
  · exact b9_C4x24
  · exact b9_C4x25
  · exact b9_C4x26
  · exact b9_C4x27
  · exact b9_C4x28
  · exact b9_C4x29
  · exact b9_C4x30
  · exact b9_C4x31
  · exact b9_C4x32
  · exact b9_C4x33
  · exact b9_C4x34
  · exact b9_C4x35
  · exact b9_C4x36
  · exact b9_C4x37
  · exact b9_C4x38
  · exact b9_C4x39
  · exact b9_C4x40
  · exact b9_C4x41
  · exact b9_C4x42
  · exact b9_C4x43
  · exact b9_C4x44
  · exact b9_C4x45
  · exact b9_C4x46
  · exact b9_C4x47
  · exact b9_C4x48
  · exact b9_C4x49
  · exact b9_C4x50
  · exact b9_C4x51
  · exact b9_C4x52
  · exact b9_C4x53
  · exact b9_C4x54
  · exact b9_C4x55
  · exact b9_C4x56
  · exact b9_C4x57
  · exact b9_C4x58
  · exact b9_C4x59
  · exact b9_C4x60
  · exact b9_C4x61
  · exact b9_C4x62
  · exact b9_C4x63
  · exact b9_C4x64
  · exact b9_C4x65
  · exact b9_C4x66
  · exact b9_C4x67
  · exact b9_C4x68
  ))
theorem b9_C5x0:lv true b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
theorem b9_C5x1:lv true b9_T b9_t 4 b9_D4 b9_D5 1:=lF (by decide +kernel)
theorem b9_C5x2:lv true b9_T b9_t 4 b9_D4 b9_D5 2:=lF (by decide +kernel)
theorem b9_C5x3:lv true b9_T b9_t 4 b9_D4 b9_D5 3:=lF (by decide +kernel)
theorem b9_C5x4:lv true b9_T b9_t 4 b9_D4 b9_D5 4:=lF (by decide +kernel)
theorem b9_C5x5:lv true b9_T b9_t 4 b9_D4 b9_D5 5:=lF (by decide +kernel)
theorem b9_C5x6:lv true b9_T b9_t 4 b9_D4 b9_D5 6:=lF (by decide +kernel)
theorem b9_C5x7:lv true b9_T b9_t 4 b9_D4 b9_D5 7:=lF (by decide +kernel)
theorem b9_C5x8:lv true b9_T b9_t 4 b9_D4 b9_D5 8:=lF (by decide +kernel)
theorem b9_C5x9:lv true b9_T b9_t 4 b9_D4 b9_D5 9:=lF (by decide +kernel)
theorem b9_C5x10:lv true b9_T b9_t 4 b9_D4 b9_D5 10:=lF (by decide +kernel)
theorem b9_C5x11:lv true b9_T b9_t 4 b9_D4 b9_D5 11:=lF (by decide +kernel)
theorem b9_C5x12:lv true b9_T b9_t 4 b9_D4 b9_D5 12:=lF (by decide +kernel)
theorem b9_C5x13:lv true b9_T b9_t 4 b9_D4 b9_D5 13:=lF (by decide +kernel)
theorem b9_C5x14:lv true b9_T b9_t 4 b9_D4 b9_D5 14:=lF (by decide +kernel)
theorem b9_C5x15:lv true b9_T b9_t 4 b9_D4 b9_D5 15:=lF (by decide +kernel)
theorem b9_C5x16:lv true b9_T b9_t 4 b9_D4 b9_D5 16:=lF (by decide +kernel)
theorem b9_C5x17:lv true b9_T b9_t 4 b9_D4 b9_D5 17:=lF (by decide +kernel)
theorem b9_C5x18:lv true b9_T b9_t 4 b9_D4 b9_D5 18:=lF (by decide +kernel)
theorem b9_C5x19:lv true b9_T b9_t 4 b9_D4 b9_D5 19:=lF (by decide +kernel)
theorem b9_C5x20:lv true b9_T b9_t 4 b9_D4 b9_D5 20:=lF (by decide +kernel)
theorem b9_C5x21:lv true b9_T b9_t 4 b9_D4 b9_D5 21:=lF (by decide +kernel)
theorem b9_C5x22:lv true b9_T b9_t 4 b9_D4 b9_D5 22:=lF (by decide +kernel)
theorem b9_C5x23:lv true b9_T b9_t 4 b9_D4 b9_D5 23:=lF (by decide +kernel)
theorem b9_C5x24:lv true b9_T b9_t 4 b9_D4 b9_D5 24:=lF (by decide +kernel)
theorem b9_C5x25:lv true b9_T b9_t 4 b9_D4 b9_D5 25:=lF (by decide +kernel)
theorem b9_C5x26:lv true b9_T b9_t 4 b9_D4 b9_D5 26:=lF (by decide +kernel)
theorem b9_C5x27:lv true b9_T b9_t 4 b9_D4 b9_D5 27:=lF (by decide +kernel)
theorem b9_C5x28:lv true b9_T b9_t 4 b9_D4 b9_D5 28:=lF (by decide +kernel)
theorem b9_C5x29:lv true b9_T b9_t 4 b9_D4 b9_D5 29:=lF (by decide +kernel)
theorem b9_C5x30:lv true b9_T b9_t 4 b9_D4 b9_D5 30:=lF (by decide +kernel)
theorem b9_C5x31:lv true b9_T b9_t 4 b9_D4 b9_D5 31:=lF (by decide +kernel)
theorem b9_C5x32:lv true b9_T b9_t 4 b9_D4 b9_D5 32:=lF (by decide +kernel)
theorem b9_C5x33:lv true b9_T b9_t 4 b9_D4 b9_D5 33:=lF (by decide +kernel)
theorem b9_C5x34:lv true b9_T b9_t 4 b9_D4 b9_D5 34:=lF (by decide +kernel)
theorem b9_C5x35:lv true b9_T b9_t 4 b9_D4 b9_D5 35:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 36 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  · exact b9_C5x1
  · exact b9_C5x2
  · exact b9_C5x3
  · exact b9_C5x4
  · exact b9_C5x5
  · exact b9_C5x6
  · exact b9_C5x7
  · exact b9_C5x8
  · exact b9_C5x9
  · exact b9_C5x10
  · exact b9_C5x11
  · exact b9_C5x12
  · exact b9_C5x13
  · exact b9_C5x14
  · exact b9_C5x15
  · exact b9_C5x16
  · exact b9_C5x17
  · exact b9_C5x18
  · exact b9_C5x19
  · exact b9_C5x20
  · exact b9_C5x21
  · exact b9_C5x22
  · exact b9_C5x23
  · exact b9_C5x24
  · exact b9_C5x25
  · exact b9_C5x26
  · exact b9_C5x27
  · exact b9_C5x28
  · exact b9_C5x29
  · exact b9_C5x30
  · exact b9_C5x31
  · exact b9_C5x32
  · exact b9_C5x33
  · exact b9_C5x34
  · exact b9_C5x35
  ))
theorem b9_C6x0:lv true b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
theorem b9_C6x1:lv true b9_T b9_t 5 b9_D5 b9_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  · exact b9_C6x1
  ))
theorem b9_C7x0:lv true b9_T b9_t 6 b9_D6 b9_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN true b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 24 b9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  ))
theorem b9_L : LowN true b9_R b9_T 8 := lowSearch b9_B b9_I7 (by decide +kernel)
def b10_T : Nat := 0xfffffe0080800000fffffe0080800000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,33,41),(4,7,23),(5,9,41)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) b10_B b9_B b9_L (by decide +kernel)
def b10_Z : List SliceD := [(0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x7f7ffe00000000007f7ffe00000000000000000000000000000000000000000001ff7e008080000001ff7e0080800000000000000000000000000000000000000001fe00008000000001fe00008000000000000000000000000000000000000000001e008080000000001e008080000000000000000000000000000000000000000006008080000000000600808000000000000000000000000000000000000000000200808000000000020080800000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D8 : List StD := ([
([c0,b0,c5,c6,a0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D7 : List StD := []
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := by intro s h; cases h
theorem b10_C8x0:lv true b10_T b10_t 7 b10_D7 b10_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 24 b10_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  ))
theorem b10_L : LowN true b10_R b10_T 9 := lowSearch b10_B b10_I8 (by decide +kernel)
def b11_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xf4c00000f4c00000f4c00000f4c000000000000000000000000000000000000330c7000330c7000330c7000330c7000000000000000000000000000000000000300f0800300f0800300f0800300f0800000000000000000000000000000000000cc308000cc308000cc308000cc30800000000000000000000000000000000000441080004410800044108000441080))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([c0,b0,c5,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfec00000fec00000fec00000fec00000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) b12_B b2_B b2_L (by decide +kernel)
def b12_Z : List SliceD := [(0xffff0000,5,[0, 1, 2, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfec00000fec00000fec00000fec00000000000000000000000000000000000003ec000003ec000003ec000003ec000000000000000000000000000000000000012c0000012c0000012c0000012c000000000000000000000000000000000000004c0000004c0000004c0000004c000000000000000000000000000000000000002400000024000000240000002400000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D5 : List StD := ([
([c0,b0,c5,c6,a0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv true b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_L : LowN true b12_R b12_T 6 := lowSearch b12_B b12_I5 (by decide +kernel)
def b13_T : Nat := 0xeaeaea00eaaae800eaeaaa00aaaaa800
def b13_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,1,17),(5,9,41),(6,14,78)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0xcccccccccccccccccccccccccccccccc,7,[5, 6, 2, 3, 4, 0]) := mkSlice (w:=2) b13_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[5, 6, 1, 3, 4, 0]) := mkSlice (w:=4) b13_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 5, 6, 1, 2, 0]) := mkSlice (w:=8) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0xffffffff00000000ffffffff,8,[6, 1, 2, 3, 4, 0]) := mkSlice (w:=0) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S4 : SliceN false b13_R b13_T (0xffffffffffffffff,9,[1, 2, 5, 3, 4, 0]) := mkSlice (w:=0) b13_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b13_S5 : SliceN false b13_R b13_T (0xcccccccc00000000cccccccc00000000,5,[6, 2, 3, 0, 4]) := mkSlice (w:=34) b13_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b13_S6 : SliceN false b13_R b13_T (0xcccccccccccccccc0000000000000000,5,[5, 2, 4, 0, 3]) := mkSlice (w:=66) b13_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b13_S7 : SliceN false b13_R b13_T (0xf0f0f0f000000000f0f0f0f000000000,5,[6, 1, 3, 0, 4]) := mkSlice (w:=36) b13_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b13_S8 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f00000000000000000,5,[5, 1, 4, 0, 3]) := mkSlice (w:=68) b13_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b13_S9 : SliceN false b13_R b13_T (0xffff0000ffff0000000000000000,6,[5, 1, 2, 0, 3]) := mkSlice (w:=64) b13_B b12_B (lower_down b12_L) (by decide +kernel)
def b13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[5, 6, 2, 3, 4, 0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[5, 6, 1, 3, 4, 0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 5, 6, 1, 2, 0]),(0xffffffff00000000ffffffff,8,[6, 1, 2, 3, 4, 0]),(0xffffffffffffffff,9,[1, 2, 5, 3, 4, 0]),(0xcccccccc00000000cccccccc00000000,5,[6, 2, 3, 0, 4]),(0xcccccccccccccccc0000000000000000,5,[5, 2, 4, 0, 3]),(0xf0f0f0f000000000f0f0f0f000000000,5,[6, 1, 3, 0, 4]),(0xf0f0f0f0f0f0f0f00000000000000000,5,[5, 1, 4, 0, 3]),(0xffff0000ffff0000000000000000,6,[5, 1, 2, 0, 3])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,b13_S5,b13_S6,b13_S7,b13_S8,b13_S9,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(5,[]),(0,[]),(1,[]),(6,[]),(8,[]),(7,[]),(2,[]),(3,[]),(4,[]),(2,[(0,3,5)]),(4,[(0,0,5)]),(2,[(1,3,5)]),(4,[(1,0,5)]),(2,[(0,4,5)]),(4,[(0,1,5)]),(2,[(1,4,5)]),(4,[(1,1,5)]),(2,[(0,0,5)]),(4,[(0,4,5)]),(2,[(1,0,5)]),(4,[(1,4,5)]),(2,[(1,1,5)]),(4,[(1,2,5)]),(2,[(1,2,5)]),(3,[(1,0,5)]),(2,[(0,3,4)]),(4,[(0,0,1)]),(2,[(1,3,4)]),(2,[(0,0,3)]),(4,[(0,0,4)]),(2,[(1,0,3)]),(4,[(1,0,4)]),(2,[(1,1,3)]),(4,[(1,0,2)]),(2,[(0,0,4)]),(4,[(0,1,4)]),(2,[(1,0,4)]),(4,[(1,1,4)]),(2,[(1,1,4)]),(4,[(1,1,2)]),(2,[(1,0,1)]),(4,[(1,2,4)]),(2,[(0,3,5),(1,4,6)]),(4,[(0,0,5),(1,1,6)]),(2,[(0,3,5),(1,1,6)]),(4,[(0,0,5),(1,2,6)]),(2,[(0,3,5),(1,2,6)]),(2,[(0,3,5),(1,3,5)]),(2,[(0,3,5),(0,3,4)]),(2,[(1,3,5),(1,2,5)]),(2,[(1,3,5),(0,4,6)]),(4,[(1,0,5),(0,1,6)]),(4,[(1,0,5),(0,3,6)]),(2,[(1,3,5),(0,0,6)]),(4,[(1,0,5),(0,4,6)]),(2,[(0,4,5),(1,3,6)]),(4,[(0,1,5),(1,0,6)]),(2,[(0,4,5),(1,1,6)]),(4,[(0,1,5),(1,2,6)]),(2,[(0,4,5),(1,2,6)]),(2,[(0,4,5),(1,4,5)]),(2,[(0,4,5),(1,2,5)]),(2,[(0,4,5),(0,3,4)]),(2,[(1,4,5),(1,2,5)]),(2,[(1,4,5),(0,3,6)]),(4,[(1,1,5),(0,0,6)]),(4,[(1,1,5),(0,3,6)]),(2,[(1,4,5),(0,0,6)]),(4,[(1,1,5),(0,4,6)]),(2,[(0,0,5),(1,3,6)]),(4,[(0,4,5),(1,0,6)]),(2,[(0,0,5),(1,4,6)]),(4,[(0,4,5),(1,1,6)]),(2,[(0,0,5),(1,1,6)]),(4,[(0,4,5),(1,2,6)]),(2,[(0,0,5),(1,2,6)]),(4,[(1,4,5),(0,0,6)]),(4,[(1,4,5),(0,1,6)]),(4,[(1,2,5),(0,0,6)]),(4,[(1,2,5),(0,1,6)]),(2,[(1,1,5),(0,0,6)]),(3,[(0,4,5)]),(4,[(1,2,5),(0,4,6)]),(2,[(1,2,5),(0,3,4)]),(2,[(1,2,5),(1,3,4)]),(2,[(1,2,5),(0,3,6)]),(3,[(1,0,5),(0,1,6)]),(2,[(1,2,5),(0,4,6)]),(3,[(1,0,5),(0,2,6)]),(3,[(1,0,5),(0,3,6)]),(2,[(0,3,4),(1,5,6)]),(2,[(0,3,4),(1,3,4)]),(4,[(0,0,1),(1,0,1)]),(2,[(0,3,4),(1,0,3)]),(2,[(0,3,4),(1,1,3)]),(2,[(0,3,4),(1,0,4)]),(2,[(0,3,4),(1,1,4)]),(2,[(1,3,4),(0,5,6)]),(2,[(0,0,3),(1,5,6)]),(2,[(1,0,3),(0,5,6)]),(4,[(1,0,4),(0,5,6)]),(2,[(0,0,4),(1,5,6)]),(2,[(1,0,4),(0,5,6)]),(4,[(1,1,4),(0,5,6)]),(2,[(1,1,4),(0,5,6)]),(3,[(0,2,5)]),(4,[(1,1,2),(0,5,6)]),(2,[(0,3,5),(1,4,6),(1,3,5)]),(2,[(0,3,5),(1,1,6),(1,3,5)]),(2,[(0,3,5),(1,1,6),(0,3,4)]),(2,[(0,3,5),(1,3,5),(0,4,7)]),(2,[(1,3,5),(1,2,5),(0,3,7)]),(2,[(1,3,5),(1,2,5),(0,4,6)]),(4,[(0,3,5)]),(2,[(0,4,5),(1,3,6),(1,1,6)]),(2,[(0,4,5),(1,3,6),(1,2,6)]),(2,[(0,4,5),(1,3,6),(1,4,5)]),(2,[(0,4,5),(1,3,6),(1,2,5)]),(2,[(0,4,5),(1,1,6),(1,4,5)]),(2,[(0,4,5),(1,1,6),(0,3,4)]),(2,[(0,4,5),(1,4,5),(0,3,7)]),(2,[(1,4,5),(1,2,5),(0,3,6)]),(2,[(1,4,5),(1,2,5),(0,4,7)]),(2,[(1,2,5),(0,3,4),(1,3,4)]),(2,[(1,2,5),(0,3,4),(0,3,6)]),(2,[(1,2,5),(0,3,4),(0,4,6)]),(2,[(1,2,5),(1,3,4),(0,6,7)]),(2,[(0,3,4),(1,5,6),(1,3,4)]),(4,[(0,0,1),(1,5,6),(0,3,7)]),(2,[(0,3,4),(1,3,4),(0,5,7)]),(2,[(1,3,4),(0,5,6),(1,1,7)]),(2,[(0,3,5),(1,4,6),(1,3,5),(0,7,8)]),(2,[(0,3,5),(1,1,6),(1,3,5),(0,4,8)]),(2,[(1,3,5),(1,2,5),(0,3,7),(0,4,6)]),(2,[(0,4,5),(1,1,6),(1,4,5),(0,3,8)]),(2,[(1,4,5),(1,2,5),(0,3,6),(0,4,7)]),(2,[(1,2,5),(0,3,4),(1,3,4),(0,6,8)]),(2,[(0,3,4),(1,3,4),(0,5,7),(1,1,8)])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[],[(13,86,30,17,103,78),(41,86,46,17,103,78),(11,124,122,13,73,54),(41,86,122,17,103,78),(13,122,124,17,73,54),(13,122,30,41,73,54),(11,124,30,41,73,54),(11,124,46,17,73,54),(41,30,46,11,73,54),(17,46,122,11,73,54),(41,86,124,17,103,78),(41,86,103,78,73,54),(11,124,122,17,73,54),(41,30,122,17,73,54),(41,30,124,17,73,54)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(19,0),(17,0),(13,0),(46,0),(44,0),(49,0),(86,0),(69,0),(35,0),(33,0),(70,0),(68,0),(0,5),(90,0),(92,0)],0x8000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000a2a2aa00aaa2e800a2aaaa00aaaaa800000000000000000000000000000000000400000a000000000000000000000000000000000000000000000000000000001000002a00000000000000000000000000000000000000000000000000000000151510011555140115155000000000000000000000000000000000000000000015150007155510051515400000000000000000000000000000000000000000001515001515550000000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000100115d514011555100000000000000000000000000000000000000000000000040004ae000002aa000000000000000000000000000000000000000000000000100010ba000002aa000000000000000000000000000000000000000000000000150015551500155d15001555550000000000000000000000000000000000000014011555100115d514015555500000000000000000000000000000000000000010051557000517551005555540000000000000000000000000000000000000000000400040004000000000000000000000000000000000000000000000000000004002000000400040400200000000000000000000000000000000000000000000ea000002aa000040ea000002aa0000000000000000000000000000000000000000ea004002e8000040aa000002a8000000000000000000000000000000000040404a004000680040400a00000028000000000000000000000000000000000040404200400048004040020000000800000000000000000000000000000000002a2a2a002aaa28002a2aaa00aaaaa800))
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [140,0,1,2,3,4,141,142,5,143,6,144,155]
def b13_P : List Nat := [9,8,151,153,145,150,24,90,146,147,7,51,65,25,12,16,148,14,26,56,149,92,152,86,88,54,58,68,91,10,22,28,29,31,33,35,37,39,154,114,45,11,50,60,15,72,81,84,94,95,96,97,99,18,20,27,41,110,87,113,120,122,89,124,125,126,128,43,46,47,49,52,53,59,63,64,66,67,70,74,75,76,82,83,85,100,102,103,105,106,19,21,23,30,36,42,132,133,134,135,136,137,138,108,109,111,112,115,116,117,118,119,121,123,127,129,130,131,44,48,55,57,61,62,69,71,73,77,78,79,80,93,98,101,104,107,13,17,32,34,38,40]
noncomputable def b13_D10 : List StD := ([
([c0,b0,c5,c6,a0,c7,d0],0x101010201b01b01b0102001b0102001b00102001b00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D9 : List StD := ([
([c0,b0,c5,c6,a0,c7,n8],0x101e00070707001e007001e0070001e00700),
([d7,c0,b0,c5,c6,a0,c7,d0],0x100003e0005a0003e05a0000000503e000102001b3e000),
([d9,c0,b0,c5,c6,a0,c7,d0],0x100002a02a02a05d0002a05d0002a0001a01902a000102002a000),
([g8,c0,b0,c5,c6,a0,c7,d0],0x100006e0001bb00001bb05006e02900006e0190500001b000),
([c0,d3,b0,c5,c6,a0,c7,d0],0x100002b02b02b0780002b0780002b0017802002b00002d02902b000),
([c0,h7,b0,c5,c6,a0,c7,d0],0x10000490001be0004901be00049000001b00000049000),
([c0,b0,e3,c5,c6,a0,c7,d0],0x100001f001f02990001f0102001f000001f00000501f000),
([c0,b0,h8,c5,c6,a0,c7,d0],0x100004c0001bf0004c00001b001bf0004c0000004c000),
([c0,b0,c5,e6,c6,a0,c7,d0],0x10000280028010200280000280029a000280000019028000),
([c0,b0,c5,f5,c6,a0,c7,d0],0x10000480048010200480000000000000029048000),
([c0,b0,c5,c6,a0,e8,c7,d0],0x10010200006f006f001bc000001bc00000000006f00),
([c0,b0,c5,c6,a0,e9,c7,d0],0x10010200004a004a0029b00004a000000000004a00),
([c0,b0,c5,c6,a0,g9,c7,d0],0x10010200004d004d000000029d00004d0000004d00),
([c0,b0,c5,c6,a0,c7,v9,d0],0x1010000003f03f03f001bd000001bd000002d0002003f01a0),
([c0,b0,c5,c6,a0,c7,w7,d0],0x10100000204b04b00029c002004b0000000000504b00),
([c0,b0,c5,c6,a0,c7,g7,d0],0x10100000204e04e0000000029e002004e0000004e00),
([c0,b0,c5,c6,a0,c7,f7,d0],0x101000000790790001c80020001c8002000000007900)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D8 : List StD := ([
([c0,b0,c5,i8,a0,c7],0x1001800180001800001800700),
([c0,C8,b0,c5,c6,a0,c7],0x10000003807b0000003800000380001),
([c0,b0,C9,c5,c6,a0,c7],0x100007f000003900003900000390010),
([c0,b0,E4,c5,c6,c7,d0],0x1003a001f9003a00000003a000003a000),
([c0,b0,c5,E8,c6,c7,d0],0x1003c00000003c001fd003c000003c000),
([c0,b0,D9,c5,a0,c7,d0],0x1000019900019900501a000000005001f0),
([c0,b0,c5,K4,a0,c7,d0],0x1000019e000000019e00000001902800),
([c0,b0,c5,c6,B1,c7,d0],0x100005f05f001ac00001ac00002d001ab005f0190),
([c0,b0,A8,c6,a0,c7,d0],0x100001c001c01980001c00001c0000501c00),
([c0,B0,c5,c6,a0,c7,d0],0x100001d001d00001d019d0001d00001901d00),
([c0,A9,c5,c6,a0,c7,d0],0x100002c002c01fa0002c000000001902c00),
([c0,k0,c5,c6,a0,c7,d0],0x1000019f0001fe00000000000019f00),
([c0,b0,A7,c6,a0,c7,d0],0x1000018c00000001ef00000005018c00),
([c0,b0,m0,c6,a0,c7,d0],0x100005e00000001ff0005e000005e00),
([c0,d3,f5,c6,a0,c7,d0],0x100002e002e00002e028c0002e00002902e00),
([c0,b0,c5,c6,a0,c7,I1],0x1000018e00000005a0000000018e00),
([c0,b0,c5,c6,a0,c7,I2],0x100005c0005d0000000000005c00),
([c0,b0,c5,c6,a0,c7,b38],0x100001aa0000000000000001aa00),
([c0,b0,c5,i8,a0,c7,n8],0x1018000000000000000000700),
([c0,b0,c5,c6,a0,z5,d0],0x100005900018d00059018d0000000505900),
([c0,b0,c5,c6,a0,z6,d0],0x100003b00019a000019a0003b0001a003b00),
([c0,b0,c5,c6,a0,a0n,d0],0x100001a80001a900001a900002900001a80190),
([c0,b0,c5,c6,a0,F5,e8,d0],0x10000000000000000000000000000),
([d9,c0,d3,b0,c6,a0,c7,d0],0x1000019b00000019b000000000000000000),
([d7,c0,d3,c5,c6,a0,c7,d0],0x1000018f00000018f000000000000000000),
([C7,c0,b0,c5,c6,a0,c7,d0],0x10000000000000000000000000000),
([K8,c0,b0,c5,c6,a0,c7,d0],0x1000028d000000000000000000000000),
([k4,c0,b0,c5,c6,a0,c7,d0],0x100001ae00028e000000003030001ae000505000500),
([k8,c0,b0,c5,c6,a0,c7,d0],0x100001b8000000028f000029030001b8000190190000190),
([b3d,c0,b0,c5,c6,a0,c7,d0],0x10000000000000000000000000000),
([b3g,c0,b0,c5,c6,a0,c7,d0],0x10001ba01b9000000029801ba0002d02f01a000001a01a001b9001a0),
([B4,c0,b0,c5,c6,a0,c7,d0],0x10000000000001ab0000000000000000),
([c0,B0,b0,c5,c6,a0,c7,d0],0x100001d0000001d019d0001d001000000000000),
([c0,k1,b0,c5,c6,a0,c7,d0],0x10000000000028800000000000000000),
([c0,k9,b0,c5,c6,a0,c7,d0],0x100000000000000001000000000000),
([c0,b39,b0,c5,c6,a0,c7,d0],0x10000000000028a00000000000000000),
([c0,b3h,b0,c5,c6,a0,c7,d0],0x100000000000000001000000000000),
([c0,B5,b0,c5,c6,a0,c7,d0],0x10000000000000000000000000000),
([c0,b0,A8,c5,c6,a0,c7,d0],0x100001c0001980001c010001c000001c000000000),
([c0,b0,K7,c5,c6,a0,c7,d0],0x100003d0000003d0102003d000003d0003000000),
([d9,c0,A9,c5,c6,a0,c7,d0],0x100002c0000000000000000000002c000),
([c0,b0,k3,c5,c6,a0,c7,d0],0x100006d000000002006d000006d000000000),
([d7,c0,e3,c5,c6,a0,c7,d0],0x100001f8000000000000000000000000),
([c0,b0,m6,c5,c6,a0,c7,d0],0x10000000289000000000000000000000),
([c0,b0,k5,c5,c6,a0,c7,d0],0x100000000000100000000000000000),
([c0,b0,b3a,c5,c6,a0,c7,d0],0x1000000028b000000000000000000000),
([c0,b0,b3e,c5,c6,a0,c7,d0],0x100000000000100000000000000000),
([c0,b0,b3i,c5,c6,a0,c7,d0],0x10000000000000000000000000000),
([d7,c0,b0,A7,c6,a0,c7,d0],0x10000000000000000000000000000),
([c0,b0,c5,k7,c6,a0,c7,d0],0x100001af000020000001af00000000000000),
([d9,c0,b0,e6,c6,a0,c7,d0],0x100001fb0000000000006000000000000),
([d7,c0,b0,c5,c6,a0,c7,I1],0x10000000000000000000000000000),
([d9,c0,b0,c5,c6,a0,c7,I2],0x100005c000000000000000000000000),
([d7,c0,b0,c5,c6,a0,c7,n8],0x10000000000000000000000000000),
([d9,c0,b0,c5,c6,a0,c7,n8],0x100001fc0000000000000000600000000),
([c0,d3,b0,c5,c6,a0,c7,n8],0x100006800000068000068000000000000003),
([c0,C8,b0,c5,c6,a0,c7,n8],0x10000000000000000000000000000),
([c0,b0,e3,c5,c6,a0,c7,n8],0x100005b0000000101e005b000005b000000000),
([c0,b0,C9,c5,c6,a0,c7,n8],0x10000000000000000000000000000),
([c0,b0,c5,e6,c6,a0,c7,n8],0x1000019c000101e00000019c000000000000060),
([c0,b0,c5,f5,c6,a0,c7,n8],0x100001ad0000001ad000000000000000000),
([c0,b0,c5,c6,a0,E1,c7,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,E6,c7,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,e8,c7,n8],0x10001e0000000000000000000000000),
([c0,b0,c5,c6,a0,F0,c7,d0],0x100100000000000000000000000000),
([c0,d3,c5,c6,a0,e9,c7,d0],0x100000006900690000006900000000030000),
([c0,b0,c5,c6,a0,e9,c7,n8],0x100000000000000000000000030000),
([c0,d3,b0,c6,a0,g9,c7,d0],0x100000006b006b0000006b000000000290000),
([c0,b0,c5,c6,a0,g9,c7,n8],0x100000000000000000000000030000),
([d7,c0,b0,c5,c6,a0,z5,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,z5,d0],0x10000000000000000000000000000),
([d9,c0,b0,c5,c6,a0,z6,d0],0x100003b000000000000000000000000),
([c0,b0,c5,c6,a0,c7,z6,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,a0n,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,B1,c7,v9,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,v9,n8],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,b3b,d0],0x101000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,b3c,d0],0x10000000000000000000000000000),
([c0,d3,c5,c6,a0,c7,w7,d0],0x100000006a06a00000006a0000000000000),
([c0,b0,c5,c6,a0,v9,w7,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,w7,n8],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,b3f,d0],0x10000000000000000000000000000),
([c0,d3,b0,c6,a0,c7,g7,d0],0x100000006c06c00000006c000000002d00000),
([c0,b0,c5,c6,a0,v9,g7,d0],0x1000000000000000000000001a00000),
([c0,b0,c5,c6,a0,c7,g7,n8],0x1000000000000000000000002f00000),
([c0,b0,c5,c6,a0,v9,f7,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,N5,d0],0x10000000000000000000000000000),
([c0,b0,c5,c6,a0,c7,f7,n8],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D7 : List StD := ([
([d7,c0,b0,c5,i8,a0,c7],0x1000000000000000000000),
([d9,c0,b0,c5,i8,a0,c7],0x10000000000000060000000),
([c0,d3,b0,c5,i8,a0,c7],0x1000000400040000000000003),
([c0,d3,b0,C9,c6,a0,c7],0x100000018a00018a000000000000),
([c0,d3,C8,c5,c6,a0,c7],0x1000000189000189000000000000),
([c0,b3o,b0,c5,c6,a0,c7],0x10000000000000000000001),
([c0,b3t,b0,c5,i8,a0,c7],0x1000000000040000000038004058),
([c0,C8,b0,c5,i8,a0,c7],0x1000000000000000000000),
([c0,b3l,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b3m,b0,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,e3,c5,i8,a0,c7],0x100000001800580000400000000),
([c0,C8,e3,c5,c6,a0,c7],0x100000007b0000001db00000000),
([c0,b0,b3v,c5,i8,a0,c7],0x100000000000000400003904f0580),
([c0,b0,C9,c5,i8,a0,c7],0x1000000000000000000000),
([c0,b0,b3k,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,b3n,c5,c6,a0,c7],0x1000000000000000000000),
([c0,b0,c5,e6,i8,a0,c7],0x1000018000004f0000000000060),
([c0,b0,C9,e6,c6,a0,c7],0x100007f000001ea000000000000),
([c0,b0,c5,f5,i8,a0,c7],0x10000004000000000000000),
([c0,b0,c5,a0o,c6,a0,c7],0x10000001eb000000000000000),
([c0,b0,c5,i8,b3u,a0,c7],0x1001800000000000000007000),
([c0,b0,c5,i8,b3w,a0,c7],0x1001800000000000000007000),
([c0,b0,c5,i8,a0,e8,c7],0x101800000000000000000000),
([c0,b0,c5,c6,a0,b3p,c7],0x1000000000000000000000),
([c0,b0,c5,i8,a0,e9,c7],0x10000000000000000030000),
([c0,b0,c5,c6,a0,b3r,c7],0x1000000000000000000000),
([c0,b0,c5,i8,a0,g9,c7],0x10000000000000000030000),
([c0,b0,c5,i8,a0,b3x,c7],0x1018000000000000000070000),
([c0,b0,c5,i8,a0,c7,v9],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,b3q],0x1000000000000000000000),
([c0,b0,c5,i8,a0,c7,w7],0x1000000000000000000000),
([c0,b0,c5,c6,a0,c7,b3s],0x1000000000000000000000),
([c0,b0,c5,i8,a0,c7,g7],0x100000000000000002f00000),
([c0,b0,c5,i8,a0,c7,b3y],0x10000000000000000700000),
([c0,b0,c5,i8,a0,c7,f7],0x1000000000000000000000),
([c0,b0,b3z,c5,a0,c7,d0],0x100000001ec000000000300000),
([c0,b0,D9,c5,a0,c7,n8],0x100000002f00000000000000),
([K8,c0,d3,c6,a0,c7,d0],0x100001ed00000000000000000),
([d9,c0,B0,c6,a0,c7,d0],0x100001e900000000000000000),
([d7,c0,A8,c6,a0,c7,d0],0x100001da00000000000000000),
([c0,e3,A7,c6,a0,c7,d0],0x100001d800000000000000000),
([c0,A9,e6,c6,a0,c7,d0],0x100001de000000000000600000),
([c0,K7,f5,c6,a0,c7,d0],0x1000018b00000018b000000300000),
([c0,b0,c5,K4,a0,c7,n8],0x1000000000000000000000),
([c0,b0,A7,c6,a0,c7,I1],0x1000000000000000000000),
([c0,A9,c5,c6,a0,c7,I2],0x100001dd00000000000000000),
([c0,b0,A8,c6,a0,c7,n8],0x100007c00000000007c0000000),
([c0,B0,c5,c6,a0,c7,n8],0x100007e0000007e00000000000),
([c0,A9,c5,c6,a0,c7,n8],0x100001df000000000000000060),
([c0,b0,A7,c6,a0,c7,n8],0x1000000000000000000000),
([c0,d3,f5,c6,a0,c7,n8],0x10000188000000188000000000003),
([c0,b0,c5,c6,a0,b3j,d0],0x1000000000000000000000),
([c0,d3,c5,c6,a0,z5,d0],0x100007a0000007a00000000000),
([c0,b0,c5,c6,a0,z5,d0],0x1000000000000000000000),
([c0,e3,c5,c6,a0,z5,d0],0x100001d900000000000000000),
([c0,b0,A7,c6,a0,z5,d0],0x1000000000000000000000),
([c0,b0,c5,c6,a0,z5,I1],0x1000000000000000000000),
([c0,b0,c5,c6,a0,z5,n8],0x1000000000000000000000),
([c0,d3,b0,c6,a0,z6,d0],0x100007d0000007d00000000000),
([c0,b0,c5,c6,a0,z6,d0],0x1000000000000000000000),
([c0,A9,c5,c6,a0,z6,d0],0x100001dc00000000000000000),
([c0,b0,e6,c6,a0,z6,d0],0x100001e8000000000000600000),
([c0,b0,c5,c6,a0,z6,I2],0x1000000000000000000000),
([c0,b0,c5,c6,a0,z6,n8],0x10000000000000000000060),
([c0,b0,c5,c6,a0,a0p,d0],0x100001ee00000000000000000),
([c0,b0,c5,c6,a0,b3A,d0],0x1000000000000000000000),
([c0,b0,c5,c6,a0,b3B,d0],0x1000000000000000000000),
([c0,b0,c5,c6,B1,w7,d0],0x1000000000000000000000),
([c0,b0,c5,c6,B1,g7,d0],0x1000000000000000001a0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([c0,b0,b3D,c5,a0,c7],0x1000000000000000),
([c0,b0,c5,b3E,a0,c7],0x1000000000000000),
([c0,b0,A8,i8,a0,c7],0x10000000004000000),
([c0,C8,A8,c6,a0,c7],0x10000000001cb000000),
([c0,b0,b3H,i8,a0,c7],0x1000000000000000),
([c0,b0,b3M,i8,a0,c7],0x1000000000000000),
([c0,B0,c5,i8,a0,c7],0x10000004000000000),
([c0,B0,C9,c6,a0,c7],0x10000001cd000000000),
([c0,b3K,c5,i8,a0,c7],0x1000000000000000),
([c0,b0,b3O,i8,a0,c7],0x1000000000000000),
([c0,b3L,c5,i8,a0,c7],0x1000000000000000),
([c0,b3N,c5,i8,a0,c7],0x1000000000000000),
([c0,A9,c5,i8,a0,c7],0x10000000000000060),
([c0,b0,A7,i8,a0,c7],0x1000000000000000),
([c0,d3,f5,i8,a0,c7],0x100000040000000003),
([c0,d3,a0o,c6,a0,c7],0x10000001ce000000000),
([c0,b0,c5,i8,b3F,c7],0x1000000000000000),
([c0,b0,c5,i8,b3I,c7],0x10000000000000060),
([c0,b0,c5,i8,a0,z5],0x1000000000000000),
([c0,b0,c5,i8,a0,z6],0x10000000000000060),
([c0,b0,c5,i8,a0,b3G],0x100000000004000004),
([c0,b0,c5,i8,a0,b3J],0x10000000000400004f0),
([c0,b3C,c6,a0,c7,d0],0x100001c900000000000),
([c0,A8,c6,a0,z5,d0],0x100001ca00000000000),
([c0,B0,c6,a0,z6,d0],0x100001cc00000000000),
([c0,d3,c6,a0,a0p,d0],0x100001cf00000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D5 : List StD := []
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := by intro s h; cases h
theorem b13_C6x0:lv false b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
theorem b13_C6x1:lv false b13_T b13_t 5 b13_D5 b13_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN false b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  · exact b13_C6x1
  ))
theorem b13_C7x0:lv false b13_T b13_t 6 b13_D6 b13_D7 0:=lF (by decide +kernel)
theorem b13_C7x1:lv false b13_T b13_t 6 b13_D6 b13_D7 1:=lF (by decide +kernel)
theorem b13_C7x2:lv false b13_T b13_t 6 b13_D6 b13_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN false b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  · exact b13_C7x1
  · exact b13_C7x2
  ))
theorem b13_C8x0:lv false b13_T b13_t 7 b13_D7 b13_D8 0:=lF (by decide +kernel)
theorem b13_C8x1:lv false b13_T b13_t 7 b13_D7 b13_D8 1:=lF (by decide +kernel)
theorem b13_C8x2:lv false b13_T b13_t 7 b13_D7 b13_D8 2:=lF (by decide +kernel)
theorem b13_C8x3:lv false b13_T b13_t 7 b13_D7 b13_D8 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I8 : LevelN false b13_T 8 b13_D8 := levelStep b13_B b13_W b13_I7 (chunks 24 b13_D8 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C8x0
  · exact b13_C8x1
  · exact b13_C8x2
  · exact b13_C8x3
  ))
theorem b13_C9x0:lv false b13_T b13_t 8 b13_D8 b13_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I9 : LevelN false b13_T 9 b13_D9 := levelStep b13_B b13_W b13_I8 (chunks 24 b13_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C9x0
  ))
theorem b13_C10x0:lv false b13_T b13_t 9 b13_D9 b13_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I10 : LevelN false b13_T 10 b13_D10 := levelStep b13_B b13_W b13_I9 (chunks 24 b13_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C10x0
  ))
theorem b13_L : LowN false b13_R b13_T 11 := lowSearch b13_B b13_I10 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b13_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b13_T
theorem graph_proper : proper graph := (baseOK_ok b13_B).prop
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
  have b := baseOK_ok b13_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b13_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b13_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (312259094635040823708926979771692918784 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [10, 16]⟩]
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
  exact excludes b13_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 11 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 10 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b4_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.L_meta_115026

theorem PEqualNP.Outside.L_meta_115026 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259094635040823708926979771692918784 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259094635040823708926979771692918784 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro t ⟨C, hfan, hsize, heval⟩
  have hb := PEqualNP.Outside.L_meta_115026.lower C.gates C.output hfan heval
  have hsz : C.size = C.gates.length := rfl
  refine ⟨⟨PEqualNP.Outside.L_meta_115026.wg, 17⟩, ?_, ?_, fun x => PEqualNP.Outside.L_meta_115026.weval x⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_115026.wg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hw : PEqualNP.CircuitLowerBounds.Circuit.size ⟨PEqualNP.Outside.L_meta_115026.wg, 17⟩ = 11 := rfl
    omega
