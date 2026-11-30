import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105116__k12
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
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x (Nat.mul ih 3)) l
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
  bif Nat.blt i 188 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 193 then (match t.seps[i-188]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 209 then (match t.kws[i-193]? with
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
  | i::l,c => bif Nat.blt i 188 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 193 then (match t.seps[i-188]? with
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
    cases h1 : Nat.blt i 188
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 193
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-188]? with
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
      cases h1 : Nat.blt i 188
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 193
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 209
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-193]? with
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
          cases hg : t.seps[i-188]? with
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
    (fun i _ ih c => bi (Nat.blt i 188)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 193)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 188))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 188)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 193)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 188))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 188 = i - 188 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-188]? <;> rfl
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
  bi (Nat.blt i 209) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 209
  · have g : ¬ i < 209 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 188 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 193 = false := by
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

def c6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c5:=0xcccccccccccccccccccccccccccccccc
def c0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def e6:=oA c5 c6
def e0:=oO c5 c6
def d0:=oA c0 c6
def m0:=oO c0 c6
def A7:=oO c0 c5
def g4:=oA a0 c6
def g5:=oO a0 c6
def k7:=oA a0 c5
def f9:=oO a0 c5
def j6:=oD a0 c5
def C5:=oD c5 a0
def d5:=oA a0 c0
def m5:=oO a0 c0
def e7:=oA b0 c6
def f2:=oO b0 c6
def p4:=oD b0 c6
def c9:=oO b0 c5
def j5:=oD b0 c5
def l4:=oA b0 c0
def i5:=oO b0 c0
def m6:=oD b0 c0
def g7:=oA b0 a0
def d4:=oO b0 a0
def i6:=oD b0 a0
def f7:=oD a0 b0
def l0:=oO c7 c6
def C6:=oA c7 c5
def e4:=oO c7 c5
def q2:=oD c5 c7
def f4:=oO c7 c0
def q3:=oD c0 c7
def C7:=oA c7 a0
def h9:=oO c7 a0
def q5:=oD c7 a0
def q4:=oD a0 c7
def e8:=oO c7 b0
def q6:=oD c7 b0
def f6:=oA c8 c6
def g9:=oO c8 c6
def d2:=oO c8 c5
def m9:=oD c8 c5
def d6:=oA c8 c0
def e3:=oA c8 a0
def i0:=oO c8 a0
def A9:=oD a0 c8
def i7:=oA c8 b0
def d1:=oO c8 b0
def i8:=oD c8 b0
def k5:=oD b0 c8
def d7:=oO c8 c7
def C8:=oO e6 a0
def C9:=oO e6 c7
def j1:=oA e0 c0
def r6:=oA e0 a0
def v1:=oA e0 b0
def v2:=oO e0 b0
def v3:=oD e0 b0
def v4:=oD b0 e0
def n4:=oA e0 c8
def f8:=oO d0 c5
def n5:=oO d0 a0
def i3:=oO d0 b0
def e9:=oO d0 c8
def v5:=oA m0 b0
def v6:=oO m0 b0
def v7:=oD m0 b0
def v8:=oD b0 m0
def n6:=oO g4 c5
def n7:=oO g4 b0
def D9:=oO g4 c7
def r7:=oO g4 c8
def d9:=oA g5 c0
def n8:=oA g5 c8
def j0:=oO k7 b0
def k8:=oO k7 c7
def s0:=oA f9 c0
def w3:=oA f9 b0
def p6:=oO f9 b0
def w4:=oD f9 b0
def w5:=oD b0 f9
def s1:=oA f9 c8
def E7:=oO f9 c8
def s3:=oA f9 A7
def h7:=oO d5 b0
def E9:=oA d5 c8
def j3:=oO d5 c8
def x2:=oA m5 b0
def x3:=oO m5 b0
def x4:=oD m5 b0
def x5:=oD b0 m5
def e5:=oO e7 c5
def j2:=oO e7 a0
def l5:=oO e7 c8
def s2:=oO e7 e6
def G8:=oO e7 d5
def v9:=oD f2 c5
def E0:=oA f2 c0
def w0:=oD f2 c0
def E1:=oA f2 a0
def p5:=oD f2 a0
def E2:=oA f2 c8
def t0:=oO f2 c8
def w1:=oO p4 c5
def w2:=oO p4 c0
def w6:=oD c9 c6
def o0:=oA c9 c0
def m7:=oD c9 c0
def l7:=oA c9 a0
def w7:=oD c9 a0
def o5:=oO c9 c7
def h8:=oA c9 c8
def g0:=oO c9 c8
def B0:=oD c9 c8
def B1:=oD c8 c9
def t8:=oO c9 d0
def s4:=oA c9 A7
def k4:=oA c9 f9
def y0:=oD c9 j6
def I2:=oO c9 d5
def w8:=oO j5 c6
def w9:=oO j5 a0
def B2:=oD a0 j5
def B3:=oO j5 c8
def B4:=oD c8 j5
def p8:=oO j5 j6
def s5:=oO l4 c8
def k9:=oO l4 d5
def x6:=oD i5 c6
def m8:=oD i5 c5
def x7:=oD i5 a0
def A8:=oA i5 m5
def x8:=oO m6 c6
def x9:=oO m6 a0
def D6:=oD c5 g7
def D7:=oD c0 g7
def n0:=oO g7 c8
def B6:=oD c8 g7
def p7:=oD d4 c6
def D8:=oA d4 c5
def p9:=oD d4 c0
def s8:=oA d4 c8
def F2:=oO d4 c8
def y1:=oO i6 c0
def D0:=oO f7 c7
def E3:=oA l0 a0
def E4:=oA l0 c8
def q9:=oO C6 k7
def j8:=oO e4 c8
def D2:=oO q2 C5
def D1:=oD c6 C7
def q7:=oO C7 b0
def q8:=oA h9 c6
def D3:=oD h9 b0
def F0:=oA h9 c8
def D5:=oD h9 e6
def D4:=oO q5 b0
def k0:=oO e8 c8
def r8:=oO f6 c5
def l6:=oO f6 b0
def n9:=oO f6 c7
def E6:=oO f6 e6
def H7:=oO f6 d5
def d8:=oO f6 e7
def H4:=oO f6 c9
def H5:=oO f6 e4
def H6:=oO f6 e8
def r9:=oA g9 c0
def E5:=oA g9 a0
def s6:=oA g9 m0
def l8:=oA g9 g5
def F1:=oA g9 f2
def g6:=oA d2 c0
def j9:=oA d2 a0
def E8:=oA d2 b0
def B5:=oD d2 b0
def t9:=oO d2 d0
def j4:=oA d2 A7
def l9:=oA d2 f9
def J2:=oO d2 d5
def u7:=oO d2 e7
def f5:=oA d2 c9
def C3:=oD d2 j5
def J3:=oO d2 l4
def J5:=oO d2 g7
def J6:=oA d2 d4
def I8:=oO d2 e8
def q0:=oO m9 b0
def C2:=oD c9 m9
def C1:=oO m9 j5
def s7:=oO d6 a0
def i4:=oO d6 b0
def d3:=oO d6 c7
def G2:=oA d6 g5
def s9:=oO d6 d5
def G9:=oO d6 e7
def I4:=oO d6 c9
def k1:=oO d6 l4
def L2:=oO d6 g7
def K6:=oO d6 l0
def K7:=oO d6 e4
def K9:=oO d6 h9
def L1:=oO d6 e8
def g8:=oO e3 b0
def o6:=oO e3 c7
def o9:=oO e3 d0
def H0:=oO e3 e7
def I6:=oO e3 c9
def K4:=oO e3 l4
def k6:=oO e3 g7
def J1:=oO e3 e4
def t7:=oO e3 C7
def M1:=oO e3 e8
def I7:=oA i0 c9
def o8:=oA i0 d4
def B7:=oO A9 b0
def B9:=oO A9 f7
def B8:=oD c0 i7
def j7:=oO i7 c7
def G0:=oO i7 d0
def K2:=oO i7 d5
def C0:=oD d1 c6
def F7:=oA d1 e0
def u3:=oA d1 d0
def u2:=oO d1 d0
def G4:=oA d1 g5
def J8:=oO d1 d5
def q1:=oD d1 i7
def F3:=oA d7 c6
def J0:=oA d7 c9
def F4:=oO j1 b0
def F5:=oO j1 c8
def u6:=oA j1 c9
def H3:=oA j1 d2
def G5:=oA r6 c9
def y2:=oO v1 c0
def y3:=oO v1 a0
def y4:=oD v2 c0
def y5:=oD v2 a0
def F6:=oA v2 d1
def F8:=oA n4 A7
def N0:=oO n4 e7
def G6:=oA n4 c9
def F9:=oA n5 c8
def u4:=oO i3 d5
def H8:=oO i3 d6
def u5:=oO e9 d5
def H1:=oO e9 l4
def y6:=oO v5 c5
def y7:=oO v5 a0
def y8:=oD v6 c5
def y9:=oD v6 a0
def G1:=oA r7 c0
def L9:=oA d9 g9
def G3:=oO n8 b0
def N6:=oO n8 e7
def r0:=oD j0 c0
def r5:=oA j0 f4
def J7:=oO j0 e3
def H9:=oO s0 b0
def I0:=oO s0 c8
def z2:=oO w3 c6
def z3:=oO w3 c0
def z4:=oD p6 c6
def z5:=oD p6 c0
def L4:=oA p6 A7
def L6:=oA p6 d2
def I9:=oA p6 i0
def I1:=oA p6 d1
def N3:=oO s1 d0
def M2:=oA E7 A7
def J9:=oA s3 d2
def M3:=oO h7 d6
def u8:=oA h7 d1
def K0:=oO E9 c7
def M0:=oO E9 l4
def K8:=oO E9 C7
def K1:=oA j3 c5
def L5:=oO j3 l4
def z9:=oO x2 c6
def A0:=oO x2 c5
def A1:=oD x3 c6
def A2:=oD x3 c5
def G7:=oA l5 c0
def k2:=oO s2 f6
def M4:=oA E0 g9
def z0:=oD w1 c0
def z1:=oD w2 c5
def I3:=oO o0 c8
def u9:=oA o0 d2
def f3:=oO o0 d6
def A5:=oD m7 j6
def I5:=oO l7 c8
def M5:=oA l7 d2
def i9:=oA o5 d7
def C4:=oD c0 h8
def N4:=oO h8 d0
def O3:=oA g0 d0
def M6:=oA g0 A7
def J4:=oA g0 i5
def N1:=oA t8 d1
def z6:=oD w8 a0
def z8:=oD w9 c6
def K3:=oA s5 c6
def M8:=oO k9 d6
def A3:=oD x8 a0
def A4:=oD x9 c6
def L3:=oA n0 c0
def N5:=oO s8 d0
def M7:=oA F2 c6
def A6:=oD y1 c5
def H2:=oO E4 b0
def k3:=oA j8 a0
def M9:=oO q7 e3
def O8:=oO q7 E9
def L7:=oO F0 c5
def L8:=oO F0 b0
def p3:=oA k0 c6
def p0:=oA d8 i5
def v0:=oA u7 c0
def O2:=oA I8 c0
def K5:=oA d3 c6
def L0:=oA d3 b0
def O5:=oA d3 d4
def N7:=oO G2 c5
def N8:=oO G2 b0
def N9:=oO G2 c7
def O6:=oA K6 g5
def O9:=oA K6 f2
def O4:=oA K7 a0
def O7:=oA K7 f9
def P0:=oA K7 c9
def P1:=oA K9 d4
def P2:=oA L1 c6
def O1:=oO u3 d3
def N2:=oO F8 c7
def O0:=oO G6 c7
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([c6,c5,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xffeefac0ffeefac0ffeefac0ffeefac0
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x3030303,4,[0, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x3030303,4,[0, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x52e0000052e0000052e0000052e00000000000000000000000000000000000011043a0011043a0011043a0011043a0000000000000000000000000000000000010052c0010052c0010052c0010052c000000000000000000000000000000000004410c0004410c0004410c0004410c00000000000000000000000000000000000220a4000220a4000220a4000220a40))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x1001000100000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D4 : List StD := []
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := by intro s h; cases h
theorem b1_C5x0:lv true b1_T b1_t 4 b1_D4 b1_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 24 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_L : LowN true b1_R b1_T 6 := lowSearch b1_B b1_I5 (by decide +kernel)
def b2_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D3 : List StD := ([
([c6,c5,c0,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D2 : List StD := []
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := by intro s h; cases h
theorem b2_C3x0:lv true b2_T b2_t 2 b2_D2 b2_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 24 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_L : LowN true b2_R b2_T 4 := lowSearch b2_B b2_I3 (by decide +kernel)
def b3_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D4 : List StD := ([
([c6,c5,c0,a0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xf880f880f880f880f880f880f880f880
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([c6,c5,c0,a0],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
theorem b4_C4x0:lv true b4_T b4_t 3 b4_D3 b4_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 24 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
theorem b4_L : LowN true b4_R b4_T 5 := lowSearch b4_B b4_I4 (by decide +kernel)
def b5_T : Nat := 0xfffcfefcfff08800fffcfefcfff08800
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20),(5,2,34)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa,6,[1, 2, 4, 3, 5]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xcccccccc,4,[0, 2, 4, 3]) := mkSlice (w:=2) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xf000f000f000f00,5,[0, 1, 5, 4]) := mkSlice (w:=8) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xf0f00000f0f,5,[0, 3, 1, 5]) := mkSlice (w:=0) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1, 2, 4, 3, 5]),(0xcccccccc,4,[0, 2, 4, 3]),(0xf000f000f000f00,5,[0, 1, 5, 4]),(0xf0f00000f0f,5,[0, 3, 1, 5])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0xc76fc00000000000c76fc00000000000000000000000000000000000000000100000c77f000000100000c77f0000000000000000000000000000000000000030002000f708800030002000f708800000000000000000000000000000000000030103000f008000030103000f0080000000000000000000000000000000000000c040c00308800000c040c003088000000000000000000000000000000000000040204001088000004020400108800))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [1,0,2,3]
noncomputable def b5_D7 : List StD := ([
([c6,c5,c0,a0,b0,c7],0x103010101010104030101020230210202)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D6 : List StD := []
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := by intro s h; cases h
theorem b5_C7x0:lv true b5_T b5_t 6 b5_D6 b5_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  ))
theorem b5_L : LowN true b5_R b5_T 8 := lowSearch b5_B b5_I7 (by decide +kernel)
def b6_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fa000002fa000002fa000002fa0000000000000000000000000000000000000402fc000402fc000402fc000402fc000000000000000000000000000000000010503c0010503c0010503c0010503c000000000000000000000000000000000004100c0004100c0004100c0004100c0000000000000000000000000000000000020a0400020a0400020a0400020a0400))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D4 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
theorem b6_C4x0:lv true b6_T b6_t 3 b6_D3 b6_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 24 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfffeeac0fffeeac0fffeeac0fffeeac0
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x550055,4,[1, 2, 4]) := mkSlice (w:=0) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0x3030303,4,[0, 3, 4]) := mkSlice (w:=0) b7_B b0_B b0_L (by decide +kernel)
def b7_Z : List SliceD := [(0x550055,4,[1, 2, 4]),(0x3030303,4,[0, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,15),(0,14),(0,12)],0x1152e0001152e0001152e0001152e00000000000000000000000000000000000454ec000454ec000454ec000454ec000000000000000000000000000000000008a9e80008a9e80008a9e80008a9e800000000000000000000000000000000000153e0000153e0000153e0000153e00000000000000000000000000000000000001142a0001142a0001142a0001142a0000000000000000000000000000000000001042c0001042c0001042c0001042c000000000000000000000000000000000000440c0000440c0000440c0000440c00000000000000000000000000000000000022a4000022a4000022a4000022a40))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,209]
def b7_P : List Nat := []
noncomputable def b7_D7 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([i6,c6,c5,c0,a0,b0],0x1000000000000000),
([m6,c6,c5,c0,a0,b0],0x1000000000000000),
([j5,c6,c5,c0,a0,b0],0x1000000000000000),
([p4,c6,c5,c0,a0,b0],0x1000000000000000),
([c6,c5,e0,c0,a0,b0],0x1000000000000000),
([c6,c5,c0,m0,a0,b0],0x1000000000000000),
([c6,c5,c0,a0,f9,b0],0x1000000000000000),
([c6,c5,c0,a0,m5,b0],0x1000000000000000),
([c6,c5,c0,a0,b0,f2],0x1000000000000000),
([c6,c5,c0,a0,b0,c9],0x1000000000000000),
([c6,c5,c0,a0,b0,i5],0x1000000000000000),
([c6,c5,c0,a0,b0,d4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([p5,c6,c5,c0,b0],0x10000000000),
([m7,c6,c5,a0,b0],0x10000000000),
([m8,c6,c0,a0,b0],0x10000000000),
([p7,c5,c0,a0,b0],0x10000000000),
([v3,c6,c5,c0,a0,b0],0x1000000000000000),
([v7,c6,c5,c0,a0,b0],0x1000000000000000),
([w4,c6,c5,c0,a0,b0],0x1000000000000000),
([x4,c6,c5,c0,a0,b0],0x1000000000000000),
([x5,c6,c5,c0,a0,b0],0x1000000000000000),
([w5,c6,c5,c0,a0,b0],0x1000000000000000),
([w7,c6,c5,c0,a0,b0],0x1000000000000000),
([x7,c6,c5,c0,a0,b0],0x1000000000000000),
([v8,c6,c5,c0,a0,b0],0x1000000000000000),
([w0,c6,c5,c0,a0,b0],0x1000000000000000),
([p9,c6,c5,c0,a0,b0],0x1000000000000000),
([v4,c6,c5,c0,a0,b0],0x1000000000000000),
([v9,c6,c5,c0,a0,b0],0x1000000000000000),
([p8,c6,c5,c0,a0,b0],0x1000000000000000),
([p5,c6,c5,c0,b0,f2],0x1000000000000000),
([i6,c6,c5,c0,b0,d4],0x1000000000000000),
([w6,c6,c5,c0,a0,b0],0x1000000000000000),
([x6,c6,c5,c0,a0,b0],0x1000000000000000),
([c6,x8,c5,c0,a0,b0],0x1000000000000000),
([c6,w8,c5,c0,a0,b0],0x1000000000000000),
([c6,c5,y0,c0,a0,b0],0x1000000000000000),
([c6,c5,w1,c0,a0,b0],0x1000000000000000),
([m7,c6,c5,a0,b0,c9],0x1000000000000000),
([m6,c6,c5,a0,b0,i5],0x1000000000000000),
([c6,c5,v1,c0,a0,b0],0x1000000000000000),
([c6,c5,c0,y1,a0,b0],0x1000000000000000),
([c6,c5,c0,w2,a0,b0],0x1000000000000000),
([j5,c6,c0,a0,b0,c9],0x1000000000000000),
([m8,c6,c0,a0,b0,i5],0x1000000000000000),
([c6,c5,c0,v5,a0,b0],0x1000000000000000),
([p4,c5,c0,a0,b0,f2],0x1000000000000000),
([p7,c5,c0,a0,b0,d4],0x1000000000000000),
([c6,c5,c0,a0,x9,b0],0x1000000000000000),
([c6,c5,c0,a0,w9,b0],0x1000000000000000),
([c6,c5,c0,a0,w3,b0],0x1000000000000000),
([c6,c5,c0,a0,x2,b0],0x1000000000000000),
([c6,c5,c0,a0,b0,v2],0x1000000000000000),
([c6,c5,c0,a0,b0,v6],0x1000000000000000),
([c6,c5,c0,a0,b0,p6],0x1000000000000000),
([c6,c5,c0,a0,b0,x3],0x1000000000000000),
([c6,c5,c0,f9,b0,d4],0x1000000000000000),
([c6,c5,c0,m5,b0,d4],0x1000000000000000),
([c6,c5,m0,a0,b0,i5],0x1000000000000000),
([c6,e0,c0,a0,b0,c9],0x1000000000000000),
([c5,e0,c0,a0,b0,f2],0x1000000000000000),
([c6,c5,a0,m5,b0,i5],0x1000000000000000),
([c5,c0,m0,a0,b0,f2],0x1000000000000000),
([c6,c0,a0,f9,b0,c9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([A3,c6,c5,c0,b0],0x10000000000),
([z6,c6,c5,c0,b0],0x10000000000),
([y5,c6,c5,c0,b0],0x10000000000),
([y9,c6,c5,c0,b0],0x10000000000),
([A5,c6,c5,a0,b0],0x10000000000),
([z0,c6,c5,a0,b0],0x10000000000),
([y4,c6,c5,a0,b0],0x10000000000),
([z5,c6,c5,a0,b0],0x10000000000),
([A6,c6,c0,a0,b0],0x10000000000),
([z1,c6,c0,a0,b0],0x10000000000),
([y8,c6,c0,a0,b0],0x10000000000),
([A2,c6,c0,a0,b0],0x10000000000),
([A4,c5,c0,a0,b0],0x10000000000),
([z8,c5,c0,a0,b0],0x10000000000),
([z4,c5,c0,a0,b0],0x10000000000),
([A1,c5,c0,a0,b0],0x10000000000),
([c6,c5,c0,y3,b0],0x10000000000),
([c6,c5,c0,y7,b0],0x10000000000),
([c6,c5,y2,a0,b0],0x10000000000),
([c6,c5,a0,z3,b0],0x10000000000),
([c6,c0,y6,a0,b0],0x10000000000),
([c6,c0,a0,A0,b0],0x10000000000),
([c5,c0,a0,z2,b0],0x10000000000),
([c5,c0,a0,z9,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
theorem b7_C5x1:lv true b7_T b7_t 4 b7_D4 b7_D5 1:=lF (by decide +kernel)
theorem b7_C5x2:lv true b7_T b7_t 4 b7_D4 b7_D5 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  · exact b7_C5x1
  · exact b7_C5x2
  ))
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
theorem b7_C7x0:lv true b7_T b7_t 6 b7_D6 b7_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 24 b7_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  ))
theorem b7_L : LowN true b7_R b7_T 8 := lowSearch b7_B b7_I7 (by decide +kernel)
def b8_T : Nat := 0xffffffeefefafc00ffffffeefefafc00
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17),(5,1,33)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5]) := mkSlice (w:=0) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x10503ee00000000010503ee00000000000000000000000000000000000000000011010402fa00000011010402fa000000000000000000000000000000000000000011000402fc00000011000402fc00000000000000000000000000000000000000010010503c000000010010503c00000000000000000000000000000000000000004404100c000000004404100c000000000000000000000000000000000000000022020a040000000022020a0400))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D8 : List StD := ([
([c6,c5,c0,a0,b0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D7 : List StD := []
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := by intro s h; cases h
theorem b8_C8x0:lv true b8_T b8_t 7 b8_D7 b8_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN true b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 24 b8_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  ))
theorem b8_L : LowN true b8_R b8_T 9 := lowSearch b8_B b8_I8 (by decide +kernel)
def b9_T : Nat := 0xfffefff0eac00000fffefff0eac00000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,4,36)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) b9_B b7_B b7_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffff0000ffff0000,8,[0, 1, 2, 3, 5])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x153efff000000000153efff00000000000000000000000000000000000000000000e1530eac00000000e1530eac000000000000000000000000000000000000001000f102ac0000001000f102ac0000000000000000000000000000000000000001000f042c00000001000f042c00000000000000000000000000000000000000004003040c000000004003040c0000000000000000000000000000000000000000200102a400000000200102a400000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D8 : List StD := ([
([c6,c5,c0,a0,b0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D7 : List StD := []
theorem b9_I7 : LevelN true b9_T 7 b9_D7 := by intro s h; cases h
theorem b9_C8x0:lv true b9_T b9_t 7 b9_D7 b9_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I8 : LevelN true b9_T 8 b9_D8 := levelStep b9_B b9_W b9_I7 (chunks 24 b9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C8x0
  ))
theorem b9_L : LowN true b9_R b9_T 9 := lowSearch b9_B b9_I8 (by decide +kernel)
def b10_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
def b10_Z : List SliceD := []
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  intro s h; cases h
def b10_C : List (Nat × List (Nat × Nat × Nat)) := []
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x53f0000053f0000053f0000053f00000000000000000000000000000000000000053a0000053a0000053a0000053a0000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a40))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := []
noncomputable def b10_D4 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
theorem b10_C4x0:lv true b10_T b10_t 3 b10_D3 b10_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 24 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_L : LowN true b10_R b10_T 5 := lowSearch b10_B b10_I4 (by decide +kernel)
def b11_T : Nat := 0xfffceac0fffceac0fffceac0fffceac0
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaaaaaa,5,[1, 2, 4, 3]) := mkSlice (w:=1) b11_B b3_B b3_L (by decide +kernel)
theorem b11_S1 : SliceN true b11_R b11_T (0x33333333,4,[0, 2, 4, 3]) := mkSlice (w:=0) b11_B b2_B b2_L (by decide +kernel)
theorem b11_S2 : SliceN true b11_R b11_T (0xf0f0f0f,4,[0, 1, 4, 3]) := mkSlice (w:=0) b11_B b2_B b2_L (by decide +kernel)
theorem b11_S3 : SliceN true b11_R b11_T (0x550055,4,[1, 2, 4]) := mkSlice (w:=0) b11_B b0_B b0_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 4, 3]),(0x33333333,4,[0, 2, 4, 3]),(0xf0f0f0f,4,[0, 1, 4, 3]),(0x550055,4,[1, 2, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x153c0000153c0000153c0000153c00000000000000000000000000000000000003142a0003142a0003142a0003142a0000000000000000000000000000000000003042c0003042c0003042c0003042c000000000000000000000000000000000000c40c0000c40c0000c40c0000c40c00000000000000000000000000000000000042a4000042a4000042a4000042a40))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,209]
def b11_P : List Nat := []
noncomputable def b11_D6 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D5 : List StD := ([
([m6,c6,c5,c0,a0,b0],0x1000000000000000),
([j5,c6,c5,c0,a0,b0],0x1000000000000000),
([c6,c5,c0,A7,a0,b0],0x1000000000000000),
([c6,c5,c0,a0,b0,c9],0x1000000000000000),
([c6,c5,c0,a0,b0,i5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D4 : List StD := ([
([m7,c6,c5,a0,b0],0x10000000000),
([m8,c6,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_C5x0:lv true b11_T b11_t 4 b11_D4 b11_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 24 b11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  ))
theorem b11_C6x0:lv true b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_L : LowN true b11_R b11_T 7 := lowSearch b11_B b11_I6 (by decide +kernel)
def b12_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xf0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) b12_B b2_B b2_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b12_B b0_B b0_L (by decide +kernel)
def b12_Z : List SliceD := [(0xf0f0f0f,4,[0, 1, 3, 4]),(0x11111111,4,[2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa0000000000000000000000000000000000000502fc000502fc000502fc000502fc000000000000000000000000000000000000503c0000503c0000503c0000503c000000000000000000000000000000000000100c0000100c0000100c0000100c0000000000000000000000000000000000000a0400000a0400000a0400000a0400))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [1,0]
noncomputable def b12_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x10000101020101020)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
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
def b13_T : Nat := 0xfeeef800feeef800feeef800feeef800
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xff00ff00,5,[0, 1, 4, 2]) := mkSlice (w:=8) b13_B b3_B b3_L (by decide +kernel)
def b13_Z : List SliceD := [(0xff00ff00,5,[0, 1, 4, 2])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x6ee000006ee000006ee000006ee0000000000000000000000000000000000001006f8001006f8001006f8001006f800000000000000000000000000000000001000780010007800100078001000780000000000000000000000000000000000044418000444180004441800044418000000000000000000000000000000000002220800022208000222080002220800))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x100010000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D4 : List StD := []
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := by intro s h; cases h
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
theorem b13_L : LowN true b13_R b13_T 6 := lowSearch b13_B b13_I5 (by decide +kernel)
def b14_T : Nat := 0xfffcf800fffcf800fffcf800fffcf800
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b14_B b0_B b0_L (by decide +kernel)
theorem b14_S1 : SliceN true b14_R b14_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b14_B b0_B b0_L (by decide +kernel)
theorem b14_S2 : SliceN true b14_R b14_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0x11111111,4,[2, 3, 4]),(0x22222222,4,[2, 3, 4]),(0xa0a0a0a,4,[1, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc0000000000000000000000000000000000000304f8000304f8000304f8000304f800000000000000000000000000000000000030780000307800003078000030780000000000000000000000000000000000000c1800000c1800000c1800000c18000000000000000000000000000000000000040800000408000004080000040800))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,209]
def b14_P : List Nat := []
noncomputable def b14_D6 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D5 : List StD := ([
([f7,c6,c5,c0,a0,b0],0x1000000000000000),
([i6,c6,c5,c0,a0,b0],0x1000000000000000),
([c6,c5,c0,g7,a0,b0],0x1000000000000000),
([c6,c5,c0,a0,b0,d4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D4 : List StD := ([
([f7,i6,c6,c5,c0],0x10000000000),
([p9,c6,c5,a0,b0],0x10000000000),
([p8,c6,c0,a0,b0],0x10000000000),
([c6,c5,a0,A8,b0],0x10000000000),
([c6,c0,a0,k4,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
theorem b14_C4x0:lv true b14_T b14_t 3 b14_D3 b14_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 24 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_C5x0:lv true b14_T b14_t 4 b14_D4 b14_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 24 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_C6x0:lv true b14_T b14_t 5 b14_D5 b14_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 24 b14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  ))
theorem b14_L : LowN true b14_R b14_T 7 := lowSearch b14_B b14_I6 (by decide +kernel)
def b15_T : Nat := 0xffeac000ffeac000ffeac000ffeac000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b4_B b4_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fea00003fea00003fea00003fea000000000000000000000000000000000000152ac000152ac000152ac000152ac000000000000000000000000000000000000142c0000142c0000142c0000142c000000000000000000000000000000000000040c0000040c0000040c0000040c00000000000000000000000000000000000002a4000002a4000002a4000002a4000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x10000001010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D4 : List StD := []
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := by intro s h; cases h
theorem b15_C5x0:lv true b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN true b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b16_B b3_B b3_L (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000037c0000037c0000037c0000037c0000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c800000000000000000000000000000000000000480000004800000048000000480))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := [0]
noncomputable def b16_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D4 : List StD := []
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := by intro s h; cases h
theorem b16_C5x0:lv true b16_T b16_t 4 b16_D4 b16_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 24 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_L : LowN true b16_R b16_T 6 := lowSearch b16_B b16_I5 (by decide +kernel)
def b17_T : Nat := 0xfff08800fff08800fff08800fff08800
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b17_B b2_B b2_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x77f0000077f0000077f0000077f00000000000000000000000000000000000000f7088000f7088000f7088000f7088000000000000000000000000000000000000f0080000f0080000f0080000f0080000000000000000000000000000000000003088000030880000308800003088000000000000000000000000000000000000108800001088000010880000108800))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D4 : List StD := ([
([c6,c5,c0,a0,b0],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D3 : List StD := []
theorem b17_I3 : LevelN true b17_T 3 b17_D3 := by intro s h; cases h
theorem b17_C4x0:lv true b17_T b17_t 3 b17_D3 b17_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := levelStep b17_B b17_W b17_I3 (chunks 24 b17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C4x0
  ))
theorem b17_L : LowN true b17_R b17_T 5 := lowSearch b17_B b17_I4 (by decide +kernel)
def b18_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
def b18_Z : List SliceD := []
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  intro s h; cases h
def b18_C : List (Nat × List (Nat × Nat × Nat)) := []
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xf4c00000f4c00000f4c00000f4c000000000000000000000000000000000000330c7000330c7000330c7000330c7000000000000000000000000000000000000300f0800300f0800300f0800300f0800000000000000000000000000000000000cc308000cc308000cc308000cc30800000000000000000000000000000000000441080004410800044108000441080))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := []
noncomputable def b18_D4 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D3 : List StD := []
theorem b18_I3 : LevelN true b18_T 3 b18_D3 := by intro s h; cases h
theorem b18_C4x0:lv true b18_T b18_t 3 b18_D3 b18_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := levelStep b18_B b18_W b18_I3 (chunks 24 b18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C4x0
  ))
theorem b18_L : LowN true b18_R b18_T 5 := lowSearch b18_B b18_I4 (by decide +kernel)
def b19_T : Nat := 0xffffffecfffffcecffffff00e0a0c000
def b19_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40),(6,2,66)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0x55555555555555555555555555555555,8,[2, 1, 4, 3, 5, 6]) := mkSlice (w:=0) b19_B b5_B b5_L (by decide +kernel)
theorem b19_S1 : SliceN true b19_R b19_T (0x5050505050505050505050505050505,5,[1, 3, 4, 5, 6]) := mkSlice (w:=0) b19_B b6_B b6_L (by decide +kernel)
theorem b19_S2 : SliceN true b19_R b19_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 5, 3, 4, 6]) := mkSlice (w:=4) b19_B b8_B b8_L (by decide +kernel)
theorem b19_S3 : SliceN true b19_R b19_T (0xffffffff00000000ffffffff,9,[0, 3, 1, 4, 2, 6]) := mkSlice (w:=0) b19_B b9_B b9_L (by decide +kernel)
theorem b19_S4 : SliceN true b19_R b19_T (0x44444444444444444444444444444444,5,[2, 4, 5, 3, 6]) := mkSlice (w:=2) b19_B b10_B b10_L (by decide +kernel)
theorem b19_S5 : SliceN true b19_R b19_T (0x22222222222222222222222222222222,7,[3, 2, 6, 5, 4]) := mkSlice (w:=1) b19_B b11_B b11_L (by decide +kernel)
theorem b19_S6 : SliceN true b19_R b19_T (0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 5, 2, 4, 6]) := mkSlice (w:=1) b19_B b12_B b12_L (by decide +kernel)
theorem b19_S7 : SliceN true b19_R b19_T (0xaaaa0000aaaa0000aaaa0000aaaa,6,[1, 2, 5, 3, 6]) := mkSlice (w:=1) b19_B b13_B b13_L (by decide +kernel)
theorem b19_S8 : SliceN true b19_R b19_T (0xaaaaaaaa00000000aaaaaaaa,7,[3, 1, 4, 2, 6]) := mkSlice (w:=1) b19_B b14_B b14_L (by decide +kernel)
theorem b19_S9 : SliceN true b19_R b19_T (0x330033003300330033003300330033,6,[5, 0, 2, 6, 4]) := mkSlice (w:=0) b19_B b15_B b15_L (by decide +kernel)
theorem b19_S10 : SliceN true b19_R b19_T (0x33003300330033003300330033003300,6,[0, 2, 4, 6, 5]) := mkSlice (w:=8) b19_B b16_B b16_L (by decide +kernel)
theorem b19_S11 : SliceN true b19_R b19_T (0x3333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b19_B b17_B b17_L (by decide +kernel)
theorem b19_S12 : SliceN true b19_R b19_T (0x33333333333333330000000000000000,5,[0, 5, 3, 2, 4]) := mkSlice (w:=64) b19_B b10_B b10_L (by decide +kernel)
theorem b19_S13 : SliceN true b19_R b19_T (0xcccccccccccccccc,5,[0, 2, 4, 5, 3]) := mkSlice (w:=2) b19_B b18_B b18_L (by decide +kernel)
theorem b19_S14 : SliceN true b19_R b19_T (0xf000f000f000f000f000f000f000f0,6,[1, 5, 0, 4, 6]) := mkSlice (w:=4) b19_B b12_B b12_L (by decide +kernel)
theorem b19_S15 : SliceN true b19_R b19_T (0xf0f00000f0f00000f0f00000f0f0,6,[0, 5, 1, 3, 6]) := mkSlice (w:=4) b19_B b12_B b12_L (by decide +kernel)
theorem b19_S16 : SliceN true b19_R b19_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]) := mkSlice (w:=4) b19_B b6_B b6_L (by decide +kernel)
theorem b19_S17 : SliceN true b19_R b19_T (0x5500000055000000550000005500,5,[1, 2, 6, 5]) := mkSlice (w:=8) b19_B b3_B b3_L (by decide +kernel)
theorem b19_S18 : SliceN true b19_R b19_T (0xff00ff0000000000ff00ff,6,[1, 0, 2, 4, 6]) := mkSlice (w:=0) b19_B b15_B b15_L (by decide +kernel)
theorem b19_S19 : SliceN true b19_R b19_T (0xff00ff0000000000ff00ff00,7,[0, 4, 1, 2, 6]) := mkSlice (w:=8) b19_B b14_B b14_L (by decide +kernel)
theorem b19_S20 : SliceN true b19_R b19_T (0xffff0000ffff0000000000000000,5,[0, 5, 3, 2, 1]) := mkSlice (w:=64) b19_B b10_B b10_L (by decide +kernel)
def b19_Z : List SliceD := [(0x55555555555555555555555555555555,8,[2, 1, 4, 3, 5, 6]),(0x5050505050505050505050505050505,5,[1, 3, 4, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 5, 3, 4, 6]),(0xffffffff00000000ffffffff,9,[0, 3, 1, 4, 2, 6]),(0x44444444444444444444444444444444,5,[2, 4, 5, 3, 6]),(0x22222222222222222222222222222222,7,[3, 2, 6, 5, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 5, 2, 4, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[1, 2, 5, 3, 6]),(0xaaaaaaaa00000000aaaaaaaa,7,[3, 1, 4, 2, 6]),(0x330033003300330033003300330033,6,[5, 0, 2, 6, 4]),(0x33003300330033003300330033003300,6,[0, 2, 4, 6, 5]),(0x3333333333333333,5,[0, 2, 3, 4, 5]),(0x33333333333333330000000000000000,5,[0, 5, 3, 2, 4]),(0xcccccccccccccccc,5,[0, 2, 4, 5, 3]),(0xf000f000f000f000f000f000f000f0,6,[1, 5, 0, 4, 6]),(0xf0f00000f0f00000f0f00000f0f0,6,[0, 5, 1, 3, 6]),(0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]),(0x5500000055000000550000005500,5,[1, 2, 6, 5]),(0xff00ff0000000000ff00ff,6,[1, 0, 2, 4, 6]),(0xff00ff0000000000ff00ff00,7,[0, 4, 1, 2, 6]),(0xffff0000ffff0000000000000000,5,[0, 5, 3, 2, 1])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,b19_S6,b19_S7,b19_S8,b19_S9,b19_S10,b19_S11,b19_S12,b19_S13,b19_S14,b19_S15,b19_S16,b19_S17,b19_S18,b19_S19,b19_S20,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(17,[]),(11,[]),(15,[]),(9,[]),(12,[]),(6,[]),(4,[]),(14,[]),(10,[]),(20,[]),(2,[]),(0,[]),(19,[]),(3,[]),(13,[]),(2,[(1,1,4)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(2,[(1,1,5)]),(3,[(1,2,5)]),(2,[(3,1,5)]),(3,[(3,2,5)]),(3,[(0,3,5)]),(2,[(1,4,5)]),(3,[(1,3,5)]),(3,[(2,3,5)]),(2,[(3,4,5)]),(3,[(3,3,5)]),(2,[(1,1,4),(1,1,5)]),(3,[(1,2,3),(1,2,5)]),(2,[(1,1,4),(1,4,5)]),(16,[]),(3,[(1,2,3),(0,5,6)]),(5,[(1,2,4)]),(1,[]),(3,[(1,2,3),(1,5,6)]),(2,[(1,1,4),(3,5,6)]),(3,[(1,2,3),(2,5,6)]),(2,[(1,1,5),(3,4,6)]),(2,[(3,1,5),(1,4,6)]),(3,[(3,2,5),(1,3,6)]),(18,[]),(2,[(1,4,5),(0,0,6)]),(3,[(1,3,5),(0,0,6)]),(2,[(1,4,5),(3,0,6)]),(8,[(1,2,4)]),(3,[(2,3,5),(1,5,6)]),(5,[(2,2,4)])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,48)],0x313000000ff1c4c3fff00000000000000000000000000000000000000000000000000ec1f5f3cec00000000000000000000000000000000000000000000000000000300000000ec1f5f3f000000000000000000000000000000000000000000001300000313000000ff1f0020a000000000000000000000000000000000000000001300000310000000ff004020c00000000000000000000000000000000000000001200000302000000f00e0a0c000000000000000000000000000000000000000004c00000c4c000003006020c0000000000000000000000000000000000000000024000004240000010020a04000))
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,209]
def b19_P : List Nat := [16,14,15,13,33,12,36,43,25,17,22,26,28,29,18,20,35,23,27,32,38,41,42,44,45,46,47,48,19,21,30,31,34,37,39,40,49,24]
noncomputable def b19_D10 : List StD := ([
([c6,c5,c0,a0,b0,c7,c8],0x103003020302060606060030020604040404060)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D9 : List StD := ([
([A9,c6,c5,c0,a0,b0,c7,c8],0x1020020200200000000000000000200000),
([k5,c6,c5,c0,a0,b0,c7,c8],0x102b000000000002b0000000000032b00000),
([f7,c6,c5,c0,a0,b0,c7,c8],0x10200000200000000000000000000004),
([i8,c6,c5,c0,a0,b0,c7,c8],0x101e001e001e0001d001d001e010101d000001d00031e0001d00),
([j6,c6,c5,c0,a0,b0,c7,c8],0x10201020000000000000000000000000),
([j5,c6,c5,c0,a0,b0,c7,c8],0x103d000000000000000000000033d002000),
([m9,c6,c5,c0,a0,b0,c7,c8],0x10002a000001b01b0002a0001b000001b00032a0001b00),
([c6,c5,c0,g7,a0,b0,c7,c8],0x10200000200200000000000000000000),
([c6,c5,c0,e3,a0,b0,c7,c8],0x1020020200002000000000000000000400),
([c6,c5,c0,a0,i7,b0,c7,c8],0x10000034e000002000060001000000004000),
([c6,c5,c0,a0,b0,c9,c7,c8],0x101f0101f0101f0000001a01a01a00001f00001a0000001a0),
([c6,c5,c0,a0,b0,c7,c8,d2],0x1003e00003e000002800280280000000000000280),
([c6,c5,c0,a0,b0,c7,c8,d1],0x1001c01c0001c0001c001901901900190001c000190400000190)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D8 : List StD := ([
([k5,i8,c6,c5,c0,a0,c7],0x10000100000000000000000),
([B9,c6,c5,c0,b0,c7,c8],0x1000000000000000000000),
([c6,B2,c5,c0,b0,c7,c8],0x10100000000000000000000),
([B8,c6,c5,a0,b0,c7,c8],0x10000000010000000000000),
([c6,c5,c0,a0,b0,j7,c8],0x10000000000001000000000),
([c6,c0,a0,b0,f5,c7,c8],0x1000000000000000000000),
([k5,i8,c6,c5,c0,a0,c7,c8],0x10000000000000000000000000000),
([j6,m9,c6,c0,a0,b0,c7,c8],0x10000000000000000000000000000),
([B0,c6,c5,c0,a0,b0,c7,c8],0x100000002d00000000000002d0001000700),
([B1,c6,c5,c0,a0,b0,c7,c8],0x100000000000000000000500034b000700),
([i8,c6,c5,c0,a0,b0,c7,c8],0x10000000000000000000000000000),
([B5,c6,c5,c0,a0,b0,c7,c8],0x1000000000000000000004c00000000),
([k5,c6,c5,c0,a0,c9,c7,c8],0x100000000000010000000000000000),
([i8,c6,c5,c0,a0,c7,c8,d1],0x100000000000000000000500000000),
([B6,c6,c5,c0,a0,b0,c7,c8],0x10000000000000000000000000000),
([C1,c6,c5,c0,a0,b0,c7,c8],0x1000000000000000000002900000000),
([j5,c6,c5,c0,a0,c7,c8,d1],0x100010000000000000000000000000),
([c6,c5,C2,c0,a0,b0,c7,c8],0x10000000000000000000000000000),
([c6,c5,B4,c0,a0,b0,c7,c8],0x10000000000000000000000000000),
([c6,c5,C3,c0,a0,b0,c7,c8],0x1000000000000000000000000004d00),
([j6,c6,c0,a0,b0,c9,c7,c8],0x1001001000000000000000000000000),
([m9,c6,c0,a0,b0,c7,c8,d2],0x10000000000000000000000000000),
([C0,c5,c0,a0,b0,c7,c8,d1],0x1003b03b000000003a00000000000000003a0),
([c6,c5,c0,a0,b0,B7,c7,c8],0x100018001800000000000000000000000),
([c6,c5,c0,a0,b0,q0,c7,c8],0x10002f0000000000700002f00002e000000292e0),
([c6,c5,c0,a0,b0,h8,c7,c8],0x10003490000000050050000100010100000050),
([c6,c5,c0,a0,b0,f5,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,g8,c7,c8],0x100018001800000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,B3],0x1001010000000000000000000000000),
([c6,c5,c0,a0,i7,c7,c8,d1],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,n0],0x100180180000000000000000000000000),
([d8,c5,c0,a0,b0,c7,c8,d1],0x1003903900000000380000000000000000380),
([c6,c5,c0,a0,b0,c7,c8,d1],0x1003c03c0000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,g0],0x10034a00000000070000000000000000290),
([c6,c5,c0,a0,c9,c7,c8,d1],0x100010010000000000000100102c0000002c0),
([c6,c0,a0,b0,c9,c7,c8,d2],0x10048000000000000003f000000000000),
([j6,c6,c5,c0,a0,b0,c7,c8,d1],0x10000000000000000000100000000000000000),
([c6,c5,c0,e3,a0,b0,c7,c8,d1],0x1000000000000000000000000000000000000),
([c6,c5,c0,k6,a0,b0,c7,c8,d1],0x1000000000000000000000000000000000000),
([c6,c5,c0,a0,b0,c9,c7,c8,d1],0x1000000000000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D7 : List StD := ([
([i8,q1,c6,c5,c0,a0,c7],0x1000000000000000000000),
([q1,c6,c5,c0,a0,c7,c8],0x1000000000000000000000),
([C4,c6,c5,a0,b0,c7,c8],0x10000000000000000000007),
([c6,c5,f3,a0,b0,c7,c8],0x10000000000000000000070),
([c6,c5,c0,a0,b0,i9,c8],0x10000000000000000000050),
([c6,c0,a0,b0,h8,c7,d2],0x10000000000000000000005),
([c6,c0,a0,f5,c7,c8,d1],0x1000000000000000000000),
([j6,c6,c0,a0,b0,q0,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,h8,c7,d1],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D6 : List StD := ([
([c6,c5,c0,a0,b0,i9,d1],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D5 : List StD := []
theorem b19_I5 : LevelN true b19_T 5 b19_D5 := by intro s h; cases h
theorem b19_C6x0:lv true b19_T b19_t 5 b19_D5 b19_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN true b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 24 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
theorem b19_C7x0:lv true b19_T b19_t 6 b19_D6 b19_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN true b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 24 b19_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  ))
theorem b19_C8x0:lv true b19_T b19_t 7 b19_D7 b19_D8 0:=lF (by decide +kernel)
theorem b19_C8x1:lv true b19_T b19_t 7 b19_D7 b19_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN true b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 24 b19_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  · exact b19_C8x1
  ))
theorem b19_C9x0:lv true b19_T b19_t 8 b19_D8 b19_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I9 : LevelN true b19_T 9 b19_D9 := levelStep b19_B b19_W b19_I8 (chunks 24 b19_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C9x0
  ))
theorem b19_C10x0:lv true b19_T b19_t 9 b19_D9 b19_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I10 : LevelN true b19_T 10 b19_D10 := levelStep b19_B b19_W b19_I9 (chunks 24 b19_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C10x0
  ))
theorem b19_L : LowN true b19_R b19_T 11 := lowSearch b19_B b19_I10 (by decide +kernel)
def b20_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b20_R : List Nat := [0, 1, 2, 3]
def b20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b20_B b0_B b0_L (by decide +kernel)
def b20_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := []
def b20_P : List Nat := [0]
noncomputable def b20_D4 : List StD := ([
([c6,c5,c0,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
def b20_D3 : List StD := []
theorem b20_I3 : LevelN true b20_T 3 b20_D3 := by intro s h; cases h
theorem b20_C4x0:lv true b20_T b20_t 3 b20_D3 b20_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I4 : LevelN true b20_T 4 b20_D4 := levelStep b20_B b20_W b20_I3 (chunks 24 b20_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C4x0
  ))
theorem b20_L : LowN true b20_R b20_T 5 := lowSearch b20_B b20_I4 (by decide +kernel)
def b21_T : Nat := 0xffffff88f8f0c800ffffff88f8f0c800
def b21_R : List Nat := [0, 1, 2, 3, 4, 5]
def b21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20),(5,3,35)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN true b21_R b21_T (0x5555555555555555,5,[1, 2, 3, 5, 4]) := mkSlice (w:=0) b21_B b18_B b18_L (by decide +kernel)
theorem b21_S1 : SliceN true b21_R b21_T (0xaaaaaaaaaaaaaaaa,7,[2, 1, 3, 4, 5]) := mkSlice (w:=1) b21_B b11_B b11_L (by decide +kernel)
theorem b21_S2 : SliceN true b21_R b21_T (0x1111111111111111,4,[2, 3, 5, 4]) := mkSlice (w:=0) b21_B b2_B b2_L (by decide +kernel)
theorem b21_S3 : SliceN true b21_R b21_T (0xf0f0f0f0f0f0f0f0,6,[0, 1, 5, 3, 4]) := mkSlice (w:=4) b21_B b16_B b16_L (by decide +kernel)
theorem b21_S4 : SliceN true b21_R b21_T (0xa0a0a0a0a0a0a0a,5,[4, 1, 3, 5]) := mkSlice (w:=1) b21_B b20_B b20_L (by decide +kernel)
theorem b21_S5 : SliceN true b21_R b21_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]) := mkSlice (w:=5) b21_B b3_B b3_L (by decide +kernel)
theorem b21_S6 : SliceN true b21_R b21_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) b21_B b0_B b0_L (by decide +kernel)
theorem b21_S7 : SliceN true b21_R b21_T (0xc0c0c0c0c0c0c0c,5,[4, 0, 3, 5]) := mkSlice (w:=2) b21_B b20_B b20_L (by decide +kernel)
theorem b21_S8 : SliceN true b21_R b21_T (0xcc00cc00cc00cc,4,[0, 2, 4, 5]) := mkSlice (w:=2) b21_B b2_B b2_L (by decide +kernel)
theorem b21_S9 : SliceN true b21_R b21_T (0xcccc0000cccc,5,[2, 0, 5, 3]) := mkSlice (w:=2) b21_B b20_B b20_L (by decide +kernel)
theorem b21_S10 : SliceN true b21_R b21_T (0xcccccccc,4,[0, 4, 2, 3]) := mkSlice (w:=2) b21_B b2_B b2_L (by decide +kernel)
theorem b21_S11 : SliceN true b21_R b21_T (0xff00ff00,4,[0, 4, 2, 1]) := mkSlice (w:=8) b21_B b2_B b2_L (by decide +kernel)
def b21_Z : List SliceD := [(0x5555555555555555,5,[1, 2, 3, 5, 4]),(0xaaaaaaaaaaaaaaaa,7,[2, 1, 3, 4, 5]),(0x1111111111111111,4,[2, 3, 5, 4]),(0xf0f0f0f0f0f0f0f0,6,[0, 1, 5, 3, 4]),(0xa0a0a0a0a0a0a0a,5,[4, 1, 3, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]),(0xa0a00000a0a,4,[1, 3, 5]),(0xc0c0c0c0c0c0c0c,5,[4, 0, 3, 5]),(0xcc00cc00cc00cc,4,[0, 2, 4, 5]),(0xcccc0000cccc,5,[2, 0, 5, 3]),(0xcccccccc,4,[0, 4, 2, 3]),(0xff00ff00,4,[0, 4, 2, 1])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN true b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(10,[]),(6,[]),(2,[]),(11,[]),(8,[]),(9,[]),(1,[]),(3,[]),(4,[]),(0,[]),(9,[(1,0,2)]),(5,[]),(1,[(1,2,4)]),(7,[(1,0,2)]),(3,[(1,2,4)]),(3,[(2,2,4)])]
def b21_t : Tabs := (b21_C.map (mkCut true b21_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(24,0)],0x40000f37ff000000400000000000000000000000000000000000000000070f378800000000070f378800000000000000000000000000000000000000000077070830f000000077070830f0000000000000000000000000000000000000000077000830c800000077000830c800000000000000000000000000000000000000070070f048000000070070f0480000000000000000000000000000000000000001881830c800000001881830c8000000000000000000000000000000000000000088081048000000008808104800))
theorem b21_W : TabsP true b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,209]
def b21_P : List Nat := [12,14,15,16,13]
noncomputable def b21_D8 : List StD := ([
([c6,c5,c0,a0,b0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D7 : List StD := ([
([q3,c6,c5,a0,b0,c7],0x1000000000000000),
([e6,c5,c0,a0,b0,c7],0x1000000000000000),
([c6,c5,a0,b0,c7,f4],0x1000000000000100101),
([q2,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([q4,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([f7,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([q6,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([C5,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([q5,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([c6,k7,c5,c0,a0,b0,c7],0x1000000000000000000000),
([c6,C6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([c6,c5,c0,C7,a0,b0,c7],0x1000000000000000000000),
([c6,c5,c0,a0,b0,d4,c7],0x1000000000000000000000),
([c6,c5,c0,a0,b0,c7,h9],0x10000000000000000000005),
([c6,c5,c0,a0,b0,c7,e8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D6 : List StD := ([
([q4,q5,c6,c5,c0,b0],0x1000000000000000),
([q6,c6,c5,a0,b0,f4],0x10400000000000000),
([q2,e6,c0,a0,b0,c7],0x1000000000000000),
([D2,c6,c0,a0,b0,c7],0x1000000000000000),
([D1,c5,c0,a0,b0,c7],0x1000000000000000),
([e6,k7,c0,a0,b0,c7],0x1000000000000000),
([c6,q9,c0,a0,b0,c7],0x1000000000000000),
([q8,c5,c0,a0,b0,c7],0x1000000000000000),
([c6,c5,c0,a0,j0,c7],0x100002020000000000),
([c6,c5,c0,a0,q7,c7],0x1000000000000000),
([e6,c5,a0,b0,c7,f4],0x100100000100000000),
([c6,c5,a0,b0,f4,e8],0x10003000000000000),
([D3,c6,c5,c0,a0,b0,c7],0x1000000000000000000000),
([f7,c6,c5,c0,b0,c7,h9],0x1000000000000000000000),
([f7,c6,c5,a0,b0,c7,f4],0x1000000000000000000000),
([c6,k7,c5,a0,b0,c7,f4],0x1000000000000000000000),
([e6,c5,c0,a0,C8,b0,c7],0x1000000000000000000000),
([e6,c5,c0,a0,b0,c7,C9],0x1000000000000000000000),
([e6,c5,c0,a0,b0,c7,h9],0x1000000000000000000000),
([c6,c5,c0,a0,b0,D4,c7],0x1000000000000000000000),
([c6,c5,c0,a0,b0,q7,c7],0x1000000000000000000000),
([c6,c5,c0,a0,b0,c7,D0],0x1000000000000000000000),
([c6,c5,c0,a0,b0,c7,k8],0x1000000000000000000000),
([c6,c5,a0,b0,c7,f4,e8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D5 : List StD := ([
([e6,c0,a0,j0,c7],0x1000020200000),
([f7,c6,q9,c0,b0,c7],0x1000000000000000),
([f7,q8,c5,c0,b0,c7],0x1000000000000000),
([r0,c6,c5,a0,j0,c7],0x1000000000000000),
([D5,c5,c0,a0,b0,c7],0x1000000000000000),
([e6,k7,a0,b0,c7,f4],0x1000000000000000),
([c6,c5,a0,b0,k8,f4],0x1000000000000000),
([c6,c5,a0,j0,c7,f4],0x1000000000000000),
([e6,c0,a0,b0,c7,k8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D4 : List StD := ([
([r0,e6,a0,j0,c7],0x10000000000),
([c6,c5,a0,r5,c7],0x10000000000),
([e6,a0,b0,k8,f4],0x10000000000),
([e6,a0,j0,c7,f4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D3 : List StD := ([
([e6,a0,r5,c7],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
def b21_D2 : List StD := []
theorem b21_I2 : LevelN true b21_T 2 b21_D2 := by intro s h; cases h
theorem b21_C3x0:lv true b21_T b21_t 2 b21_D2 b21_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I3 : LevelN true b21_T 3 b21_D3 := levelStep b21_B b21_W b21_I2 (chunks 24 b21_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C3x0
  ))
theorem b21_C4x0:lv true b21_T b21_t 3 b21_D3 b21_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I4 : LevelN true b21_T 4 b21_D4 := levelStep b21_B b21_W b21_I3 (chunks 24 b21_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C4x0
  ))
theorem b21_C5x0:lv true b21_T b21_t 4 b21_D4 b21_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I5 : LevelN true b21_T 5 b21_D5 := levelStep b21_B b21_W b21_I4 (chunks 24 b21_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C5x0
  ))
theorem b21_C6x0:lv true b21_T b21_t 5 b21_D5 b21_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I6 : LevelN true b21_T 6 b21_D6 := levelStep b21_B b21_W b21_I5 (chunks 24 b21_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C6x0
  ))
theorem b21_C7x0:lv true b21_T b21_t 6 b21_D6 b21_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I7 : LevelN true b21_T 7 b21_D7 := levelStep b21_B b21_W b21_I6 (chunks 24 b21_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C7x0
  ))
theorem b21_C8x0:lv true b21_T b21_t 7 b21_D7 b21_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I8 : LevelN true b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 24 b21_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C8x0
  ))
theorem b21_L : LowN true b21_R b21_T 9 := lowSearch b21_B b21_I8 (by decide +kernel)
def b22_T : Nat := 0xffffff00e0a0c000ffffff00e0a0c000
def b22_R : List Nat := [0, 1, 2, 3, 4, 5]
def b22_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40)]
theorem b22_B : baseOK b22_T b22_R b22_E = true := by decide +kernel
theorem b22_S0 : SliceN true b22_R b22_T (0x5555555555555555,5,[1, 2, 4, 3, 5]) := mkSlice (w:=0) b22_B b17_B b17_L (by decide +kernel)
theorem b22_S1 : SliceN true b22_R b22_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b22_B b18_B b18_L (by decide +kernel)
theorem b22_S2 : SliceN true b22_R b22_T (0x3333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b22_B b17_B b17_L (by decide +kernel)
theorem b22_S3 : SliceN true b22_R b22_T (0xcccccccccccccccc,5,[0, 2, 4, 5, 3]) := mkSlice (w:=2) b22_B b18_B b18_L (by decide +kernel)
theorem b22_S4 : SliceN true b22_R b22_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]) := mkSlice (w:=4) b22_B b6_B b6_L (by decide +kernel)
def b22_Z : List SliceD := [(0x5555555555555555,5,[1, 2, 4, 3, 5]),(0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]),(0x3333333333333333,5,[0, 2, 3, 4, 5]),(0xcccccccccccccccc,5,[0, 2, 4, 5, 3]),(0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4])]
theorem b22_Y : ∀ s ∈ b22_Z, SliceN true b22_R b22_T s := by
  unfold b22_Z
  simp only [List.forall_mem_cons]
  exact ⟨b22_S0,b22_S1,b22_S2,b22_S3,b22_S4,by simp⟩
def b22_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[])]
def b22_t : Tabs := (b22_C.map (mkCut true b22_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x1f5f3f00000000001f5f3f00000000000000000000000000000000000000000000ff1f0020a0000000ff1f0020a00000000000000000000000000000000000000000ff004020c0000000ff004020c0000000000000000000000000000000000000000f00e0a0c00000000f00e0a0c00000000000000000000000000000000000000003006020c000000003006020c000000000000000000000000000000000000000010020a040000000010020a04000))
theorem b22_W : TabsP true b22_R b22_T b22_t := ⟨cutsGood b22_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b22_d : List Nat := []
def b22_P : List Nat := [0,1,2,3,4,209]
noncomputable def b22_D6 : List StD := ([
([c6,c5,c0,a0,b0,c7],0x1000016000450045010230230010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b22_P b22_d 900 p.2 b22_d)
noncomputable def b22_D5 : List StD := ([
([q3,c6,c5,a0,b0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b22_P b22_d 900 p.2 b22_d)
def b22_D4 : List StD := []
theorem b22_I4 : LevelN true b22_T 4 b22_D4 := by intro s h; cases h
theorem b22_C5x0:lv true b22_T b22_t 4 b22_D4 b22_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b22_I5 : LevelN true b22_T 5 b22_D5 := levelStep b22_B b22_W b22_I4 (chunks 24 b22_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b22_C5x0
  ))
theorem b22_C6x0:lv true b22_T b22_t 5 b22_D5 b22_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b22_I6 : LevelN true b22_T 6 b22_D6 := levelStep b22_B b22_W b22_I5 (chunks 24 b22_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b22_C6x0
  ))
theorem b22_L : LowN true b22_R b22_T 7 := lowSearch b22_B b22_I6 (by decide +kernel)
def b23_T : Nat := 0xfffffee0fffffee0fffffee0fffffee0
def b23_R : List Nat := [0, 1, 2, 3, 4]
def b23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
theorem b23_B : baseOK b23_T b23_R b23_E = true := by decide +kernel
theorem b23_S0 : SliceN true b23_R b23_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b23_B b3_B b3_L (by decide +kernel)
def b23_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b23_Y : ∀ s ∈ b23_Z, SliceN true b23_R b23_T s := by
  unfold b23_Z
  simp only [List.forall_mem_cons]
  exact ⟨b23_S0,by simp⟩
def b23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b23_t : Tabs := (b23_C.map (mkCut true b23_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x11f0000011f0000011f0000011f00000000000000000000000000000000000000011e0000011e0000011e0000011e0000000000000000000000000000000000000010e0000010e0000010e0000010e000000000000000000000000000000000000004600000046000000460000004600000000000000000000000000000000000000220000002200000022000000220))
theorem b23_W : TabsP true b23_R b23_T b23_t := ⟨cutsGood b23_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b23_d : List Nat := []
def b23_P : List Nat := [0]
noncomputable def b23_D5 : List StD := ([
([c6,c5,c0,a0,b0],0x1010100100010001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b23_P b23_d 900 p.2 b23_d)
def b23_D4 : List StD := []
theorem b23_I4 : LevelN true b23_T 4 b23_D4 := by intro s h; cases h
theorem b23_C5x0:lv true b23_T b23_t 4 b23_D4 b23_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b23_I5 : LevelN true b23_T 5 b23_D5 := levelStep b23_B b23_W b23_I4 (chunks 24 b23_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b23_C5x0
  ))
theorem b23_L : LowN true b23_R b23_T 6 := lowSearch b23_B b23_I5 (by decide +kernel)
def b24_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b24_R : List Nat := [0, 1, 2, 3, 4]
def b24_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b24_B : baseOK b24_T b24_R b24_E = true := by decide +kernel
theorem b24_S0 : SliceN true b24_R b24_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b24_B b0_B b0_L (by decide +kernel)
theorem b24_S1 : SliceN true b24_R b24_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) b24_B b20_B b20_L (by decide +kernel)
theorem b24_S2 : SliceN true b24_R b24_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b24_B b0_B b0_L (by decide +kernel)
def b24_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,5,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b24_Y : ∀ s ∈ b24_Z, SliceN true b24_R b24_T s := by
  unfold b24_Z
  simp only [List.forall_mem_cons]
  exact ⟨b24_S0,b24_S1,b24_S2,by simp⟩
def b24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b24_t : Tabs := (b24_C.map (mkCut true b24_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b24_W : TabsP true b24_R b24_T b24_t := ⟨cutsGood b24_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b24_d : List Nat := [0,1,2,209]
def b24_P : List Nat := []
noncomputable def b24_D6 : List StD := ([
([c6,c5,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P b24_d 900 p.2 b24_d)
noncomputable def b24_D5 : List StD := ([
([f7,c6,c5,c0,a0,b0],0x1000000000000000),
([i6,c6,c5,c0,a0,b0],0x1000000000000000),
([c6,c5,c0,g7,a0,b0],0x1000000000000000),
([c6,c5,c0,a0,b0,d4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P b24_d 900 p.2 b24_d)
noncomputable def b24_D4 : List StD := ([
([f7,i6,c6,c5,c0],0x10000000000),
([D7,c6,c5,a0,b0],0x10000000000),
([D6,c6,c0,a0,b0],0x10000000000),
([c6,c5,k9,a0,b0],0x10000000000),
([c6,D8,c0,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P b24_d 900 p.2 b24_d)
def b24_D3 : List StD := []
theorem b24_I3 : LevelN true b24_T 3 b24_D3 := by intro s h; cases h
theorem b24_C4x0:lv true b24_T b24_t 3 b24_D3 b24_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b24_I4 : LevelN true b24_T 4 b24_D4 := levelStep b24_B b24_W b24_I3 (chunks 24 b24_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C4x0
  ))
theorem b24_C5x0:lv true b24_T b24_t 4 b24_D4 b24_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b24_I5 : LevelN true b24_T 5 b24_D5 := levelStep b24_B b24_W b24_I4 (chunks 24 b24_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C5x0
  ))
theorem b24_C6x0:lv true b24_T b24_t 5 b24_D5 b24_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b24_I6 : LevelN true b24_T 6 b24_D6 := levelStep b24_B b24_W b24_I5 (chunks 24 b24_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C6x0
  ))
theorem b24_L : LowN true b24_R b24_T 7 := lowSearch b24_B b24_I6 (by decide +kernel)
def b25_T : Nat := 0xffffffecfffffcecffffff00e0a0c000
def b25_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b25_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,8,40),(6,2,66)]
theorem b25_B : baseOK b25_T b25_R b25_E = true := by decide +kernel
theorem b25_S0 : SliceN false b25_R b25_T (0x55555555555555555555555555555555,8,[2, 1, 4, 3, 5, 6]) := mkSlice (w:=0) b25_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b25_S1 : SliceN false b25_R b25_T (0x33333333333333333333333333333333,9,[0, 2, 3, 6, 5, 4]) := mkSlice (w:=0) b25_B b21_B (lower_down b21_L) (by decide +kernel)
theorem b25_S2 : SliceN false b25_R b25_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 5, 3, 4, 6]) := mkSlice (w:=4) b25_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b25_S3 : SliceN false b25_R b25_T (0xffffffff00000000ffffffff,9,[0, 3, 1, 4, 2, 6]) := mkSlice (w:=0) b25_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b25_S4 : SliceN false b25_R b25_T (0xffffffffffffffff,7,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=0) b25_B b22_B (lower_down b22_L) (by decide +kernel)
theorem b25_S5 : SliceN false b25_R b25_T (0x44444444444444444444444444444444,5,[2, 4, 5, 3, 6]) := mkSlice (w:=2) b25_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b25_S6 : SliceN false b25_R b25_T (0x22222222222222222222222222222222,7,[3, 2, 6, 5, 4]) := mkSlice (w:=1) b25_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b25_S7 : SliceN false b25_R b25_T (0x50505050505050505050505050505050,6,[1, 4, 5, 3, 6]) := mkSlice (w:=4) b25_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b25_S8 : SliceN false b25_R b25_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 3, 4, 5, 6]) := mkSlice (w:=1) b25_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b25_S9 : SliceN false b25_R b25_T (0x50005000500050005000500050005,4,[1, 5, 4, 6]) := mkSlice (w:=0) b25_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b25_S10 : SliceN false b25_R b25_T (0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 5, 2, 4, 6]) := mkSlice (w:=1) b25_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b25_S11 : SliceN false b25_R b25_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,6,[1, 4, 2, 6, 5]) := mkSlice (w:=9) b25_B b23_B (lower_down b23_L) (by decide +kernel)
theorem b25_S12 : SliceN false b25_R b25_T (0xaaaa0000aaaa0000aaaa0000aaaa,6,[1, 2, 5, 3, 6]) := mkSlice (w:=1) b25_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b25_S13 : SliceN false b25_R b25_T (0x555555550000000055555555,6,[4, 2, 3, 1, 6]) := mkSlice (w:=0) b25_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b25_S14 : SliceN false b25_R b25_T (0xaaaaaaaa00000000aaaaaaaa,7,[3, 1, 4, 2, 6]) := mkSlice (w:=1) b25_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b25_S15 : SliceN false b25_R b25_T (0x5555555555555555,5,[1, 2, 4, 3, 5]) := mkSlice (w:=0) b25_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b25_S16 : SliceN false b25_R b25_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b25_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b25_S17 : SliceN false b25_R b25_T (0x1010101010101010101010101010101,4,[3, 6, 4, 5]) := mkSlice (w:=0) b25_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b25_S18 : SliceN false b25_R b25_T (0x30303030303030303030303030303030,6,[0, 3, 5, 4, 6]) := mkSlice (w:=4) b25_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b25_S19 : SliceN false b25_R b25_T (0x330033003300330033003300330033,6,[5, 0, 2, 6, 4]) := mkSlice (w:=0) b25_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b25_S20 : SliceN false b25_R b25_T (0x33003300330033003300330033003300,6,[0, 2, 4, 6, 5]) := mkSlice (w:=8) b25_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b25_S21 : SliceN false b25_R b25_T (0x333333330000000033333333,7,[3, 0, 2, 4, 6]) := mkSlice (w:=0) b25_B b24_B (lower_down b24_L) (by decide +kernel)
theorem b25_S22 : SliceN false b25_R b25_T (0x3333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b25_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b25_S23 : SliceN false b25_R b25_T (0x33333333333333330000000000000000,5,[0, 5, 3, 2, 4]) := mkSlice (w:=64) b25_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b25_S24 : SliceN false b25_R b25_T (0xcccccccccccccccc,5,[0, 2, 4, 5, 3]) := mkSlice (w:=2) b25_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b25_S25 : SliceN false b25_R b25_T (0xf000f000f000f000f000f000f000f0,6,[1, 5, 0, 4, 6]) := mkSlice (w:=4) b25_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b25_S26 : SliceN false b25_R b25_T (0xf0f00000f0f00000f0f00000f0f0,6,[0, 5, 1, 3, 6]) := mkSlice (w:=4) b25_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b25_S27 : SliceN false b25_R b25_T (0xf0f0f0f000000000f0f0f0f0,8,[0, 1, 3, 4, 6]) := mkSlice (w:=4) b25_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b25_S28 : SliceN false b25_R b25_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]) := mkSlice (w:=4) b25_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b25_S29 : SliceN false b25_R b25_T (0x5500000055000000550000005500,5,[1, 2, 6, 5]) := mkSlice (w:=8) b25_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b25_S30 : SliceN false b25_R b25_T (0xff00ff0000000000ff00ff,6,[1, 0, 2, 4, 6]) := mkSlice (w:=0) b25_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b25_S31 : SliceN false b25_R b25_T (0xff00ff0000000000ff00ff00,7,[0, 4, 1, 2, 6]) := mkSlice (w:=8) b25_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b25_S32 : SliceN false b25_R b25_T (0xffff000000000000ffff,7,[0, 3, 2, 1, 6]) := mkSlice (w:=0) b25_B b24_B (lower_down b24_L) (by decide +kernel)
theorem b25_S33 : SliceN false b25_R b25_T (0xffff0000ffff0000000000000000,5,[0, 5, 3, 2, 1]) := mkSlice (w:=64) b25_B b10_B (lower_down b10_L) (by decide +kernel)
def b25_Z : List SliceD := [(0x55555555555555555555555555555555,8,[2, 1, 4, 3, 5, 6]),(0x33333333333333333333333333333333,9,[0, 2, 3, 6, 5, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[0, 1, 5, 3, 4, 6]),(0xffffffff00000000ffffffff,9,[0, 3, 1, 4, 2, 6]),(0xffffffffffffffff,7,[0, 1, 2, 3, 4, 5]),(0x44444444444444444444444444444444,5,[2, 4, 5, 3, 6]),(0x22222222222222222222222222222222,7,[3, 2, 6, 5, 4]),(0x50505050505050505050505050505050,6,[1, 4, 5, 3, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 3, 4, 5, 6]),(0x50005000500050005000500050005,4,[1, 5, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[1, 5, 2, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,6,[1, 4, 2, 6, 5]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[1, 2, 5, 3, 6]),(0x555555550000000055555555,6,[4, 2, 3, 1, 6]),(0xaaaaaaaa00000000aaaaaaaa,7,[3, 1, 4, 2, 6]),(0x5555555555555555,5,[1, 2, 4, 3, 5]),(0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]),(0x1010101010101010101010101010101,4,[3, 6, 4, 5]),(0x30303030303030303030303030303030,6,[0, 3, 5, 4, 6]),(0x330033003300330033003300330033,6,[5, 0, 2, 6, 4]),(0x33003300330033003300330033003300,6,[0, 2, 4, 6, 5]),(0x333333330000000033333333,7,[3, 0, 2, 4, 6]),(0x3333333333333333,5,[0, 2, 3, 4, 5]),(0x33333333333333330000000000000000,5,[0, 5, 3, 2, 4]),(0xcccccccccccccccc,5,[0, 2, 4, 5, 3]),(0xf000f000f000f000f000f000f000f0,6,[1, 5, 0, 4, 6]),(0xf0f00000f0f00000f0f00000f0f0,6,[0, 5, 1, 3, 6]),(0xf0f0f0f000000000f0f0f0f0,8,[0, 1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f0,5,[0, 1, 5, 3, 4]),(0x5500000055000000550000005500,5,[1, 2, 6, 5]),(0xff00ff0000000000ff00ff,6,[1, 0, 2, 4, 6]),(0xff00ff0000000000ff00ff00,7,[0, 4, 1, 2, 6]),(0xffff000000000000ffff,7,[0, 3, 2, 1, 6]),(0xffff0000ffff0000000000000000,5,[0, 5, 3, 2, 1])]
theorem b25_Y : ∀ s ∈ b25_Z, SliceN false b25_R b25_T s := by
  unfold b25_Z
  simp only [List.forall_mem_cons]
  exact ⟨b25_S0,b25_S1,b25_S2,b25_S3,b25_S4,b25_S5,b25_S6,b25_S7,b25_S8,b25_S9,b25_S10,b25_S11,b25_S12,b25_S13,b25_S14,b25_S15,b25_S16,b25_S17,b25_S18,b25_S19,b25_S20,b25_S21,b25_S22,b25_S23,b25_S24,b25_S25,b25_S26,b25_S27,b25_S28,b25_S29,b25_S30,b25_S31,b25_S32,b25_S33,by simp⟩
def b25_C : List (Nat × List (Nat × Nat × Nat)) := [(29,[]),(5,[]),(6,[]),(9,[]),(4,[]),(10,[]),(0,[]),(19,[]),(24,[]),(23,[]),(32,[]),(8,[]),(1,[]),(2,[]),(3,[]),(11,[]),(12,[]),(2,[(1,0,1)]),(14,[]),(31,[]),(27,[]),(1,[(0,0,1)]),(7,[]),(2,[(1,0,3)]),(2,[(1,0,4)]),(2,[(1,0,5)]),(2,[(1,1,3)]),(2,[(1,1,4)]),(21,[]),(2,[(1,1,5)]),(1,[(0,1,5)]),(1,[(0,1,3)]),(25,[]),(20,[]),(2,[(1,3,4)]),(1,[(1,2,5)]),(30,[]),(2,[(1,3,5)]),(26,[]),(1,[(0,3,5)]),(1,[(1,3,5)]),(2,[(1,4,5)]),(17,[]),(10,[(1,0,3)]),(14,[(1,1,2)]),(2,[(1,0,1),(1,1,4)]),(11,[(1,0,1)]),(28,[]),(14,[(0,3,4)]),(14,[(1,2,4)]),(27,[(1,0,1)]),(27,[(1,0,3)]),(27,[(1,0,4)]),(15,[]),(27,[(1,1,3)]),(27,[(1,1,4)]),(27,[(0,2,4)]),(27,[(1,3,4)]),(27,[(1,0,2)]),(1,[(0,0,1),(1,3,6)]),(27,[(1,1,2)]),(19,[(0,1,2)]),(27,[(0,2,3)]),(1,[(0,0,1),(1,2,5)]),(27,[(1,2,3)]),(27,[(1,2,4)]),(27,[(0,3,4)]),(1,[(0,0,1),(1,3,5)]),(27,[(0,0,2)]),(32,[(0,0,1)]),(6,[(0,1,2)]),(31,[(0,3,4)]),(6,[(1,2,4)]),(32,[(1,3,4)]),(27,[(0,0,3)]),(33,[]),(32,[(0,1,4)]),(2,[(1,0,4),(1,4,5)]),(13,[]),(16,[]),(6,[(1,2,3)]),(27,[(0,0,4)]),(32,[(0,0,4)]),(29,[(1,2,3)]),(31,[(1,1,4)]),(31,[(1,1,2)]),(2,[(1,1,4),(1,1,5)]),(2,[(1,1,4),(1,3,4)]),(2,[(1,1,4),(1,4,5)]),(21,[(0,3,4)]),(32,[(0,3,4)]),(2,[(1,1,4),(1,5,6)]),(21,[(1,3,4)]),(31,[(1,2,4)]),(22,[]),(31,[(1,3,4)]),(1,[(0,1,3),(1,5,6)]),(1,[(0,1,3),(1,4,6)]),(1,[(0,1,3),(1,2,5)]),(1,[(1,2,5),(1,3,5)]),(2,[(1,3,4),(1,4,5)]),(1,[(0,3,5),(1,4,6)]),(2,[(1,4,5),(0,0,6)]),(1,[(1,3,5),(0,0,6)]),(1,[(1,3,5),(0,1,6)]),(6,[(1,1,2)]),(18,[]),(14,[(1,0,2)]),(14,[(1,1,2),(1,2,4)]),(1,[(0,0,1),(1,5,6)]),(2,[(1,0,1),(1,4,6)]),(14,[(1,2,3)]),(2,[(1,0,1),(1,1,5)]),(6,[(1,1,4)]),(2,[(1,0,4),(1,0,5)]),(27,[(1,0,3),(1,3,4)]),(2,[(1,0,5),(1,0,3)]),(14,[(1,3,4)]),(27,[(0,2,4),(1,0,5)]),(27,[(1,0,1),(1,0,2)]),(27,[(1,0,1),(1,0,4)]),(27,[(1,0,1),(1,1,3)]),(27,[(1,0,1),(1,1,4)]),(27,[(1,0,1),(1,3,5)]),(27,[(1,0,1),(0,4,5)]),(2,[(1,0,1),(1,5,6)]),(2,[(1,0,3),(1,0,5)]),(27,[(1,0,2),(1,0,4)]),(31,[(0,0,3)]),(27,[(1,0,3),(1,0,4)]),(2,[(1,0,4),(1,5,6)]),(27,[(1,0,3),(1,4,5)]),(2,[(1,0,5),(1,4,5)]),(27,[(1,0,4),(1,3,4)]),(25,[(1,0,3)]),(27,[(1,1,3),(1,2,3)]),(27,[(1,1,3),(1,3,4)]),(1,[(0,0,1),(0,3,5)]),(27,[(1,1,3),(0,4,5)]),(22,[(0,0,1)]),(1,[(0,0,1),(0,1,3)]),(32,[(0,0,2)]),(27,[(0,2,4),(1,3,5)]),(27,[(1,3,4),(0,0,5)]),(27,[(0,0,2),(1,4,5)]),(2,[(1,0,3),(1,4,6)]),(2,[(1,0,3),(1,5,6)]),(32,[(0,2,3)]),(32,[(0,1,3)]),(32,[(0,1,2)]),(32,[(0,2,4)]),(27,[(0,0,4),(1,1,5)]),(27,[(0,0,4),(1,2,5)]),(2,[(1,0,5),(1,4,6)]),(31,[(1,1,3)]),(2,[(1,1,3),(1,5,6)]),(2,[(1,1,3),(1,1,5)]),(27,[(1,1,3),(1,1,4)]),(31,[(1,1,2),(1,2,4)]),(30,[(1,0,3)]),(21,[(1,3,4),(0,2,5)]),(27,[(1,1,3),(1,4,5)]),(32,[(1,3,4),(0,2,5)]),(2,[(1,1,5),(1,3,5)]),(2,[(1,1,5),(1,4,6)]),(27,[(1,1,4),(1,3,5)]),(27,[(1,2,3),(1,3,4)]),(2,[(1,3,4),(1,5,6)]),(2,[(1,3,5),(0,1,6)]),(2,[(1,3,5),(1,3,4)]),(2,[(1,4,5),(1,3,4)]),(31,[(0,3,4),(1,1,5)]),(1,[(0,1,3),(1,5,6),(1,2,5)]),(1,[(0,1,3),(1,4,6),(1,2,5)]),(31,[(1,2,3)]),(2,[(1,4,5),(1,1,6)]),(27,[(1,1,4),(0,2,5)]),(27,[(1,0,1),(0,4,5),(1,3,6)]),(2,[(1,0,4),(1,0,5),(1,4,5)]),(27,[(1,0,3),(1,0,4),(1,3,4)]),(31,[(0,0,3),(1,4,5)]),(1,[(0,0,1),(0,3,5),(1,6,7)]),(27,[(1,1,3),(0,4,5),(1,0,6)]),(14,[(0,3,4),(1,1,5)]),(31,[(0,3,4),(1,2,5)]),(27,[(1,2,3),(0,4,5)]),(1,[(0,1,3),(1,4,6),(1,2,5),(0,7,8)]),(26,[(1,1,4)])]
def b25_t : Tabs := (b25_C.map (mkCut false b25_Z),[(76,13),(80,27),(14,27),(80,100),(14,39)],[(14,73,13,66,27,76),(76,97,73,69,100,40),(14,97,13,66,22,40),(76,27,73,14,28,66),(40,22,39,14,13,48),(21,73,27,69,13,80),(48,13,39,21,22,40),(69,22,100,21,39,66),(14,97,13,66,39,40),(48,73,39,80,22,40),(48,73,97,80,22,40),(69,28,100,21,13,76),(66,28,73,14,22,76),(66,28,73,14,22,80),(66,28,73,14,27,76),(21,100,22,69,13,48)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(57,0),(49,0),(0,39),(0,9),(7,0),(8,0),(0,27),(0,30),(0,48),(0,44),(0,7),(14,0),(6,0),(52,0),(34,0)],0x1300000003000000000000000000000000000000000000000000000000000000130000020000000000000000000000000000000000000000000000000000000013000003130000003808100000000000000000000000000000000000000000001300000313000000281000000000000000000000000000000000000000000009800001888000007f00a080c0000000000000000000000000000000000000313000000ff0e4f3fff00000000000000000000000000000000000000000000313000000ff1c4c3fff00000000000000000000000000000000000000000000c00000c4c000002cc7d7cf00c0000000000000000000000000000000000000009800000898000004f8faf900e0000000000000000000000000000000000000000000001300000013000000e00040000000000000000000000000000000000000000000130000021300000070104000000000000000000000000000000000000000002600000624000001fe00a020c000000000000000000000000000000000000001898000007c8caf9fff00000000000000000000000000000000000000000000000013000001010000000000000000000000000000000000000000000000000000001200000100000000000000000000000000000000000000000000000000000000ec1f5f3cec00000000000000000000000000000000000000000000000000000300000000ec1f5f3f000000000000000000000000000000000000000000001300000313000000ff1f0020a000000000000000000000000000000000000000001300000310000000ff004020c00000000000000000000000000000000000000001200000302000000f00e0a0c000000000000000000000000000000000000000004c00000c4c000003006020c0000000000000000000000000000000000000000024000004240000010020a04000))
theorem b25_W : TabsP false b25_R b25_T b25_t := ⟨cutsGood b25_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b25_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,209]
def b25_P : List Nat := [193,32,194,197,18,19,13,15,20,22,53,78,195,57,42,196,16,33,36,28,200,55,72,56,41,199,38,75,54,29,198,71,65,73,64,34,27,94,37,102,25,31,61,85,14,12,49,40,17,35,47,21,48,203,150,39,79,143,70,97,24,23,30,50,26,44,201,142,204,43,60,105,138,46,52,205,84,82,101,135,103,66,89,86,91,149,76,80,171,92,59,113,87,95,51,81,111,118,128,141,90,124,136,45,137,58,202,93,68,188,191,189,77,63,88,160,162,190,206,62,117,177,139,185,192,110,115,67,147,153,170,74,122,157,134,208,109,112,114,119,120,154,96,104,164,167,168,176,182,161,159,187,106,108,126,140,144,146,148,158,98,100,166,169,83,207,178,179,180,181,183,184,186,107,116,121,123,125,127,129,130,131,132,133,145,151,152,155,156,163,165,172,173,174,175,69,99]
noncomputable def b25_D11 : List StD := ([
([c6,c5,c0,a0,b0,c7,c8],0x105d005d005d007075d070705e05e05e05e05e7005d000705e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
noncomputable def b25_D10 : List StD := ([
([d0,c5,c0,a0,b0,c7,c8],0x10190019001900707070706c01906c06c0700190000),
([d0,c6,c5,c0,a0,b0,c7,c8],0x10190019005007070707001900070019000700019006000),
([g4,c6,c5,c0,a0,b0,c7,c8],0x1050000001a01a501a0000001a00000000000700),
([e7,c6,c5,c0,a0,b0,c7,c8],0x100000001a000000001a000000000060700),
([f6,c6,c5,c0,a0,b0,c7,c8],0x1000005001a01a501a0000001a000000000060700),
([c6,c5,e0,c0,a0,b0,c7,c8],0x10502905018018018069069502969018000000000000000000),
([c6,c5,d5,c0,a0,b0,c7,c8],0x1019001906019060707070700190000019000700019000700),
([c6,c5,l4,c0,a0,b0,c7,c8],0x100000007000700006007f0007f070029000070029),
([c6,c5,d6,c0,a0,b0,c7,c8],0x10190019001900707070700190060001905a05a07000190007005a),
([c6,c5,c0,g7,a0,b0,c7,c8],0x10000000000020000700000020000000),
([c6,c5,c0,e3,a0,b0,c7,c8],0x10002b0602b06002b00020260202072000000200600000),
([c6,c5,c0,a0,g5,b0,c7,c8],0x1050050000006007e0507e000000000000000),
([c6,c5,c0,a0,f9,b0,c7,c8],0x10600606060606000018906018907005e0605e0005e0000000),
([c6,c5,c0,a0,i7,b0,c7,c8],0x10000000000603b00070000007803b780290000029029),
([c6,c5,c0,a0,b0,f2,c7,c8],0x10500000000007d07d007d00000000000000),
([c6,c5,c0,a0,b0,c9,c7,c8],0x10000000006004d04d04d04d04d05e05e0005e05e0000000),
([c6,c5,c0,a0,b0,d4,c7,c8],0x10606065d006006060004c04c0604c0606a0606002a6a02a4c0180180006018018),
([c6,c5,c0,a0,b0,c7,l0,c8],0x1005d0000018005d01801901905d019018000000000000190),
([c6,c5,c0,a0,b0,c7,e4,c8],0x102c05d0002c00602c605d0601901905d01901905e0005e0605e002c0000190),
([c6,c5,c0,a0,b0,c7,h9,c8],0x10605d0006006005d0601901905d01901902a0605d002a019018005d00019018),
([c6,c5,c0,a0,b0,c7,e8,c8],0x10000005d0606006019070001902c00002c60190500005019052c),
([c6,c5,c0,a0,b0,c7,c8,g9],0x100050029050018018018005905029590180000000000000),
([c6,c5,c0,a0,b0,c7,c8,d2],0x1002c02c0002c06002c003e03e03e2c03e03e005e05e05e05e05e0002c0000),
([c6,c5,c0,a0,b0,c7,c8,i0],0x1006060600600606060604f0604f06065e02a0600602a4f001801800018018),
([c6,c5,c0,a0,b0,c7,c8,d1],0x100000006000039039039039039068068000680683900000039068),
([c6,c5,c0,a0,b0,c7,c8,d7],0x10005d000060605d0601901901901901902c02c05d002c6019050505d0505019052c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
noncomputable def b25_D9 : List StD := ([
([d0,c5,d5,a0,b0,c7,c8],0x101900190019000190005b0190005b00190000),
([c6,c5,d9,a0,b0,c7,c8],0x10500500060050000000000000),
([d8,c5,c0,a0,b0,c7,c8],0x101c0019e001c00580581c058001a901a9001a901a958000000),
([c6,c5,c0,a0,b0,d3,c8],0x101900000019019019019007c07c07c019000001907c),
([c6,c5,c0,a0,b0,j7,c8],0x100000003b000000019f03b19f029000029029),
([c6,c5,c0,j2,b0,c7,c8],0x1000060001a000602a0002a01a2a000000),
([c6,c5,c0,b0,o8,c7,c8],0x100000003b00600002a002a3b018000018018),
([c6,e5,c0,a0,b0,c7,c8],0x100000001a000000001a000000),
([c6,c0,a0,b0,f5,c7,c8],0x1000000000003b003b00029002900029),
([c5,c0,a0,l8,b0,c7,c8],0x1050050000180180180020502920018000000),
([c5,c0,a0,b0,F1,c7,c8],0x1000000000003b0000000000),
([d0,c6,c5,d5,a0,b0,c7,c8],0x10190000000190003f0190000000000000000),
([c6,c5,j1,c0,a0,b0,c7,c8],0x10501d05018018018069069069001d0501d00000000000006c06c0),
([d0,c5,f8,c0,a0,b0,c7,c8],0x101880280188040188006906906906901f0188001f206c00188006c06c00018800000),
([c6,c5,f8,c0,a0,b0,c7,c8],0x10188028018800188006906906906900188001f00018800000000000),
([d0,c5,e0,c0,a0,b0,c7,c8],0x1050105000069069069000500206c0000000050018000),
([c6,c5,r6,c0,a0,b0,c7,c8],0x105010500018020502001801801800700000000000200),
([c6,c5,n6,c0,a0,b0,c7,c8],0x101010100001a01a1f01a00180180180070000000000000),
([c6,c5,e5,c0,a0,b0,c7,c8],0x100000001a0001f00001f071f000001a00000000),
([e7,c5,e0,c0,a0,b0,c7,c8],0x10502902900001a1f0501a000000000290000050018000),
([c6,c5,n4,c0,a0,b0,c7,c8],0x10500500180180050296b01800500070000000000000),
([c6,c5,r8,c0,a0,b0,c7,c8],0x1030303001c001a01a1c01a01f001c001f071f000001a00000000),
([c6,c5,E9,c0,a0,b0,c7,c8],0x100038000002020003800000000000000200),
([c6,c5,d9,c0,a0,b0,c7,c8],0x105018b05000607e0507e003a0503a00000000000007e07e0),
([c6,c5,s0,c0,a0,b0,c7,c8],0x1018f01d018f00001890189018900018f0000000000000018900),
([c6,c5,E0,c0,a0,b0,c7,c8],0x1050000007d07d000050000000000000000),
([c6,c5,o0,c0,a0,b0,c7,c8],0x103d0303d0303d02d04d04d04d00303d07f0007f07f07f07f07f07f000004d00),
([c6,c5,k9,c0,a0,b0,c7,c8],0x104b01d04b00004c04c04c001d04b04c000404b04004c01f000004c00),
([c6,c5,r9,c0,a0,b0,c7,c8],0x10501d0501801801805905905900590501d0000000000000590590),
([c6,c5,g6,c0,a0,b0,c7,c8],0x102e0402e03a02e02d03e03e03e005a02e040005a05a05a05a05a05a000003e00),
([c6,c5,s9,c0,a0,b0,c7,c8],0x104906e049000604f04f04f004f049018d0003a049018d004f01f000004f00),
([c6,c5,k1,c0,a0,b0,c7,c8],0x101e0393b01e01db01e019c039039039003901e039000401e04040392a801f000003900),
([c6,c5,d6,c0,a0,b0,d3,c8],0x10001d0018b01ef0019019000000001f01f000000001900),
([c6,c5,d5,c0,b0,d4,c7,c8],0x104b0604b019c04b004c04c04c04c03f04b004c003f04b002d04c06a000004c0180),
([c6,c5,c0,s3,a0,b0,c7,c8],0x1018f04018f0000018f00018901890189000018f00000000001890),
([c6,c5,c0,s4,a0,b0,c7,c8],0x100000000001f04d0004d07f00007f007f029000004d029),
([c6,c5,c0,j4,a0,b0,c7,c8],0x102e0402e03a02e02d002e01f01f03e03e03e03e05a005a05a05a005a07b07b07b07b003e0),
([d0,c5,c0,g7,a0,b0,c7,c8],0x101f800000001f800020200070405b1f8000020000000),
([d0,c5,c0,e3,a0,b0,c7,c8],0x10380103800000380200202020020403804005b0201b0380002004),
([c6,c5,c0,E1,a0,b0,c7,c8],0x1050000001801800020500070000000000000),
([c6,c5,c0,l7,a0,b0,c7,c8],0x102b0302b000002b0002020200700000000000020),
([c6,c5,c0,E3,a0,b0,c7,c8],0x101c0101c00180018001800201c020070000000000001c0),
([c6,c5,c0,E5,a0,b0,c7,c8],0x10501050000018018002050200700000000000020),
([c6,c5,c0,j9,a0,b0,c7,c8],0x102b04e6e02b000002b0002020200700000000000020),
([c6,c5,c0,k6,a0,b0,c7,c8],0x102b0102b000002b0002020200700000000000020),
([c6,c5,c0,t7,a0,b0,c7,c8],0x10380103806038000380002020200700000000000020),
([d0,c5,c0,a0,n5,b0,c7,c8],0x101da000050000007e07e007e003a01da00007e001da00000),
([d0,c5,c0,a0,g5,b0,c7,c8],0x105000050000007e07e007e000000000500000),
([e7,c5,c0,a0,g5,b0,c7,c8],0x10500000000001a01a00000000000500000),
([c6,c5,c0,a0,n8,b0,c7,c8],0x100050050000000506b0700000000000000),
([d0,c5,c0,a0,f9,b0,c7,c8],0x1018f0000500000018901890018900018f00000000000),
([c6,c5,c0,a0,k4,b0,c7,c8],0x1000000000002000700000000000000),
([c6,c5,c0,a0,s1,b0,c7,c8],0x100060060000000606b070006000000180000180),
([c6,c5,c0,a0,l9,b0,c7,c8],0x103f0402d000000002022b0407000000020000000),
([d0,c5,c0,a0,i7,b0,c7,c8],0x101aa00001aa0000003b03b00700401aa00003b0000000),
([d0,c5,c0,a0,b0,i3,c7,c8],0x101bf001bf000000007d07d07000401bf00007d001bf00000),
([d0,c5,c0,a0,b0,f2,c7,c8],0x10500000000007d07d00000000000500000),
([d0,c5,c0,a0,b0,c9,c7,c8],0x103d0403d02803d00403d0228004d04d04d04d04d003d0006c06c0403d00000),
([d0,c5,c0,a0,b0,d4,c7,c8],0x104b0019004b0000004c04c04c004c01ea2d01ea4b0001ea04c0000000),
([d0,c5,c0,a0,b0,c7,c8,e9],0x10019b019b0101019b01b201b019b005905905905905901bb104019b0401bb0590000000),
([d0,c5,c0,a0,b0,c7,c8,g9],0x10050500105020000590590590590000000000001800),
([d0,c5,c0,a0,b0,c7,c8,d2],0x1002e02e040402e023a03a02e042d03e03e03e03e03e006c000000402e0403a00),
([d0,c5,c0,a0,b0,c7,c8,i0],0x1005049000000004f04f04f0006c03a0490004f0000000),
([d0,c5,c0,a0,b0,c7,c8,d1],0x1001e01e0001e0210101e00390390390390390280401e0280288039010101e000028),
([c6,c5,c0,a0,b0,i3,c7,c8],0x101bf001bf000000007d07d0000401bf00007d001bf00000),
([c6,c5,c0,a0,b0,n7,c7,c8],0x101018018000000001d01a2b070003030180001a0000000),
([c6,c5,c0,a0,b0,E2,c7,c8],0x10005000000000507000000000000000),
([c6,c5,c0,a0,b0,l6,c7,c8],0x10100000000001a01a1c0701a0030300002f1a0000000),
([c6,c5,c0,a0,b0,h8,c7,c8],0x1000001cd0001ab306018d001ab6b0706b1cd03a00780078078078001b79001b7901b7901b79078),
([c6,c5,c0,a0,b0,f5,c7,c8],0x10000000004e003b0074e003a00000780783b0290000029029),
([c6,c5,c0,a0,b0,h7,c7,c8],0x104b01d04b01d04b0000004c04c04c04c00404b0404004c0000004c0),
([c6,c5,c0,a0,b0,i4,c7,c8],0x101e03901e03901e002ce01e019c019c0390390390390390401e04040429f03901d01e01d01d018b03901d),
([c6,c5,c0,a0,b0,s8,c7,c8],0x100060060006000060706b06002a0002a02a00180000180),
([c6,c5,c0,a0,b0,g8,c7,c8],0x10101010101af0000002022b021d020040280280280020000000),
([c6,c5,c0,a0,b0,c7,D9,c8],0x10180500101805000001a1dd0182b0501a0030180503001a0000000),
([c6,c5,c0,a0,b0,c7,E4,c8],0x10000001c0001801800701c0296b0180000000000001c0),
([f6,c5,c0,a0,b0,c7,l0,c8],0x1001c001001c000001a7901c0501a0000000000001800),
([c6,c5,c0,a0,b0,c7,n9,c8],0x101c01c00101c01c001c01c001a01c801c801a01c80301c01c0301b801a1b80000000),
([c6,c5,c0,a0,b0,c7,F0,c8],0x100038000380003800070380380380002a002a02a00018000380),
([c6,c5,c0,a0,b0,c7,o6,c8],0x103803800102b03802b03803802b02038038038020302b03803002002b03801af00380),
([c6,c5,c0,a0,b0,c7,o5,c8],0x100000005c028005c03d03d0003d000002c02c018a000018a03d0),
([c6,c5,c0,a0,b0,c7,c8,e9],0x10019b01b00019b01b01b019b005905905905905900019b0300590000000),
([c6,c5,c0,a0,b0,c7,c8,r7],0x1001801b018001000001801b01a2b01a001800303001a0000000),
([f6,c5,c0,a0,b0,c7,c8,g9],0x100000050000000501a0000000000001800),
([c6,c5,c0,a0,b0,c7,c8,l5],0x100000001b01b00071b01a1b0001db0000001a0000000),
([c6,c5,c0,a0,b0,c7,c8,j3],0x1004904903c03c0490004901be04f04f04f04f04f0004903004f030304903c004f0),
([c6,c5,c0,a0,b0,c7,c8,s5],0x100000001010003903900039000000390029000039029),
([c6,c5,c0,a0,b0,c7,c8,n0],0x10000000000071d01d00000000020000000),
([d8,c5,c0,a0,b0,c7,c8,d1],0x10019e019e00019e0101019e00581d01d05819e05806e01a900303005800010005803),
([c6,c5,c0,a0,b0,c7,c8,g0],0x1004a00004a028004a3028074001ad4a04a1ad02d0000000002f02f02f02f0),
([c6,c5,c0,a0,b0,c7,c8,j8],0x100004a002c03f002c04a1dc02e002c02e02e002c00000001b801b801b802e0),
([c6,c5,c0,a0,b0,c7,c8,k0],0x100000001010001e01e0001e0000019d01e0101000101e05f),
([c6,c5,c0,a0,b0,c7,d1,d7],0x1000000010610001e01e01e001e0000019d01e0101000101e05f),
([c6,c5,c0,a0,b0,e4,c8,d7],0x1002c000003f0602c06019001901901902c02c0006003002c01b801b830190),
([c6,c5,c0,a0,b0,e8,c8,d7],0x100000001061006019019019001902c3c02c3c0002c601901010001019052c),
([c6,c5,c0,a0,c9,d4,c7,c8],0x105c02a02a018d2805c06a02a02a0001bd01bd02a02d006a05c06a006a06a019a019a0019a02a01bd019a),
([c6,c5,c0,a0,c9,c7,c8,d1],0x10000680002a280030304001eb0306e000006806803002f0302f30280),
([c6,e0,c0,a0,b0,c9,c7,c8],0x1018a0018a02902900018e018e019a01d802c18a03029018e000000000029000),
([c5,c0,e3,a0,l8,b0,c7,c8],0x10002b0000000002b00000202020020000000),
([c6,c0,a0,b0,c9,c7,e4,c8],0x1000000000005c02c006305c03d02c003d003d00000003d),
([c6,c0,a0,b0,c9,c7,c8,d2],0x1002c03c0002c04a03c04a002d03c02c30302d0401ac01ac2c0304a1ac02d0000000),
([e7,c6,c5,d5,c0,a0,b0,c7,c8],0x1000000000003c028c000000000000000001db028c0060001f0),
([f6,c6,c5,d5,c0,a0,b0,c7,c8],0x100000000000301c80000000000000000001c8000001f0),
([g4,c6,c5,d6,c0,a0,b0,c7,c8],0x100000001a01a00001dd01d00000000000000001b01dd01d0001800),
([e7,c6,c5,d6,c0,a0,b0,c7,c8],0x100000001a01a000028c03b000000000003b00001f01b028c000000),
([c6,c5,e0,d6,c0,a0,b0,c7,c8],0x1000000006900006d01d00001f01f00000000000001f00000),
([d0,c6,c5,c0,e3,a0,b0,c7,c8],0x1000000003800002000000000000000001b038000000),
([e7,c6,c5,c0,e3,a0,b0,c7,c8],0x1000000001af0000000000000000000001b01af0060000),
([c6,c5,d6,c0,s6,a0,b0,c7,c8],0x100000000000059000006d01d00000000007b00000000),
([d0,c6,c5,c0,a0,b0,c9,c7,c8],0x1001b05028000000004d00000000000000000303d000000),
([d0,c6,c5,c0,a0,b0,c7,c8,d2],0x1005000000000003e003f00000000000000002e0402a000),
([d0,c6,c5,c0,a0,b0,c7,c8,d1],0x1001e01e00000000700390000002800010101e00039010001e0000280),
([g4,c6,c5,c0,a0,b0,c9,c7,c8],0x1001b050300000000000000000000000003030180004d00),
([g4,c6,c5,c0,a0,b0,c7,e4,c8],0x101b0300000000000000000000000000030180503001900),
([g4,c6,c5,c0,a0,b0,c7,e8,c8],0x1010100000000001a00000000000000000101838c050003b010),
([g4,c6,c5,c0,a0,b0,c7,c8,d2],0x10050000000000000000000000000001800303003e00),
([g4,c6,c5,c0,a0,b0,c7,c8,d1],0x100101000000001a00000000300000000001800100039010),
([g4,c6,c5,c0,a0,b0,c7,c8,d7],0x10005010101002b05001a001dd0000030000000001dd00182b02b0501001dd010),
([s2,c6,c5,c0,a0,b0,c9,c7,c8],0x1001b01c03000000000000000000000000030300004d00),
([f6,c6,c5,c0,a0,b0,c9,c7,c8],0x10001c000000000000000000000000000300004d00),
([e7,c6,c5,c0,a0,b0,c7,c8,d2],0x100000000000000000000000000000004a002a03e00),
([f6,c6,c5,c0,a0,b0,c7,e4,c8],0x100000000000000000000000000000001c0302a01900),
([f6,c6,c5,c0,a0,b0,c7,e8,c8],0x1010100000000001a00000000005001c00000019e01c0003b030),
([f6,c6,c5,c0,a0,b0,c7,c8,d2],0x1001c0000000000000000000000000000030302a03e00),
([E6,c6,c5,c0,a0,b0,c7,c8,d2],0x1001c0000000000000000000000000000030302a03e00),
([f6,c6,c5,c0,a0,b0,c7,c8,d1],0x100101000000001a000000000000010000000100039030),
([f6,c6,c5,c0,a0,b0,c7,c8,d7],0x1000010101002cd01c001a001c8000000000001c01c001c00001c0106019030),
([d8,c6,c5,c0,a0,b0,c7,c8,d1],0x1001010000000058000002f00030000010005801000100039030),
([F3,c6,c5,c0,a0,b0,c7,c8,d7],0x10001c010101002cd01c001a001c80001b800300005001c01c001c00001c0101c601c8030),
([c6,c5,d6,c0,j4,a0,b0,c7,c8],0x1000000006d01f0003e000002e0403a0000000000000003e07b0),
([c6,c5,d6,c0,g7,a0,b0,c7,c8],0x100000001d01f8000202000001f803b0000000000400000000),
([c6,c5,l4,c0,e3,a0,b0,c7,c8],0x100000000380000000010380000000004000000029000),
([c6,c5,d6,c0,a0,g5,b0,c7,c8],0x100000000048007e07e000006d018b00000000007b00000000),
([c6,c5,d6,c0,a0,f9,b0,c7,c8],0x1000006d03b0000001890000018f04000000000000000018900),
([c6,c5,e0,c0,a0,b0,c7,c8,d1],0x1005f05f000000006900000100290290101d0000290000100290290290100),
([c6,c5,d6,c0,a0,s7,b0,c7,c8],0x10000049048000480004f0000049019c00000000003a00000000),
([c6,c5,d5,c0,a0,i7,b0,c7,c8],0x1000001aa0001aa00600007003c01aa003a0000003a0007800000000),
([c6,c5,d5,c0,a0,b0,c9,c7,c8],0x1003a2d03d06e0000002d0007000303d0040002d03d000000000004d0018e),
([c6,c5,d5,c0,a0,b0,h7,c7,c8],0x1003a3f04b06e04b00004c04c000700018d04b000000000000000004c00),
([c6,c5,d5,c0,a0,b0,c7,c8,d2],0x1002e002d0000003f0700000002e040000002d0000000003e3f00),
([c6,c5,d5,c0,a0,b0,c7,c8,j3],0x1004904903f0000003f07000000049018d0000000000000004f00),
([c6,c5,d5,c0,a0,b0,c7,c8,d1],0x1001e01e0000001e019c06e000001d3f001e06e1d0002d0006e000406e000003902f0),
([c6,c5,d6,c0,a0,b0,f2,c7,c8],0x10006d000000007d07d000006d001d000005a00007b00003b0000),
([c6,c5,o0,c0,a0,b0,c9,c7,c8],0x100303d0300000402d0004d04d00303d00000303d0007f07f07f0000004d003),
([c6,c5,d6,c0,a0,b0,c9,c7,c8],0x10006d0000000004d000003d00400000005a05a00000004d00),
([c6,c5,d6,c0,a0,b0,i4,c7,c8],0x10001e0000004801ef00390700001e00019c00005a000040001d0003901d0),
([c6,c5,l4,c0,a0,b0,c7,c8,d2],0x1002e004a00000003c0003e004a002e002a0007f004a0004a0000003e00),
([c6,c5,d6,c0,a0,b0,d4,c7,c8],0x1004804b004b004804b0004c04c048004c001ef04801ef04800005a002c9002d000004804c00),
([c6,c5,d6,c0,a0,b0,c7,c8,g9],0x1006d001b00000000059000006d01d0005a0000007b00000000),
([c6,c5,d6,c0,a0,b0,c7,c8,d2],0x1006d003b0000000003e000002e0402a000000000000003e00),
([c6,c5,g6,c0,a0,b0,c7,c8,d2],0x1002e004000400003e003e03c00002e0402a0005a0040000000003e00),
([c6,c5,d6,c0,a0,b0,c7,c8,i0],0x1004904903b48000000480704f04f000004902ce0005a480000003a0000004f00),
([c6,c5,d6,c0,a0,b0,c7,c8,d1],0x1001e01e000048000070039000001e0390005a000000401d000003902f0),
([c6,c5,k1,c0,a0,b0,c7,c8,d1],0x1001e01e00001d000039003903906e0001e03901d0040004000401d000003901d0),
([c6,c5,c0,l7,a0,b0,c9,c7,c8],0x100303030000003030300000020004d030300000000000028018e),
([c6,c5,c0,e3,a0,b0,c9,c7,c8],0x1000380000000003002800000004d0000000000000040),
([c6,c5,c0,g7,a0,b0,c7,c8,d2],0x1004a004a0000000004a0002000003e00004a000000000040),
([c6,c5,c0,e3,a0,b0,g8,c7,c8],0x10002b002b00000002b0000002020020000000000000020),
([c6,c5,c0,e3,a0,b0,c7,e4,c8],0x100000000000003802800000001900000000000000380),
([c6,c5,c0,e3,a0,b0,c7,e8,c8],0x1010100003800002b002b1af02b02b1af00020000380000002d000000052b0380),
([c6,c5,c0,e3,a0,b0,c7,c8,d2],0x1004e0000000000030400000003e0000000000000040),
([c6,c5,c0,j9,a0,b0,c7,c8,d2],0x1003f002d0000003f000304002000003e00002d00000000003a0),
([c6,c5,c0,e3,a0,b0,c7,c8,d1],0x100101000000000010100200000390000004001000002f010),
([c6,c5,c0,e3,a0,b0,c7,c8,d7],0x1000010101002b038000038010020038000190000003f000000050380),
([c6,c5,c0,k6,a0,b0,c7,c8,d1],0x1001010000000000101002000001d028000280028001000002f010),
([c6,c5,c0,t7,a0,b0,c7,c8,d7],0x100038010101060603800038038010020038003803803f003f0003f000000052b0380),
([c6,c5,c0,a0,g5,b0,c7,c8,d1],0x1005f05f000010000000007e000018b002f0002f00000290290000029),
([c6,c5,c0,a0,f9,b0,c7,c8,d1],0x10019d019d00001000000000400001d000019d000000000000),
([c6,c5,c0,a0,i7,b0,c7,c8,d2],0x10000000004a004e00002a04e00003e00000000000000040),
([c6,c5,c0,a0,E8,b0,c7,c8,d2],0x1004a004a000004a004e00002a04e3b00003e4e00078004a04e0002900000040),
([c6,c5,c0,a0,b0,h8,c9,c7,c8],0x10001ab0030000000030018d000304d00000000780780001b000040),
([c6,c5,c0,a0,b0,f2,c7,c8,d1],0x100000000000000007d0003901e9002f0002f02f00002f000000),
([c6,c5,c0,a0,b0,c9,d4,c7,c8],0x100002818d00028000000030000402d01bd02d02d000006a06a00000000),
([c6,c5,c0,a0,b0,c9,p6,c7,c8],0x100000600000000000004040000000006a00000000),
([c6,c5,c0,a0,b0,c9,c7,h9,c8],0x10000302b3003000000002a003d003d00030000002a00000000),
([c6,c5,c0,a0,b0,c9,c7,o5,c8],0x100000000000000305c003d003d000000002c02c00000000),
([c6,c5,c0,a0,b0,c9,c7,c8,i0],0x10005c03005c02a000000002a018d0004f300003c05c00002a00000000),
([c6,c5,c0,a0,b0,c9,c7,c8,d1],0x1000068000000000030280400039301eb0003c000068068030002f02f0028029),
([c6,c5,c0,a0,b0,c9,c7,c8,g0],0x10000004a000000003028040003000000006806800000000),
([c6,c5,c0,a0,b0,c9,c7,c8,d7],0x100003000000005c002b605c03d003d03d0003c03c00002c02c00001b81c0003d018a),
([c6,c5,c0,a0,b0,d4,c7,c8,d2],0x1001dc002a4e001dc2c028001dc003f02a02a0002d0004003f006a0002d06a00000002a02d0),
([c6,c5,c0,a0,b0,d4,c7,c8,d1],0x10000100000000000019c0001d02ca019c028000028038d000000000),
([c6,c5,c0,a0,b0,c7,l0,c8,d1],0x1001c10000000000010001a001e00002f002f002f00010100002f01e02f),
([c6,c5,c0,a0,b0,c7,e4,c8,d1],0x1001ba0000000002a001ba0001e001e000068068000019d003002f00001e0),
([c6,c5,c0,a0,b0,c7,h9,c8,d2],0x1002b4e002c0003002a4a000002c02a02e002e000002a00030000000002e0),
([c6,c5,c0,a0,b0,c7,h9,c8,d1],0x1002b1000000000000001e001e00003000030000000000),
([c6,c5,c0,a0,b0,c7,e8,c8,d2],0x1004a002c03c004a0002c02b002a001dc02e002e000002c0004a000290000002e0),
([c6,c5,c0,a0,b0,c7,c8,g9,d1],0x100001c000000001000001d00000000000000002f02f010),
([c6,c5,c0,a0,b0,c7,c8,d2,i0],0x100002c049004a000000002a03a03a00000002a003c0000000003a0),
([c6,c5,c0,a0,b0,c7,c8,d2,E7],0x100002c06004a0000000004040000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,d2,d1],0x10680002c000000006e0000404000000068003c00000000040),
([c6,c5,c0,a0,b0,c7,c8,d2,g0],0x100002c01ba0004a00002d00004040000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,d2,d7],0x102c0000004a0003c002b002c002e02e002e00000003c00001c000002e0),
([c6,c5,c0,a0,b0,c7,c8,d2,j8],0x1000002c004a04a00003f00002e02e0000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,i0,d1],0x10000490000000000001db06e000000680000000000000),
([c6,c5,c0,a0,b0,c7,c8,d1,t0],0x10000050000001000001d000000000000000000010),
([c6,c5,c0,a0,b0,c7,c8,d1,g0],0x1000001ba000000280280000404000000000000000000280),
([c6,c5,c0,a0,b0,c7,c8,d1,F2],0x1000006000000000001d01d000006800000000000000),
([c6,c5,c0,a0,b0,c7,c8,d1,d7],0x100000000000102b010001e01e01e01e000000000001c0100001e0),
([c6,c5,c0,a0,b0,c7,c8,d1,k0],0x10000000000010100001e01e00000000000001000001e0),
([c6,c5,c0,a0,b0,c7,c8,d7,j8],0x1000000004a003c02b03f002c002e02e002e00002c0003c0001c0000002e0),
([c6,c5,c0,a0,b0,c7,c8,d7,k0],0x1000000000002b0100001e01e001e00000000001c01000001e0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
noncomputable def b25_D8 : List StD := ([
([d0,c5,d9,a0,b0,c7,c8],0x1050000003a0500000000050000),
([d0,c5,s0,a0,b0,c7,c8],0x1018f0000005b018f0001f01f000000000),
([d0,c5,k9,a0,b0,c7,c8],0x104b0000001d04b000404b0001f000000),
([d0,c5,g6,a0,b0,c7,c8],0x102e0402e03a02e02d02bc02e04007b2bc07b07b000402e04000),
([d0,c5,s9,a0,b0,c7,c8],0x10490000004f0490003a0490001f000000),
([d0,c5,c0,a0,b0,j7,c8],0x101aa0000003b03b000401cc0003b000000),
([e7,c5,d9,a0,b0,c7,c8],0x10500000018b0500000000050000),
([c6,c5,f3,a0,b0,c7,c8],0x10001ec1ed003028002d04000000000000),
([c6,c5,c0,k3,b0,c7,c8],0x10002b000002020000000000020),
([c6,c5,c0,a0,b0,K0,c8],0x10002b000002020000000000020),
([c6,c5,c0,a0,b0,i9,c8],0x100030018d018d00199301991cd03a0019f019f019f019f001b7901b7901b7901b79019f),
([c6,c5,c0,a0,u8,c7,c8],0x100018c000002020000000000020),
([d0,c5,d5,b0,d4,c7,c8],0x104b0019004b003f04b0003f04b0005b000000),
([d0,c5,c0,b0,o8,c7,c8],0x101cb0000003b03b000401cb0003b000000),
([c5,L9,c0,a0,b0,c7,c8],0x10501d05018018018020502001b0501d00000000),
([c5,M4,c0,a0,b0,c7,c8],0x1050000003b050000000000000),
([c5,e0,c0,j2,b0,c7,c8],0x101c2de029029018018001a1f01a1c01a018018018001801801f01c02901801f0),
([c6,c0,J9,a0,b0,c7,c8],0x10002b000000000202000000002),
([d0,c0,a0,b0,f5,c7,c8],0x101cc01b01cc000000003b03b03b00000000),
([c5,c0,a0,o9,b0,c7,c8],0x101ca0101ca01b01ca010000020202000401ca0401002),
([c5,c0,a0,b0,G0,c7,c8],0x101cc00000000003b03b0000401cc00003b),
([e5,c0,a0,g5,b0,c7,c8],0x1018a00000000001a01a00001db018a00001a),
([d0,c6,c5,g6,a0,b0,c7,c8],0x1000000002e0007b0000000000002e00000),
([g4,c6,c5,c0,a0,b0,d3,c8],0x100000000000000000000001b01d01d0000),
([e7,c6,c5,c0,a0,b0,d3,c8],0x10000000000000000006f0001f01b01d00000),
([K5,c6,c5,c0,a0,b0,d3,c8],0x100000000000000001b01d000001b001d0000),
([e7,c6,c5,c0,a0,h7,c7,c8],0x100000000000000000000001d01ae00001f0),
([c6,c5,u6,c0,a0,b0,c7,c8],0x10000000001a00028900001f003b0000000000),
([e7,c5,j1,c0,a0,b0,c7,c8],0x1000000001a01a000029000002900001d0500000),
([c6,c5,j1,d6,a0,b0,c7,c8],0x1000000006d01d0006d0000000000000000),
([c6,c5,H3,c0,a0,b0,c7,c8],0x1000000001a00002fa0280007b0040000000000),
([d0,c5,f8,d5,a0,b0,c7,c8],0x1000005b0001880001f101880001f03a0188000003a01880001f00),
([d0,c5,F8,c0,a0,b0,c7,c8],0x101ce00000001ce001f001b1ce01b2801b01b01e81b01ce001f01f01b01de1b01ce01b0001b0),
([d0,c5,n4,c0,a0,b0,c7,c8],0x1050000000500005010071b00000001de050290001b2b90),
([d0,c5,d5,d9,a0,b0,c7,c8],0x100000003a01da0003a01da000000001f01f03a01da000001f),
([e7,c5,n4,c0,a0,b0,c7,c8],0x105000000000000290000000001e805002902901b029),
([c6,c5,F7,c0,a0,b0,c7,c8],0x105f000000000005f0007000000002f02902f01f01a90),
([c6,c5,e0,c0,a0,b0,d3,c8],0x10000000000001f01f000000000001f0000),
([c6,c5,G2,d9,a0,b0,c7,c8],0x10000004807906d00006d018b000000007b0000000),
([u3,c5,k1,c0,a0,b0,c7,c8],0x100000005805801ee0007a058000000000000000),
([c6,c5,d5,k1,a0,b0,c7,c8],0x100000019c0000001e01ee000000000000000),
([d8,c5,d5,c0,a0,b0,c7,c8],0x10000000000007a0000000000000000),
([c6,c5,d5,c0,a0,b0,j7,c8],0x1000001ae0000003c01ae00000000019f0000000),
([e7,c5,d9,c0,a0,b0,c7,c8],0x100000001a01a0000000000000018b0500000),
([c6,c5,d9,d6,a0,b0,c7,c8],0x100000048006d018b0006d000000007b00000000),
([c6,c5,l4,g6,a0,b0,c7,c8],0x10000000001ed0002e00001f001ed0000000000),
([c6,c5,o0,d6,a0,b0,c7,c8],0x100000000030003d0000000000000000),
([c6,c5,u9,c0,a0,b0,c7,c8],0x100000000000028900001f003b0000000000),
([p0,c5,d6,c0,a0,b0,c7,c8],0x100000005805800007a058000000000000000),
([c6,c5,k9,d6,a0,b0,c7,c8],0x10000000001d0004b000000001f00000000),
([c6,c5,M0,c0,a0,b0,c7,c8],0x10000000001ee00018c0000000000000000),
([d8,c5,d6,c0,a0,b0,c7,c8],0x1000000005800007a058000000000000000),
([f6,c5,r9,c0,a0,b0,c7,c8],0x1000000001a000050000000000001d0000),
([c6,c5,G1,c0,a0,b0,c7,c8],0x1000000001a00002bd01d000000000000000),
([c6,c5,G7,c0,a0,b0,c7,c8],0x1000000001a00006f0000000000000000),
([c6,c5,L3,c0,a0,b0,c7,c8],0x100000000200006f0000000000000000),
([d8,c5,k1,c0,a0,b0,c7,c8],0x1000000005801ee0007a058000000000000000),
([c6,c5,f3,c0,a0,b0,c7,c8],0x1000000001ad01ad0002ae01ad000000000000000),
([c6,u6,e5,c0,a0,b0,c7,c8],0x10000000001a001f003b0003c028900000000000),
([c6,c5,d6,c0,j2,b0,c7,c8],0x100000001a01a00004803b0000000000000001f),
([c6,c5,d5,c0,c9,d4,c7,c8],0x10002a001a8000000301a800003f01a800006a000001bd019a018e),
([c6,G5,e5,c0,a0,b0,c7,c8],0x1000000000001f000003c02bf00000000000),
([c6,G6,e5,c0,a0,b0,c7,c8],0x1000000000000001f01f001cd0001a000001db01b00),
([c6,e5,d5,c0,a0,b0,c7,c8],0x1000000000003c01ae0000000000000000),
([c6,e5,d6,c0,a0,b0,c7,c8],0x1000000001a00006f03b000000000000000),
([c6,c5,c0,G8,a0,b0,c7,c8],0x1000000001ae00000000000000000000),
([c6,c5,c0,H7,a0,b0,c7,c8],0x1000000002fb00000000000000000000),
([c6,c5,c0,G9,a0,b0,c7,c8],0x1000000006f0001a01a0000000000003b00001f),
([c6,c5,c0,s6,a0,b0,d3,c8],0x10000000000000000000000000000),
([c6,c5,c0,L4,a0,b0,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,M2,a0,b0,c7,c8],0x100000000000038a0000000000000000),
([c6,c5,c0,M6,a0,b0,c7,c8],0x100000000000038b0000000000000000),
([c6,c5,c0,j4,a0,b0,d3,c8],0x1000000007c01f0002e0000000000000001f0),
([c6,c5,c0,g7,a0,b0,d3,c8],0x100000001d01d00000000000000000000),
([d8,c5,c0,e3,a0,b0,c7,c8],0x100000000100000000000000000000),
([d8,c5,c0,k6,a0,b0,c7,c8],0x100000000100000000000000000000),
([c6,c5,c0,K8,a0,b0,d3,c8],0x1038003f029801fd0019002d000000190000000000000),
([d0,c5,c0,a0,F9,b0,c7,c8],0x1000001cb00000006b00000000001b01cb002000),
([d0,c5,c0,a0,o9,b0,c7,c8],0x1000001ca0000000200000000001b01ca000004),
([d0,c5,c0,a0,n8,b0,c7,c8],0x10000050000000500000000001b05002000),
([c6,e0,c0,j4,a0,b0,c7,c8],0x100000000000029a0000000000000000),
([c6,c5,c0,a0,o9,b0,c7,c8],0x1000001ca000000020000000000000000),
([e7,c5,c0,a0,n8,b0,c7,c8],0x100000000000000000000001b0500000),
([c6,c5,c0,a0,H0,b0,c7,c8],0x1000001af00000000000000000000000),
([c6,c5,c0,a0,G4,b0,c7,c8],0x1000005f000000000000000002f02f000002f),
([c6,c5,c0,a0,g5,b0,d3,c8],0x1000000000480000000000000000000),
([d0,c5,c0,a0,k4,b0,c7,c8],0x100001b01c000000020000000000000000),
([d0,c5,c0,a0,s1,b0,c7,c8],0x1000001cb00000006b0070001cb000000001b000),
([d0,c5,c0,a0,l9,b0,c7,c8],0x1000001c00000002005b001b000000000000),
([d0,c5,d5,a0,b0,c9,c7,c8],0x1003a2803d02800005b00003d05b05b002d03d000018e0000000),
([d0,c5,d5,a0,b0,h7,c7,c8],0x1003a104b06e04b00000018d04b0000005b05b000000000),
([d0,c5,d5,a0,b0,c7,c8,e9],0x10019b000000019b003a0019b0001f1000000000003a03a),
([d0,c5,d5,a0,b0,c7,c8,d2],0x1002e0028000005b03f05b05b02e00005b002d005b010000003a),
([d0,c5,d5,a0,b0,c7,c8,j3],0x10049049010000003f00049018d005b05b00005b03a000003a0),
([d0,c5,d5,a0,b0,c7,c8,d1],0x1001e01e0000001e001001e06e002800028000000000),
([c6,c5,c0,a0,f9,b0,d3,c8],0x1000002d06f00000000000000000000018f0),
([d0,c5,c0,a0,b0,h8,c7,c8],0x10001b1990001d90001b001b01990199003a01b019901b001d906b0001b0000),
([d0,c5,c0,a0,b0,f5,c7,c8],0x1001d901c0000000003b00001d901d900001d90000000),
([d0,c5,c0,a0,b0,t8,c7,c8],0x1001b01c028000000001fe0000000002990402e900000),
([d0,c5,c0,a0,b0,s8,c7,c8],0x10001cb0000000006b07000000000001b0000),
([d0,c5,c0,a0,b0,g8,c7,c8],0x100018c0018c0000000207020000028000000000),
([d0,c5,g6,a0,b0,c7,c8,d2],0x1001fb001fb0000000002e005b001fb00000000000),
([d0,c5,c0,a0,b0,c7,c8,t9],0x1001c000000000002ea00100000000000100),
([d0,c5,c0,a0,b0,c7,c8,n0],0x1001cc01cc000000007002000000000000000),
([u3,c5,c0,a0,b0,c7,c8,d1],0x1007a07a000000005800580001f00028000000000),
([d0,c5,c0,a0,b0,c7,c8,u2],0x1001c2ee0000000007002ed000000000000000),
([d0,c5,c0,a0,b0,c7,c8,g0],0x1001c000000000001ad00280000000000000),
([d0,c5,c0,a0,b0,c7,e9,d1],0x10002f800000000002ef0000002800000000028),
([d0,c5,c0,a0,i3,c7,c8,d1],0x10001ff00000000001e9000000280000101ff0000),
([d0,c5,c0,a0,c9,d4,c7,c8],0x1000001a80000028001bd0001bd02d01a80001ea01ea0000000),
([d0,c5,c0,a0,c9,c7,c8,d1],0x10001cf02880000000001eb002800401cf002880288028028002800028),
([c6,c5,c0,a0,L2,b0,c7,c8],0x1000006f0000002020000000000000000),
([c6,c5,c0,a0,K4,b0,c7,c8],0x10000018c00000000000000000000000),
([c6,c5,c0,a0,s7,b0,d3,c8],0x1000004904800048000490000000000000000),
([c6,c5,d9,a0,b0,u4,c7,c8],0x10079101c903a00000003a01c90000001bc00001bc01bc000001bc),
([c6,c5,d9,a0,b0,c7,c8,u5],0x1001f90010000001be0079003a001980000019803a01980198018b003a0198),
([c6,c5,d9,a0,b0,c7,c8,d1],0x1005f05f0000000010003a002f0002f00002f02f00002f),
([c6,c5,c0,a0,L0,b0,d3,c8],0x10001df6f01aa00003f00486f00001aa000006f0000006f001aa0),
([c6,c5,c0,a0,b0,f2,d3,c8],0x10001d0000000000000007c00000006f000),
([c6,c5,c0,a0,b0,I7,c7,c8],0x10005c0002a000000070003c05c00002a0000000),
([c6,c5,f3,a0,b0,c9,c7,c8],0x10001ec00000002800000000002a802a80000000),
([d8,c5,c0,a0,b0,c9,c7,c8],0x1001b01c0000000000000000001a90000000),
([k2,c5,c0,a0,b0,c9,c7,c8],0x10001c0000000000000000001a90000000),
([c6,c5,c0,a0,b0,J0,c7,c8],0x10003001cd0001ab000001990003c01ab01cd001ab01ab00030001990),
([c6,c5,c0,a0,b0,c9,d3,c8],0x10001d00000002d00000000007c07c0000003d0),
([c6,c5,c0,a0,b0,c9,i9,c8],0x100030000003018d0003000000019f019f0001b00040),
([c6,c5,c0,a0,b0,F4,c7,c8],0x10001c901000000001fe00000000002902901fe029002990),
([c6,c5,c0,a0,b0,t8,c7,c8],0x10000000000001fe000000000299001bc00000),
([c6,c5,c0,a0,b0,F6,c7,c8],0x105f005f0000000000706b0000000002f010290010),
([c6,c5,c0,a0,b0,H4,c7,c8],0x1000000000000000000000002f00000),
([c6,c5,c0,a0,b0,K2,c7,c8],0x10001ae000001ae00000000000000000000),
([c6,c5,c0,a0,b0,u8,c7,c8],0x100018c0018c0000000002000000000000020),
([c6,c5,c0,a0,b0,u4,c7,c8],0x10001c901d00000002f901c900000000001bc01bc00000),
([c6,c5,c0,a0,b0,H9,c7,c8],0x100029e01d000000000000000000000000),
([p0,c5,c0,a0,b0,i4,c7,c8],0x1005807a000000019c0580580000001f040000001d01d05801d),
([c6,c5,c0,a0,b0,H8,c7,c8],0x10001c90000000028a028a00000000000028a00028a0),
([c6,c5,c0,a0,b0,J4,c7,c8],0x10002ff00000002d02a902a90401ed000000000040002a90),
([c6,c5,c0,a0,b0,M3,c7,c8],0x100029e000000003c029e00000004000000000),
([c6,c5,c0,a0,b0,i4,d3,c8],0x10001e001df00004801ef001e019000007c0000001d0001e0),
([c6,c5,c0,l7,b0,d4,c7,c8],0x1000002b003c02b00000000000000000000),
([c6,c5,c0,a0,b0,I2,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,I4,c7,c8],0x100000000002d001ad0000000000000000),
([c6,c5,c0,a0,b0,J6,c7,c8],0x10001dc000000000070002a00040000000040),
([c6,c5,c0,j9,b0,d4,c7,c8],0x10002b002b006a02b000000000002d000000018020),
([c6,c5,c0,a0,b0,g8,c7,c8],0x10002b002b0000000070200000000000000),
([c6,c5,c0,a0,b0,J7,c7,c8],0x10002b04e02b00000000702000000000000020),
([c6,c5,c0,a0,b0,M9,c7,c8],0x100018c01af018c0019d01fd00000702000000000000020),
([c6,c5,c0,a0,b0,d4,d3,c8],0x1004802d002d00480480000019004b0007c02d03890000004804b0),
([c6,c5,c0,a0,b0,G3,c7,c8],0x10005f0000000000706b0000000002f00000),
([c6,c5,c0,a0,b0,L6,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,I1,c7,c8],0x100019d0019d00000000706b00019d00000000000),
([c6,c5,c0,a0,b0,I6,c7,c8],0x10000000000000000000000000000),
([d8,c5,c0,a0,b0,c7,e4,c8],0x101b0000000000000001a9000000000000),
([c6,c5,c0,a0,b0,c7,H5,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,L7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,J1,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,H2,c8],0x10000000000007000000000001c00001c0),
([c6,c5,c0,a0,b0,c7,H6,c8],0x100000000000070000000000000000),
([c6,c5,c0,a0,b0,c7,i9,c8],0x1000002c01cd0001ab3000701990000019f0000001b790001990),
([c6,c5,c0,a0,b0,c7,L8,c8],0x100018c00000000070000000000000000),
([c6,c5,c0,a0,b0,c7,M1,c8],0x1000000000000700000000000000018c0),
([c6,c5,f3,a0,b0,c7,c8,d2],0x1001ec001ed000000000000000000000000),
([d8,c5,c0,a0,b0,c7,c8,d2],0x1001c0000000000000001e800000000000),
([k2,c5,c0,a0,b0,c7,c8,d2],0x1001c00000000000000000000000000),
([c6,c5,c0,k3,b0,c7,c8,d2],0x1002b003c000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,F5],0x1000000000000003c000003c000000019801bb0),
([c6,c5,c0,a0,b0,c7,c8,t9],0x10000000000000000000000000019800),
([c6,c5,c0,a0,b0,c7,c8,u7],0x1000000000000000000000000002f00),
([c6,K1,c0,a0,b0,c7,c8,j3],0x1002c003c0000003c02ab02ab00000000001f000002ab0),
([c6,c5,c0,a0,b0,c7,c8,u5],0x100000000001be00002be00000000000002be0),
([c6,c5,c0,a0,b0,c7,c8,I0],0x10000000000000000000000000002fc0),
([K3,c5,c0,a0,b0,c7,c8,s5],0x1001c00000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,H1],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,I3],0x1000000000000001ad00000000000001ad0),
([c6,c5,c0,a0,b0,c7,c8,L5],0x1000000000000002aa00000000000002aa0),
([c6,c5,c0,a0,b0,c7,c8,J2],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,J3],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,I5],0x100000000003c0000000000000000020),
([c6,c5,c0,a0,b0,c7,c8,J5],0x10000000000000000000000000000),
([c6,c5,f3,a0,b0,c7,c8,d1],0x1001ec0000000000000000000000000280),
([d8,c5,c0,a0,b0,c7,c8,d1],0x1001c00000000000000000000000000),
([k2,c5,c0,a0,b0,c7,c8,d1],0x1001c00000000000000000000000000),
([c6,c5,M8,a0,b0,c7,c8,d1],0x100600000000000000000000000000),
([M7,c5,c0,a0,b0,c7,c8,d1],0x1001c00000000000000000000000000),
([p3,c5,c0,a0,b0,c7,c8,d1],0x1001c00000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,u2],0x10000000000000000000000000000),
([d8,c5,c0,a0,b0,c7,c8,t0],0x1001c00000000000000000000000000),
([c6,c5,f3,a0,b0,c7,c8,g0],0x1001ec00000000000000000000000000),
([d8,c5,c0,a0,b0,c7,c8,g0],0x1001c00000000000000000000000000),
([k2,c5,c0,a0,b0,c7,c8,g0],0x1001c00000000000000000000000000),
([c6,c5,c0,a0,b0,c7,c8,J8],0x10000000000000000000000000002aa0),
([d8,c5,c0,a0,b0,c7,c8,d7],0x100000019e0001c00007a000000000000001c0),
([d8,c5,c0,a0,b0,c7,c8,k0],0x10000000000000000000000000007a0),
([c6,c5,c0,k3,b0,c7,c8,d7],0x100003c003c0002ac00002ac0000003c00000002b02ac0),
([p3,c5,c0,a0,b0,c7,c8,d7],0x100000019e0001c00007a000000000000001c0),
([c6,c5,c0,k3,b0,c7,c8,j8],0x100003c00000000000000000000003f00),
([p3,c5,c0,a0,b0,c7,c8,k0],0x10000000000000000000000000007a0),
([c6,c5,c0,a0,b0,c7,c8,I8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,d2,j3],0x100000000003c0000000003c000000002fe0),
([c6,c5,c0,a0,b0,c7,e9,d1],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,c7,r7,d7],0x10000003c0001c00002bd000000000000001c0),
([d8,c5,c0,a0,b0,c7,d1,d7],0x100000019e0007a00007a000000000000007a0),
([c6,c5,c0,a0,b0,n9,e4,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,b0,n9,e8,c8],0x10000000000001a0000000000000000),
([c6,c5,c0,a0,b0,e4,o6,c8],0x1000000000000000000000000000380),
([c6,c5,c0,a0,b0,e4,d1,d7],0x10000000001ba00001e000000019d00000001e0),
([c6,c5,c0,a0,b0,d3,K6,c8],0x1000006f0000000000007c0000079001d0000),
([c6,c5,c0,a0,b0,d3,K7,c8],0x1000006f00000000000000000000002e0),
([c6,c5,c0,a0,b0,d3,K9,c8],0x10490000486f00001fd0480019000007c0000000000490),
([c6,c5,c0,a0,b0,d3,L1,c8],0x101e01e00001df6f0048002d0019000007c0000001d00001e0),
([c6,c5,c0,a0,b0,d3,c8,g9],0x1001b001b0000000000007c000000001b0000),
([c6,c5,c0,a0,b0,d3,c8,d2],0x1004e004e000000000000000000000002e0),
([c6,c5,c0,a0,b0,d3,c8,i0],0x100490490486f0000029804801904900007c4800000000000490),
([c6,c5,c0,a0,b0,d3,c8,d1],0x1001e01e000048000019000007c0000001d000001e0),
([c6,c5,c0,a0,b0,o6,e8,c8],0x10000001df00002b002000000000000000380),
([c6,c5,c0,a0,b0,j7,c8,d2],0x100000004e00004e000000000000000040),
([c6,c5,c0,a0,b0,o5,c8,d7],0x1000000005c02b05c000000000000000003d0),
([c6,c5,c0,a0,n7,c9,c7,c8],0x10000000000000000000000000000),
([c6,c5,c0,a0,l6,c9,c7,c8],0x10000000000000000000002f002f00000),
([c6,c5,c0,a0,f2,i4,c7,c8],0x1000000000001e901e90000000000001d0000),
([c6,c5,c0,a0,c9,h7,c7,c8],0x10000401a800000000000401a800000000001bd018e),
([c6,c5,c0,a0,c9,i4,c7,c8],0x10000000000001eb0000000029f029f00040001eb0),
([c6,c5,c0,a0,i3,c7,c8,d1],0x10001ff00000000001e90000000000101ff0000),
([c6,c5,c0,a0,n7,c7,e8,c8],0x100100000000000000000000000000),
([c6,c5,c0,l7,c9,d4,c7,c8],0x10002a005c00305c00000000305c0006a00000019a028018e),
([c6,c5,c0,a0,c9,g8,c7,c8],0x1000000000000000000000000000280),
([d8,c5,c0,a0,c9,c7,c8,d1],0x10019e001a90000000000000030000000002803),
([c6,c5,c0,a0,c9,c7,d1,d7],0x100000000000001cf000000000000001cf02ba),
([c6,c5,c0,a0,i4,d4,c7,c8],0x10001b9001b9001b901b900028b028b01b90028b00002d03880000019c01b9028b0),
([c6,c5,c0,a0,h7,c7,c8,d1],0x1002cb02cb000000001ee0000040000001d000002ca0),
([c6,c5,c0,a0,g8,c7,e8,c8],0x1001000018c000000200000000000000018c0),
([c6,c5,c0,j2,b0,c7,c8,d2],0x1000000000000000001b00000000000),
([c6,e5,c0,e3,a0,b0,c7,c8],0x1000000001af00000000000000000000),
([c6,c5,c0,b0,c9,I9,c7,c8],0x1000006000000000300000002a0000000),
([c6,c5,c0,b0,o8,c7,c8,d2],0x100002a00000004e000000000000000040),
([c6,c5,c0,b0,d4,c7,c8,j3],0x1001be01be03b01be01be0001be0002cc00006a3c03c000300000002cc0),
([c6,j1,c0,a0,b0,c9,c7,c8],0x100001d00000019a001d8001d8018e03c018a03b0000001d029006c06c),
([d0,f8,c0,a0,b0,c9,c7,c8],0x1000028000000001d80000000006c0402e800000),
([d0,f8,c0,a0,b0,c7,c8,d2],0x1000000000000029a003a001e81b0000004028d003a00),
([d0,e0,c0,a0,b0,c9,c7,c8],0x100001000000001d80000000006c01018a00000),
([c6,f8,c0,a0,b0,c9,c7,c8],0x10000000000001d80000000000000000),
([c6,f8,c0,a0,b0,c7,c8,d2],0x1000000000000029a000000000000000),
([c6,r6,c0,a0,b0,c9,c7,c8],0x10000100000019a00000019a019a00000000000),
([c5,f8,c0,a0,n5,b0,c7,c8],0x100000000000029c00001029c000003a029c00000),
([c6,n6,c0,a0,b0,c9,c7,c8],0x10000000000000000000000000000),
([c6,n6,c0,a0,b0,c7,e4,c8],0x10000000000000000000000000000),
([s2,e0,c0,a0,b0,c9,c7,c8],0x10000000000000000000001d0018a00000),
([c6,r8,c0,a0,b0,c9,c7,c8],0x100000000000000000000040000000),
([c6,e5,c0,a0,b0,c7,c8,d2],0x10000000000000000000000000000),
([c6,e5,c0,a0,b0,c7,c8,u7],0x1000000000000000000000000002d00),
([c6,e0,c0,a0,c9,c7,c8,d1],0x10002ba00000000000000000101d01002f002f010),
([c6,d5,c0,a0,b0,f5,c7,c8],0x1000000001ae000000003c01ae04e0000000000),
([c6,u9,c0,a0,b0,f5,c7,c8],0x1004e00003b0000000000780289007804e00000003b029),
([c6,g6,c0,a0,b0,c9,c7,c8],0x1004e0040000002d01ac01ac0303c00028e03b0000000001ac0),
([c5,f8,c0,a0,b0,c7,c8,e9],0x10029d000280000000029d003a01bb01de1b004001bb004029d0401bb01bb0),
([c5,e0,c0,a0,b0,c7,c8,e9],0x100000000000000001982b901de00198001bb00001000),
([c5,e0,c0,a0,b0,c7,c8,l5],0x100000000000000002f01e8002f001d000029000),
([c6,c0,j4,a0,f9,b0,c7,c8],0x1000000000000000002fd00000000000),
([c6,c0,s3,a0,b0,c7,c8,d2],0x10000000000000000000000000000),
([c6,c0,j4,a0,b0,c9,c7,c8],0x100000000002d00000001ac00005a0000000),
([c6,c0,s4,a0,b0,c7,c8,d2],0x10000000000000000000000000000),
([c6,c0,M5,a0,b0,f5,c7,c8],0x1004e0000000007802bf00784e00000004e3b000000294e0),
([c6,c0,j9,a0,b0,c9,c7,c8],0x1004e006e0000002d002af000000000000000028f),
([d0,c0,a0,b0,c9,c7,c8,d2],0x1000001b000400028f00002d01ac001ac0002d0000000),
([c6,c0,a0,l9,b0,c9,c7,c8],0x10000000000000000000000000000),
([c6,c0,a0,k4,b0,c7,c8,d2],0x10000000000000000000000000000),
([c6,c0,a0,l9,b0,c7,e4,c8],0x10000000000000000000000000000),
([c6,c0,a0,b0,h8,c7,e4,c8],0x10000000000001ab0060001ab00000000000199),
([c6,c0,a0,b0,f5,c7,c8,d2],0x1000000000004e000004e000000000000),
([c6,c0,a0,b0,c9,c7,c8,j8],0x10000000000000002c8028e000000000000),
([c6,c0,a0,b0,c9,e4,c8,d7],0x100003000000005c02c005c00000000000003d),
([c6,c0,a0,c9,d4,c7,c8,d2],0x1002c8002a002a000003f02a02a00302d000003f018e000002a02d),
([c6,c0,a0,c9,c7,e4,c8,d1],0x100000006800002a001ba000001ba000030000001cf),
([c6,c0,a0,c9,c7,c8,d2,d1],0x10000000000006e000004000000000004),
([c5,c0,a0,n5,b0,c7,c8,e9],0x1002eb000001b201b00000000002bb002bb001000000),
([c5,c0,a0,l8,b0,g8,c7,c8],0x10002b002b00000000000002020200000000),
([c5,c0,a0,g5,b0,c7,c8,e9],0x1001f9000001b201b0000000000002df00198000000),
([c5,c0,a0,g5,b0,c7,c8,l5],0x1005f05f00001b01b0000000001a00018b002f000000),
([c5,c0,a0,l8,b0,c7,c8,d1],0x1005f05f00001000000000200001d00000000),
([c5,c0,a0,b0,i3,c7,c8,e9],0x1002ec00000010000000029b0029b00000004000),
([c5,c0,a0,b0,i3,c7,c8,g9],0x1001bc00000010000000029b001c90000000000),
([c5,c0,a0,b0,l6,c7,l0,c8],0x102f00000000000000001c0001a000002f02f00),
([c5,c0,a0,b0,f2,c7,c8,e9],0x1001f900000000000000000000000198000),
([c5,c0,a0,b0,l6,c7,c8,g9],0x1002f000000000000001d00001a00000000),
([c6,c5,d6,c0,a0,c9,d4,c7,c8],0x1000000000000000002d002d00000002c9002d00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
noncomputable def b25_D7 : List StD := ([
([e5,d9,a0,b0,c7,c8],0x1018a00000018b018a0001f2d018a0001f),
([c6,c5,j1,a0,b0,d3,c8],0x1000000000000000000000),
([O3,c5,f3,a0,b0,c7,c8],0x100000000280000000000000),
([d0,c5,f3,a0,b0,c7,c8],0x1000000002ae0000000000000),
([d0,c5,c0,a0,b0,N2,c8],0x1000000001ce001f00000000000),
([d0,c5,c0,a0,b0,i9,c8],0x100000000199003a00000000000),
([d0,c5,c0,a0,N1,c7,c8],0x101fa00000001fa001f01b01fa001f01f01de1b01fa01b000),
([c6,c5,d9,a0,b0,N9,c8],0x100000048000000000000000),
([c6,c5,d9,a0,b0,d3,c8],0x100000048000000000000000),
([c6,c5,d9,a0,N8,c7,c8],0x10000001b907901b90000000000000),
([c6,c5,c0,a0,b0,O5,c8],0x101fc003f0480480001fc001fc003f002dd0003f0001fc0),
([p0,c5,c0,a0,b0,d3,c8],0x100000001b07a0000000000000),
([c6,c5,v0,a0,b0,c7,c8],0x1000000000000000000000),
([d8,c5,f3,a0,b0,c7,c8],0x1000000000000000000000),
([k2,c5,f3,a0,b0,c7,c8],0x1000000000000000000000),
([c6,c5,f3,a0,b0,c7,c8],0x1000000000000000000000),
([c6,c5,O2,a0,b0,c7,c8],0x1000000000000000000000),
([c6,c5,c0,O4,b0,d3,c8],0x1000000000000000000000),
([P2,c5,c0,a0,b0,d3,c8],0x1000000000000000000000),
([d8,c5,c0,a0,b0,d3,c8],0x1000000000000000000000),
([c6,c5,c0,a0,b0,O1,c8],0x1000000000000000000000),
([d8,c5,c0,a0,h7,c7,c8],0x1000000000000000000000),
([c6,c5,c0,a0,O8,d3,c8],0x1018c003f029801fd0000000000000000),
([d0,c5,d5,c9,d4,c7,c8],0x1000001a80001a80003f01a800018e000000),
([c6,c5,c0,j2,b0,d3,c8],0x10000000000000000000001f),
([c6,c5,c0,b0,P1,d3,c8],0x100048001df0000000000000002b80),
([d0,f8,g6,a0,b0,c7,c8],0x10000000028d0001f000004028d0000),
([c6,e5,v0,a0,b0,c7,c8],0x1000000000000000000000),
([c6,e5,c0,a0,b0,O0,c8],0x1000000000000000000018b01b0),
([c6,e5,c0,a0,b0,d3,c8],0x1000000000000000000000),
([c6,e5,c0,a0,h7,c7,c8],0x1000000000000000000000),
([c5,j1,c0,j2,b0,c7,c8],0x1000000001a01a00000000029000),
([c5,N0,c0,a0,b0,c7,c8],0x1000000000000000000000),
([e5,d9,c0,a0,b0,c7,c8],0x100000001a01a0000000000001a0),
([c6,d9,N7,a0,b0,c7,c8],0x10000002dc000007902db000000000),
([d0,g6,a0,b0,c9,c7,c8],0x1001fb0040000002d0028e00018e000000),
([c6,c0,a0,O7,b0,d3,c8],0x1000000000000000000000),
([c6,c0,k3,b0,c9,c7,c8],0x1000000000000000000000),
([c6,c0,a0,b0,P0,d3,c8],0x10000000000000000000002b8),
([c6,c0,j9,c9,d4,c7,c8],0x10002a00006a02af00000000000019a028f),
([c6,c0,a0,c9,e4,d1,d7],0x10000000001ba0000000000001cf),
([c5,c0,a0,N6,b0,c7,c8],0x1000000000000000000000),
([c5,c0,a0,O6,b0,d3,c8],0x1000000000000000000000),
([c5,c0,a0,N3,b0,c7,c8],0x10000000000006b000002d90000),
([c5,d9,a0,b0,c7,c8,e9],0x1001f90000000000000019800000),
([c5,d9,a0,b0,c7,c8,l5],0x1005f05f00000000018b00002f00000),
([c5,c0,a0,b0,O9,d3,c8],0x1000000000000000000000),
([c5,c0,a0,b0,N4,c7,c8],0x10000000000002ad01b003a01b02ad0002da06b),
([c5,c0,a0,b0,N5,c7,c8],0x10000000000006b000000000),
([c5,c0,a0,i3,c7,e9,d1],0x10002d800000000002cf0000002800)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
def b25_D6 : List StD := []
theorem b25_I6 : LevelN false b25_T 6 b25_D6 := by intro s h; cases h
theorem b25_C7x0:lv false b25_T b25_t 6 b25_D6 b25_D7 0:=lF (by decide +kernel)
theorem b25_C7x1:lv false b25_T b25_t 6 b25_D6 b25_D7 1:=lF (by decide +kernel)
theorem b25_C7x2:lv false b25_T b25_t 6 b25_D6 b25_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I7 : LevelN false b25_T 7 b25_D7 := levelStep b25_B b25_W b25_I6 (chunks 24 b25_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C7x0
  · exact b25_C7x1
  · exact b25_C7x2
  ))
theorem b25_C8x0:lv false b25_T b25_t 7 b25_D7 b25_D8 0:=lF (by decide +kernel)
theorem b25_C8x1:lv false b25_T b25_t 7 b25_D7 b25_D8 1:=lF (by decide +kernel)
theorem b25_C8x2:lv false b25_T b25_t 7 b25_D7 b25_D8 2:=lF (by decide +kernel)
theorem b25_C8x3:lv false b25_T b25_t 7 b25_D7 b25_D8 3:=lF (by decide +kernel)
theorem b25_C8x4:lv false b25_T b25_t 7 b25_D7 b25_D8 4:=lF (by decide +kernel)
theorem b25_C8x5:lv false b25_T b25_t 7 b25_D7 b25_D8 5:=lF (by decide +kernel)
theorem b25_C8x6:lv false b25_T b25_t 7 b25_D7 b25_D8 6:=lF (by decide +kernel)
theorem b25_C8x7:lv false b25_T b25_t 7 b25_D7 b25_D8 7:=lF (by decide +kernel)
theorem b25_C8x8:lv false b25_T b25_t 7 b25_D7 b25_D8 8:=lF (by decide +kernel)
theorem b25_C8x9:lv false b25_T b25_t 7 b25_D7 b25_D8 9:=lF (by decide +kernel)
theorem b25_C8x10:lv false b25_T b25_t 7 b25_D7 b25_D8 10:=lF (by decide +kernel)
theorem b25_C8x11:lv false b25_T b25_t 7 b25_D7 b25_D8 11:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I8 : LevelN false b25_T 8 b25_D8 := levelStep b25_B b25_W b25_I7 (chunks 24 b25_D8 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C8x0
  · exact b25_C8x1
  · exact b25_C8x2
  · exact b25_C8x3
  · exact b25_C8x4
  · exact b25_C8x5
  · exact b25_C8x6
  · exact b25_C8x7
  · exact b25_C8x8
  · exact b25_C8x9
  · exact b25_C8x10
  · exact b25_C8x11
  ))
theorem b25_C9x0:lv false b25_T b25_t 8 b25_D8 b25_D9 0:=lF (by decide +kernel)
theorem b25_C9x1:lv false b25_T b25_t 8 b25_D8 b25_D9 1:=lF (by decide +kernel)
theorem b25_C9x2:lv false b25_T b25_t 8 b25_D8 b25_D9 2:=lF (by decide +kernel)
theorem b25_C9x3:lv false b25_T b25_t 8 b25_D8 b25_D9 3:=lF (by decide +kernel)
theorem b25_C9x4:lv false b25_T b25_t 8 b25_D8 b25_D9 4:=lF (by decide +kernel)
theorem b25_C9x5:lv false b25_T b25_t 8 b25_D8 b25_D9 5:=lF (by decide +kernel)
theorem b25_C9x6:lv false b25_T b25_t 8 b25_D8 b25_D9 6:=lF (by decide +kernel)
theorem b25_C9x7:lv false b25_T b25_t 8 b25_D8 b25_D9 7:=lF (by decide +kernel)
theorem b25_C9x8:lv false b25_T b25_t 8 b25_D8 b25_D9 8:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I9 : LevelN false b25_T 9 b25_D9 := levelStep b25_B b25_W b25_I8 (chunks 24 b25_D9 9 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C9x0
  · exact b25_C9x1
  · exact b25_C9x2
  · exact b25_C9x3
  · exact b25_C9x4
  · exact b25_C9x5
  · exact b25_C9x6
  · exact b25_C9x7
  · exact b25_C9x8
  ))
theorem b25_C10x0:lv false b25_T b25_t 9 b25_D9 b25_D10 0:=lF (by decide +kernel)
theorem b25_C10x1:lv false b25_T b25_t 9 b25_D9 b25_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I10 : LevelN false b25_T 10 b25_D10 := levelStep b25_B b25_W b25_I9 (chunks 24 b25_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C10x0
  · exact b25_C10x1
  ))
theorem b25_C11x0:lv false b25_T b25_t 10 b25_D10 b25_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I11 : LevelN false b25_T 11 b25_D11 := levelStep b25_B b25_W b25_I10 (chunks 24 b25_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C11x0
  ))
theorem b25_L : LowN false b25_R b25_T 12 := lowSearch b25_B b25_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b25_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b25_T
theorem graph_proper : proper graph := (baseOK_ok b25_B).prop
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
  have b := baseOK_ok b25_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b25_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b25_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282365415603361174764606049273036800 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [16, 17]⟩]
theorem wfits : FanInTwo ⟨wg, 18⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = ffun x := by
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
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 12 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b25_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b19_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_105116__k12

theorem PEqualNP.Outside.V_meta_105116__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603361174764606049273036800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603361174764606049273036800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_105116__k12.wg, 18⟩, PEqualNP.Outside.V_meta_105116__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_105116__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_105116__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
