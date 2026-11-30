import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109681__k12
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
  bif Nat.blt i 596 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 598 then (match t.seps[i-596]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 688 then (match t.kws[i-598]? with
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
  | i::l,c => bif Nat.blt i 596 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 598 then (match t.seps[i-596]? with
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
    cases h1 : Nat.blt i 596
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 598
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-596]? with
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
      cases h1 : Nat.blt i 596
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 598
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 688
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-598]? with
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
          cases hg : t.seps[i-596]? with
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
    (fun i _ ih c => bi (Nat.blt i 596)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 598)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 596))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 596)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 598)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 596))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 596 = i - 596 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-596]? <;> rfl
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
  bi (Nat.blt i 688) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 688
  · have g : ¬ i < 688 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 596 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 598 = false := by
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

def c7:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c8:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c0:=0xffffffff00000000ffffffff00000000
def c5:=0xffffffffffffffff0000000000000000
def u8:=oA c8 c7
def L8:=oO c8 c7
def M0:=oD c8 c7
def L9:=oD c7 c8
def d6:=oA c6 c7
def M1:=oO c6 c7
def M3:=oD c6 c7
def M2:=oD c7 c6
def p0:=oA c6 c8
def M4:=oO c6 c8
def Y8:=oD c6 c8
def D9:=oD c8 c6
def o9:=oA a0 c7
def Y7:=oO a0 c7
def H1:=oD a0 c7
def u9:=oD c7 a0
def e6:=oA a0 c8
def d4:=oO a0 c8
def p3:=oD a0 c8
def v0:=oD c8 a0
def e0:=oA a0 c6
def v1:=oO a0 c6
def k4:=oD a0 c6
def M5:=oD c6 a0
def e8:=oA b0 c7
def E1:=oD c7 b0
def i9:=oA b0 c8
def d5:=oO b0 c8
def x3:=oD c8 b0
def c9:=oA b0 c6
def s4:=oO b0 c6
def k5:=oD b0 c6
def q2:=oD c6 b0
def d0:=oA b0 a0
def j8:=oO b0 a0
def l9:=oD b0 a0
def j6:=oD a0 b0
def E5:=oA c0 c8
def O3:=oD c8 c0
def e5:=oA c0 c6
def u2:=oO c0 c6
def p4:=oD c0 c6
def x5:=oD c6 c0
def d1:=oA c0 a0
def g0:=oO c0 a0
def z3:=oD a0 c0
def d7:=oA c0 b0
def k7:=oO c0 b0
def n4:=oD c0 b0
def s5:=oD b0 c0
def d9:=oA c5 c7
def j1:=oA c5 c6
def d8:=oA c5 a0
def i3:=oO c5 a0
def d2:=oA c5 b0
def r7:=oO c5 b0
def d3:=oA c5 c0
def g6:=oO c5 c0
def a39:=oA u8 c6
def a3a:=oD c6 u8
def a3b:=oA u8 a0
def a3c:=oD a0 u8
def a0h:=oD L8 u8
def Z1:=oO M0 c6
def Z2:=oD c6 M0
def Y9:=oO L9 c6
def Z0:=oD c6 L9
def a3d:=oD c8 d6
def a3e:=oA d6 a0
def f2:=oO d6 a0
def a3f:=oD a0 d6
def g5:=oA d6 b0
def f5:=oO d6 c0
def a04:=oO d6 L9
def a05:=oD M1 M0
def a0i:=oD M1 d6
def Z5:=oO M3 c8
def Z6:=oD c8 M3
def a03:=oD L8 M3
def Z3:=oO M2 c8
def Z4:=oD c8 M2
def a06:=oO M2 u8
def a3g:=oO M2 L9
def L4:=oA p0 a0
def H2:=oD a0 p0
def Y2:=oA p0 b0
def Y3:=oD b0 p0
def a0U:=oD a0 D9
def a0V:=oD b0 D9
def Z7:=oO o9 c8
def M6:=oD c8 o9
def Z8:=oO o9 c6
def M7:=oD c6 o9
def a0j:=oA o9 b0
def N0:=oO o9 b0
def a0k:=oD o9 b0
def a0l:=oD b0 o9
def a08:=oO o9 u8
def E3:=oO o9 L9
def a0d:=oO o9 d6
def Z9:=oA Y7 c8
def a00:=oD Y7 c8
def a01:=oA Y7 c6
def a02:=oD Y7 c6
def a07:=oA Y7 L8
def a0c:=oA Y7 M1
def a09:=oO H1 M0
def a0e:=oO H1 M3
def E2:=oD c8 u9
def a0m:=oA u9 b0
def N1:=oO u9 b0
def a0n:=oD u9 b0
def N2:=oD b0 u9
def M8:=oO u9 L9
def M9:=oO u9 M2
def x2:=oO e6 c6
def s3:=oD c6 e6
def H3:=oA e6 b0
def v2:=oO e6 b0
def a0q:=oD e6 b0
def r5:=oD b0 e6
def a0f:=oO e6 p0
def a0a:=oA d4 c6
def a0b:=oD d4 c6
def e4:=oA d4 c0
def f4:=oA d4 c5
def E0:=oA d4 M4
def a0g:=oO p3 Y8
def a0r:=oA v0 b0
def N5:=oO v0 b0
def a0s:=oD v0 b0
def N6:=oD b0 v0
def D8:=oO v0 D9
def g4:=oA e0 b0
def a18:=oO e0 b0
def r6:=oD b0 e0
def j3:=oA e0 c0
def J4:=oO e0 c0
def E6:=oD c0 e0
def C6:=oA e0 c5
def C7:=oO e0 c5
def C4:=oA v1 b0
def z9:=oA v1 c0
def O9:=oA k4 b0
def z4:=oD b0 k4
def I3:=oA k4 c0
def B5:=oD c0 k4
def N3:=oD c8 e8
def q1:=oO e8 a0
def a0o:=oD a0 e8
def s6:=oO e8 c0
def k6:=oA e8 c5
def v3:=oO e8 o9
def a0u:=oO e8 u9
def a0p:=oO E1 a0
def N4:=oD a0 E1
def N7:=oO E1 L9
def a0w:=oO E1 o9
def x4:=oO E1 u9
def Y4:=oD c6 i9
def N8:=oO i9 a0
def L5:=oD a0 i9
def a19:=oO i9 D9
def t9:=oO i9 e6
def a0v:=oO i9 v0
def e7:=oA d5 c0
def e3:=oA d5 c5
def n5:=oA d5 M4
def l5:=oA d5 d4
def a0W:=oO x3 c6
def H9:=oD c6 x3
def a0t:=oO x3 a0
def H4:=oD a0 x3
def I1:=oO x3 p0
def L6:=oO x3 D9
def a0x:=oO x3 e6
def t8:=oO x3 v0
def a1l:=oO x3 e0
def v8:=oO c9 a0
def j9:=oD a0 c9
def h7:=oA c9 c0
def s7:=oO c9 c0
def B6:=oD c0 c9
def v9:=oA c9 c5
def r8:=oO c9 c5
def G4:=oA c9 Y7
def P7:=oO c9 e6
def a1j:=oD c9 e6
def k0:=oO c9 e0
def a1J:=oO c9 k4
def a1c:=oO c9 M5
def I0:=oA s4 a0
def v4:=oA s4 c0
def a1k:=oD s4 e6
def O8:=oA s4 v1
def a1D:=oD s4 M5
def v7:=oD s4 c9
def z5:=oD a0 k5
def z6:=oA k5 c0
def B8:=oD c0 k5
def I8:=oO k5 e6
def a1X:=oD e6 k5
def B7:=oD a0 q2
def E7:=oD c0 q2
def I7:=oO q2 e6
def a1S:=oD e6 q2
def n0:=oO q2 M5
def H5:=oO d0 c7
def h8:=oA d0 c0
def g8:=oO d0 c0
def P0:=oD d0 c0
def q4:=oD c0 d0
def k1:=oA d0 c5
def A0:=oO d0 c5
def x8:=oO d0 d6
def O0:=oD d6 d0
def a0O:=oD M3 d0
def O1:=oD p0 d0
def a0P:=oD Y8 d0
def a1h:=oO d0 D9
def a1e:=oD d0 D9
def H6:=oD j8 c7
def H7:=oD j8 c8
def F8:=oA j8 c0
def w6:=oA j8 c5
def H8:=oA j8 d6
def a0Q:=oA j8 M3
def O2:=oA j8 p0
def a0R:=oA j8 Y8
def E4:=oD j8 d0
def I4:=oA j6 c0
def P1:=oD c0 j6
def a0X:=oD c6 E5
def a0Y:=oD a0 E5
def a0Z:=oD b0 E5
def E9:=oO E5 p0
def a3l:=oO E5 e6
def a1r:=oO E5 e0
def P4:=oO E5 i9
def a1s:=oO E5 c9
def a1t:=oO E5 d0
def a1o:=oD d0 E5
def a17:=oD c6 O3
def O4:=oD a0 O3
def O5:=oD b0 O3
def v5:=oO O3 D9
def l0:=oO O3 x3
def a1z:=oO O3 d0
def a1w:=oD d0 O3
def I2:=oO e5 c8
def S0:=oO e5 a0
def p7:=oD a0 e5
def E8:=oO e5 b0
def q3:=oD b0 e5
def F7:=oA e5 c5
def x7:=oO e5 c5
def C1:=oO e5 e6
def a24:=oD e6 e5
def G2:=oA e5 d4
def P9:=oO e5 p3
def a25:=oD p3 e5
def C5:=oO e5 e0
def a1K:=oO e5 k4
def P2:=oO e5 M5
def S6:=oA e5 d5
def p8:=oO e5 c9
def a21:=oO e5 k5
def F0:=oO e5 q2
def a28:=oO e5 d0
def a26:=oD d0 e5
def a29:=oO e5 j6
def u3:=oA u2 a0
def w3:=oA u2 b0
def a1a:=oD u2 b0
def x6:=oA u2 v1
def w4:=oA u2 s4
def J0:=oA u2 d0
def a2a:=oD u2 d0
def R0:=oA u2 j6
def a2b:=oD u2 j6
def u4:=oD u2 e5
def a1b:=oD a0 p4
def O7:=oD b0 p4
def a1d:=oO p4 k5
def O6:=oD a0 x5
def B9:=oD b0 x5
def C0:=oO x5 M5
def I5:=oO x5 c9
def w5:=oO x5 q2
def a2h:=oO x5 d0
def a2d:=oD d0 x5
def a2i:=oO x5 j6
def j2:=oO d1 c8
def l6:=oO d1 b0
def m5:=oD b0 d1
def l7:=oA d1 c5
def A1:=oO d1 c5
def J6:=oO d1 d6
def S1:=oO d1 e8
def S7:=oA d1 d5
def C2:=oO d1 c9
def Q3:=oD d1 c9
def Q5:=oA d1 s4
def Q7:=oD s4 d1
def a22:=oO d1 k5
def a1Y:=oD d1 k5
def a1V:=oO d1 q2
def a1T:=oD d1 q2
def g9:=oO d1 d0
def P5:=oO d1 j6
def j0:=oA g0 b0
def f8:=oA g0 c5
def a3m:=oO g0 c5
def J9:=oA g0 d5
def r9:=oA g0 j8
def P3:=oD b0 z3
def a1P:=oD s4 z3
def a23:=oO z3 k5
def P6:=oO z3 d0
def m0:=oO z3 j6
def j4:=oO d7 c8
def m6:=oA d7 c5
def C9:=oO d7 c5
def J7:=oO d7 d6
def z8:=oO d7 e6
def a2x:=oD e6 d7
def a3p:=oA d7 d4
def Q0:=oO d7 p3
def a2y:=oD p3 d7
def F2:=oO d7 e0
def a1B:=oD d7 e0
def a1L:=oO d7 k4
def a1F:=oD d7 k4
def a1W:=oO d7 q2
def a2q:=oO d7 j6
def a2v:=oO d7 z3
def j5:=oA k7 c5
def a46:=oA k7 d6
def U1:=oA k7 e0
def R7:=oA k7 k4
def a1M:=oD k7 k4
def a2o:=oD k7 l9
def q6:=oD k7 d7
def a1E:=oO n4 e0
def a1O:=oO n4 k4
def a1N:=oO s5 k4
def a2s:=oO s5 d1
def i5:=oO d9 a0
def h9:=oO d9 c0
def A2:=oO d9 o9
def A4:=oA d9 d5
def y0:=oO d9 d0
def a3N:=oA d9 j8
def y1:=oO d9 d1
def S4:=oO d9 g0
def A3:=oO d9 d7
def U2:=oA d9 k7
def J5:=oO j1 a0
def C8:=oO j1 c0
def a3r:=oA j1 d4
def i0:=oO j1 e0
def a3v:=oA j1 d5
def p5:=oO j1 c9
def f7:=oO j1 e5
def a48:=oA j1 k7
def k2:=oO d8 c8
def u6:=oO d8 c6
def a3n:=oO d8 b0
def s8:=oO d8 c0
def G0:=oO d8 d6
def S2:=oO d8 e8
def D1:=oA d8 d5
def y2:=oO d8 c9
def n7:=oO d8 d0
def f3:=oO d8 d1
def a3K:=oA d8 d7
def K4:=oO d8 d7
def K5:=oA d8 k7
def f6:=oA i3 b0
def f9:=oA i3 c0
def a3Y:=oA i3 d6
def U0:=oA i3 e8
def K0:=oA i3 d5
def w1:=oA i3 c9
def m7:=oA i3 j8
def k8:=oA i3 g0
def K6:=oA i3 d7
def a3Z:=oA i3 k7
def i4:=oO d2 c8
def n6:=oO d2 c0
def a3s:=oA d2 d4
def a3C:=oO d2 c9
def i7:=oO d2 d1
def T6:=oA d2 g0
def e9:=oO d2 d7
def n8:=oA r7 c0
def a4a:=oA r7 d6
def K2:=oA r7 d1
def a3T:=oA r7 g0
def F9:=oA r7 k7
def p9:=oO d3 c6
def J8:=oO d3 d6
def o6:=oA d3 d4
def a3o:=oO d3 e8
def q8:=oA d3 d5
def y3:=oO d3 c9
def y5:=oO d3 d0
def a3M:=oA d3 j8
def o0:=oA g6 c7
def K8:=oA g6 d6
def s9:=oA g6 d4
def D5:=oA g6 e8
def s0:=oA g6 d5
def w2:=oA g6 c9
def A6:=oA g6 d0
def a3O:=oA g6 j8
def a3h:=oD a0 a39
def a3i:=oO a3a M5
def a0I:=oO a3b e8
def a0A:=oO a3b i9
def a3j:=oO a3d v0
def a0B:=oO a3e c9
def g7:=oA f2 b0
def m8:=oA f2 c5
def i6:=oA f2 j8
def a4g:=oA f2 k7
def a4f:=oA f2 d2
def a4h:=oA f2 r7
def a4i:=oA f2 g6
def i8:=oO g5 c0
def W7:=oO g5 d4
def w7:=oO g5 e0
def x9:=oO g5 e5
def a59:=oO g5 d1
def a57:=oO g5 g0
def p6:=oO g5 d7
def a5a:=oO g5 d8
def a5b:=oO g5 d3
def j7:=oA f5 c5
def G5:=oA f5 d5
def U9:=oA f5 c9
def a4j:=oA f5 j8
def a4k:=oA f5 i3
def a4l:=oA f5 d2
def a4m:=oA f5 r7
def a3k:=oO a3g u9
def Q2:=oO L4 x3
def N9:=oO L4 c9
def P8:=oO L4 q2
def Y5:=oO H2 j6
def a1f:=oD b0 a0U
def I9:=oD a0U O3
def a1g:=oD a0 a0V
def a0y:=oO M6 x3
def a0z:=oO M7 q2
def a0T:=oO a0k L9
def a0K:=oO E3 e8
def a0J:=oO E3 E1
def k9:=oA a01 i3
def a0S:=oD E2 e8
def a0D:=oO E2 i9
def a0C:=oO E2 x3
def a0E:=oD c6 a0n
def a0H:=oO M8 E1
def a1i:=oA x2 b0
def I6:=oD b0 s3
def L7:=oO s3 q2
def a2k:=oO H3 D9
def a2l:=oO H3 E5
def Q1:=oO a0q k4
def a2p:=oO a0q O3
def a3q:=oO e4 c5
def a4n:=oO e4 d6
def a4y:=oO e4 e8
def T3:=oA e4 d5
def a4E:=oO e4 d9
def a4L:=oO e4 d8
def V6:=oA e4 i3
def L0:=oO e4 d2
def a5N:=oO e4 g5
def a3t:=oO f4 c0
def a3J:=oA f4 d5
def a4J:=oO f4 d1
def a4K:=oA f4 g0
def a4P:=oO f4 d7
def a4u:=oO E0 g5
def a0L:=oD c6 a0s
def Y6:=oO D8 x3
def a3z:=oO g4 c0
def a2m:=oO g4 e5
def T1:=oO g4 d1
def a3w:=oO g4 d7
def A5:=oO g4 j1
def l4:=oO g4 d8
def w0:=oO g4 d2
def a2c:=oO a18 d1
def F6:=oA a18 k7
def a1A:=oO r6 c8
def a1C:=oD c0 r6
def F3:=oD r6 d1
def a2j:=oD r6 z3
def F1:=oO r6 s5
def Q8:=oO j3 e6
def C3:=oO j3 c9
def a2H:=oO j3 k5
def a27:=oO j3 j6
def A7:=oO j3 j1
def s1:=oO j3 d8
def w9:=oO j3 d3
def V0:=oO j3 g5
def a3x:=oA J4 c5
def a4S:=oA J4 d5
def Q6:=oD E6 d0
def a1Z:=oD E6 j6
def a3X:=oO C6 c9
def a3H:=oO C6 d1
def V7:=oA C7 d5
def a5e:=oA C7 d0
def a5B:=oA C7 f5
def a3D:=oA C4 g0
def a3F:=oA C4 i3
def S9:=oA z9 j8
def a3G:=oA z9 i3
def R3:=oD c8 O9
def a2n:=oO O9 p4
def a20:=oO O9 z3
def a1I:=oO O9 s5
def a1G:=oD c0 z4
def a2e:=oD z4 d1
def Q9:=oD z4 z3
def a2L:=oD a18 z4
def R4:=oO I3 k5
def R2:=oO I3 j6
def a1H:=oD c8 B5
def a1U:=oD B5 d0
def Q4:=oD B5 j6
def a2Q:=oD J4 B5
def G1:=oA q1 c5
def D4:=oA q1 i3
def a4w:=oA q1 g6
def D0:=oA s6 c5
def a4x:=oA s6 i3
def y8:=oA s6 g6
def o5:=oO k6 d0
def X1:=oO k6 d1
def q7:=oO k6 d7
def a0F:=oD c8 N4
def a0G:=oD c6 N4
def a0M:=oD x4 p3
def t0:=oO e7 a0
def a3u:=oO e7 c5
def a4o:=oO e7 d6
def G3:=oA e7 M4
def G8:=oO e7 d0
def a4F:=oO e7 d9
def a4Y:=oO e7 d8
def V9:=oA e7 i3
def W0:=oO e7 d2
def a5O:=oO e7 g5
def w8:=oO e3 a0
def S8:=oO e3 c0
def a3y:=oA e3 M4
def a4U:=oO e3 d0
def D7:=oO e3 d1
def a4W:=oA e3 g0
def a4Z:=oO e3 d7
def a5A:=oA e3 f5
def T5:=oO l5 d7
def A8:=oO l5 d2
def U7:=oO l5 g5
def V1:=oO l5 k6
def a0N:=oD c6 H4
def J2:=oD H4 O3
def F4:=oO t8 O3
def T0:=oA v8 c5
def a3A:=oA v8 g0
def T2:=oA v8 i3
def R5:=oD j9 e5
def R8:=oD j9 x5
def v6:=oO j9 z3
def R1:=oD j9 d7
def a2A:=oO h7 e6
def a2J:=oD e6 h7
def a2E:=oO h7 p3
def a2K:=oD p3 h7
def a2I:=oO h7 k4
def D3:=oO h7 j1
def q9:=oO h7 d2
def m9:=oO h7 d3
def K1:=oA s7 c5
def V4:=oA s7 d4
def a3B:=oA s7 g6
def a2N:=oA B6 s4
def U3:=oO v9 e0
def y9:=oO v9 e5
def a3I:=oO v9 d7
def a5i:=oO v9 j3
def G7:=oA r8 d4
def a5y:=oA r8 f2
def a5C:=oA r8 f5
def K3:=oA r8 C4
def X7:=oO G4 d8
def z0:=oA G4 i3
def a2M:=oD a1J r6
def a1Q:=oD c8 v4
def a1R:=oD a0 v4
def a2B:=oO v4 e6
def q5:=oA O8 u2
def R6:=oO O8 d1
def a2T:=oD O8 g4
def a2O:=oD c0 v7
def a2g:=oD z5 d7
def a31:=oD k7 z6
def a2R:=oD s7 B8
def a2z:=oD B7 e5
def a2w:=oD B7 x5
def u5:=oO n0 x5
def F5:=oO h8 c8
def J1:=oO h8 e6
def a2r:=oO h8 k5
def a32:=oD k7 h8
def y7:=oO h8 d8
def s2:=oO h8 d2
def y4:=oO h8 d3
def a4G:=oO h8 k6
def n9:=oA g8 c5
def a33:=oA g8 j8
def a4b:=oO g8 d8
def a40:=oO g8 d2
def o8:=oA g8 g6
def a2U:=oD g8 h8
def a2t:=oO P0 k5
def T4:=oO k1 c8
def a3L:=oO k1 c6
def l8:=oO k1 d1
def T9:=oO k1 d7
def a47:=oO A0 d1
def a4q:=oO x8 d1
def a4r:=oO x8 d8
def K7:=oA F8 i3
def a43:=oA w6 g0
def a3Q:=oA w6 k7
def L2:=oA w6 f2
def a5f:=oO H8 c0
def J3:=oO I4 P0
def a1m:=oD a0 a0X
def a1n:=oD b0 a0X
def a1p:=oD b0 a0Y
def a1q:=oD a0 a0Z
def a1u:=oD a0 a17
def a1v:=oD b0 a17
def a1x:=oD b0 O4
def a1y:=oD a0 O5
def a2P:=oO l0 k5
def a2X:=oO l0 z6
def a2Z:=oO l0 h8
def a3E:=oA S0 c5
def a2S:=oD u2 E8
def U5:=oO F7 c9
def V5:=oA x7 d4
def V8:=oA x7 d5
def a5z:=oA x7 f2
def a4N:=oO G2 j1
def a5H:=oO G2 g5
def a2G:=oO P9 q2
def a3W:=oO C5 j1
def a51:=oO S6 j1
def a58:=oA u3 s6
def U4:=oA w3 r8
def a2C:=oD x6 e6
def a2V:=oD x6 j3
def a35:=oD k7 w4
def a30:=oD w4 h7
def a34:=oO O7 a1a
def a2f:=oO B9 c8
def a2F:=oO B9 p3
def a3P:=oA j2 c5
def r0:=oO j2 d8
def X2:=oO j2 d2
def a5t:=oO j2 k1
def a2D:=oD l6 e6
def a4d:=oO l6 d8
def D2:=oA l6 r7
def a41:=oO l6 d3
def a2W:=oD l6 h8
def a3R:=oO l7 c8
def a3S:=oO l7 c6
def U6:=oO l7 d0
def T8:=oO l7 E5
def Y1:=oO l7 e3
def a4V:=oA A1 d5
def a4t:=oO J6 d8
def a4p:=oO J6 d3
def a4A:=oO S1 d8
def a4z:=oO S1 d3
def a52:=oO S7 d8
def a4H:=oO g9 d9
def R9:=oD P5 n4
def A9:=oA j0 i3
def T7:=oO j0 d2
def G6:=oO j0 k6
def a3U:=oO f8 c6
def a3V:=oO f8 b0
def W8:=oO f8 c9
def a4e:=oA a3m j8
def a5w:=oA a3m f2
def a5k:=oA a3m f5
def a5x:=oA a3m q1
def a5l:=oA a3m s6
def a4X:=oA J9 g6
def y6:=oA r9 i3
def a4c:=oO r9 d3
def a37:=oA r9 a1d
def a2u:=oO P3 c8
def a42:=oA j4 c5
def q0:=oO j4 d2
def U8:=oO j4 g5
def V3:=oO j4 k6
def a2Y:=oD j4 h8
def a44:=oO m6 c8
def a45:=oO m6 c6
def t7:=oO m6 E5
def Y0:=oO m6 e4
def a4Q:=oA C9 d4
def a4s:=oO J7 d3
def a4O:=oO a3p d2
def a49:=oO j5 a0
def z2:=oA j5 f5
def a5o:=oO a46 a0
def a5p:=oO U1 j1
def S3:=oA i5 c0
def a4C:=oA i5 k7
def a5s:=oA i5 k0
def k3:=oA h9 c6
def S5:=oA h9 a0
def V2:=oA h9 d4
def B0:=oA h9 d5
def B1:=oA h9 c9
def a4D:=oA h9 j8
def H0:=oA h9 p8
def W2:=oO A4 a0
def W3:=oO A4 c0
def a5P:=oO A4 d1
def B2:=oA y0 c6
def B3:=oA y1 c6
def a4B:=oA S4 c6
def a5I:=oA S4 c9
def D6:=oA A3 c6
def a5q:=oO U2 a0
def a4I:=oA C8 d4
def a4T:=oA C8 d5
def W4:=oO a3v e0
def W5:=oO a3v e5
def a56:=oO a3v S6
def a5r:=oO a48 e0
def G9:=oO k2 g4
def W9:=oO k2 j3
def a4v:=oO k2 k6
def a5n:=oO k2 h8
def a5E:=oO G0 g4
def a5G:=oO G0 j3
def a53:=oO D1 c0
def L1:=oO D1 d1
def a5m:=oO K6 E5
def W6:=oO i4 g4
def X0:=oO i4 h7
def a5g:=oO i4 h8
def a4R:=oA n6 d4
def a5h:=oA i7 c7
def X3:=oO T6 c9
def a5u:=oO a4a a0
def a5v:=oO a4a c0
def a54:=oA p9 d5
def a5D:=oO J8 j3
def a5F:=oO J8 h7
def a4M:=oO o6 c6
def K9:=oO o6 b0
def a50:=oO q8 c6
def B4:=oO q8 a0
def u7:=oO q8 d1
def z1:=oO q8 d8
def X9:=oA y3 f5
def a55:=oA o0 d5
def X8:=oO a4f f8
def X6:=oA W7 c0
def a5J:=oA G5 f7
def X4:=oA k9 W7
def a5R:=oA k9 a57
def a5K:=oA a4E c6
def a5j:=oO a3X F7
def a36:=oD c8 a2L
def a5c:=oO G3 a0
def a5Q:=oO G3 d2
def a5L:=oA a4F c6
def a5d:=oO a3y a0
def a38:=oD v1 a35
def a5M:=oA a4H c6
def L3:=oO y6 E5
def X5:=oA k3 S8
def b0_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D4 : List StD := ([
([c7,c8,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D3 : List StD := []
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := by intro s h; cases h
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_L : LowN true b0_R b0_T 5 := lowSearch b0_B b0_I4 (by decide +kernel)
def b1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b1_R : List Nat := [0, 1, 2]
def b1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := []
noncomputable def b1_D3 : List StD := ([
([c7,c8,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
theorem b1_C3x0:lv true b1_T b1_t 2 b1_D2 b1_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 24 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_L : LowN true b1_R b1_T 4 := lowSearch b1_B b1_I3 (by decide +kernel)
def b2_T : Nat := 0xfec08000fec08000fec08000fec08000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0xa0a0a0a0,4,[1, 3, 4]) := mkSlice (w:=5) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S3 : SliceN true b2_R b2_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xff00ff00,5,[0, 1, 2, 4]),(0x88888888,4,[2, 3, 4]),(0xa0a0a0a0,4,[1, 3, 4]),(0x55550000,4,[1, 2, 3])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,b2_S3,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ec000007ec000007ec000007ec00000000000000000000000000000000000003e4080003e4080003e4080003e4080000000000000000000000000000000000012c0800012c0800012c0800012c080000000000000000000000000000000000004c0800004c0800004c0800004c080000000000000000000000000000000000002408000024080000240800002408000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,3,688]
def b2_P : List Nat := []
noncomputable def b2_D7 : List StD := ([
([c7,c8,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D6 : List StD := ([
([H1,c8,c6,a0,b0],0x10000000000),
([o9,c8,c6,a0,b0],0x10000000000),
([c7,p0,c8,c6,a0,b0],0x1000000000000000),
([c7,e6,c8,c6,a0,b0],0x1000000000000000),
([c7,i9,c8,c6,a0,b0],0x1000000000000000),
([c7,c8,e0,c6,a0,b0],0x1000000000000000),
([c7,c8,c9,c6,a0,b0],0x1000000000000000),
([c7,c8,c6,d0,a0,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([c7,i9,c8,c6,d0,a0],0x1000000000000000),
([c7,c8,c9,c6,d0,a0],0x1000000000000000),
([c7,e6,c8,c6,d0,b0],0x1000000000000000),
([c7,c8,e0,c6,d0,b0],0x1000000000000000),
([c7,p0,c8,e0,a0,b0],0x1000000000000000),
([c7,p0,c8,c9,a0,b0],0x1000000000000000),
([c7,c8,e0,c9,a0,b0],0x1000000000000000),
([c7,p0,e6,c6,a0,b0],0x1000000000000000),
([c7,p0,i9,c6,a0,b0],0x1000000000000000),
([c7,e6,i9,c6,a0,b0],0x1000000000000000),
([t8,c7,c8,c6,a0,b0],0x1000000000000000),
([n0,c7,c8,c6,a0,b0],0x1000000000000000),
([L6,c7,c8,c6,a0,b0],0x1000000000000000),
([D8,c7,c8,c6,a0,b0],0x1000000000000000),
([j9,c7,c8,c6,a0,b0],0x1000000000000000),
([r6,c7,c8,c6,a0,b0],0x1000000000000000),
([Y4,c7,c8,c6,a0,b0],0x1000000000000000),
([s3,c7,c8,c6,a0,b0],0x1000000000000000),
([L5,c7,c8,c6,a0,b0],0x1000000000000000),
([r5,c7,c8,c6,a0,b0],0x1000000000000000),
([H2,c7,c8,c6,a0,b0],0x1000000000000000),
([Y3,c7,c8,c6,a0,b0],0x1000000000000000),
([c7,L4,c8,c6,a0,b0],0x1000000000000000),
([c7,Y2,c8,c6,a0,b0],0x1000000000000000),
([o9,p0,c8,c6,a0,b0],0x1000000000000000),
([c7,H3,c8,c6,a0,b0],0x1000000000000000),
([c7,c8,g4,c6,a0,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([c7,c8,e0,c9,d0],0x10000000000),
([c7,e6,i9,c6,d0],0x10000000000),
([H2,o9,c8,c6,b0],0x10000000000),
([Y5,c7,c8,c6,b0],0x10000000000),
([L7,c7,c8,a0,b0],0x10000000000),
([Y6,c7,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  ))
theorem b2_C6x0:lv true b2_T b2_t 5 b2_D5 b2_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 24 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_C7x0:lv true b2_T b2_t 6 b2_D6 b2_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 24 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,7),(0,6)],0x5e805e805e805e805e805e805e805e8000000000000000000000000000000000be80be80be80be80be80be80be80be80000000000000000000000000000000007e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [688]
def b3_P : List Nat := []
noncomputable def b3_D5 : List StD := ([
([c7,c8,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([u9,c7,c8,c6,a0],0x10000000000),
([v0,c7,c8,c6,a0],0x10000000000),
([M5,c7,c8,c6,a0],0x10000000000),
([M2,c7,c8,c6,a0],0x10000000000),
([D9,c7,c8,c6,a0],0x10000000000),
([k4,c7,c8,c6,a0],0x10000000000),
([L9,c7,c8,c6,a0],0x10000000000),
([Y8,c7,c8,c6,a0],0x10000000000),
([p3,c7,c8,c6,a0],0x10000000000),
([M0,c7,c8,c6,a0],0x10000000000),
([M3,c7,c8,c6,a0],0x10000000000),
([H1,c7,c8,c6,a0],0x10000000000),
([u8,c7,c8,c6,a0],0x10000000000),
([d6,c7,c8,c6,a0],0x10000000000),
([o9,c7,c8,c6,a0],0x10000000000),
([c7,p0,c8,c6,a0],0x10000000000),
([c7,e6,c8,c6,a0],0x10000000000),
([c7,c8,L8,c6,a0],0x10000000000),
([c7,c8,e0,c6,a0],0x10000000000),
([c7,c8,c6,M1,a0],0x10000000000),
([c7,c8,c6,M4,a0],0x10000000000),
([c7,c8,c6,a0,Y7],0x10000000000),
([c7,c8,c6,a0,d4],0x10000000000),
([c7,c8,c6,a0,v1],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([M5,k4,c7,c8],0x1000000),
([v0,p3,c7,c6],0x1000000),
([u9,H1,c8,c6],0x1000000),
([M2,M3,c8,a0],0x1000000),
([a02,c7,c8,a0],0x1000000),
([a0b,c7,c8,a0],0x1000000),
([s3,c7,c8,a0],0x1000000),
([M7,c7,c8,a0],0x1000000),
([c7,Z2,c8,a0],0x1000000),
([c7,c8,Z0,a0],0x1000000),
([c7,c8,a01,a0],0x1000000),
([c7,c8,a0a,a0],0x1000000),
([L9,M0,c6,a0],0x1000000),
([D8,c7,c6,a0],0x1000000),
([a00,c7,c6,a0],0x1000000),
([a0g,c7,c6,a0],0x1000000),
([M6,c7,c6,a0],0x1000000),
([Z6,c7,c6,a0],0x1000000),
([c7,Z4,c6,a0],0x1000000),
([c7,Z9,c6,a0],0x1000000),
([c7,a0f,c6,a0],0x1000000),
([M9,c8,c6,a0],0x1000000),
([M8,c8,c6,a0],0x1000000),
([a09,c8,c6,a0],0x1000000),
([a0e,c8,c6,a0],0x1000000),
([a06,c8,c6,a0],0x1000000),
([a04,c8,c6,a0],0x1000000),
([a08,c8,c6,a0],0x1000000),
([a0d,c8,c6,a0],0x1000000),
([a03,c8,c6,a0],0x1000000),
([a05,c8,c6,a0],0x1000000),
([c7,Z3,c6,a0],0x1000000),
([c7,Z5,c6,a0],0x1000000),
([c8,a07,c6,a0],0x1000000),
([c7,Z7,c6,a0],0x1000000),
([u8,L8,c6,a0],0x1000000),
([c7,c8,Y9,a0],0x1000000),
([c7,c8,Z1,a0],0x1000000),
([c8,c6,a0c,a0],0x1000000),
([c7,c8,Z8,a0],0x1000000),
([d6,c8,M1,a0],0x1000000),
([c7,c6,E0,a0],0x1000000),
([c7,c8,x2,a0],0x1000000),
([c7,p0,M4,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D2 : List StD := ([
([a0i,c8,a0],0x1000),
([a0h,c6,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
theorem b3_C3x1:lv true b3_T b3_t 2 b3_D2 b3_D3 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 24 b3_D3 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  · exact b3_C3x1
  ))
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
theorem b3_L : LowN true b3_R b3_T 6 := lowSearch b3_B b3_I5 (by decide +kernel)
def b4_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,2,3),(3,2,3)])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fe000007fe000007fe000007fe00000000000000000000000000000000000001f6080001f6080001f6080001f6080000000000000000000000000000000000001e0800001e0800001e0800001e0800000000000000000000000000000000000006080000060800000608000006080000000000000000000000000000000000000208000002080000020800000208000))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,688]
def b4_P : List Nat := [19,21,22,24,12,13,14,15,16,17,26,18,20,23,25]
noncomputable def b4_D7 : List StD := ([
([c7,c8,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D6 : List StD := ([
([E1,c7,c8,c6,a0,b0],0x1000000000000000),
([x3,c7,c8,c6,a0,b0],0x1000000500050000500),
([j6,c7,c8,c6,a0,b0],0x1000000000000000),
([u9,c7,c8,c6,a0,b0],0x1000000000000000),
([v0,c7,c8,c6,a0,b0],0x1000000000000000),
([l9,c7,c8,c6,a0,b0],0x1000000000000000),
([o9,c7,c8,c6,a0,b0],0x1000000000000000),
([e8,c7,c8,c6,a0,b0],0x1000000000000000),
([c7,e6,c8,c6,a0,b0],0x1000000000000000),
([c7,i9,c8,c6,a0,b0],0x1000000000000000),
([c7,c8,c6,d0,a0,b0],0x1000000000000000),
([c7,c8,c6,a0,b0,j8],0x1000060000006000060)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([j6,l9,c7,c8,c6],0x101b01b00000000),
([n0,c7,c8,a0,b0],0x10000000000),
([t8,c7,c6,a0,b0],0x1000000200020),
([N3,c7,c6,a0,b0],0x100000018000180),
([c7,c8,k0,a0,b0],0x10000000000),
([c7,E2,c6,a0,b0],0x1000000700070),
([x4,c8,c6,a0,b0],0x1000000100010),
([N7,c8,c6,a0,b0],0x10000001a0001a0),
([c7,t9,c6,a0,b0],0x1000000400040),
([E3,c8,c6,a0,b0],0x100000019000190),
([v3,c8,c6,a0,b0],0x1000000300030),
([j6,l9,c7,c8,c6,a0],0x1000000000000000),
([l9,c7,c8,c6,d0,a0],0x1000000000000000),
([j6,l9,c7,c8,c6,b0],0x1000000000000000),
([u9,l9,c7,c8,c6,b0],0x1000000000000000),
([v0,l9,c7,c8,c6,b0],0x1000000000000000),
([l9,o9,c7,c8,c6,b0],0x1000000000000000),
([l9,c7,e6,c8,c6,b0],0x1000000000000000),
([j6,c7,c8,c6,d0,b0],0x1000000000000000),
([u9,c7,c8,c6,d0,b0],0x1000000000000000),
([v0,c7,c8,c6,d0,b0],0x1000000000000000),
([o9,c7,c8,c6,d0,b0],0x1000000000000000),
([c7,e6,c8,c6,d0,b0],0x1000000000000000),
([x3,v0,c7,c6,a0,b0],0x1000000000000000),
([N3,e8,c7,c6,a0,b0],0x1000000000000000),
([v0,c7,e6,c6,a0,b0],0x1000000000000000),
([u9,c7,E2,c6,a0,b0],0x1000000000000000),
([x3,c7,i9,c6,a0,b0],0x1000000000000000),
([c7,e6,i9,c6,a0,b0],0x1000000000000000),
([E1,u9,c8,c6,a0,b0],0x1000000000000000),
([u9,o9,c8,c6,a0,b0],0x1000000000000000),
([v0,E3,c8,c6,a0,b0],0x1000000000000000),
([E1,e8,c8,c6,a0,b0],0x1000000000000000),
([o9,e8,c8,c6,a0,b0],0x1000000000000000),
([a0n,c7,c8,c6,a0,b0],0x1000000000000000),
([a0s,c7,c8,c6,a0,b0],0x1000000000000000),
([a0k,c7,c8,c6,a0,b0],0x1000000000000000),
([a0q,c7,c8,c6,a0,b0],0x1000000000000000),
([a0m,c7,c8,c6,a0,b0],0x1000000000000000),
([x4,c7,c8,c6,a0,b0],0x1000000000000000),
([a0r,c7,c8,c6,a0,b0],0x1000000000000000),
([t8,c7,c8,c6,a0,b0],0x1000000000000000),
([L5,c7,c8,c6,a0,b0],0x1000000000000000),
([r5,c7,c8,c6,a0,b0],0x1000000000000000),
([a0o,c7,c8,c6,a0,b0],0x1000000000000000),
([a0l,c7,c8,c6,a0,b0],0x1000000000000000),
([a0j,c7,c8,c6,a0,b0],0x1000000000000000),
([a0w,c7,c8,c6,a0,b0],0x1000000000000000),
([a0u,c7,c8,c6,a0,b0],0x1000000000000000),
([v3,c7,c8,c6,a0,b0],0x1000000000000000),
([c7,H3,c8,c6,a0,b0],0x1000000000000000),
([c7,a0x,c8,c6,a0,b0],0x1000000000000000),
([N7,i9,c8,c6,a0,b0],0x1000000000000000),
([c7,a0v,c8,c6,a0,b0],0x1000000000000000),
([c7,t9,c8,c6,a0,b0],0x1000000000000000),
([n0,c7,c8,d0,a0,b0],0x1000000000000000),
([t8,c7,c6,d0,a0,b0],0x10000002000000000),
([x4,c8,c6,d0,a0,b0],0x10000001000000000),
([c7,c8,c6,H4,a0,b0],0x1000000000000000),
([c7,c8,c6,N4,a0,b0],0x1000000000000000),
([c7,c8,c6,a0,a0p,b0],0x1000000000000000),
([c7,c8,c6,a0,a0t,b0],0x1000000000000000),
([c7,c8,c6,a0,N6,b0],0x1000000000000000),
([c7,c8,c6,a0,N2,b0],0x1000000000000000),
([c8,c6,d0,a0,H5,b0],0x100000000001c00000),
([c7,c8,c6,a0,q1,b0],0x1000000000000000),
([c7,c6,d0,a0,l5,b0],0x100000000001d00000),
([c7,c8,c6,a0,N8,b0],0x1000000000000000),
([c7,c8,c6,a0,b0,N1],0x1000000000000000),
([c7,c8,c6,a0,b0,N5],0x1000000000000000),
([c7,c8,c6,a0,b0,N0],0x1000000000000000),
([c7,c8,c6,a0,b0,v2],0x1000000000000000),
([j6,c7,c8,c6,a0,j8],0x1000000000000000),
([c7,c8,c6,d0,a0,j8],0x1000000000000000),
([l9,c7,c8,c6,b0,j8],0x1000000000000000),
([c7,c8,c6,d0,b0,j8],0x1000000000000000),
([H7,c7,c6,a0,b0,j8],0x100001f00000000000),
([c7,c8,k0,a0,b0,j8],0x1000000000000000),
([H6,c8,c6,a0,b0,j8],0x100001e00000000000),
([c7,t9,c6,a0,b0,j8],0x10000400000000000),
([v3,c8,c6,a0,b0,j8],0x10000300000000000),
([c7,c8,c6,a0,b0,j8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([j6,l9,c7,c8,c6],0x10000000000),
([j6,E4,c7,c8,c6],0x10000000000),
([l9,E4,c7,c8,c6],0x10000000000),
([j6,c7,c8,k0,a0],0x10000000000),
([E4,c7,c8,c6,a0],0x10000000000),
([c7,c8,k0,d0,a0],0x10000000000),
([x3,c7,c6,a0,N6],0x10000000000),
([E1,c8,c6,a0,N2],0x10000000000),
([l9,c7,c8,k0,b0],0x10000000000),
([l9,c7,E2,c6,b0],0x10000000000),
([l9,c7,t9,c6,b0],0x10000000000),
([l9,E3,c8,c6,b0],0x10000000000),
([l9,v3,c8,c6,b0],0x10000000000),
([E4,c7,c8,c6,b0],0x10000000000),
([l9,c7,c8,c6,N1],0x10000000000),
([l9,c7,c8,c6,N5],0x10000000000),
([c7,c8,k0,d0,b0],0x10000000000),
([c7,E2,c6,d0,b0],0x10000000000),
([c7,t9,c6,d0,b0],0x10000000000),
([E3,c8,c6,d0,b0],0x10000000000),
([v3,c8,c6,d0,b0],0x10000000000),
([v0,c7,c6,H4,b0],0x10000000000),
([u9,c8,c6,N4,b0],0x10000000000),
([a0P,n0,c7,a0,b0],0x10000000000),
([O1,n0,c7,a0,b0],0x10000000000),
([t8,n0,c7,a0,b0],0x10000000000),
([a0O,n0,c8,a0,b0],0x10000000000),
([O0,n0,c8,a0,b0],0x10000000000),
([x4,n0,c8,a0,b0],0x10000000000),
([a0G,c7,c8,a0,b0],0x10000000000),
([a0N,c7,c8,a0,b0],0x10000000000),
([L7,c7,c8,a0,b0],0x10000000000),
([a0z,c7,c8,a0,b0],0x10000000000),
([c7,c8,a0B,a0,b0],0x10000000000),
([c7,c8,N9,a0,b0],0x10000000000),
([x4,t8,c6,a0,b0],0x10000000000),
([a0R,c7,k0,a0,b0],0x10000000000),
([H7,c7,k0,a0,b0],0x10000000000),
([a0F,c7,c6,a0,b0],0x10000000000),
([t8,c7,c6,a0,b0],0x10000000000),
([H7,v3,c6,a0,b0],0x10000000000),
([a0S,c7,c6,a0,b0],0x10000000000),
([a0y,c7,c6,a0,b0],0x10000000000),
([c7,O2,k0,a0,b0],0x10000000000),
([a0Q,c8,k0,a0,b0],0x10000000000),
([H6,c8,k0,a0,b0],0x10000000000),
([c7,t9,k0,a0,b0],0x10000000000),
([H8,c8,k0,a0,b0],0x10000000000),
([v3,c8,k0,a0,b0],0x10000000000),
([c7,c8,k0,a0,b0],0x10000000000),
([c7,c8,a0L,a0,b0],0x10000000000),
([c7,c8,a0E,a0,b0],0x10000000000),
([c7,a0C,c6,a0,b0],0x10000000000),
([c7,a0A,c6,a0,b0],0x10000000000),
([a0M,c8,c6,a0,b0],0x10000000000),
([x4,c8,c6,a0,b0],0x10000000000),
([a0T,c8,c6,a0,b0],0x10000000000),
([a0H,c8,c6,a0,b0],0x10000000000),
([H6,t9,c6,a0,b0],0x10000000000),
([v3,t9,c6,a0,b0],0x10000000000),
([c7,t9,c6,a0,b0],0x10000000000),
([c7,a0D,c6,a0,b0],0x10000000000),
([a0J,c8,c6,a0,b0],0x10000000000),
([a0I,c8,c6,a0,b0],0x10000000000),
([v3,c8,c6,a0,b0],0x10000000000),
([a0K,c8,c6,a0,b0],0x10000000000),
([n0,c8,a0,H5,b0],0x10000000000),
([t8,c6,a0,H5,b0],0x10000000000),
([o9,c8,c6,q1,b0],0x10000000000),
([n0,c7,a0,l5,b0],0x10000000000),
([x4,c6,a0,l5,b0],0x10000000000),
([c7,e6,c6,N8,b0],0x10000000000),
([e8,c8,c6,a0,N0],0x10000000000),
([c7,i9,c6,a0,v2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D3 : List StD := ([
([O0,O1,a0,b0],0x1000000),
([H8,O2,a0,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
theorem b4_C3x0:lv true b4_T b4_t 2 b4_D2 b4_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 24 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
theorem b4_C4x0:lv true b4_T b4_t 3 b4_D3 b4_D4 0:=lF (by decide +kernel)
theorem b4_C4x1:lv true b4_T b4_t 3 b4_D3 b4_D4 1:=lF (by decide +kernel)
theorem b4_C4x2:lv true b4_T b4_t 3 b4_D3 b4_D4 2:=lF (by decide +kernel)
theorem b4_C4x3:lv true b4_T b4_t 3 b4_D3 b4_D4 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 24 b4_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  · exact b4_C4x1
  · exact b4_C4x2
  · exact b4_C4x3
  ))
theorem b4_C5x0:lv true b4_T b4_t 4 b4_D4 b4_D5 0:=lF (by decide +kernel)
theorem b4_C5x1:lv true b4_T b4_t 4 b4_D4 b4_D5 1:=lF (by decide +kernel)
theorem b4_C5x2:lv true b4_T b4_t 4 b4_D4 b4_D5 2:=lF (by decide +kernel)
theorem b4_C5x3:lv true b4_T b4_t 4 b4_D4 b4_D5 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 24 b4_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  · exact b4_C5x1
  · exact b4_C5x2
  · exact b4_C5x3
  ))
theorem b4_C6x0:lv true b4_T b4_t 5 b4_D5 b4_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 24 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_C7x0:lv true b4_T b4_t 6 b4_D6 b4_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I7 : LevelN true b4_T 7 b4_D7 := levelStep b4_B b4_W b4_I6 (chunks 24 b4_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C7x0
  ))
theorem b4_L : LowN true b4_R b4_T 8 := lowSearch b4_B b4_I7 (by decide +kernel)
def b5_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b5_B b1_B b1_L (by decide +kernel)
def b5_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,688]
def b5_P : List Nat := []
noncomputable def b5_D6 : List StD := ([
([c7,c8,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([j6,c7,c8,c6,a0,b0],0x1000000000000000),
([l9,c7,c8,c6,a0,b0],0x1000000000000000),
([c7,c8,c6,d0,a0,b0],0x1000000000000000),
([c7,c8,c6,a0,b0,j8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([j6,l9,c7,c8,c6],0x10000000000),
([n0,c7,c8,a0,b0],0x10000000000),
([t8,c7,c6,a0,b0],0x10000000000),
([c7,c8,k0,a0,b0],0x10000000000),
([c7,t9,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
def b6_T : Nat := 0xe800e800e800e800e800e800e800e800
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b6_B b1_B b1_L (by decide +kernel)
def b6_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0xe800e800e800e800e800e800e800e800000000000000000000000000000000006800680068006800680068006800680000000000000000000000000000000000480048004800480048004800480048000000000000000000000000000000000028002800280028002800280028002800))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([c7,c8,c6,a0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
def b7_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b7_B b1_B b1_L (by decide +kernel)
def b7_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D4 : List StD := ([
([c7,c8,c6,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_L : LowN true b7_R b7_T 5 := lowSearch b7_B b7_I4 (by decide +kernel)
def b8_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := []
noncomputable def b8_D3 : List StD := ([
([c7,c8,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D2 : List StD := []
theorem b8_I2 : LevelN true b8_T 2 b8_D2 := by intro s h; cases h
theorem b8_C3x0:lv true b8_T b8_t 2 b8_D2 b8_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 24 b8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  ))
theorem b8_L : LowN true b8_R b8_T 4 := lowSearch b8_B b8_I3 (by decide +kernel)
def b9_T : Nat := 0xfffafc00c0000000fffafc00c0000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,48,49),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,10,42)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x5555555555555555,8,[1, 2, 4, 3, 5]) := mkSlice (w:=0) b9_B b2_B b2_L (by decide +kernel)
theorem b9_S1 : SliceN true b9_R b9_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b9_B b4_B b4_L (by decide +kernel)
theorem b9_S2 : SliceN true b9_R b9_T (0xcccccccccccccccc,7,[0, 2, 4, 3, 5]) := mkSlice (w:=2) b9_B b5_B b5_L (by decide +kernel)
theorem b9_S3 : SliceN true b9_R b9_T (0x5500550055005500,6,[1, 2, 4, 5]) := mkSlice (w:=8) b9_B b3_B b3_L (by decide +kernel)
theorem b9_S4 : SliceN true b9_R b9_T (0x1111111111111111,5,[2, 3, 4, 5]) := mkSlice (w:=0) b9_B b6_B b6_L (by decide +kernel)
theorem b9_S5 : SliceN true b9_R b9_T (0xaa00aa00aa00aa00,6,[1, 2, 4, 5]) := mkSlice (w:=9) b9_B b3_B b3_L (by decide +kernel)
theorem b9_S6 : SliceN true b9_R b9_T (0x5555555500000000,5,[1, 2, 4, 3]) := mkSlice (w:=32) b9_B b7_B b7_L (by decide +kernel)
theorem b9_S7 : SliceN true b9_R b9_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b9_B b1_B b1_L (by decide +kernel)
theorem b9_S8 : SliceN true b9_R b9_T (0xcccc0000cccc0000,5,[0, 2, 3, 5]) := mkSlice (w:=18) b9_B b7_B b7_L (by decide +kernel)
theorem b9_S9 : SliceN true b9_R b9_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) b9_B b7_B b7_L (by decide +kernel)
theorem b9_S10 : SliceN true b9_R b9_T (0xf0f0f0f00000000,4,[0, 1, 3, 4]) := mkSlice (w:=32) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0x5555555555555555,8,[1, 2, 4, 3, 5]),(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 4, 3, 5]),(0x5500550055005500,6,[1, 2, 4, 5]),(0x1111111111111111,5,[2, 3, 4, 5]),(0xaa00aa00aa00aa00,6,[1, 2, 4, 5]),(0x5555555500000000,5,[1, 2, 4, 3]),(0x4040404040404040,4,[3, 4, 5]),(0xcccc0000cccc0000,5,[0, 2, 3, 5]),(0x3333333300000000,5,[0, 2, 3, 4]),(0xf0f0f0f00000000,4,[0, 1, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,b9_S4,b9_S5,b9_S6,b9_S7,b9_S8,b9_S9,b9_S10,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(10,[]),(9,[]),(6,[]),(4,[]),(3,[]),(2,[]),(5,[]),(0,[]),(1,[]),(3,[(0,2,3)]),(1,[(0,0,1)]),(3,[(0,0,1)]),(1,[(2,0,1)]),(3,[(2,0,1)]),(1,[(0,0,3)]),(3,[(0,0,2)]),(1,[(2,0,3)]),(3,[(2,0,2)]),(1,[(0,0,4)]),(3,[(0,0,3)]),(1,[(2,0,4)]),(3,[(2,0,3)]),(0,[(0,1,2)]),(1,[(0,1,3)]),(3,[(0,1,2)]),(1,[(1,1,3)]),(3,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,1,3)]),(3,[(2,1,2)]),(1,[(3,1,3)]),(3,[(3,1,2)]),(0,[(0,1,4)]),(1,[(0,1,4)]),(3,[(0,1,3)]),(1,[(1,1,4)]),(3,[(1,1,3)]),(1,[(2,1,4)]),(3,[(2,1,3)]),(1,[(3,1,4)]),(3,[(3,1,3)]),(2,[(0,3,4)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(3,[(1,2,3)]),(1,[(2,3,4)]),(3,[(2,2,3)]),(0,[(3,2,4)]),(1,[(3,3,4)]),(3,[(3,2,3)]),(5,[(2,0,1)]),(1,[(2,0,1),(2,3,5)]),(3,[(2,0,1),(2,2,4)]),(3,[(3,0,1)]),(5,[(3,0,1)]),(5,[(3,0,2)]),(3,[(1,0,1)]),(5,[(1,0,1)]),(5,[(1,0,2)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(5,[(3,1,2)]),(5,[(0,1,3)]),(5,[(3,1,3)]),(5,[(0,2,3)]),(5,[(3,2,3)]),(5,[(2,1,3)]),(5,[(2,2,3)]),(5,[(0,0,2)]),(1,[(2,0,3),(1,1,5)]),(1,[(2,0,3),(2,1,5)]),(3,[(2,0,2),(2,1,4)]),(5,[(2,0,2)]),(1,[(0,0,4),(2,1,5)]),(5,[(0,0,3)]),(2,[(2,3,4)]),(1,[(0,0,4),(2,3,5)]),(3,[(0,0,3),(2,2,4)]),(1,[(2,0,4),(2,1,5)]),(5,[(2,0,3)]),(1,[(2,0,4),(2,3,5)]),(5,[(1,2,3)]),(1,[(0,1,3),(2,0,5)]),(0,[(0,1,2),(0,4,5)]),(1,[(0,1,3),(0,4,5)]),(0,[(0,1,2),(2,4,5)]),(1,[(0,1,3),(2,4,5)]),(1,[(0,1,3),(1,1,3)]),(3,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(0,1,4)]),(1,[(0,1,3),(0,1,4)]),(1,[(0,1,3),(3,1,4)]),(0,[(0,1,2),(0,2,4)]),(1,[(0,1,3),(0,3,4)]),(0,[(0,1,2),(3,2,4)]),(1,[(0,1,3),(3,3,4)]),(1,[(1,1,3),(0,4,5)]),(1,[(2,1,3),(2,0,5)]),(1,[(2,1,3),(2,1,5)]),(0,[(2,1,2),(2,4,5)]),(1,[(2,1,3),(2,4,5)]),(1,[(2,1,3),(3,1,3)]),(3,[(2,1,2),(3,1,2)]),(0,[(2,1,2),(0,2,4)]),(1,[(2,1,3),(0,3,4)]),(1,[(3,1,3),(2,0,5)]),(3,[(3,1,2),(2,0,4)]),(1,[(3,1,3),(2,2,5)]),(1,[(3,1,3),(2,4,5)]),(1,[(3,1,3),(0,1,4)]),(1,[(0,1,4),(1,0,5)]),(3,[(0,1,3),(1,0,4)]),(1,[(0,1,4),(2,0,5)]),(0,[(0,1,4),(2,0,5)]),(3,[(0,1,3),(2,0,4)]),(0,[(0,1,4),(1,2,5)]),(1,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(2,2,5)]),(1,[(0,1,4),(2,3,5)]),(3,[(0,1,3),(2,2,4)]),(1,[(0,1,4),(1,1,4)]),(3,[(0,1,3),(1,1,3)]),(1,[(1,1,4),(0,0,5)]),(3,[(1,1,3),(0,0,4)]),(5,[(1,1,3)]),(1,[(1,1,4),(0,2,5)]),(1,[(1,1,4),(0,3,5)]),(3,[(1,1,3),(0,2,4)]),(1,[(1,1,4),(3,3,5)]),(1,[(2,1,4),(2,1,5)]),(1,[(2,1,4),(2,3,5)]),(1,[(2,1,4),(3,1,4)]),(3,[(2,1,3),(3,1,3)]),(1,[(3,1,4),(2,3,5)]),(2,[(0,3,4),(2,1,5)]),(2,[(0,3,4),(2,2,5)]),(0,[(0,2,4),(1,0,5)]),(1,[(0,3,4),(1,0,5)]),(3,[(0,2,3),(1,0,4)]),(0,[(0,2,4),(2,0,5)]),(1,[(0,3,4),(2,0,5)]),(3,[(0,2,3),(2,0,4)]),(0,[(0,2,4),(0,1,5)]),(1,[(0,3,4),(0,1,5)]),(1,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(2,1,5)]),(0,[(0,2,4),(2,1,5)]),(3,[(0,2,3),(2,1,4)]),(1,[(0,3,4),(3,1,5)]),(1,[(0,3,4),(2,2,5)]),(3,[(0,2,3),(1,2,3)]),(1,[(1,3,4),(0,0,5)]),(3,[(1,2,3),(0,0,4)]),(1,[(1,3,4),(0,1,5)]),(3,[(1,2,3),(0,1,4)]),(1,[(1,3,4),(3,1,5)]),(1,[(1,3,4),(0,2,5)]),(1,[(2,3,4),(2,1,5)]),(1,[(2,3,4),(2,3,5)]),(1,[(2,3,4),(3,3,4)]),(3,[(2,2,3),(3,2,3)]),(0,[(3,2,4),(2,1,5)]),(1,[(3,3,4),(2,1,5)]),(5,[(3,0,2),(2,1,4)]),(3,[(2,1,2),(1,0,4)]),(5,[(2,1,2),(1,0,4)]),(5,[(3,1,2),(1,0,4)]),(5,[(0,1,3),(1,0,4)]),(5,[(0,2,3),(1,0,4)]),(5,[(0,2,3),(2,1,4)]),(5,[(0,1,3),(2,0,4)]),(5,[(0,2,3),(2,0,4)]),(5,[(2,0,2),(2,1,4)]),(5,[(2,0,2),(1,1,4)]),(5,[(0,0,3),(2,1,4)]),(5,[(0,0,3),(1,1,4)]),(1,[(2,0,4),(2,3,5),(2,2,6)]),(5,[(3,1,2),(2,0,4)]),(5,[(0,1,3),(2,2,4)]),(5,[(0,2,3),(1,1,4)]),(5,[(1,2,3),(0,1,4)]),(5,[(1,2,3),(0,0,4)]),(5,[(2,2,3),(3,2,3)]),(0,[(0,1,2),(0,4,5),(2,3,6)]),(1,[(0,1,3),(0,4,5),(2,2,6)]),(1,[(0,1,3),(1,1,3),(3,5,6)]),(3,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,1,3),(1,1,3),(0,4,6)]),(1,[(0,1,3),(0,3,4),(1,1,6)]),(1,[(1,1,3),(0,4,5),(2,0,6)]),(5,[(2,1,2),(2,0,4)]),(1,[(3,1,3),(2,2,5),(0,0,6)]),(1,[(3,1,3),(2,2,5),(0,1,4)]),(1,[(3,1,3),(0,1,4),(1,5,6)]),(1,[(0,1,4),(1,0,5),(0,2,6)]),(1,[(0,1,4),(1,1,4),(3,5,6)]),(3,[(0,1,3),(1,1,3),(3,4,5)]),(1,[(2,1,4),(2,3,5),(1,0,6)]),(1,[(2,1,4),(2,3,5),(2,2,6)]),(5,[(1,2,3),(3,1,4)]),(5,[(1,2,3),(0,2,3)]),(3,[(0,1,3),(1,2,4)]),(5,[(0,1,3),(1,2,4)]),(3,[(1,2,3),(0,2,3)]),(3,[(3,2,3),(2,2,3)]),(1,[(0,3,4),(1,0,5),(2,1,5)]),(1,[(0,3,4),(1,0,5),(2,2,5)]),(1,[(0,3,4),(2,0,5),(1,1,5)]),(1,[(0,3,4),(2,0,5),(2,1,5)]),(1,[(0,3,4),(2,0,5),(2,2,5)]),(0,[(0,2,4),(0,1,5),(2,3,6)]),(1,[(0,3,4),(0,1,5),(2,2,6)]),(1,[(0,3,4),(1,3,4)]),(1,[(0,3,4),(2,2,5),(0,0,6)]),(1,[(0,3,4),(2,2,5),(3,0,6)]),(3,[(0,2,3),(1,2,3),(3,4,5)]),(1,[(1,3,4),(0,2,5),(3,1,6)]),(5,[(0,2,3),(1,2,3)]),(1,[(0,3,4),(1,3,4),(3,5,6)])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,15),(0,10),(0,22),(0,27),(0,26)],0xfcfafc00c0000000fcfafc00c000000000000000000000000000000000000000f9fafc00c0000000f9fafc00c000000000000000000000000000000000000000ffcafc00c0000000ffcafc00c000000000000000000000000000000000000000140afc00c0000000140afc00c00000000000000000000000000000000000000081fa9c00c000000081fa9c00c0000000000000000000000000000000000000003ffafc00000000003ffafc00000000000000000000000000000000000000000003fa3c00c000000003fa3c00c0000000000000000000000000000000000000000502fc00c00000000502fc00c00000000000000000000000000000000000000000503c00c000000000503c00c00000000000000000000000000000000000000000100c00c000000000100c00c000000000000000000000000000000000000000000a040040000000000a040040000000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,688]
def b9_P : List Nat := [68,26,36,52,62,33,66,49,45,144,31,43,69,42,145,175,65,71,35,142,189,40,174,116,28,183,63,129,25,173,130,58,170,115,85,172,153,151,141,64,51,32,41,70,123,149,154,184,219,168,171,118,157,160,38,47,20,48,121,122,74,181,91,111,114,131,67,39,24,34,44,190,200,169,139,126,135,53,57,76,78,21,79,22,27,30,112,113,37,134,140,143,182,128,155,163,187,188,105,109,125,203,158,148,12,14,56,61,16,18,77,83,23,84,46,96,97,100,150,29,50,206,198,221,222,55,176,81,110,185,191,194,199,127,136,15,59,72,19,80,82,87,88,89,90,92,93,94,95,101,107,108,117,133,137,161,162,167,177,178,179,180,186,192,193,195,196,197,201,202,204,205,207,208,209,210,211,212,213,214,215,216,217,218,220,54,60,73,75,86,98,99,102,103,104,106,119,120,124,132,138,146,147,152,156,159,164,165,166,13,17]
noncomputable def b9_D9 : List StD := ([
([c7,c8,c6,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D8 : List StD := ([
([p3,c7,c6,a0,b0,c0],0x1000000000000000),
([c7,e6,c6,a0,b0,c0],0x1000000000000000),
([O3,c7,c8,c6,a0,b0,c0],0x10001e90000000001ac01ac01ac0000000),
([x5,c7,c8,c6,a0,b0,c0],0x10002e00000000018c018c018c0000000),
([z3,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([s5,c7,c8,c6,a0,b0,c0],0x100018000180000007a07a07a0000000),
([x3,c7,c8,c6,a0,b0,c0],0x100000029b00000001de01de0000000),
([q2,c7,c8,c6,a0,b0,c0],0x1001b0000000001f81ae001f81ae01f81ae0000000),
([j6,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([n4,c7,c8,c6,a0,b0,c0],0x100400004000001f959001f95901f9590000000),
([D9,c7,c8,c6,a0,b0,c0],0x10002980000000001da01da00000000),
([k4,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([k5,c7,c8,c6,a0,b0,c0],0x100606000000005a05a05a00000000),
([p4,c7,c8,c6,a0,b0,c0],0x1001e01e000000005b05b05b00000000),
([c7,p0,c8,c6,a0,b0,c0],0x10003aa000000000000001d901d9000),
([c7,e6,c8,c6,a0,b0,c0],0x1000000000000000000000),
([c7,i9,c8,c6,a0,b0,c0],0x10000003ab0000000000001dd01dd00),
([c7,E5,c8,c6,a0,b0,c0],0x10001aa0001aa000000000007907907900),
([c7,c8,e0,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c9,c6,a0,b0,c0],0x10020200000020000200018d3d018d3d018d3d018d3d018d3d0),
([c7,c8,e5,c6,a0,b0,c0],0x1003030000003000000018e2b018e2b018e2b018e2b018e2b0),
([c7,c8,c6,d0,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,d1,a0,b0,c0],0x10000000000001c001c01c000000),
([c7,c8,c6,a0,d7,b0,c0],0x1000000000000000018f19018f19018f19018f19018f190),
([c7,c8,c6,a0,b0,s4,c0],0x10000390000000000001ad0001ad00),
([c7,c8,c6,a0,b0,c0,u2],0x10000006f0000000000001b901b900),
([c7,c8,c6,a0,b0,c0,k7],0x10000000000780000000001eb01eb0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D7 : List StD := ([
([s5,n4,c7,c8,c6,a0],0x1039f0001c801c80000000000),
([x5,p4,c7,c8,a0,b0],0x1028f00019d019d0000000000),
([q2,k5,c7,c8,a0,c0],0x1038c0001cb01cb0000000000),
([a1a,c7,c8,c6,a0,c0],0x1000000003980000000),
([c7,c8,c6,a0,w3,c0],0x100018a0000000003f03f00),
([a1d,c7,c8,a0,b0,c0],0x100000000039e000000),
([c7,e6,c6,d1,b0,c0],0x1000000000000000),
([c7,c8,c6,u3,b0,c0],0x10000000000003c03c00),
([c7,c8,H9,a0,b0,c0],0x10000002fd00000007d07d0),
([l0,c7,c6,a0,b0,c0],0x10001f0001f001a01a01a00000),
([v5,c7,c6,a0,b0,c0],0x10006c000003803803800000),
([c7,I1,c6,a0,b0,c0],0x10002890000000001cc01cc00),
([c7,c8,c6,g9,b0,c0],0x100000000000006e06e0),
([c7,a19,c6,a0,b0,c0],0x100000000000002ae02ae0),
([c7,c8,p8,a0,b0,c0],0x10000001cf00000006d06d0),
([c7,E9,c6,a0,b0,c0],0x100028e00000000019c019c00),
([c7,P4,c6,a0,b0,c0],0x100000039d00000001bf01bf0),
([c7,c8,a0W,a0,b0,c0],0x100000000000002fc00),
([c7,c8,c9,a0,s4,c0],0x1002aa00002aa000007f007f07f0),
([c7,c8,e5,a0,b0,u2],0x10001cd0001cd0000000038f0),
([c7,c8,c6,a0,d7,k7],0x10005f0005f000000000),
([s5,c7,c8,c6,d1,a0,b0],0x10180000000180002a01802a02a0000000),
([z3,c7,c8,c6,a0,d7,b0],0x1000000000001010010000000),
([c7,c8,c6,d1,a0,d7,b0],0x10000000000000000101001010),
([n4,c7,c8,c9,c6,a0,c0],0x10000000000002ff388000000000),
([n4,c7,c8,c6,d0,a0,c0],0x1040000000400041d04041d041d0000000),
([q2,c7,c8,c6,a0,d7,c0],0x10000000000002af2b802af2b800000000),
([j6,c7,c8,c6,a0,d7,c0],0x1000000000001010010000000),
([c7,c8,c9,c6,a0,d7,c0],0x1000000000000000001ec1ed01ec1ed000),
([c7,c8,c6,d0,a0,d7,c0],0x10000000000000000101001010),
([k5,c7,c8,e0,a0,b0,c0],0x1006000000060029029060290000000),
([p4,c7,c8,e0,a0,b0,c0],0x10000000001e00018b01e00000000),
([c7,c8,e0,c6,d1,b0,c0],0x1000000000000000000000),
([k4,c7,c8,c9,a0,b0,c0],0x100000000020050502050000000),
([p4,c7,c8,c9,a0,b0,c0],0x10000000000002ad02ad00000000),
([c7,c8,e0,c9,a0,b0,c0],0x10000000000000200002502000),
([x5,p3,c7,c6,a0,b0,c0],0x1000000005c02e0000000002e000),
([s5,p3,c7,c6,a0,b0,c0],0x100180000000180182a0000000018000),
([q2,c7,e6,c6,a0,b0,c0],0x1001b0000000001b58001b01b5801b580001b000),
([n4,c7,e6,c6,a0,b0,c0],0x1000400000000004041d00004000),
([k5,c7,e6,c6,a0,b0,c0],0x10060000600000290290600290006000),
([p4,c7,e6,c6,a0,b0,c0],0x10000001e00000018b01e000001e000),
([s3,c7,e6,c6,a0,b0,c0],0x10000001db00000019f01db019f000000019f),
([r5,c7,e6,c6,a0,b0,c0],0x10004800000000048048048000000048),
([k4,c7,c8,e5,a0,b0,c0],0x100000000030070703070000000),
([k5,c7,c8,e5,a0,b0,c0],0x1000000000001b801b801b801b80000000),
([w5,c7,c8,c6,a0,b0,c0],0x10000004e0000001ef5e01ef5e05e0000000),
([m0,c7,c8,c6,a0,b0,c0],0x1000000000004d04d04d04d00000004d),
([C0,c7,c8,c6,a0,b0,c0],0x10000002e0002e0399002e5c02e00000000),
([n0,c7,c8,c6,a0,b0,c0],0x10000001b0001b0001b5801b00000000),
([m5,c7,c8,c6,a0,b0,c0],0x1000180000019b01800182a0182a0180182a0000000182a),
([q4,c7,c8,c6,a0,b0,c0],0x1004000000040041d041d04041d000000041d),
([p7,c7,c8,c6,a0,b0,c0],0x1003030000003003703703037000000037),
([j9,c7,c8,c6,a0,b0,c0],0x100020000002002502502025000000025),
([q3,c7,c8,c6,a0,b0,c0],0x10005d000000007b7c07b7c07b7c07b7c00000007b7c),
([B6,c7,c8,c6,a0,b0,c0],0x10000000000002a82a902a82a900000000),
([r6,c7,c8,c6,a0,b0,c0],0x10060600000060062906290606290000000629),
([E6,c7,c8,c6,a0,b0,c0],0x1001e00000001e0001e18b01e00000000),
([a0X,c7,c8,c6,a0,b0,c0],0x10000000000001df01df01df0000000),
([s3,c7,c8,c6,a0,b0,c0],0x100000000000019f01db00000000),
([a0Y,c7,c8,c6,a0,b0,c0],0x1000000001ab01ab01ab001a901aa01a90000001aa01a9),
([a0Z,c7,c8,c6,a0,b0,c0],0x1000288000000000029c029c0000000),
([r5,c7,c8,c6,a0,b0,c0],0x100048000000000048048000000048),
([c7,c8,e0,e5,a0,b0,c0],0x10000000000000300003703000),
([c7,c8,g4,c6,a0,b0,c0],0x100000000020000200002502000),
([c7,c8,j3,c6,a0,b0,c0],0x100000000030000300003703000),
([c7,c8,a1b,c6,a0,b0,c0],0x100000000000001e000018b01e000),
([c7,c8,z5,c6,a0,b0,c0],0x1006060000000000600018801880618800290),
([c7,c8,c9,e5,a0,b0,c0],0x1000000000000000002ab2ac02ab2ac000),
([p3,c7,c9,c6,a0,b0,c0],0x100000020002005002005000000),
([c7,e6,c9,c6,a0,b0,c0],0x100200002000200000002502502025025025),
([c7,c8,h7,c6,a0,b0,c0],0x10000000000000000029e29f029e29f000),
([c7,c8,c9,c6,a0,b0,c0],0x1000000000000000000389000),
([c7,c8,I5,c6,a0,b0,c0],0x10000000000000000003a83a9000),
([c7,c8,O7,c6,a0,b0,c0],0x1000000000000000002bb02bb000),
([c7,c8,a1c,c6,a0,b0,c0],0x1000000200000002000002000),
([c7,c8,H9,c6,a0,b0,c0],0x10000000000000000007d07d00),
([v5,c7,e5,c6,a0,b0,c0],0x10000000006c0002b9380382b90038000000),
([p3,c7,e5,c6,a0,b0,c0],0x1000000300030070703007000000),
([c7,e6,e5,c6,a0,b0,c0],0x1000000300030000000037030370370),
([c7,c8,e5,c6,a0,b0,c0],0x1000000000000000002ba02ba000),
([c7,c8,F0,c6,a0,b0,c0],0x1000000000000000002bc02bc000),
([c7,c8,P2,c6,a0,b0,c0],0x10000003000000030000703000),
([c7,c8,a17,c6,a0,b0,c0],0x10000000000000000029d029d000),
([c7,c8,p8,c6,a0,b0,c0],0x10000001cf0000000000006d06d00),
([c7,c8,c6,B8,a0,b0,c0],0x100000000000000001af01af01af01af00),
([c7,c8,c6,z4,a0,b0,c0],0x10002000200000002000505020500),
([c7,c8,c6,B5,a0,b0,c0],0x10030000300000003000707030700),
([c7,c8,c6,a0U,a0,b0,c0],0x10000000000000000019e0298019e00),
([c7,c8,c6,a0V,a0,b0,c0],0x10001fe0000000000000002fa000),
([c7,e6,c6,x2,a0,b0,c0],0x1000000000299000000002fb0299000),
([c7,e5,c6,I2,a0,b0,c0],0x100000000000004a00001890189000189),
([c7,c8,c6,d0,d1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,h8,a0,b0,c0],0x10000000000000000101001010),
([c7,c8,c6,P6,a0,b0,c0],0x100400000000000400041d004041d041d0),
([c7,c8,c6,B7,a0,b0,c0],0x1001b000000000001b0001b58001b01b5801b580),
([c7,c8,c6,H4,a0,b0,c0],0x100000000000000000029b01a801a80),
([c7,c8,c6,I0,a0,b0,c0],0x1003900000000000390003b003903b00),
([c7,c8,c6,P5,a0,b0,c0],0x10001800000000001800002a01802a02a0),
([c7,c8,c6,O6,a0,b0,c0],0x10002e00000000002e00005c02e05c05c0),
([c7,c8,c6,O4,a0,b0,c0],0x10001e90000000001c01c01c01c001e801e901e801e80),
([c7,c8,c6,u3,a0,b0,c0],0x10006f000000000000003c06f3c01be00),
([c7,c8,c6,g9,a0,b0,c0],0x100000000078000000000786e04b04b0),
([l0,c7,c6,a0,d7,b0,c0],0x10000001f0000001bc1a01a1bc01bc1a01bc1a000000),
([p3,c7,c6,a0,d7,b0,c0],0x1000000000001001001000000),
([c7,e6,c6,a0,d7,b0,c0],0x1000000000000000001010010),
([c7,c8,c6,a0,d7,b0,c0],0x10000000000000000002bd002bd0),
([c7,c8,c6,a0,P3,b0,c0],0x1000000000000000001010010),
([c7,c8,c6,a0,B9,b0,c0],0x1000000000000000001ba01ba01ba01ba0),
([c7,c8,c6,a0,O5,b0,c0],0x10000000000000000001ea01ea01ea0),
([c7,c8,c6,a0,w3,b0,c0],0x10000018a0000000000003f03f03f00),
([c7,c8,c6,a0,b0,P1,c0],0x1000000000000000010100010),
([c7,c8,c6,a0,b0,E7,c0],0x1000000000000000000038a38b00),
([c7,e6,c6,a0,b0,v2,c0],0x10000001dc00000000000001dc01dc0),
([c7,c6,a0,d7,b0,j4,c0],0x100000000002c0000001bb4f0004f1bb01bb4f01bb4f),
([c7,c8,c6,a0,b0,v4,c0],0x100000000000000001ee01ee001ee00),
([c7,e6,c6,a0,b0,s4,c0],0x1000039039000000000003b00039003b),
([x5,j6,c7,c8,c6,a0,b0,c0],0x10002e00000000000000000018c0000000),
([s5,k4,c7,c8,c6,a0,b0,c0],0x1000000000000002a00000007a0000000),
([n4,k4,c7,c8,c6,a0,b0,c0],0x10000004000000001d0000000590000000),
([z3,k5,c7,c8,c6,a0,b0,c0],0x10060000000000000000001ab00000005a0),
([s5,k5,c7,c8,c6,a0,b0,c0],0x10000000000000000000007a0000005a0),
([j6,p4,c7,c8,c6,a0,b0,c0],0x10001e0000000000000000000000005b0),
([n4,p4,c7,c8,c6,a0,b0,c0],0x1000000000000000000000590000005b0),
([x3,c7,c8,e0,c6,a0,b0,c0],0x100000000000000000001a801de00000000),
([n4,c7,c8,e0,c6,a0,b0,c0],0x1000000400000000000001d05900000000),
([D8,c7,c8,e0,c6,a0,b0,c0],0x1000000000000000000019e019e00000000),
([r6,c7,c8,e0,c6,a0,b0,c0],0x10000006000000000000029062900000000),
([c7,i9,c8,e0,c6,a0,b0,c0],0x1000000000000000000000000029a01dd00),
([c7,E5,c8,e0,c6,a0,b0,c0],0x100000000000000000000000001a907900),
([L6,c7,c8,c9,c6,a0,b0,c0],0x1000000000000000000002fe00000000),
([j9,c7,c8,c9,c6,a0,b0,c0],0x10000000000000000000025000000003d),
([c7,e6,c8,c9,c6,a0,b0,c0],0x100000000000000000000000000003d),
([c7,E5,c8,c9,c6,a0,b0,c0],0x1000000000000000000000000007900),
([j6,c7,c8,e5,c6,a0,b0,c0],0x1000300000000000000000000000002b),
([n4,c7,c8,e5,c6,a0,b0,c0],0x10000000000000000000059000000002b),
([p7,c7,c8,e5,c6,a0,b0,c0],0x10000000000000000000037000000002b),
([q3,c7,c8,e5,c6,a0,b0,c0],0x1000000000000000000007b7c000000002b),
([O3,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000001ac000000000),
([x5,c7,c8,c6,d0,a0,b0,c0],0x1000000000000000000018c000000000),
([P0,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000002a000000000),
([s5,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000007a000000000),
([t8,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000001a8000000000),
([n0,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000001b58000000000),
([q4,c7,c8,c6,d0,a0,b0,c0],0x1000000000000000000041d000000000),
([D9,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000001da000000000),
([O9,c7,c8,c6,d0,a0,b0,c0],0x1000000000000000000029000000000),
([k5,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000005a000000000),
([p4,c7,c8,c6,d0,a0,b0,c0],0x100000000000000000005b000000000),
([c7,p0,c8,c6,d0,a0,b0,c0],0x100000000000000000000000001d9000),
([c7,H3,c8,c6,d0,a0,b0,c0],0x1000000000000000000000000029a000),
([c7,E5,c8,c6,d0,a0,b0,c0],0x1000000000000000000000000079000),
([c7,c8,g4,c6,d0,a0,b0,c0],0x1000000000000000000000000025000),
([c7,c8,c9,c6,d0,a0,b0,c0],0x1000000000000000000000002003d000),
([c7,c8,e5,c6,d0,a0,b0,c0],0x100000000000000000000000002b000),
([c7,c8,c6,h8,d0,a0,b0,c0],0x100000000000000000000000001000),
([q2,c7,c8,c6,d1,a0,b0,c0],0x100000000000000000001ae000000001c0),
([I4,c7,c8,c6,d1,a0,b0,c0],0x10040000000000000000041d000000000),
([n4,c7,c8,c6,d1,a0,b0,c0],0x1000000000000000000059000000000),
([C0,c7,c8,c6,d1,a0,b0,c0],0x100000000000000000002e5c000000000),
([m5,c7,c8,c6,d1,a0,b0,c0],0x1001800000000000000000182a000000000),
([I3,c7,c8,c6,d1,a0,b0,c0],0x1001e0000000000000000018b000000000),
([k5,c7,c8,c6,d1,a0,b0,c0],0x1006000000000000000005a000000001c0),
([p4,c7,c8,c6,d1,a0,b0,c0],0x100000000000000000005b000000000),
([c7,c8,j3,c6,d1,a0,b0,c0],0x10000000000000000000001c000037000),
([c7,c8,c9,c6,d1,a0,b0,c0],0x100000000000000000000000003d000),
([c7,c8,e5,c6,d1,a0,b0,c0],0x10000000000000000000001c030002b000),
([c7,c8,c6,h8,d1,a0,b0,c0],0x1000000000000000000001c000001000),
([c7,c8,c6,d0,a0,O8,b0,c0],0x1000000000000000000000000003b00),
([c7,c8,c6,d1,a0,x6,b0,c0],0x100006f000000000000001c000000001be00),
([w5,c7,c8,c6,a0,d7,b0,c0],0x10000000000000000005e1ef005e0000000019),
([m0,c7,c8,c6,a0,d7,b0,c0],0x10000000000000000004d04d00000000019),
([k4,c7,c8,c6,a0,d7,b0,c0],0x10000000000000000000010000000019),
([z6,c7,c8,c6,a0,d7,b0,c0],0x100000000000000000039c000000000019),
([k5,c7,c8,c6,a0,d7,b0,c0],0x10000000000000000005a000000000019),
([p4,c7,c8,c6,a0,d7,b0,c0],0x10000000000000000005b000000000019),
([c7,c8,e0,c6,a0,d7,b0,c0],0x10000000000000000000000000010190),
([c7,c8,h7,c6,a0,d7,b0,c0],0x100000000000000000000000039a39b000190),
([c7,c8,c9,c6,a0,d7,b0,c0],0x1000000000000000000000001ec1ed03d000190),
([c7,c8,e5,c6,a0,d7,b0,c0],0x10000000000000000000000002b000190),
([c7,c8,c6,h8,a0,d7,b0,c0],0x10000000000000000000000001001900),
([c7,c8,c6,d0,a0,d7,b0,c0],0x10000000000000000000000010001900),
([c7,c8,c6,d1,a0,d7,b0,c0],0x10000000000000000001c0000100001900),
([c7,c8,e0,c6,a0,b0,a18,c0],0x100000000003900000000000000003b0393b0),
([c7,c8,c6,a0,d7,b0,w4,c0],0x10000000000000000000000019001d8001d80),
([c7,c8,e5,c6,a0,b0,E8,c0],0x1000000000000000000000002b000038d38e0),
([z3,c7,c8,c6,a0,b0,s4,c0],0x10000390000000000000000000000001ad),
([c7,c8,c6,d1,a0,b0,s4,c0],0x100003900000000000000000000001ad00),
([c7,c8,c6,d1,a0,b0,l6,c0],0x100007800000000000001c000000000784b00),
([j6,c7,c8,c6,a0,b0,c0,u2],0x10000006f00000000000000000000001b9),
([c7,c8,c6,d0,a0,b0,c0,u2],0x1000000000000000000000000001b900),
([c7,c8,c6,d0,a0,b0,c0,g8],0x1000000000000000000000000004b00),
([k4,c7,c8,c6,a0,b0,c0,k7],0x1000000000000000000004b000000001eb)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D6 : List StD := ([
([q6,c7,c8,c6,a0],0x106900000069000),
([c7,c8,c6,g9,d7],0x105f000000000),
([u4,c7,c8,a0,b0],0x1019900000001990028d),
([v7,c7,c8,a0,c0],0x101980002d02d000198002d),
([q6,c7,c8,c6,a0,d7],0x106900000000000000),
([c7,c8,c6,d0,d1,d7],0x10000000000010101010),
([c7,c8,c6,g9,a0,d7],0x105f05f0005f0000000000),
([u4,c7,c8,e5,a0,b0],0x100019900000028d000000),
([c7,e6,c6,d1,d7,b0],0x10000000000010101010),
([v7,c7,c8,c9,a0,c0],0x1000198000002d02d0000002d),
([F1,c7,c8,c6,a0,c0],0x1000005d0005d00000005d1bd),
([j9,c7,e6,c6,b0,c0],0x10000000250250250250000025),
([v6,c7,c8,c6,b0,c0],0x1000000001c91ca00000001c91ca),
([c7,e6,c6,I0,b0,c0],0x1000000000003b003b003b),
([u5,c7,c8,a0,b0,c0],0x10000004e004e3e04e000000),
([c7,I7,c6,a0,b0,c0],0x1006a0000000006a19a006a06a19a06a19a),
([c7,I8,c6,a0,b0,c0],0x1004900004900000490490490049),
([c7,c6,I9,a0,b0,c0],0x10000000000002f06c02f02f),
([c7,c6,P9,a0,b0,c0],0x10000000006c002f02f06c02f0),
([c7,c6,C1,a0,b0,c0],0x10000000004a0004a6b04a04a6b04a6b),
([c7,c6,J2,a0,b0,c0],0x10000000000002801f028028),
([c7,c6,a0,b0,Q0,c0],0x100001f001f000001f2801f28001f01f28),
([c7,c6,a0,b0,z8,c0],0x100002c002c0000002c4c02c4c02c02c4c),
([c7,c8,c9,a0,v4,c0],0x100000000000028b028b00),
([s5,n4,k4,c7,c8,c6,a0],0x1000002cb000001c800000000000),
([q4,c7,c8,c6,d0,a0,d7],0x1000000000000000000000),
([q2,c7,c8,c6,d1,a0,d7],0x1000000000000000000000),
([m5,c7,c8,c6,d1,a0,d7],0x1000000000000000000000),
([c7,c8,c9,c6,d1,a0,d7],0x1000000000000000000000),
([x5,j6,p4,c7,c8,a0,b0],0x1028f000000000000019d0000000),
([P0,q4,c7,c8,c6,a0,b0],0x1000000000000000000000),
([s5,q4,c7,c8,c6,a0,b0],0x1000000000000000000000),
([s5,c7,c8,c6,B8,a0,b0],0x1000000000000000000000),
([s5,c7,c8,c6,d0,d1,b0],0x1000000000000000000000),
([q4,c7,c8,c6,d0,d1,b0],0x1000000000000000000000),
([x5,p4,c7,c8,d0,a0,b0],0x100000000019d000000000000),
([q4,c7,c8,c6,h8,a0,b0],0x1000000000000000000000),
([q4,c7,c8,c6,d1,a0,b0],0x1000000000000000000000),
([E6,c7,c8,c6,d1,a0,b0],0x1000000000000000000000),
([c7,c8,c6,B5,d1,a0,b0],0x1000000000000000000000),
([c7,c8,c6,d1,a0,a2s,b0],0x1000000000000000000000),
([m0,c7,c8,c6,d1,d7,b0],0x1000000000000000000000),
([c7,c8,e0,c6,d1,d7,b0],0x10000000000000000000100),
([q4,c7,c8,c6,a0,d7,b0],0x1000000000000000000000),
([B6,c7,c8,c6,a0,d7,b0],0x1000000000000000000000),
([c7,c8,c6,B8,a0,d7,b0],0x1000000000000000000000),
([c7,c8,c6,d0,d1,d7,b0],0x10000000000000000100000),
([l0,c7,c6,d1,a0,d7,b0],0x1000000000000000000000),
([c7,c8,c6,a0,d7,a2v,b0],0x1000000000000000000000),
([c7,c8,c6,d1,a0,b0,E7],0x1000000000000000000000),
([z3,c7,c6,a0,d7,b0,j4],0x1000000000000000000000),
([c7,c6,d1,a0,d7,b0,j4],0x1000000000000000000000),
([z3,c7,c8,c6,a0,b0,v4],0x1000000000000000000000),
([c7,c8,c6,d1,a0,b0,v4],0x1000000000000000000000),
([c7,c8,c6,d1,a0,d7,l6],0x100000000000000000002dd00),
([n4,k4,c7,c8,c9,a0,c0],0x1000000000000000000000),
([q2,r5,c7,e6,c6,a0,c0],0x1000000000000000000000),
([I4,m5,c7,c8,c6,a0,c0],0x102de00000000000000000000),
([n4,m5,c7,c8,c6,a0,c0],0x1000000000000000000000),
([n4,j9,c7,c8,c6,a0,c0],0x1000000000000000000000),
([n4,q3,c7,c8,c6,a0,c0],0x1000000000000000000000),
([m5,k5,c7,c8,c6,a0,c0],0x10000000000000019b0000000),
([x3,r6,c7,c8,c6,a0,c0],0x1000000000000000000000),
([r6,c7,i9,c8,c6,a0,c0],0x1000000000000000000000),
([n4,c7,e6,c9,c6,a0,c0],0x1000000000000000000000),
([r5,c7,e6,c9,c6,a0,c0],0x1000000000000000000000),
([r5,c7,c8,c9,c6,a0,c0],0x1000000000000000000000),
([n4,c7,c8,c6,z4,a0,c0],0x1000000000000000000000),
([n4,c7,c8,c6,d0,d1,c0],0x1000000000000000000000),
([m5,c7,c8,c6,d0,d1,c0],0x1000000000000000000000),
([m5,c7,c8,c6,h8,a0,c0],0x1000000000000000000000),
([m5,c7,c8,c6,d0,a0,c0],0x1000000000000000000000),
([r6,c7,c8,c6,d0,a0,c0],0x1000000000000000000000),
([r5,c7,c8,c6,d0,a0,c0],0x1000000000000000000000),
([c7,c8,c6,z4,d0,a0,c0],0x1000000000000000000000),
([q2,k5,c7,c8,d1,a0,c0],0x10000000001cb000000000000),
([F1,c7,c8,c6,d1,a0,c0],0x100000000000005d1bd00000000),
([c7,c8,c6,d0,a0,a2o,c0],0x1000000000000000000000),
([m0,k4,c7,c8,c6,b0,c0],0x100000000010000004d000000),
([j6,p7,c7,c8,c6,b0,c0],0x1000000000000000000000),
([j9,c7,e6,c8,c6,b0,c0],0x1000000000000000000000),
([j9,c7,e6,c9,c6,b0,c0],0x100000000000000250000000),
([m0,c7,c8,c6,d0,d7,c0],0x1000000000000000000000),
([k4,c7,c8,c9,a0,d7,c0],0x1000000000000000000000),
([l0,q2,c7,c6,a0,d7,c0],0x1000000000000000000000),
([l0,j6,c7,c6,a0,d7,c0],0x1000000000000000000000),
([q2,c7,e6,c6,a0,d7,c0],0x1000000000000000000000),
([m5,c7,c8,c6,a0,d7,c0],0x10000000019b0000000000000),
([j9,c7,c8,c6,a0,d7,c0],0x1000000000000000000000),
([q3,c7,c8,c6,a0,d7,c0],0x1000000000000000000000),
([l0,c7,c9,c6,a0,d7,c0],0x1000000000000000000000),
([p3,c7,c9,c6,a0,d7,c0],0x1000000000000000000000),
([c7,e6,c9,c6,a0,d7,c0],0x1000000000000000000000),
([c7,c8,c6,z4,a0,d7,c0],0x1000000000000000000000),
([c7,c8,c6,d0,d1,d7,c0],0x10000000000000000100000),
([l0,c7,c6,d0,a0,d7,c0],0x1000000000000000000000),
([c7,c8,c6,B7,a0,d7,c0],0x1000000000000000000000),
([j6,c7,c8,c6,a0,B9,c0],0x1000000000000000000000),
([c7,c8,c6,d0,a0,B9,c0],0x1000000000000000000000),
([c7,c8,c6,d0,a0,O5,c0],0x1000000000000000000000),
([m0,c7,c8,c6,h8,b0,c0],0x10000000000000100000000),
([m0,c7,c8,c6,d0,b0,c0],0x10000000000000100000000),
([j9,c7,c8,c6,d0,b0,c0],0x1000000000000000000000),
([c7,c8,z5,c6,d0,b0,c0],0x1000000000000000000188000),
([j6,c7,c8,c6,a0,w3,c0],0x10000000000000000000003f),
([R1,c7,c8,c6,a0,w3,c0],0x100018a0000000000000000003f),
([c7,c8,c6,J0,a0,w3,c0],0x100000000000000000003f00),
([c7,c8,c6,d0,a0,w3,c0],0x100000000000000000003f00),
([k5,s3,c7,e6,a0,b0,c0],0x1000000000000000000000),
([n0,D9,c7,c8,a0,b0,c0],0x1000000000000000000000),
([n0,O9,c7,c8,a0,b0,c0],0x1000000000000000000000),
([C0,I3,c7,c8,a0,b0,c0],0x1000000000000000000000),
([w5,z6,c7,c8,a0,b0,c0],0x10000000000000005e000000),
([w5,k5,c7,c8,a0,b0,c0],0x10000000000000005e000000),
([n0,k5,c7,c8,a0,b0,c0],0x1000000000000000000000),
([p7,k5,c7,c8,a0,b0,c0],0x1000000000000000000000),
([k4,q3,c7,c8,a0,b0,c0],0x1000000000000000000000),
([j9,p4,c7,c8,a0,b0,c0],0x1000000000000000000000),
([k4,B6,c7,c8,a0,b0,c0],0x1000000000000000000000),
([p4,r6,c7,c8,a0,b0,c0],0x1000000000000000000000),
([k5,E6,c7,c8,a0,b0,c0],0x1000000000000000000000),
([k5,c7,c8,e0,d1,b0,c0],0x1000000000000000000000),
([k5,c7,c8,j3,a0,b0,c0],0x1000000000000000000000),
([q3,c7,c8,e0,a0,b0,c0],0x1000000000000000000000),
([q2,c7,e6,c6,d1,b0,c0],0x1000000000000000000000),
([I4,c7,e6,c6,d1,b0,c0],0x100000000000001d00000000),
([C0,c7,e6,c6,d1,b0,c0],0x100000000000005c00000000),
([m5,c7,e6,c6,d1,b0,c0],0x1000000000000000000000),
([I3,c7,e6,c6,d1,b0,c0],0x1000000000000000000000),
([k5,c7,e6,c6,d1,b0,c0],0x1000000000000000000000),
([m0,c7,c8,c6,d1,b0,c0],0x10000000000000100000000),
([p7,c7,c8,c6,d1,b0,c0],0x1000000000000000000000),
([r6,c7,c8,c6,d1,b0,c0],0x1000000000000000000000),
([c7,e6,j3,c6,d1,b0,c0],0x10000000000000001c0007000),
([c7,c8,z5,c6,d1,b0,c0],0x1000000000000000000188000),
([c7,e6,c9,c6,d1,b0,c0],0x1000000000000000000000),
([p4,c7,e6,c9,a0,b0,c0],0x1000000000000000000000),
([s3,c7,e6,c9,a0,b0,c0],0x1000000000000000000000),
([k4,c7,c8,h7,a0,b0,c0],0x1000000000000000000000),
([p7,c7,c8,c9,a0,b0,c0],0x1000000000000000000000),
([k4,c7,c8,I5,a0,b0,c0],0x1000000000000000000000),
([R0,c7,c8,c6,u3,b0,c0],0x10000000000000000000003c),
([j6,c7,c8,c6,u3,b0,c0],0x10000000000000000000003c),
([F3,c7,c8,c6,u3,b0,c0],0x10000000000000000000003c),
([Q1,c7,c8,H9,a0,b0,c0],0x1000000000000001ff00000007d),
([v5,k4,c7,e5,a0,b0,c0],0x100000000002f00000000000),
([v5,k5,c7,e5,a0,b0,c0],0x1000000000000000000000),
([l0,w5,c7,c6,a0,b0,c0],0x100000000002ea000001a000000),
([a2y,m0,c7,c6,a0,b0,c0],0x10000000002f80000004c000000),
([a2x,m0,c7,c6,a0,b0,c0],0x10000000002ef00000028000000),
([l0,m0,c7,c6,a0,b0,c0],0x10000000002eb0000001a000000),
([j6,v5,c7,c6,a0,b0,c0],0x100000000000000000000380),
([l0,k4,c7,c6,a0,b0,c0],0x1000000000028000001a000000),
([a25,p7,c7,c6,a0,b0,c0],0x10000000000000006b000000),
([a24,p7,c7,c6,a0,b0,c0],0x10000000000000002f000000),
([v5,p7,c7,c6,a0,b0,c0],0x100000000000000038000000),
([l0,z6,c7,c6,a0,b0,c0],0x10000000000000001a000000),
([l0,k5,c7,c6,a0,b0,c0],0x10000000000000001a000000),
([v5,q3,c7,c6,a0,b0,c0],0x100000000000000038000000),
([w5,p3,c7,c6,a0,b0,c0],0x100000000003e00000000000),
([q3,p3,c7,c6,a0,b0,c0],0x1000000000000000000000),
([B6,p3,c7,c6,a0,b0,c0],0x1000000000000000000000),
([r6,c7,Q2,c6,a0,b0,c0],0x10000000000000000000007e),
([R7,c7,c8,c6,g9,b0,c0],0x1000000000000002f900000006e),
([k4,c7,c8,c6,g9,b0,c0],0x1000000000000004b00000006e),
([k5,c7,e6,e5,a0,b0,c0],0x1000000000000000000000),
([w5,c7,e6,c6,a0,b0,c0],0x1000000000000003e0000000),
([q3,c7,e6,c6,a0,b0,c0],0x1000000000000000000000),
([B6,c7,e6,c6,a0,b0,c0],0x1000000000000000000000),
([a1j,c7,e6,c6,a0,b0,c0],0x1000000000000000000000),
([a1k,c7,e6,c6,a0,b0,c0],0x1000000000000000000000),
([c7,P8,e6,c6,a0,b0,c0],0x100000000000000000002be00),
([c7,e6,I7,c6,a0,b0,c0],0x10000000000000000000006a19a),
([j9,c7,c8,e5,a0,b0,c0],0x1000000000000000000000),
([r6,c7,c8,e5,a0,b0,c0],0x1000000000000000000000),
([k4,c7,c8,F0,a0,b0,c0],0x1000000000000000000000),
([k5,c7,c8,F0,a0,b0,c0],0x1000000000000000000000),
([k5,c7,c8,P2,a0,b0,c0],0x1000000000000000000000),
([k4,c7,c8,p8,a0,b0,c0],0x10000000000000000000006d),
([R5,c7,c8,p8,a0,b0,c0],0x1000000000000006800000006d),
([j6,c7,E9,c6,a0,b0,c0],0x100028e00000000000000000019c),
([a1R,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([R1,c7,c8,c6,a0,b0,c0],0x100018a000000000000000000),
([a1y,c7,c8,c6,a0,b0,c0],0x100000000000002ca00000000),
([a2g,c7,c8,c6,a0,b0,c0],0x100000000000002da00000000),
([a2i,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([F3,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1x,c7,c8,c6,a0,b0,c0],0x10000000019b0000000000000),
([a2e,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([m5,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([Q7,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([Q6,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1U,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([q4,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a2a,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1g,c7,c8,c6,a0,b0,c0],0x10001fe000000000000000000),
([a1f,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([k4,c7,P4,c6,a0,b0,c0],0x10000000000000028a00000001bf),
([a26,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a20,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1I,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([R5,c7,c8,c6,a0,b0,c0],0x100000000000000680000000),
([a1u,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a2z,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([p7,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1N,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([Q1,c7,c8,c6,a0,b0,c0],0x1000000000000001ff0000000),
([Q3,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([R2,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([R8,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([j9,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([v6,c7,c8,c6,a0,b0,c0],0x100000000000001c91ca00000000),
([a1G,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1O,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1v,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a2t,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a23,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([q3,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1B,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a2j,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([r6,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([F1,c7,c8,c6,a0,b0,c0],0x10000000000005d1bd000000000),
([a1Z,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([a1o,c7,c8,c6,a0,b0,c0],0x1000000000000000000000),
([c7,a1q,c8,c6,a0,b0,c0],0x1000288000000000000000000),
([c7,c8,a1p,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,a1m,c6,a0,b0,c0],0x100000000000000000002c800),
([c7,e6,I6,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,I6,c6,a0,b0,c0],0x1000000000000000000000),
([c7,e6,I8,c6,a0,b0,c0],0x100000000000000000000049),
([c7,c8,a1n,c6,a0,b0,c0],0x1000000000000000000000),
([r6,c7,a1A,c6,a0,b0,c0],0x100000000000000000000049),
([c7,c8,z5,e5,a0,b0,c0],0x10000000000000000002cf000),
([l0,c7,e0,c6,a0,b0,c0],0x10000001f000000002801a000000),
([c7,Q2,e0,c6,a0,b0,c0],0x100000028900000000000007e07e0),
([c7,c8,a1l,c6,a0,b0,c0],0x100000000000000000002bf00),
([c7,a1X,z5,c6,a0,b0,c0],0x10000000000000000002ce007e0),
([c7,c8,a1Y,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,a27,c6,a0,b0,c0],0x10005d000000000000000000),
([c7,c8,a1C,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,a1E,c6,a0,b0,c0],0x1000000000000000000000),
([p3,c7,c9,e5,a0,b0,c0],0x1000000000000000000000),
([c7,e6,c9,e5,a0,b0,c0],0x1000000000000000000000),
([l0,c7,h7,c6,a0,b0,c0],0x10000000001f0000001a000000),
([p3,c7,h7,c6,a0,b0,c0],0x1000000000000000000000),
([l0,c7,c9,c6,a0,b0,c0],0x10000000000000001a000000),
([c7,e6,h7,c6,a0,b0,c0],0x1000000000000000000000),
([c7,e6,c9,c6,a0,b0,c0],0x1000000000000000000000),
([c7,e6,I5,c6,a0,b0,c0],0x1000000000000000000000),
([c7,e6,O7,c6,a0,b0,c0],0x1000000000000000000000),
([c7,e6,N9,c6,a0,b0,c0],0x1000000000000000000000),
([p3,c7,F0,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,e0,B8,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a29,a0,b0,c0],0x1000000000000000000000),
([c7,e6,c6,B8,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a1F,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,Q9,a0,b0,c0],0x1000000000000000000000),
([c7,c8,e5,z4,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,Q4,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c9,B5,a0,b0,c0],0x1000000000000000000000),
([a1H,c7,c6,B5,a0,b0,c0],0x1000000000000002f0000000),
([c7,c8,c6,a1M,a0,b0,c0],0x100000000000000000000680),
([c7,c8,c6,a1e,a0,b0,c0],0x1000000000000000000000),
([c7,e5,c6,I9,a0,b0,c0],0x100000000000006c000000002f),
([c7,e5,c6,P9,a0,b0,c0],0x10000000000000000000002f),
([c7,e5,c6,Q8,a0,b0,c0],0x100000000000004a000001fb0006b),
([c7,c8,c6,a1r,a0,b0,c0],0x1000000000000000000002c90),
([c7,e6,c6,a1i,a0,b0,c0],0x1000000000000000000000),
([c7,e6,c6,P7,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,P7,a0,b0,c0],0x1000000000000000000000),
([c7,e5,c6,C1,a0,b0,c0],0x10000000000000000000004a6b),
([c7,e6,c9,x2,a0,b0,c0],0x1000000000000000000000),
([r5,c7,c6,x2,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a1s,a0,b0,c0],0x1000000000000000000000),
([p7,c7,c6,I2,a0,b0,c0],0x1000000000000000000000189),
([q3,c7,c6,I2,a0,b0,c0],0x1000000000000000000000189),
([c7,e6,c6,h8,d1,b0,c0],0x1000000000000001c0000000),
([c7,c8,c6,P6,d1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,d0,P5,b0,c0],0x1000000000000000000000),
([c7,c8,c6,B7,d1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,d0,O6,b0,c0],0x1000000000000000000000),
([c7,c8,c6,I0,d1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,d0,O4,b0,c0],0x1000000000000000000000),
([c7,c8,c6,J0,u3,b0,c0],0x100000000000000000003c00),
([c7,c8,c6,d0,u3,b0,c0],0x100000000000000000003c00),
([u5,c7,c8,h8,a0,b0,c0],0x1000000000000004e3e0000000),
([u5,c7,c8,d0,a0,b0,c0],0x1000000000000004e3e0000000),
([a2n,c7,c8,d0,a0,b0,c0],0x1000000000000001ce0000000),
([l0,c7,c6,h8,a0,b0,c0],0x1000000000000001a0000000),
([F4,c7,c6,h8,a0,b0,c0],0x100000000000000280000000),
([c7,c8,c6,a2d,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a1w,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,J0,a0,b0,c0],0x1000000000000000000000),
([l0,c7,c6,d0,a0,b0,c0],0x1000000000000001a0000000),
([F4,c7,c6,d0,a0,b0,c0],0x100000000000000280000000),
([v5,c7,c6,d0,a0,b0,c0],0x100000000000000380000000),
([c7,I1,c6,d0,a0,b0,c0],0x100000000000000000001cc00),
([c7,R3,c6,d0,a0,b0,c0],0x100000000000000000007e00),
([c7,a2k,c6,d0,a0,b0,c0],0x1000000000000000000028c00),
([c7,c8,a2m,d0,a0,b0,c0],0x100000000000000000006800),
([c7,E9,c6,d0,a0,b0,c0],0x1000000000000000000019c00),
([c7,a2l,c6,d0,a0,b0,c0],0x1000000000000000000028a00),
([c7,c8,c6,a1z,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a2h,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a1T,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a2w,a0,b0,c0],0x1000000000000000000003e0),
([c7,a1S,c6,B7,a0,b0,c0],0x1000000000000000000028c00),
([c7,c8,c6,Q5,a0,b0,c0],0x1000000000000000000000),
([u5,c7,c8,d1,a0,b0,c0],0x1000000000000004e3e0000000),
([R4,c7,c8,d1,a0,b0,c0],0x1001ce0000000000001ce0000000),
([c7,c8,C3,d1,a0,b0,c0],0x100000000000000000001cf6800),
([c7,c8,c6,a0,a1V,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,a1h,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,a2r,b0,c0],0x1000000000000000000000),
([c7,c8,e0,a0,a1D,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,a22,b0,c0],0x1000000000000000000000),
([c7,c6,h8,a0,F5,b0,c0],0x1000000000000000000004c0),
([c7,c8,c6,a0,a1t,b0,c0],0x1000000000000000000000),
([c7,c8,c9,a0,a1J,b0,c0],0x1000000000000000000000),
([c7,c8,h8,a0,q5,b0,c0],0x1000000000000000000003a0),
([c7,c8,d0,a0,q5,b0,c0],0x1000000000000000000003a0),
([c7,c8,d1,a0,q5,b0,c0],0x100003a00000000000000003a0),
([c7,c8,c6,a0,a28,b0,c0],0x1000000000000000000000),
([c7,c8,g4,a0,O8,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,C2,b0,c0],0x1000000000000000000000),
([c7,c8,e5,a0,a1K,b0,c0],0x1000000000000000000000),
([c7,c8,e0,d1,x6,b0,c0],0x100000000000000000001be00),
([c7,c8,j3,a0,x6,b0,c0],0x1000000000000000000000),
([c7,e6,c6,d1,x6,b0,c0],0x1000000000000000000000),
([c7,c8,c6,g9,R6,b0,c0],0x10000000000000000006e000),
([v6,c7,c8,c6,d7,b0,c0],0x100000000000002ec2ed00000000),
([u5,c7,c8,a0,d7,b0,c0],0x100000000000004e3e00000000),
([c7,c6,J2,a0,d7,b0,c0],0x10000001f00000000000028000),
([c7,c6,J1,a0,d7,b0,c0],0x10000002c0000000000004c000),
([p3,c7,c6,a0,B9,b0,c0],0x1000000000000000000000),
([c7,c8,a0,q5,d7,b0,c0],0x10000000003a0000000003a000),
([a2p,c7,c6,a0,b0,P1,c0],0x100000000000028000000000),
([c7,c8,c6,a0,b0,a2b,c0],0x100000018a000000000000000),
([c7,c8,c6,a0,b0,a1L,c0],0x1000000000000000000003e0),
([c7,e6,c6,a0,b0,E7,c0],0x1000000000000000000000),
([c7,c6,a0,d7,b0,Q0,c0],0x100000000000000000001f2800),
([c7,e6,c9,c6,a0,v2,c0],0x1000000000000000000000),
([c7,c6,a0,d7,b0,z8,c0],0x100000000000000000002c4c00),
([s3,c7,c6,a0,b0,v2,c0],0x1000000000000000000000),
([c7,c9,c6,a0,d7,j4,c0],0x1000000000000000000000),
([c7,c6,d0,a0,d7,j4,c0],0x10000002c000000000000000),
([w5,c7,c6,a0,b0,j4,c0],0x10000000000000002df0000004f),
([m0,c7,c6,a0,b0,j4,c0],0x1000000000000002e800000004f),
([c7,h7,c6,a0,b0,j4,c0],0x1000000000000002c00000004f),
([c7,c6,h8,a0,b0,j4,c0],0x1000000000000000000004f0),
([c7,c6,a0,P3,b0,a2u,c0],0x100000000000000000004c00),
([c7,c6,a0,B9,b0,a2f,c0],0x100000000000000000002d900),
([c7,c8,c6,d1,a0,F6,c0],0x100000000000000000002dc1fa00),
([c7,c8,c6,a0,b0,F2,c0],0x100000000003a00000000003a0),
([j9,c7,c8,c9,a0,s4,c0],0x10000000000000000000007f),
([m5,c7,c8,c6,a0,s4,c0],0x1000000000000000000000),
([c7,c8,c9,d1,a0,s4,c0],0x100000000000000000007f00),
([a1Q,c7,c6,a0,b0,v4,c0],0x10000000000002cd000000000),
([c7,e6,c6,a0,b0,v4,c0],0x1000000000000000000000),
([c7,c8,c6,a0,d7,a1W,c0],0x1000000000000000000000),
([c7,c8,c6,a0,b0,a1P,c0],0x1000000000000000000000),
([c7,c8,e5,a0,b0,a21,c0],0x1000000000000000000002d80),
([c7,c8,c9,a0,d7,w4,c0],0x10000000000000000002cc000),
([c7,c8,h7,a0,b0,w4,c0],0x100000000003a00000000001d80),
([l0,c7,c6,a0,b0,w4,c0],0x10000000000001a0002e9000000),
([v5,c7,c6,a0,b0,E8,c0],0x100000000000038000000000),
([C0,c7,c8,a0,b0,s4,c0],0x1000000000000000000000),
([c7,e6,c6,d1,b0,s4,c0],0x1000000000000000000000),
([c7,c8,c6,d0,d1,l6,c0],0x100000000000000000078000),
([c7,c8,c6,h8,a0,l6,c0],0x1000000000000000000000),
([c7,c8,c6,a0,d7,a2q,c0],0x1000000000000000000000),
([c7,e6,c6,d1,b0,l6,c0],0x100000000000000000004b00),
([c7,c8,c6,u3,b0,a2c,c0],0x106f00000000000000003c0000),
([j6,c7,c8,e5,a0,b0,u2],0x10001cd000000000000000000),
([p7,c7,c8,e5,a0,b0,u2],0x1000000000000000000000),
([q3,c7,c8,e5,a0,b0,u2],0x1000000000000000000000),
([c7,c8,e5,d0,a0,b0,u2],0x1000000000000000000000),
([c7,c8,c6,d0,a0,d7,g8],0x100000000000000000002db00),
([c7,c8,c6,d0,d1,b0,g8],0x100000000000000000004b00),
([c7,c8,c6,h8,a0,b0,g8],0x1000000000000000000000),
([m0,c7,c8,c6,a0,d7,k7],0x10005f000000000000000000),
([k4,c7,c8,c6,a0,d7,k7],0x1000000000000000000000),
([z6,c7,c8,c6,a0,d7,k7],0x1000000000000000000000),
([c7,c8,c6,h8,a0,d7,k7],0x100000000000000000002ee00),
([c7,c8,e5,a0,b0,E8,u2],0x1000000000000000000000),
([c7,c8,c6,a0,d7,w4,k7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([a35,q6,c7,c8,c6,a0],0x1000000000000000),
([J3,q6,c7,c8,c6,a0],0x100000006900000000),
([m0,q6,c7,c8,c6,a0],0x1000000000000000),
([m5,q4,c7,c8,c6,a0],0x1000000000000000),
([q6,k4,c7,c8,c6,a0],0x1000000000000000),
([q6,z6,c7,c8,c6,a0],0x1000000000000000),
([q6,c7,c8,c6,a34,a0],0x1000000000000000),
([q6,c7,c8,c6,h8,a0],0x1000000001fd0000000),
([q6,c7,c8,c6,R9,a0],0x1000000001fd0000000),
([m0,q4,c7,c8,c6,b0],0x1000000000000000),
([q2,c7,e6,c6,d1,d7],0x1000000000000000),
([m5,c7,e6,c6,d1,d7],0x1000000000000000),
([c7,e6,c9,c6,d1,d7],0x1000000000000000),
([J3,c7,c8,c6,g9,d7],0x106900000000000000),
([m0,c7,c8,c6,g9,d7],0x1000000000000000),
([R7,c7,c8,c6,g9,d7],0x1000000000000000),
([k4,c7,c8,c6,g9,d7],0x1000000000000000),
([z6,c7,c8,c6,g9,d7],0x1000000000000000),
([J3,c7,c8,c6,a0,d7],0x106900000000000000),
([a32,c7,c8,c6,a0,d7],0x1000000000000000),
([c7,c8,c6,a31,a0,d7],0x1000000000000000),
([l0,c7,c6,d0,d1,d7],0x1000000000000000),
([c7,c8,c6,B7,d1,d7],0x1000000000000000),
([c7,c8,c6,h8,g9,d7],0x100000000000001fc00),
([c7,c8,c6,R9,a0,d7],0x1000000000000000),
([c7,c8,C3,d1,a0,d7],0x1000000000000000),
([a2S,u4,c7,c8,a0,b0],0x1000000000000000),
([j6,u4,c7,c8,a0,b0],0x1019900000000000000),
([a2Q,u4,c7,c8,a0,b0],0x1000000000000000),
([p7,u4,c7,c8,a0,b0],0x1000000000000000),
([a2R,u4,c7,c8,a0,b0],0x1000000000000000),
([q3,u4,c7,c8,a0,b0],0x1000000000000000),
([q4,c7,e6,c6,d1,b0],0x1000000000000000),
([E6,c7,e6,c6,d1,b0],0x1000000000000000),
([c7,e6,c6,B5,d1,b0],0x1000000000000000),
([a2U,c7,c8,c6,a0,b0],0x1000000000000000),
([u4,c7,c8,d0,a0,b0],0x1000000000000000),
([c7,c8,c6,a0,C2,d7],0x1000000000000000),
([c7,c8,c6,g9,R6,d7],0x1000000000000000),
([c7,c6,J1,d1,d7,b0],0x1000000000000000),
([c7,e6,c6,d1,b0,E7],0x1000000000000000),
([c7,c6,d1,d7,b0,z8],0x100000000000002c00),
([c7,c6,d0,d1,d7,j4],0x1000000000000000),
([c7,c8,c6,d1,b0,F2],0x1000000000000003a0),
([c7,c8,c9,d1,a0,v4],0x1000000000000000),
([q6,c7,c8,c6,a0,w4],0x1000000000000000),
([c7,e6,c6,d1,b0,v4],0x1000000000000000),
([c7,c8,c6,g9,d7,w4],0x1000000000000000),
([u4,c7,c8,a0,b0,E8],0x1000000000000000),
([c7,c8,c6,g9,d7,a33],0x1000000000001fc0000),
([c7,e6,c6,d1,d7,l6],0x1000000000000000),
([n4,j9,c7,e6,c6,c0],0x1000000000000000),
([j9,r5,c7,e6,c6,c0],0x1000000000000000),
([R0,F3,c7,c8,c6,c0],0x1000000000000000),
([j6,F3,c7,c8,c6,c0],0x1000000000000000),
([m0,m5,c7,c8,c6,c0],0x1000000000000000),
([j9,r5,c7,c8,c6,c0],0x1000000000000000),
([m5,c7,c8,z5,c6,c0],0x1000000000000000),
([j6,c7,c8,c6,Q9,c0],0x1000000000000000),
([m0,c7,c8,c6,z4,c0],0x1000000000000000),
([a2L,v7,c7,c8,a0,c0],0x1000000000000002d0),
([j9,v7,c7,c8,a0,c0],0x1000000000000002d0),
([a2N,v7,c7,c8,a0,c0],0x1000000000000002d0),
([v7,c7,c8,a2M,a0,c0],0x10000000002d000198000),
([F1,c7,e6,c6,d1,c0],0x1000000000000000),
([v7,c7,c8,a2O,a0,c0],0x10000000002d000000),
([a2W,c7,c8,c6,a0,c0],0x1000000000000000),
([r5,c7,c9,x2,a0,c0],0x1000000000000000),
([v7,c7,c8,d1,a0,c0],0x10000000002d000000),
([m5,c7,c6,a0,F5,c0],0x1000000000000000),
([m5,c7,c8,a0,q5,c0],0x1000000000000000),
([j9,p4,c7,e6,b0,c0],0x1000000000000000),
([j9,s3,c7,e6,b0,c0],0x1000000000000000),
([j9,c7,e6,c6,d7,c0],0x1000000000000000),
([l0,v6,c7,c6,b0,c0],0x1000000000000000),
([a2K,v6,c7,c6,b0,c0],0x1000000000000000),
([a2J,v6,c7,c6,b0,c0],0x1000000000000000),
([v6,p3,c7,c6,b0,c0],0x1000000000000000),
([j9,c7,e6,e5,b0,c0],0x1000000000000000),
([Q7,c7,e6,c6,b0,c0],0x1000000000000000),
([Q6,c7,e6,c6,b0,c0],0x1000000000000000),
([Q3,c7,e6,c6,b0,c0],0x1000000000000000),
([R2,c7,e6,c6,b0,c0],0x1000000000000000),
([R8,c7,e6,c6,b0,c0],0x1000000000000000),
([j9,c7,e6,c6,b0,c0],0x1000000000000000),
([v6,c7,e6,c6,b0,c0],0x1000000000000000),
([c7,e6,c6,Q4,b0,c0],0x1000000000000000),
([p7,c7,c6,I9,b0,c0],0x1000000000000000),
([p7,c7,c6,Q8,b0,c0],0x10000000000000001fb),
([j9,c7,e6,x2,b0,c0],0x1000000000000000),
([m0,c7,c6,J2,b0,c0],0x1000000000000000),
([m0,c7,c6,J1,b0,c0],0x1000000000000000),
([c7,e6,c6,Q5,b0,c0],0x1000000000000000),
([l0,u5,c7,a0,b0,c0],0x1000000000000000),
([F4,u5,c7,a0,b0,c0],0x1000000000000000),
([n0,c7,I1,a0,b0,c0],0x1000000000000000),
([n0,c7,R3,a0,b0,c0],0x1000000000000000),
([u5,c7,e6,d1,b0,c0],0x1000000000000000),
([R4,c7,e6,d1,b0,c0],0x1000000000000000),
([a30,c7,c8,a0,b0,c0],0x1000000000000000),
([a2V,c7,c8,a0,b0,c0],0x1000000000000000),
([a2T,c7,c8,a0,b0,c0],0x1000000000000000),
([a2C,c7,c6,d1,b0,c0],0x1000000000000000),
([a2D,c7,c6,d1,b0,c0],0x1000000000000000),
([c7,e6,C3,d1,b0,c0],0x100000000000006800),
([c7,I7,c6,d1,b0,c0],0x1000000000000000),
([c7,I8,c6,d1,b0,c0],0x1000000000000000),
([a2Y,c7,c6,a0,b0,c0],0x1000000000000000),
([a2X,c7,c6,a0,b0,c0],0x1000000000000000),
([a2P,c7,c6,a0,b0,c0],0x1000000000000000),
([c7,c6,a2E,a0,b0,c0],0x1000000000000000),
([c7,c6,a2G,a0,b0,c0],0x1000000000000000),
([c7,c6,a2A,a0,b0,c0],0x1000000000000000),
([k5,c7,C1,a0,b0,c0],0x1000000000000000),
([c7,P8,x2,a0,b0,c0],0x1000000000000000),
([c7,c9,C1,a0,b0,c0],0x1000000000000000),
([c7,c6,a2Z,a0,b0,c0],0x1000000000000000),
([c7,c8,a0,a2H,b0,c0],0x1000000000000000),
([u5,c7,a0,F5,b0,c0],0x1000000000000000),
([c7,c8,a0,a2I,b0,c0],0x1000000000000000),
([m0,c7,c8,q5,b0,c0],0x1000000000000000),
([l0,c7,a0,q5,b0,c0],0x1000000000000000),
([F4,c7,a0,q5,b0,c0],0x1000000000000000),
([c7,e6,d1,q5,b0,c0],0x1000000000000000),
([c7,e6,c6,C2,b0,c0],0x1000000000000000),
([c7,e6,j3,x6,b0,c0],0x1000000000000000),
([c7,c6,a0,b0,a2F,c0],0x1000000000000000),
([j9,c7,e6,c6,v2,c0],0x1000000000000000),
([q2,c7,c6,a0,z8,c0],0x1000000000000000),
([c7,c9,c6,a0,z8,c0],0x1000000000000000),
([s3,c7,c9,a0,v2,c0],0x1000000000000000),
([c7,I6,c6,a0,v2,c0],0x1000000000000000),
([m5,c7,c6,a0,j4,c0],0x1000000000000000),
([v6,c7,c6,b0,j4,c0],0x1000000000000000),
([u5,c7,a0,b0,j4,c0],0x1000000000000000),
([c7,e6,c6,d1,F6,c0],0x100000000000001fa00),
([c7,c8,a0,x6,F6,c0],0x1000000000000000),
([l0,c7,c9,a0,w4,c0],0x1000000000000000),
([c7,c8,a0,C2,s4,c0],0x1000000000000000),
([c7,c6,a0,b0,a2B,c0],0x1000000000000000),
([c7,c8,a0,q5,l6,c0],0x1000000000000000),
([c7,c8,a0,q5,d7,k7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D4 : List StD := ([
([q6,c7,c8,a0,q5],0x10000000000),
([q6,c7,c8,a0,a38],0x10000000000),
([a37,c7,c8,g9,d7],0x10000000000),
([c7,e6,C3,d1,d7],0x10000000000),
([c7,c8,g9,q5,d7],0x10000000000),
([c7,c8,a0,C2,v4],0x10000000000),
([v7,c7,a36,a0,c0],0x10000000000),
([j9,c7,C1,b0,c0],0x10000000000),
([j9,s3,c7,v2,c0],0x10000000000),
([j9,c7,c6,z8,c0],0x10000000000),
([c7,e6,x6,F6,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D3 : List StD := []
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := by intro s h; cases h
theorem b9_C4x0:lv true b9_T b9_t 3 b9_D3 b9_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 24 b9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  ))
theorem b9_C5x0:lv true b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
theorem b9_C5x1:lv true b9_T b9_t 4 b9_D4 b9_D5 1:=lF (by decide +kernel)
theorem b9_C5x2:lv true b9_T b9_t 4 b9_D4 b9_D5 2:=lF (by decide +kernel)
theorem b9_C5x3:lv true b9_T b9_t 4 b9_D4 b9_D5 3:=lF (by decide +kernel)
theorem b9_C5x4:lv true b9_T b9_t 4 b9_D4 b9_D5 4:=lF (by decide +kernel)
theorem b9_C5x5:lv true b9_T b9_t 4 b9_D4 b9_D5 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  · exact b9_C5x1
  · exact b9_C5x2
  · exact b9_C5x3
  · exact b9_C5x4
  · exact b9_C5x5
  ))
theorem b9_C6x0:lv true b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
theorem b9_C6x1:lv true b9_T b9_t 5 b9_D5 b9_D6 1:=lF (by decide +kernel)
theorem b9_C6x2:lv true b9_T b9_t 5 b9_D5 b9_D6 2:=lF (by decide +kernel)
theorem b9_C6x3:lv true b9_T b9_t 5 b9_D5 b9_D6 3:=lF (by decide +kernel)
theorem b9_C6x4:lv true b9_T b9_t 5 b9_D5 b9_D6 4:=lF (by decide +kernel)
theorem b9_C6x5:lv true b9_T b9_t 5 b9_D5 b9_D6 5:=lF (by decide +kernel)
theorem b9_C6x6:lv true b9_T b9_t 5 b9_D5 b9_D6 6:=lF (by decide +kernel)
theorem b9_C6x7:lv true b9_T b9_t 5 b9_D5 b9_D6 7:=lF (by decide +kernel)
theorem b9_C6x8:lv true b9_T b9_t 5 b9_D5 b9_D6 8:=lF (by decide +kernel)
theorem b9_C6x9:lv true b9_T b9_t 5 b9_D5 b9_D6 9:=lF (by decide +kernel)
theorem b9_C6x10:lv true b9_T b9_t 5 b9_D5 b9_D6 10:=lF (by decide +kernel)
theorem b9_C6x11:lv true b9_T b9_t 5 b9_D5 b9_D6 11:=lF (by decide +kernel)
theorem b9_C6x12:lv true b9_T b9_t 5 b9_D5 b9_D6 12:=lF (by decide +kernel)
theorem b9_C6x13:lv true b9_T b9_t 5 b9_D5 b9_D6 13:=lF (by decide +kernel)
theorem b9_C6x14:lv true b9_T b9_t 5 b9_D5 b9_D6 14:=lF (by decide +kernel)
theorem b9_C6x15:lv true b9_T b9_t 5 b9_D5 b9_D6 15:=lF (by decide +kernel)
theorem b9_C6x16:lv true b9_T b9_t 5 b9_D5 b9_D6 16:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 17 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  · exact b9_C6x1
  · exact b9_C6x2
  · exact b9_C6x3
  · exact b9_C6x4
  · exact b9_C6x5
  · exact b9_C6x6
  · exact b9_C6x7
  · exact b9_C6x8
  · exact b9_C6x9
  · exact b9_C6x10
  · exact b9_C6x11
  · exact b9_C6x12
  · exact b9_C6x13
  · exact b9_C6x14
  · exact b9_C6x15
  · exact b9_C6x16
  ))
theorem b9_C7x0:lv true b9_T b9_t 6 b9_D6 b9_D7 0:=lF (by decide +kernel)
theorem b9_C7x1:lv true b9_T b9_t 6 b9_D6 b9_D7 1:=lF (by decide +kernel)
theorem b9_C7x2:lv true b9_T b9_t 6 b9_D6 b9_D7 2:=lF (by decide +kernel)
theorem b9_C7x3:lv true b9_T b9_t 6 b9_D6 b9_D7 3:=lF (by decide +kernel)
theorem b9_C7x4:lv true b9_T b9_t 6 b9_D6 b9_D7 4:=lF (by decide +kernel)
theorem b9_C7x5:lv true b9_T b9_t 6 b9_D6 b9_D7 5:=lF (by decide +kernel)
theorem b9_C7x6:lv true b9_T b9_t 6 b9_D6 b9_D7 6:=lF (by decide +kernel)
theorem b9_C7x7:lv true b9_T b9_t 6 b9_D6 b9_D7 7:=lF (by decide +kernel)
theorem b9_C7x8:lv true b9_T b9_t 6 b9_D6 b9_D7 8:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN true b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 24 b9_D7 9 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  · exact b9_C7x1
  · exact b9_C7x2
  · exact b9_C7x3
  · exact b9_C7x4
  · exact b9_C7x5
  · exact b9_C7x6
  · exact b9_C7x7
  · exact b9_C7x8
  ))
theorem b9_C8x0:lv true b9_T b9_t 7 b9_D7 b9_D8 0:=lF (by decide +kernel)
theorem b9_C8x1:lv true b9_T b9_t 7 b9_D7 b9_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I8 : LevelN true b9_T 8 b9_D8 := levelStep b9_B b9_W b9_I7 (chunks 24 b9_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C8x0
  · exact b9_C8x1
  ))
theorem b9_C9x0:lv true b9_T b9_t 8 b9_D8 b9_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I9 : LevelN true b9_T 9 b9_D9 := levelStep b9_B b9_W b9_I8 (chunks 24 b9_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C9x0
  ))
theorem b9_L : LowN true b9_R b9_T 10 := lowSearch b9_B b9_I9 (by decide +kernel)
def b10_T : Nat := 0xffffffccffa00000f000000000000000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b10_E : List (Nat × Nat × Nat) := [(0,84,85),(1,96,98),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,21,85)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b10_B b9_B b9_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xfffffccffa00000000000000000000000000000000000000000000000000000005fffcc0fa00000f000000000000000000000000000000000000000000000000033004cffa00000f00000000000000000000000000000000000000000000000000033005fa00000f000000000000000000000000000000000000000000000000000030005a00000f00000000000000000000000000000000000000000000000000000cc012000003000000000000000000000000000000000000000000000000000004400a000001000000000000000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D10 : List StD := ([
([c7,c8,c6,a0,b0,c0,c5],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D9 : List StD := []
theorem b10_I9 : LevelN true b10_T 9 b10_D9 := by intro s h; cases h
theorem b10_C10x0:lv true b10_T b10_t 9 b10_D9 b10_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I10 : LevelN true b10_T 10 b10_D10 := levelStep b10_B b10_W b10_I9 (chunks 24 b10_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C10x0
  ))
theorem b10_L : LowN true b10_R b10_T 11 := lowSearch b10_B b10_I10 (by decide +kernel)
def b11_T : Nat := 0xe880e880e880e880e880e880e880e880
def b11_R : List Nat := [0, 1, 2, 3]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S1 : SliceN true b11_R b11_T (0xcccc,4,[0, 2, 3]) := mkSlice (w:=2) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S2 : SliceN true b11_R b11_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S3 : SliceN true b11_R b11_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b11_B b1_B b1_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaa,4,[1, 2, 3]),(0xcccc,4,[0, 2, 3]),(0xf0f0,4,[0, 1, 3]),(0xff00,4,[0, 1, 2])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x68006800680068006800680068006800000000000000000000000000000000006080608060806080608060806080608000000000000000000000000000000000488048804880488048804880488048800000000000000000000000000000000028802880288028802880288028802880))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,688]
def b11_P : List Nat := []
noncomputable def b11_D6 : List StD := ([
([c7,c8,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D5 : List StD := ([
([u8,c7,c8,c6,a0],0x10000000000),
([d6,c7,c8,c6,a0],0x10000000000),
([o9,c7,c8,c6,a0],0x10000000000),
([c7,p0,c8,c6,a0],0x10000000000),
([c7,e6,c8,c6,a0],0x10000000000),
([c7,c8,e0,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D4 : List StD := ([
([o9,c7,e6,c8,c6],0x10000000000),
([o9,c7,c8,e0,c6],0x10000000000),
([c7,e6,c8,e0,c6],0x10000000000),
([d6,c7,p0,c8,a0],0x10000000000),
([d6,c7,c8,e0,a0],0x10000000000),
([c7,p0,c8,e0,a0],0x10000000000),
([u8,c7,p0,c6,a0],0x10000000000),
([u8,c7,e6,c6,a0],0x10000000000),
([c7,p0,e6,c6,a0],0x10000000000),
([u8,d6,c8,c6,a0],0x10000000000),
([u8,o9,c8,c6,a0],0x10000000000),
([d6,o9,c8,c6,a0],0x10000000000),
([M9,c7,c8,c6,a0],0x10000000000),
([D8,c7,c8,c6,a0],0x10000000000),
([M8,c7,c8,c6,a0],0x10000000000),
([a3g,c7,c8,c6,a0],0x10000000000),
([s3,c7,c8,c6,a0],0x10000000000),
([H2,c7,c8,c6,a0],0x10000000000),
([M6,c7,c8,c6,a0],0x10000000000),
([a3d,c7,c8,c6,a0],0x10000000000),
([M7,c7,c8,c6,a0],0x10000000000),
([a3f,c7,c8,c6,a0],0x10000000000),
([a3a,c7,c8,c6,a0],0x10000000000),
([a3c,c7,c8,c6,a0],0x10000000000),
([a39,c7,c8,c6,a0],0x10000000000),
([a3b,c7,c8,c6,a0],0x10000000000),
([a3e,c7,c8,c6,a0],0x10000000000),
([c7,L4,c8,c6,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D3 : List StD := ([
([c7,p0,e6,e0],0x1000000),
([d6,o9,c8,e0],0x1000000),
([u8,o9,e6,c6],0x1000000),
([a3h,c7,c8,c6],0x1000000),
([u8,d6,p0,a0],0x1000000),
([a3i,c7,c8,a0],0x1000000),
([a3j,c7,c6,a0],0x1000000),
([a3k,c8,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D2 : List StD := []
theorem b11_I2 : LevelN true b11_T 2 b11_D2 := by intro s h; cases h
theorem b11_C3x0:lv true b11_T b11_t 2 b11_D2 b11_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := levelStep b11_B b11_W b11_I2 (chunks 24 b11_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C3x0
  ))
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
theorem b11_C4x1:lv true b11_T b11_t 3 b11_D3 b11_D4 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  · exact b11_C4x1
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
def b12_T : Nat := 0xfcc08000fcc08000fcc08000fcc08000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaa,7,[1, 2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7cc000007cc000007cc000007cc00000000000000000000000000000000000003c4080003c4080003c4080003c4080000000000000000000000000000000000030c0800030c0800030c0800030c08000000000000000000000000000000000000cc080000cc080000cc080000cc080000000000000000000000000000000000004408000044080000440800004408000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D7 : List StD := ([
([c7,c8,c6,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D6 : List StD := []
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := by intro s h; cases h
theorem b12_C7x0:lv true b12_T b12_t 6 b12_D6 b12_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN true b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 24 b12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  ))
theorem b12_L : LowN true b12_R b12_T 8 := lowSearch b12_B b12_I7 (by decide +kernel)
def b13_T : Nat := 0xfec0c000fec0c000fec0c000fec0c000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) b13_B b11_B b11_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,7,[1, 2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ec000003ec000003ec000003ec00000000000000000000000000000000000003e00c0003e00c0003e00c0003e00c0000000000000000000000000000000000012c0c00012c0c00012c0c00012c0c0000000000000000000000000000000000004c0c00004c0c00004c0c00004c0c0000000000000000000000000000000000002404000024040000240400002404000))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D7 : List StD := ([
([c7,c8,c6,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D6 : List StD := []
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := by intro s h; cases h
theorem b13_C7x0:lv true b13_T b13_t 6 b13_D6 b13_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN true b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  ))
theorem b13_L : LowN true b13_R b13_T 8 := lowSearch b13_B b13_I7 (by decide +kernel)
def b14_T : Nat := 0xfff8f000c0000000fff8f000c0000000
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,50,51),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,12,44)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0x1111111111111111,5,[2, 3, 4, 5]) := mkSlice (w:=0) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b14_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0xaaaa0000aaaa0000,6,[1, 2, 3, 5]) := mkSlice (w:=17) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0x1111111100000000,4,[2, 3, 4]) := mkSlice (w:=32) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0xaaaaaaaa00000000,5,[1, 2, 3, 4]) := mkSlice (w:=33) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S8 : SliceN false b14_R b14_T (0x4400440044004400,4,[2, 4, 5]) := mkSlice (w:=10) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S9 : SliceN false b14_R b14_T (0xcccc0000cccc0000,5,[0, 2, 3, 5]) := mkSlice (w:=18) b14_B b7_B (lower_down b7_L) (by decide +kernel)
def b14_Z : List SliceD := [(0x5555555555555555,8,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]),(0x1111111111111111,5,[2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xaaaa0000aaaa0000,6,[1, 2, 3, 5]),(0x1111111100000000,4,[2, 3, 4]),(0xaaaaaaaa00000000,5,[1, 2, 3, 4]),(0x4040404040404040,4,[3, 4, 5]),(0x4400440044004400,4,[2, 4, 5]),(0xcccc0000cccc0000,5,[0, 2, 3, 5])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(7,[]),(4,[]),(8,[]),(4,[(0,1,3)]),(4,[(0,2,3)]),(2,[]),(4,[(0,1,2)]),(6,[]),(0,[]),(1,[]),(3,[]),(0,[(0,0,3)]),(9,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(3,[(0,1,2)]),(0,[(0,1,3)]),(3,[(0,1,3)]),(0,[(0,1,4)]),(1,[(0,1,4)]),(3,[(0,1,4)]),(0,[(0,2,3)]),(3,[(0,2,3)]),(0,[(0,2,4)]),(1,[(0,2,4)]),(3,[(0,2,4)]),(0,[(0,3,4)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,1,2),(0,3,5)]),(0,[(0,1,2),(0,4,5)]),(1,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(0,1,4)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,1,2),(0,2,4)]),(1,[(1,1,2),(0,4,5)]),(0,[(0,1,3),(0,4,5)]),(0,[(0,1,3),(0,1,4)]),(0,[(0,1,3),(0,3,4)]),(0,[(0,1,4),(0,2,4)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(0,2,4)]),(0,[(0,2,3),(0,3,4)]),(0,[(0,2,4),(0,3,4)]),(1,[(0,1,2),(1,1,2),(0,4,6)]),(0,[(0,1,2),(0,1,4),(0,2,4)]),(0,[(0,1,3),(0,1,4),(0,3,4)]),(0,[(0,2,3),(0,2,4),(0,3,4)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[],[(51,29,49,30,23,52),(51,29,49,30,23,44),(51,29,49,30,23,56),(52,15,39,30,29,44),(51,29,49,30,27,44),(30,49,29,51,23,56),(30,49,29,51,27,52),(44,49,43,52,39,56),(30,49,29,51,15,52),(30,49,29,51,15,56),(44,50,39,30,15,52),(30,49,29,51,50,44)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,28),(0,24),(0,15),(0,27),(0,23)],0xff98f000c0000000ff98f000c000000000000000000000000000000000000000f9f8f000c0000000f9f8f000c00000000000000000000000000000000000000087f89000c000000087f89000c000000000000000000000000000000000000000ff38f000c0000000ff38f000c000000000000000000000000000000000000000f3f8f000c0000000f3f8f000c0000000000000000000000000000000000000003ff8f000000000003ff8f00000000000000000000000000000000000000000000ff83000c00000000ff83000c0000000000000000000000000000000000000000708f000c00000000708f000c0000000000000000000000000000000000000000070f000c00000000070f000c00000000000000000000000000000000000000000183000c000000000183000c00000000000000000000000000000000000000000081000400000000008100040000000))
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,598,599,3,4,5,600,6,7,8,688]
def b14_P : List Nat := [13,604,606,603,608,602,11,9,609,607,605,601,39,44,14,15,16,18,19,20,23,24,25,27,46,48,49,28,29,30,32,33,34,35,37,38,41,42,43,45,12,17,22,10,47,31,36,40,21,26]
noncomputable def b14_D9 : List StD := ([
([c7,c8,c6,a0,b0,c0],0x10000000707070701801805c0185c018)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D8 : List StD := ([
([c7,i9,c6,a0,b0,c0],0x1000000000101059000059),
([c7,c8,e0,c6,a0,b0,c0],0x100000001c0000290290002901f01f02802802801f),
([c7,c8,c9,c6,a0,b0,c0],0x10060000000002a002a002a05a000005a),
([c7,c8,e5,c6,a0,b0,c0],0x1040000000000000076902b02b02c02c02c02b),
([c7,c8,c6,d0,a0,b0,c0],0x10000600000002d0002d02d05b000005b),
([c7,c8,c6,d1,a0,b0,c0],0x102000000000000076a002e02e02f02f02f02e),
([c7,c8,c6,a0,v1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,d7,b0,c0],0x10000200204004000010101038003800038),
([c7,c8,c6,a0,b0,c0,u2],0x100000000000000001800000),
([c7,c8,c6,a0,b0,c0,g0],0x1000000000600000001800000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D7 : List StD := ([
([c7,i9,c6,a0,d7,c0],0x100020040000000000),
([c7,c8,c6,a0,w3,c0],0x1000000000000000),
([c7,c8,c6,a0,j0,c0],0x10000060000000000),
([c7,c8,c6,u3,b0,c0],0x1000000000000000),
([c7,c8,C5,a0,b0,c0],0x1000000000000000),
([c7,E9,c6,a0,b0,c0],0x1000000000000000),
([c7,a3l,c6,a0,b0,c0],0x10000060000000000),
([c7,c8,e0,v1,b0,c0],0x100001c00000000005e0),
([c7,c8,e5,c6,a0,d7,b0],0x1000000000000000004d00004d),
([c7,c8,c6,d1,a0,d7,b0],0x100020000000000000058000058),
([c7,c8,c9,c6,a0,d7,c0],0x10000404030001b00000001d01d00001d),
([c7,c8,c6,d0,a0,d7,c0],0x1002020000001a01b0000001e01e00001e),
([c7,c8,e0,c6,d0,b0,c0],0x101a000000000000000490000049),
([c7,c8,e0,c6,d1,b0,c0],0x100000000000000004a000004a),
([c7,c8,e0,c9,a0,b0,c0],0x1030000000000000003f000003f),
([c7,c8,e0,e5,a0,b0,c0],0x10000000000000000480000048),
([c7,c8,g4,c6,a0,b0,c0],0x101b0000000000000003d000003d),
([c7,c8,j3,c6,a0,b0,c0],0x100000000000000003e000003e),
([c7,i9,e0,c6,a0,b0,c0],0x1000000000000000103c000003c),
([c7,c8,c9,e5,a0,b0,c0],0x1040000000000000004c000004c),
([c7,c8,h7,c6,a0,b0,c0],0x100000000000000004b000004b),
([c7,i9,e5,c6,a0,b0,c0],0x10000000000000001000000),
([c7,c8,C5,c6,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,d0,d1,b0,c0],0x1020000000000000004f000004f),
([c7,c8,c6,h8,a0,b0,c0],0x100000000000000004e000004e),
([c7,i9,c6,d1,a0,b0,c0],0x10000000000000010000000),
([c7,c8,c6,u3,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,C4,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,z9,b0,c0],0x10000000000000000005f000),
([c7,i9,c6,a0,v1,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,w3,b0,c0],0x1000000000000000000000),
([c7,c8,c6,a0,j0,b0,c0],0x10000000060000000000000),
([c7,c8,e5,c6,d1,a0,b0,c0],0x1000000000000000000000068000000),
([c7,c8,e0,c6,a0,d7,b0,c0],0x1000001a000300001b0000000000000000),
([c7,c8,c6,a0,v1,d7,b0,c0],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D6 : List StD := ([
([c7,c8,c9,e5,a0,d7],0x1000000000003a00003a),
([c7,i9,e5,c6,a0,d7],0x10000000000100000),
([c7,c8,c6,d0,d1,d7],0x1000000000003b00003b),
([c7,i9,c6,d1,a0,d7],0x102000000001000000),
([c7,i9,c6,a0,C4,c0],0x1000000000000000),
([c7,c8,e0,C4,b0,c0],0x10300000000000000),
([c7,c8,e0,z9,b0,c0],0x1050001c000000000390390),
([c7,i9,e0,v1,b0,c0],0x1000000000000000),
([c7,c8,c6,a0,z9,d7,b0],0x10000000000500000000000),
([c7,i9,e0,c6,a0,d7,c0],0x1000000000000000000000),
([c7,c8,e0,e5,d1,b0,c0],0x100000000000000005d00000),
([c7,c8,c6,a0,C4,d7,c0],0x10000000000300000000000),
([c7,i9,c6,a0,v1,d7,c0],0x1000000000000000000000),
([c7,i9,c6,a0,z9,b0,c0],0x10000000000000100000000),
([c7,c8,e0,v1,d7,b0,c0],0x10000503000019000000000000),
([c7,c8,c6,a0,b0,F2,c0],0x10000001a000301900000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D5 : List StD := ([
([c7,i9,e0,C4,c0],0x10000000000),
([c7,i9,c6,a0,z9,d7],0x100000050010000000),
([c7,i9,e0,v1,d7,c0],0x1005000190000000000),
([c7,i9,e0,z9,b0,c0],0x10500000000000000),
([c7,i9,c6,a0,F2,c0],0x100000019000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D4 : List StD := []
theorem b14_I4 : LevelN false b14_T 4 b14_D4 := by intro s h; cases h
theorem b14_C5x0:lv false b14_T b14_t 4 b14_D4 b14_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN false b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 24 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_C6x0:lv false b14_T b14_t 5 b14_D5 b14_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 24 b14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  ))
theorem b14_C7x0:lv false b14_T b14_t 6 b14_D6 b14_D7 0:=lF (by decide +kernel)
theorem b14_C7x1:lv false b14_T b14_t 6 b14_D6 b14_D7 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN false b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 24 b14_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  · exact b14_C7x1
  ))
theorem b14_C8x0:lv false b14_T b14_t 7 b14_D7 b14_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 24 b14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  ))
theorem b14_C9x0:lv false b14_T b14_t 8 b14_D8 b14_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I9 : LevelN false b14_T 9 b14_D9 := levelStep b14_B b14_W b14_I8 (chunks 24 b14_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C9x0
  ))
theorem b14_L : LowN false b14_R b14_T 10 := lowSearch b14_B b14_I9 (by decide +kernel)
def b15_T : Nat := 0xfff8c000fff8c000fff8c000fff8c000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b15_B b3_B b3_L (by decide +kernel)
def b15_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ff800003ff800003ff800003ff80000000000000000000000000000000000000738c0000738c0000738c0000738c000000000000000000000000000000000000070c0000070c0000070c0000070c000000000000000000000000000000000000018c0000018c0000018c0000018c0000000000000000000000000000000000000084000000840000008400000084000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D6 : List StD := ([
([c7,c8,c6,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D5 : List StD := []
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := by intro s h; cases h
theorem b15_C6x0:lv true b15_T b15_t 5 b15_D5 b15_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 24 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xfac00000fac00000fac00000fac00000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
def b16_Z : List SliceD := []
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  intro s h; cases h
def b16_C : List (Nat × List (Nat × Nat × Nat)) := []
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfac00000fac00000fac00000fac00000000000000000000000000000000000003ac000003ac000003ac000003ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a400000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := []
noncomputable def b16_D4 : List StD := ([
([c7,c8,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D3 : List StD := []
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := by intro s h; cases h
theorem b16_C4x0:lv true b16_T b16_t 3 b16_D3 b16_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 24 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
theorem b16_L : LowN true b16_R b16_T 5 := lowSearch b16_B b16_I4 (by decide +kernel)
def b17_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b17_R : List Nat := [0, 1, 2, 3]
def b17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b17_B b1_B b1_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D4 : List StD := ([
([c7,c8,c6,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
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
def b18_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0x55555555,5,[1, 2, 4, 3]) := mkSlice (w:=0) b18_B b7_B b7_L (by decide +kernel)
def b18_Z : List SliceD := [(0x55555555,5,[1, 2, 4, 3])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa0000000000000000000000000000000000000502fc000502fc000502fc000502fc000000000000000000000000000000000000503c0000503c0000503c0000503c000000000000000000000000000000000000100c0000100c0000100c0000100c0000000000000000000000000000000000000a0400000a0400000a0400000a0400))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := [0]
noncomputable def b18_D5 : List StD := ([
([c7,c8,c6,a0,b0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D4 : List StD := []
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := by intro s h; cases h
theorem b18_C5x0:lv true b18_T b18_t 4 b18_D4 b18_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 24 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
theorem b18_L : LowN true b18_R b18_T 6 := lowSearch b18_B b18_I5 (by decide +kernel)
def b19_T : Nat := 0xffffffccffa00000f000000000000000
def b19_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b19_E : List (Nat × Nat × Nat) := [(0,84,85),(1,96,98),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,21,85)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b19_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b19_S1 : SliceN false b19_R b19_T (0x33333333333333333333333333333333,10,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=0) b19_B b14_B b14_L (by decide +kernel)
theorem b19_S2 : SliceN false b19_R b19_T (0x33330000333300003333000033330000,7,[0, 2, 3, 5, 6]) := mkSlice (w:=16) b19_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b19_S3 : SliceN false b19_R b19_T (0x88888888888888888888888888888888,8,[2, 3, 4, 5, 6]) := mkSlice (w:=3) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S4 : SliceN false b19_R b19_T (0x50505050505050505050505050505050,8,[1, 3, 4, 5, 6]) := mkSlice (w:=4) b19_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b19_S5 : SliceN false b19_R b19_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 5, 4, 6]) := mkSlice (w:=5) b19_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b19_S6 : SliceN false b19_R b19_T (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 2, 4, 5, 6]) := mkSlice (w:=1) b19_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b19_S7 : SliceN false b19_R b19_T (0x22002200220022002200220022002200,5,[2, 4, 5, 6]) := mkSlice (w:=9) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S8 : SliceN false b19_R b19_T (0x11110000111100001111000011110000,5,[2, 3, 5, 6]) := mkSlice (w:=16) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S9 : SliceN false b19_R b19_T (0x22220000222200002222000022220000,6,[2, 3, 5, 6]) := mkSlice (w:=17) b19_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b19_S10 : SliceN false b19_R b19_T (0x5050505050505050000000000000000,5,[1, 3, 4, 5]) := mkSlice (w:=64) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S11 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaa0000000000000000,6,[1, 2, 3, 4, 5]) := mkSlice (w:=65) b19_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b19_S12 : SliceN false b19_R b19_T (0x1010101010101010101010101010101,5,[3, 4, 5, 6]) := mkSlice (w:=0) b19_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b19_S13 : SliceN false b19_R b19_T (0x30303030303030303030303030303030,8,[0, 3, 5, 4, 6]) := mkSlice (w:=4) b19_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b19_S14 : SliceN false b19_R b19_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 5, 6]) := mkSlice (w:=6) b19_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b19_S15 : SliceN false b19_R b19_T (0x44004400440044004400440044004400,5,[2, 4, 5, 6]) := mkSlice (w:=10) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S16 : SliceN false b19_R b19_T (0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 3, 5, 6]) := mkSlice (w:=18) b19_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b19_S17 : SliceN false b19_R b19_T (0x11111111000000001111111100000000,5,[2, 3, 4, 6]) := mkSlice (w:=32) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S18 : SliceN false b19_R b19_T (0xf000f000f000f000f000f000f000f0,5,[0, 1, 5, 4, 6]) := mkSlice (w:=4) b19_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b19_S19 : SliceN false b19_R b19_T (0x10001000100010001000100010001000,4,[4, 5, 6]) := mkSlice (w:=12) b19_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b19_S20 : SliceN false b19_R b19_T (0x30300000303000003030000030300000,5,[0, 3, 5, 6]) := mkSlice (w:=20) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S21 : SliceN false b19_R b19_T (0x50505050000000005050505000000000,5,[1, 3, 4, 6]) := mkSlice (w:=36) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S22 : SliceN false b19_R b19_T (0xf0f0f0f0f0f0f0f00000000000000000,6,[0, 1, 3, 5, 4]) := mkSlice (w:=68) b19_B b18_B (lower_down b18_L) (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]),(0x33333333333333333333333333333333,10,[0, 2, 3, 5, 4, 6]),(0x33330000333300003333000033330000,7,[0, 2, 3, 5, 6]),(0x88888888888888888888888888888888,8,[2, 3, 4, 5, 6]),(0x50505050505050505050505050505050,8,[1, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 5, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 2, 4, 5, 6]),(0x22002200220022002200220022002200,5,[2, 4, 5, 6]),(0x11110000111100001111000011110000,5,[2, 3, 5, 6]),(0x22220000222200002222000022220000,6,[2, 3, 5, 6]),(0x5050505050505050000000000000000,5,[1, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa0000000000000000,6,[1, 2, 3, 4, 5]),(0x1010101010101010101010101010101,5,[3, 4, 5, 6]),(0x30303030303030303030303030303030,8,[0, 3, 5, 4, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 5, 6]),(0x44004400440044004400440044004400,5,[2, 4, 5, 6]),(0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 3, 5, 6]),(0x11111111000000001111111100000000,5,[2, 3, 4, 6]),(0xf000f000f000f000f000f000f000f0,5,[0, 1, 5, 4, 6]),(0x10001000100010001000100010001000,4,[4, 5, 6]),(0x30300000303000003030000030300000,5,[0, 3, 5, 6]),(0x50505050000000005050505000000000,5,[1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f00000000000000000,6,[0, 1, 3, 5, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN false b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,b19_S6,b19_S7,b19_S8,b19_S9,b19_S10,b19_S11,b19_S12,b19_S13,b19_S14,b19_S15,b19_S16,b19_S17,b19_S18,b19_S19,b19_S20,b19_S21,b19_S22,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(15,[]),(7,[]),(10,[(1,0,2)]),(17,[]),(10,[(1,0,1)]),(6,[]),(8,[]),(0,[]),(1,[]),(4,[]),(13,[]),(1,[(0,0,4)]),(2,[]),(1,[(0,0,5)]),(3,[]),(16,[]),(0,[(0,1,2)]),(19,[]),(0,[(0,1,3)]),(20,[]),(1,[(0,1,4)]),(0,[(0,1,4)]),(21,[]),(0,[(0,1,5)]),(22,[]),(0,[(0,2,3)]),(1,[(0,2,4)]),(4,[(0,1,2)]),(9,[]),(0,[(0,2,4)]),(1,[(0,2,3)]),(4,[(0,1,3)]),(0,[(1,2,4)]),(1,[(1,2,3)]),(0,[(0,2,5)]),(1,[(0,2,5)]),(4,[(0,1,4)]),(0,[(1,2,5)]),(1,[(1,2,5)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(4,[(0,2,3)]),(0,[(0,3,5)]),(1,[(0,4,5)]),(4,[(0,2,4)]),(0,[(0,4,5)]),(1,[(0,3,5)]),(4,[(0,3,4)]),(0,[(1,4,5)]),(1,[(1,3,5)]),(13,[(1,0,1)]),(5,[]),(3,[(1,0,3)]),(13,[(1,0,2)]),(4,[(1,0,1)]),(16,[(0,0,1)]),(4,[(1,0,2)]),(13,[(0,1,3)]),(13,[(0,1,2)]),(13,[(0,1,4)]),(13,[(0,2,3)]),(13,[(0,3,4)]),(13,[(0,2,4)]),(1,[(0,0,4),(0,2,3)]),(1,[(0,0,4),(0,2,5)]),(1,[(0,0,4),(0,3,5)]),(1,[(0,0,5),(1,2,6)]),(11,[]),(3,[(1,3,4)]),(1,[(0,0,5),(1,3,6)]),(16,[(0,0,4)]),(1,[(0,0,5),(0,1,4)]),(1,[(0,0,5),(0,2,4)]),(1,[(0,0,5),(0,2,3)]),(1,[(0,0,5),(0,2,5)]),(1,[(0,0,5),(0,3,4)]),(1,[(0,0,5),(0,4,5)]),(3,[(0,3,4)]),(1,[(0,0,5),(0,3,5)]),(3,[(0,0,1)]),(16,[(0,1,2)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(3,[(0,0,4)]),(22,[(1,1,2)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(3,[(0,1,4)]),(16,[(0,2,4)]),(3,[(0,2,3)]),(3,[(0,2,4)]),(22,[(1,1,4)]),(3,[(1,1,3)]),(3,[(1,1,4)]),(12,[]),(0,[(0,1,2),(0,3,6)]),(0,[(0,1,2),(0,4,6)]),(0,[(0,1,2),(0,5,6)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(0,1,5)]),(0,[(0,1,2),(0,2,5)]),(0,[(0,1,2),(0,3,4)]),(9,[(0,0,1)]),(0,[(0,1,2),(0,3,5)]),(0,[(0,1,2),(0,4,5)]),(0,[(0,1,3),(0,4,6)]),(0,[(0,1,3),(1,4,6)]),(0,[(0,1,3),(0,5,6)]),(0,[(0,1,3),(0,1,4)]),(0,[(0,1,3),(0,1,5)]),(0,[(0,1,3),(0,2,4)]),(0,[(0,1,3),(0,2,5)]),(0,[(0,1,3),(0,3,5)]),(1,[(0,1,4),(0,0,6)]),(0,[(0,1,3),(0,2,6)]),(0,[(0,1,3),(1,2,6)]),(0,[(0,1,3),(1,5,6)]),(1,[(0,1,4),(0,2,3)]),(0,[(0,1,3),(1,2,4)]),(1,[(0,1,4),(1,2,3)]),(1,[(0,1,4),(0,2,5)]),(0,[(0,1,3),(1,2,5)]),(1,[(0,1,4),(1,2,5)]),(1,[(0,1,4),(0,4,5)]),(0,[(0,1,3),(0,4,5)]),(1,[(0,1,4),(0,3,5)]),(0,[(0,1,3),(1,4,5)]),(1,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(0,5,6)]),(0,[(0,1,4),(0,1,5)]),(0,[(0,1,4),(0,4,5)]),(0,[(0,1,5),(1,4,6)]),(9,[(0,0,3)]),(16,[(0,1,4)]),(0,[(0,1,5),(0,4,5)]),(0,[(0,2,3),(0,1,6)]),(0,[(0,2,3),(0,4,6)]),(1,[(0,2,4),(0,3,6)]),(18,[]),(0,[(0,2,3),(1,4,6)]),(0,[(0,2,3),(0,5,6)]),(1,[(0,2,4),(0,5,6)]),(1,[(0,2,4),(1,5,6)]),(0,[(0,2,3),(0,2,4)]),(1,[(0,2,4),(0,2,3)]),(0,[(0,2,3),(0,2,5)]),(1,[(0,2,4),(0,2,5)]),(0,[(0,2,3),(0,3,5)]),(1,[(0,2,4),(0,4,5)]),(4,[(0,1,2),(0,2,4)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(0,1,6)]),(0,[(0,2,4),(0,3,6)]),(0,[(0,2,4),(0,5,6)]),(1,[(0,2,3),(0,5,6)]),(1,[(0,2,3),(1,5,6)]),(0,[(0,2,4),(1,2,4)]),(1,[(0,2,3),(1,2,3)]),(0,[(0,2,4),(0,2,5)]),(1,[(0,2,3),(0,2,5)]),(1,[(0,2,3),(0,3,4)]),(0,[(0,2,4),(0,3,5)]),(1,[(0,2,3),(0,4,5)]),(0,[(0,2,4),(0,4,5)]),(1,[(0,2,3),(0,3,5)]),(4,[(0,1,3),(0,3,4)]),(0,[(1,2,4),(0,3,6)]),(1,[(1,2,3),(0,4,6)]),(1,[(1,2,3),(0,4,5)]),(0,[(1,2,4),(0,5,6)]),(1,[(1,2,3),(0,5,6)]),(14,[]),(0,[(0,2,5),(0,1,6)]),(0,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(0,3,6)]),(1,[(0,2,5),(0,4,6)]),(9,[(0,1,3)]),(0,[(0,2,5),(0,4,6)]),(1,[(0,2,5),(0,3,6)]),(0,[(0,2,5),(1,4,6)]),(1,[(0,2,5),(1,3,6)]),(1,[(0,2,5),(1,2,5)]),(0,[(0,2,5),(0,3,4)]),(1,[(0,2,5),(0,3,4)]),(0,[(0,2,5),(0,3,5)]),(1,[(0,2,5),(0,4,5)]),(0,[(0,2,5),(0,4,5)]),(1,[(0,2,5),(0,3,5)]),(1,[(0,2,5),(1,3,5)]),(1,[(1,2,5),(0,0,6)]),(0,[(1,2,5),(0,1,6)]),(1,[(1,2,5),(0,1,6)]),(1,[(1,2,5),(0,4,5)]),(1,[(1,2,5),(0,4,6)]),(0,[(1,2,5),(0,3,6)]),(1,[(1,2,5),(0,3,6)]),(0,[(1,2,5),(0,4,6)]),(0,[(0,3,4),(0,1,6)]),(0,[(0,3,4),(0,2,6)]),(0,[(0,3,4),(0,5,6)]),(1,[(0,3,4),(0,5,6)]),(1,[(0,3,4),(1,5,6)]),(0,[(0,3,4),(0,3,5)]),(1,[(0,3,4),(0,4,5)]),(0,[(0,3,4),(0,4,5)]),(1,[(0,3,4),(0,3,5)]),(4,[(0,2,3),(0,3,4)]),(1,[(0,4,5),(0,0,6)]),(1,[(0,4,5),(0,2,6)]),(0,[(0,3,5),(1,2,6)]),(1,[(0,4,5),(1,2,6)]),(1,[(0,4,5),(0,3,6)]),(1,[(0,4,5),(1,3,6)]),(0,[(0,3,5),(1,4,6)]),(0,[(0,3,5),(0,4,5)]),(1,[(0,4,5),(0,3,5)]),(0,[(0,4,5),(0,1,6)]),(0,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(0,2,6)]),(1,[(0,3,5),(0,2,6)]),(0,[(0,4,5),(0,3,6)]),(1,[(0,3,5),(0,4,6)]),(1,[(0,3,5),(1,3,5)]),(1,[(1,3,5),(0,0,6)]),(0,[(1,4,5),(0,1,6)]),(1,[(1,3,5),(0,1,6)]),(1,[(1,3,5),(0,2,6)]),(0,[(1,4,5),(0,2,6)]),(1,[(1,3,5),(0,4,6)]),(0,[(1,4,5),(0,3,6)]),(16,[(0,0,1),(1,2,5)]),(13,[(1,0,1),(0,1,2)]),(5,[(0,1,2)]),(13,[(1,0,1),(0,3,5)]),(13,[(1,0,1),(0,4,5)]),(13,[(1,0,1),(0,2,3)]),(13,[(1,0,1),(0,3,4)]),(5,[(1,3,4)]),(13,[(1,0,1),(0,2,4)]),(5,[(0,2,4)]),(5,[(1,0,1)]),(5,[(1,0,3)]),(20,[(1,0,2)]),(13,[(1,0,2),(0,1,3)]),(5,[(0,1,3)]),(13,[(1,0,2),(0,1,2)]),(13,[(1,0,2),(0,1,4)]),(5,[(0,1,4)]),(5,[(1,1,4)]),(13,[(1,0,2),(0,3,5)]),(13,[(1,0,2),(0,3,4)]),(3,[(1,0,3),(0,4,5)]),(13,[(1,0,2),(0,4,5)]),(16,[(0,0,1),(0,1,2)]),(4,[(1,0,1),(0,1,2)]),(4,[(1,0,1),(0,3,5)]),(4,[(1,0,1),(0,4,5)]),(4,[(1,0,1),(0,2,3)]),(4,[(1,0,1),(0,2,4)]),(4,[(1,0,1),(0,3,4)]),(4,[(1,0,2),(0,3,5)]),(4,[(1,0,2),(0,4,5)]),(4,[(1,0,2),(0,3,4)]),(13,[(0,1,3),(1,0,5)]),(4,[(0,1,2),(0,3,5)]),(13,[(0,1,3),(0,2,5)]),(4,[(0,1,2),(0,1,3)]),(13,[(0,1,3),(0,1,2)]),(4,[(0,1,2),(0,1,4)]),(13,[(0,1,3),(0,1,4)]),(4,[(0,1,2),(0,2,3)]),(13,[(0,1,3),(0,3,4)]),(13,[(0,1,2),(1,0,5)]),(4,[(0,1,3),(0,1,4)]),(13,[(0,1,2),(0,1,4)]),(13,[(0,1,2),(0,2,3)]),(13,[(0,1,2),(0,2,4)]),(13,[(0,1,4),(1,0,5)]),(13,[(0,1,4),(0,3,4)]),(4,[(0,1,4),(0,3,4)]),(13,[(0,2,3),(0,3,4)]),(13,[(0,2,4),(1,0,5)]),(3,[(1,2,3)]),(4,[(1,0,2),(0,1,2)]),(4,[(1,0,2),(0,1,4)]),(4,[(0,1,3),(1,0,5)]),(4,[(0,1,3),(0,4,5)]),(1,[(0,0,4),(0,2,3),(0,2,5)]),(4,[(0,1,4),(1,0,5)]),(11,[(1,0,3)]),(1,[(0,0,5),(1,2,6),(0,1,7)]),(1,[(0,0,5),(1,2,6),(0,1,4)]),(11,[(0,1,3)]),(1,[(0,0,5),(1,2,6),(0,2,5)]),(1,[(0,0,5),(1,2,6),(0,4,7)]),(1,[(0,0,5),(1,2,6),(0,4,5)]),(1,[(0,0,5),(1,3,6),(0,1,4)]),(1,[(0,0,5),(1,3,6),(0,1,7)]),(1,[(0,0,5),(1,3,6),(0,2,4)]),(1,[(0,0,5),(1,3,6),(0,2,5)]),(1,[(0,0,5),(1,3,6),(0,4,7)]),(1,[(0,0,5),(1,3,6),(0,3,5)]),(15,[(0,0,1)]),(20,[(0,0,3)]),(1,[(0,0,5),(0,1,4),(0,2,3)]),(1,[(0,0,5),(0,1,4),(0,2,5)]),(1,[(0,0,5),(0,1,4),(0,4,5)]),(1,[(0,0,5),(0,1,4),(0,3,5)]),(1,[(0,0,5),(0,2,4),(1,6,7)]),(1,[(0,0,5),(0,2,4),(0,3,7)]),(1,[(0,0,5),(0,2,4),(0,2,3)]),(1,[(0,0,5),(0,2,4),(0,2,5)]),(1,[(0,0,5),(0,2,4),(0,4,5)]),(1,[(0,0,5),(0,2,3),(1,6,7)]),(1,[(0,0,5),(0,2,3),(0,5,7)]),(1,[(0,0,5),(0,2,3),(0,2,5)]),(1,[(0,0,5),(0,2,3),(0,3,4)]),(1,[(0,0,5),(0,2,3),(0,3,5)]),(1,[(0,0,5),(0,2,5),(0,3,5)]),(1,[(0,0,5),(0,3,4),(1,6,7)]),(1,[(0,0,5),(0,3,4),(0,5,7)]),(1,[(0,0,5),(0,3,4),(0,4,5)]),(1,[(0,0,5),(0,3,4),(0,3,5)]),(1,[(0,0,5),(0,4,5),(0,3,5)]),(3,[(0,0,1),(0,0,2)]),(21,[(1,0,1)]),(3,[(0,0,2),(0,4,5)]),(3,[(0,0,2),(0,0,4)]),(3,[(0,0,2),(0,2,4)]),(3,[(0,0,2),(0,1,5)]),(7,[(0,0,1)]),(3,[(0,0,2),(1,4,5)]),(3,[(0,0,2),(0,1,4)]),(14,[(1,3,4)]),(3,[(0,1,2),(0,2,4)]),(3,[(0,1,3),(1,4,5)]),(3,[(0,1,3),(0,1,4)]),(1,[(1,2,3),(0,2,3)]),(1,[(0,2,5),(0,2,3)]),(14,[(0,3,4)]),(3,[(0,2,3),(0,2,4)]),(3,[(1,3,4),(0,0,5)]),(3,[(1,3,4),(0,1,5)]),(3,[(1,3,4),(0,2,5)]),(3,[(0,0,1),(0,3,5)]),(14,[(1,1,4)]),(3,[(0,0,1),(0,0,4)]),(3,[(0,0,1),(0,1,4)]),(15,[(0,0,2)]),(3,[(1,1,3),(0,4,5)]),(3,[(0,1,4),(1,0,5)]),(3,[(1,1,4),(0,0,5)]),(3,[(1,1,4),(0,2,5)]),(3,[(1,1,4),(0,3,5)]),(0,[(0,1,2),(0,1,3),(1,4,7)]),(0,[(0,1,2),(0,1,5),(1,4,7)]),(0,[(0,1,3),(1,4,6),(0,5,7)]),(1,[(0,1,4),(0,0,6),(1,2,7)]),(20,[(1,0,1)]),(1,[(0,1,4),(0,0,6),(1,3,7)]),(1,[(0,1,4),(0,0,6),(0,2,3)]),(1,[(0,1,4),(0,0,6),(0,2,5)]),(1,[(0,1,4),(0,0,6),(0,4,5)]),(0,[(0,1,3),(0,2,6),(1,2,6)]),(0,[(0,1,3),(0,2,6),(1,4,6)]),(0,[(0,1,3),(1,2,6),(0,5,7)]),(0,[(0,1,3),(1,2,6),(0,3,5)]),(0,[(0,1,3),(0,4,6),(1,4,6)]),(0,[(0,1,3),(1,4,6),(0,2,4)]),(0,[(0,1,3),(0,5,6),(1,2,7)]),(0,[(0,1,3),(0,5,6),(1,4,7)]),(0,[(0,1,3),(1,5,6),(0,2,7)]),(0,[(0,1,3),(1,5,6),(0,4,7)]),(1,[(0,1,4),(0,2,3),(1,2,3)]),(0,[(0,1,3),(0,2,4),(0,2,5)]),(1,[(0,1,4),(0,2,3),(0,2,5)]),(0,[(0,1,3),(0,2,4),(0,3,5)]),(1,[(0,1,4),(0,2,3),(0,4,5)]),(0,[(0,1,3),(1,2,4),(0,3,7)]),(1,[(0,1,4),(1,2,3),(0,4,7)]),(1,[(0,1,4),(1,2,3),(0,4,5)]),(0,[(0,1,3),(1,2,4),(0,5,7)]),(1,[(0,1,4),(1,2,3),(0,5,7)]),(0,[(0,1,3),(0,2,5),(1,6,7)]),(1,[(0,1,4),(0,2,5),(1,6,7)]),(0,[(0,1,3),(0,2,5),(0,3,5)]),(1,[(0,1,4),(0,2,5),(0,4,5)]),(0,[(0,1,3),(1,2,5),(0,6,7)]),(0,[(0,1,3),(1,2,5),(0,3,7)]),(1,[(0,1,4),(1,2,5),(0,4,7)]),(0,[(0,1,3),(1,2,5),(0,4,7)]),(1,[(0,1,4),(1,2,5),(0,3,7)]),(0,[(0,1,3),(0,3,5),(1,2,7)]),(1,[(0,1,4),(0,4,5),(0,0,7)]),(1,[(0,1,4),(0,4,5),(0,2,7)]),(1,[(0,1,4),(0,4,5),(1,2,7)]),(1,[(0,1,4),(0,4,5),(0,3,7)]),(1,[(0,1,4),(0,4,5),(1,3,7)]),(0,[(0,1,3),(0,3,5),(0,4,5)]),(1,[(0,1,4),(0,4,5),(0,3,5)]),(0,[(0,1,3),(0,4,5),(1,6,7)]),(0,[(0,1,3),(1,4,5),(0,6,7)]),(0,[(0,1,3),(1,4,5),(0,2,7)]),(1,[(0,1,4),(1,3,5),(0,2,7)]),(0,[(0,1,3),(1,4,5),(0,3,7)]),(1,[(0,1,4),(1,3,5),(0,4,7)]),(1,[(0,2,4),(0,3,6),(0,2,5)]),(1,[(0,2,4),(0,3,6),(0,4,5)]),(0,[(0,2,3),(1,4,6),(0,2,4)]),(0,[(0,2,3),(1,4,6),(0,5,7)]),(0,[(0,2,3),(0,5,6),(1,4,7)]),(1,[(0,2,4),(1,5,6),(0,3,7)]),(1,[(0,2,4),(0,2,3),(0,4,5)]),(14,[(0,1,2)]),(1,[(0,2,4),(0,2,5),(0,4,5)]),(0,[(0,2,3),(0,3,5),(1,2,7)]),(1,[(0,2,4),(0,4,5),(0,0,7)]),(1,[(0,2,4),(0,4,5),(1,6,7)]),(1,[(0,2,4),(0,4,5),(1,2,7)]),(1,[(0,2,4),(1,3,5),(0,1,7)]),(1,[(0,2,4),(1,3,5),(0,4,7)]),(14,[(0,1,3)]),(1,[(0,2,3),(1,5,6),(0,1,7)]),(1,[(0,2,3),(1,5,6),(0,4,7)]),(0,[(0,2,4),(1,2,4),(0,5,7)]),(1,[(0,2,3),(1,2,3),(0,4,7)]),(1,[(0,2,3),(1,2,3),(0,5,7)]),(1,[(0,2,3),(0,2,5),(1,6,7)]),(1,[(0,2,3),(0,2,5),(0,4,5)]),(1,[(0,2,3),(0,2,5),(0,3,5)]),(1,[(0,2,3),(0,3,4),(0,4,5)]),(0,[(0,2,4),(0,3,5),(1,6,7)]),(1,[(0,2,3),(0,4,5),(1,6,7)]),(1,[(1,2,3),(0,4,6),(0,5,7)]),(1,[(1,2,3),(0,4,6),(0,4,5)]),(1,[(1,2,3),(0,4,5),(0,5,6)]),(0,[(1,2,4),(0,5,6),(1,1,7)]),(16,[(0,2,4),(1,1,5)]),(4,[(0,1,4),(0,3,5)]),(13,[(0,1,4),(0,2,5)]),(0,[(0,2,5),(1,1,6),(0,3,7)]),(0,[(0,2,5),(0,3,6),(1,4,7)]),(1,[(0,2,5),(0,4,6),(1,3,7)]),(1,[(0,2,5),(1,2,5),(0,1,7)]),(1,[(0,2,5),(1,2,5),(0,4,7)]),(1,[(0,2,5),(1,2,5),(0,3,7)]),(1,[(0,2,5),(0,3,4),(0,4,5)]),(1,[(0,2,5),(1,3,5),(0,1,7)]),(1,[(0,2,5),(1,3,5),(0,4,7)]),(1,[(1,2,5),(0,1,6),(0,4,5)]),(1,[(1,2,5),(0,4,5),(0,3,6)]),(0,[(1,2,5),(0,3,6),(0,1,7)]),(1,[(1,2,5),(0,4,6),(0,1,7)]),(1,[(0,3,4),(1,5,6),(0,2,7)]),(1,[(0,3,4),(0,4,5),(0,0,7)]),(0,[(0,3,4),(0,3,5),(0,4,5)]),(1,[(0,3,4),(0,4,5),(0,3,5)]),(1,[(0,4,5),(0,0,6),(1,2,7)]),(1,[(0,4,5),(0,0,6),(1,3,7)]),(1,[(0,4,5),(0,0,6),(0,2,6)]),(1,[(0,4,5),(0,0,6),(0,3,6)]),(1,[(0,4,5),(0,0,6),(0,3,5)]),(1,[(0,4,5),(0,2,6),(1,3,7)]),(1,[(0,4,5),(0,2,6),(1,2,6)]),(0,[(0,3,5),(1,2,6),(0,1,7)]),(1,[(0,4,5),(1,2,6),(0,1,7)]),(1,[(0,4,5),(1,2,6),(0,3,7)]),(1,[(0,4,5),(0,3,6),(1,2,7)]),(1,[(0,4,5),(1,3,6),(0,2,7)]),(0,[(0,3,5),(1,4,6),(0,1,7)]),(0,[(0,3,5),(1,4,6),(0,2,7)]),(4,[(0,3,4),(0,1,5)]),(1,[(0,3,5),(1,3,5),(0,1,7)]),(1,[(0,3,5),(1,3,5),(0,2,7)]),(1,[(0,3,5),(1,3,5),(0,4,7)]),(0,[(1,4,5),(0,3,6),(0,1,7)]),(1,[(1,3,5),(0,4,6),(0,1,7)]),(1,[(1,3,5),(0,4,6),(0,2,7)]),(16,[(0,0,1),(1,2,5),(0,1,2)]),(13,[(1,0,1),(0,1,2),(0,3,5)]),(13,[(1,0,1),(0,1,2),(0,4,5)]),(13,[(1,0,1),(0,1,2),(0,2,4)]),(5,[(0,1,2),(0,2,4)]),(13,[(1,0,1),(0,3,5),(0,4,6)]),(13,[(1,0,1),(0,3,5),(0,2,3)]),(13,[(1,0,1),(0,3,5),(0,3,4)]),(13,[(1,0,1),(0,4,5),(0,3,4)]),(13,[(1,0,1),(0,4,5),(0,2,4)]),(5,[(1,3,4),(0,1,5)]),(5,[(1,3,4),(0,2,5)]),(5,[(1,0,1),(0,1,3)]),(5,[(1,0,1),(0,2,5)]),(13,[(1,0,2),(0,1,3),(0,1,2)]),(13,[(1,0,2),(0,1,3),(0,3,5)]),(13,[(1,0,2),(0,1,2),(0,3,5)]),(13,[(1,0,2),(0,1,2),(0,4,5)]),(13,[(1,0,2),(0,1,4),(0,4,5)]),(13,[(1,0,2),(0,3,5),(0,4,6)]),(13,[(1,0,2),(0,3,5),(0,3,4)]),(13,[(1,0,2),(0,3,4),(0,4,5)]),(4,[(1,0,1),(0,1,2),(0,3,5)]),(4,[(1,0,1),(0,1,2),(0,2,4)]),(4,[(1,0,1),(0,3,5),(0,4,6)]),(4,[(1,0,1),(0,3,5),(0,2,3)]),(4,[(1,0,1),(0,3,5),(0,3,4)]),(5,[(1,0,1),(0,4,5)]),(4,[(1,0,1),(0,4,5),(0,2,4)]),(4,[(1,0,1),(0,4,5),(0,3,4)]),(5,[(1,0,3),(0,4,5)]),(4,[(1,0,2),(0,3,5),(0,4,6)]),(4,[(1,0,2),(0,3,5),(0,3,4)]),(4,[(1,0,2),(0,4,5),(0,3,4)]),(13,[(0,1,2),(0,2,4),(1,0,6)]),(5,[(0,1,4),(1,0,5)]),(3,[(1,2,3),(0,0,5)]),(3,[(1,2,3),(0,4,5)]),(4,[(1,0,2),(0,1,2),(0,1,4)]),(4,[(1,0,2),(0,1,4),(0,4,5)]),(1,[(0,0,5),(1,2,6),(0,1,7),(0,2,5)]),(1,[(0,0,5),(1,2,6),(0,1,7),(0,4,5)]),(20,[(0,0,3),(1,1,4)]),(1,[(0,0,5),(1,2,6),(0,1,4),(0,2,5)]),(1,[(0,0,5),(1,2,6),(0,1,4),(0,4,5)]),(1,[(0,0,5),(1,2,6),(0,2,5),(0,4,7)]),(4,[(0,1,4),(0,1,2)]),(4,[(0,1,2),(1,0,5)]),(1,[(0,0,5),(1,2,6),(0,4,7),(0,4,5)]),(1,[(0,0,5),(1,3,6),(0,1,7),(0,2,4)]),(1,[(0,0,5),(1,3,6),(0,1,7),(0,2,5)]),(1,[(0,0,5),(1,3,6),(0,1,7),(0,3,5)]),(1,[(0,0,5),(1,3,6),(0,2,4),(0,4,7)]),(1,[(0,0,5),(0,1,4),(0,2,3),(1,6,8)]),(1,[(0,0,5),(0,1,4),(0,4,5),(0,3,5)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,1,8)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,4,8)]),(4,[(0,1,3),(0,1,4),(0,3,4)]),(1,[(0,0,5),(0,2,3),(0,2,5),(0,3,5)]),(1,[(0,0,5),(0,3,4),(0,4,5),(0,3,5)]),(3,[(0,0,2),(1,4,5),(0,1,6)]),(14,[(1,3,4),(0,1,5)]),(14,[(1,3,4),(0,2,5)]),(14,[(0,1,2),(0,2,4)]),(3,[(0,1,3),(1,4,5),(0,0,6)]),(3,[(0,1,3),(1,4,5),(0,2,6)]),(1,[(1,2,3),(0,2,3),(0,5,6)]),(4,[(1,0,1),(0,3,4),(0,5,6)]),(3,[(0,1,4),(1,0,5),(0,2,6)]),(3,[(0,1,4),(1,1,4)]),(4,[(1,0,2),(0,4,5),(0,3,6)]),(3,[(0,3,4),(1,1,5)]),(4,[(1,0,2),(0,3,4),(0,5,6)]),(1,[(0,1,4),(0,0,6),(1,2,7),(0,2,3)]),(0,[(0,1,3),(1,2,6),(0,2,4)]),(1,[(0,1,4),(0,0,6),(1,2,7),(0,5,8)]),(1,[(0,1,4),(0,0,6),(1,2,7),(0,4,5)]),(1,[(0,1,4),(0,0,6),(1,3,7),(0,2,3)]),(1,[(0,1,4),(0,0,6),(1,3,7),(0,5,8)]),(1,[(0,1,4),(0,0,6),(0,2,5),(1,7,8)]),(14,[(0,0,2)]),(10,[(0,0,3)]),(1,[(0,1,4),(0,2,3),(1,2,3),(0,4,8)]),(1,[(0,1,4),(0,2,3),(1,2,3),(0,5,8)]),(0,[(0,1,3),(0,2,4),(0,3,5),(1,7,8)]),(1,[(0,1,4),(0,2,3),(0,4,5),(1,7,8)]),(1,[(0,1,4),(1,2,3),(0,4,7),(0,5,8)]),(1,[(0,1,4),(1,2,3),(0,4,5),(0,5,7)]),(0,[(0,1,3),(1,2,4),(0,5,7),(1,6,8)]),(1,[(0,1,4),(0,4,5),(0,0,7),(1,2,8)]),(1,[(0,1,4),(0,4,5),(0,0,7),(0,3,5)]),(4,[(0,2,4),(0,1,2)]),(1,[(0,1,4),(0,4,5),(0,2,7),(1,3,8)]),(1,[(0,1,4),(0,4,5),(0,2,7),(1,2,7)]),(1,[(0,1,4),(0,4,5),(1,2,7),(0,3,8)]),(1,[(0,1,4),(0,4,5),(0,3,7),(1,2,8)]),(1,[(0,1,4),(0,4,5),(1,3,7),(0,2,8)]),(0,[(0,1,3),(0,3,5),(0,4,5),(1,6,8)]),(1,[(0,2,4),(0,2,3),(0,4,5),(1,7,8)]),(1,[(0,2,4),(0,4,5),(0,0,7),(1,2,8)]),(0,[(1,2,4),(0,5,6),(1,1,7),(0,3,8)]),(1,[(0,3,4),(0,4,5),(0,0,7),(0,3,5)]),(1,[(0,4,5),(0,0,6),(1,2,7),(0,1,8)]),(13,[(1,0,1),(0,1,2),(0,4,5),(0,2,4)]),(5,[(1,0,1),(0,1,3),(0,2,5)]),(3,[(1,0,3),(0,0,1)]),(13,[(1,0,2),(0,1,3),(0,1,2),(0,3,5)]),(4,[(1,0,1),(0,1,2),(0,4,5),(0,2,4)]),(4,[(1,0,2),(0,1,2),(0,1,4),(0,4,5)]),(4,[(1,0,2),(0,1,4),(0,1,2)]),(1,[(0,2,4),(0,4,5),(1,2,7),(0,3,8)]),(3,[(0,1,4),(1,1,4),(0,0,6)]),(3,[(0,1,4),(1,1,4),(0,3,6)]),(1,[(0,4,5),(0,2,6),(1,2,6),(0,3,8)]),(4,[(0,2,4),(1,0,5)]),(1,[(0,1,4),(0,0,6),(1,3,7),(0,4,5),(0,5,8)]),(4,[(1,0,2),(0,1,4),(0,1,2),(0,4,5)])]
def b19_t : Tabs := (b19_C.map (mkCut false b19_Z),[(60,86),(104,83)],[(88,55,83,60,59,85),(112,79,101,85,83,98),(104,55,101,60,47,98),(85,59,83,60,31,88),(104,55,101,60,59,85),(98,31,79,60,47,85),(85,47,79,60,31,98),(85,47,101,60,31,98),(88,101,83,104,79,85),(85,59,83,60,55,88),(112,79,101,88,83,98),(85,59,83,60,31,98),(60,83,59,85,31,98),(60,83,59,85,55,88),(104,55,101,60,59,98),(112,47,101,60,55,98),(88,55,83,60,31,98),(60,83,55,88,31,98),(104,83,101,88,79,98),(98,31,79,60,47,88),(88,47,79,60,31,98),(60,79,47,85,31,98),(88,47,79,60,59,98),(85,59,83,60,55,98),(88,55,86,60,31,85),(98,31,79,60,55,85),(98,31,86,60,47,85),(85,47,79,60,55,98),(88,101,86,104,79,85),(112,79,101,85,86,98),(60,101,55,104,47,85),(112,47,101,60,59,98),(60,79,47,88,31,98),(60,83,55,88,31,112),(60,79,47,85,31,104),(85,59,79,60,31,88),(112,79,101,85,83,104),(60,83,47,88,31,98),(60,101,31,104,47,85),(60,83,59,85,47,88),(85,59,83,60,79,88),(112,31,83,60,55,85),(60,101,31,98,47,85),(60,86,55,88,31,98),(85,59,83,60,31,112),(88,101,31,98,79,85),(88,101,83,104,31,98),(104,86,101,88,79,98),(88,101,83,104,79,112),(104,55,101,60,47,112),(60,101,59,85,55,104),(98,31,86,60,55,85),(60,83,59,85,86,98),(85,59,83,60,47,88),(60,83,59,85,86,88),(60,83,59,85,79,98),(60,86,47,85,31,98),(85,47,86,60,31,98),(60,101,55,104,31,112),(104,55,101,60,79,98),(104,83,101,88,47,85),(85,59,79,88,86,98),(98,31,79,60,59,85),(98,31,101,60,47,85),(88,55,83,60,31,112),(60,83,55,88,47,112),(88,55,83,60,79,85),(60,79,59,85,31,98),(98,59,101,88,79,104),(98,31,101,60,47,88),(60,79,55,104,47,85),(88,47,83,104,79,60),(98,31,79,60,55,88),(98,31,101,85,79,60),(88,101,79,85,83,98),(104,86,101,60,47,98),(104,86,101,85,79,98),(104,31,101,60,47,85),(60,101,59,85,31,112),(104,86,47,85,79,98),(88,101,31,98,79,112),(98,31,101,88,79,60),(104,31,79,60,47,88),(88,47,79,60,31,104),(112,55,79,85,83,98),(112,47,101,85,83,98),(104,55,79,60,47,85),(60,101,55,104,31,98),(112,47,79,88,83,98),(112,47,101,88,83,98)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,30),(0,19),(0,54),(0,43),(0,29),(16,0),(0,6),(0,51),(0,12),(0,39),(0,3),(0,15),(0,45),(0,53),(0,25),(3,0)],0x23000000070000000000000000000000000000000000000000000000006600bfccfe000000f00000000000000000000000000000000000000000000000ffe1ffccffa00000f00000000000000000000000000000000000000000000000ffffe1ccffa00000f000000000000000000000000000000000000000000000000019800cffa00000f000000000000000000000000000000000000000000000000000018802a000007000000000000000000000000000000000000000000000002fffff84ffa00000f0000000000000000000000000000000000000000000000000033004ffa00000f00000000000000000000000000000000000000000000000fff87fccffa00000f0000000000000000000000000000000000000000000000000000cc017a00000f00000000000000000000000000000000000000000000000000000200000f000000000000000000000000000000000000000000000000000600bffcce1a00000f00000000000000000000000000000000000000000000000fffff84cffa00000f00000000000000000000000000000000000000000000000ffc3ffccffa00000f00000000000000000000000000000000000000000000000019802ccffa00000f00000000000000000000000000000000000000000000000c017ffccc3a00000f000000000000000000000000000000000000000000000000fffffccffa00000000000000000000000000000000000000000000000000000005fffcc0fa00000f000000000000000000000000000000000000000000000000033004cffa00000f00000000000000000000000000000000000000000000000000033005fa00000f000000000000000000000000000000000000000000000000000030005a00000f00000000000000000000000000000000000000000000000000000cc012000003000000000000000000000000000000000000000000000000000004400a000001000000000000000))
theorem b19_W : TabsP false b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [0,598,599,1,600,2,3,4,601,5,6,7,688]
def b19_P : List Nat := [603,611,18,608,610,13,20,604,606,29,10,16,15,607,177,68,82,23,605,103,303,55,609,95,613,331,48,78,616,28,57,91,37,602,619,32,620,71,329,86,52,614,88,89,256,11,290,69,349,56,637,262,19,628,359,59,45,42,639,335,90,326,342,60,8,615,80,632,612,87,255,83,617,257,25,623,621,343,243,43,618,261,62,344,40,642,58,46,84,666,284,333,26,35,9,640,53,30,31,36,633,27,518,241,231,337,63,81,133,644,172,21,479,512,280,285,341,629,44,47,680,92,242,113,139,641,351,41,669,661,652,263,124,61,230,227,229,507,289,166,259,622,225,650,232,492,665,245,260,544,336,150,228,49,664,539,248,112,149,111,543,547,233,240,252,304,14,659,673,505,510,541,631,332,274,207,134,121,22,636,51,677,489,490,682,625,293,456,330,348,269,148,624,327,208,12,675,491,657,246,540,238,253,271,503,346,511,399,65,187,215,160,216,17,24,196,643,508,521,654,334,254,414,668,438,387,424,400,350,354,648,54,634,267,174,218,146,298,74,77,170,205,340,186,204,627,147,180,194,226,583,635,509,678,501,504,667,534,258,249,345,279,286,314,382,423,457,674,102,167,195,325,156,181,212,107,372,159,197,50,686,655,536,681,497,591,235,234,239,647,247,250,663,422,415,548,352,461,560,265,283,191,302,125,638,328,179,94,211,116,379,383,210,38,106,108,137,141,144,154,164,171,183,200,660,687,488,679,500,683,684,575,656,658,276,515,516,358,427,671,398,396,419,353,469,467,676,556,244,268,270,297,301,73,75,319,85,158,155,347,93,213,201,645,209,357,360,373,375,377,380,384,385,386,391,393,401,403,626,409,410,411,416,425,432,441,446,66,70,79,101,105,119,120,126,131,135,142,162,165,168,185,188,192,203,206,33,34,39,586,514,526,685,573,596,590,571,483,494,502,506,278,264,273,524,527,530,315,321,532,670,535,545,672,549,462,464,468,552,369,557,563,564,566,395,397,576,459,463,272,275,277,287,288,291,292,294,295,296,305,308,309,318,320,323,338,339,355,356,361,365,366,367,370,376,378,649,388,389,392,402,405,412,417,430,651,433,436,445,653,451,452,458,465,471,473,474,475,476,64,67,72,76,96,97,98,99,100,104,109,110,114,115,117,118,122,127,129,130,138,140,145,157,163,184,223,595,582,584,585,587,588,589,597,592,593,594,480,481,482,484,485,486,487,493,495,496,498,499,662,513,517,519,520,522,523,525,528,529,531,533,537,538,542,546,550,551,553,554,555,558,559,561,562,565,567,568,569,570,572,574,577,578,579,580,581,236,237,251,630,266,281,282,299,300,306,307,310,311,312,313,316,317,322,324,646,362,363,364,368,371,374,381,390,394,404,406,407,408,413,418,420,421,426,428,429,431,434,435,437,439,440,442,443,444,447,448,449,450,453,454,455,460,466,470,472,477,478,123,128,132,136,143,151,152,153,161,169,173,175,176,178,182,189,190,193,198,199,202,214,217,219,220,221,222,224]
noncomputable def b19_D11 : List StD := ([
([c7,c8,c6,a0,b0,c0,c5],0x100000001b01b01b01b01bf01bf01bf01bf01bf018901890189018901890189)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D10 : List StD := ([
([c7,c8,c9,a0,b0,c0,c5],0x1006060006000001e801e806061c061c06d06d06d06d06d06d),
([d6,c8,c6,a0,b0,c0,c5],0x100000001b01b01b01b05e05e05e05e01b01b01b01b01b001b),
([e8,c8,c6,a0,b0,c0,c5],0x100606000601b01b01b01b038c038c038c038c01b01b01b001b01b01b),
([d9,c8,c6,a0,b0,c0,c5],0x100000001b01b01b01b02cf02cf02cf02cf01b001b01b01b01b01b),
([c7,c6,a0,d4,b0,c0,c5],0x1001c01c01d01d01d0001c005e05e05e01d05e01d01d01d01d01d01d),
([c7,c6,a0,b0,d5,c0,c5],0x1001d01d060600001d0605e05e01d0605e01d01d01d01d01d01d),
([c7,c8,e0,c6,a0,b0,c0,c5],0x100000303001b01b01b0030630005e05e05e05e01b05e1d01b03ae01b03ae01b01891b3ae01b),
([c7,c8,c9,c6,a0,b0,c0,c5],0x10006000601b01b0601b007007005e05e0605e05e05e1d01b06d01b01b6d01b01b01b),
([c7,c8,e5,c6,a0,b0,c0,c5],0x10002a002a0001b01b01b00062a02a005e05e05e05e01b05e01b02eb01b02eb01b01891b2eb01b),
([c7,c8,j1,c6,a0,b0,c0,c5],0x100000001b01b01b01b0019b0619b019b005e05e05e05e01b05e01b03af01b01b3af01b01b01b),
([c7,c8,c6,d0,a0,b0,c0,c5],0x1006060006000003e03e0603e01b3e01ce01ce0601c6061d1c061c01bd01bd01bd01bd01bd01bd061c),
([c7,c8,c6,d1,a0,b0,c0,c5],0x10000000006004c04c04c04c01b4c01cb01cb01cb01cb01cb1d01cb01ca01ca01ca01ca01ca01ca01ca),
([c7,c8,c6,d8,a0,b0,c0,c5],0x10000000006004904904904901b4901cc01cc01cc01cc01cc1d01cc01be01be01be01be01be01be01be),
([c7,c8,c6,a0,d7,b0,c0,c5],0x1006060000006007a07a0607a07a0288028806061d1c061c061c01ad01ad01ad01ad01ad01a1ad01a),
([c7,c8,c6,a0,d2,b0,c0,c5],0x100606000000600790790607907901ef01ef06061d1c061c061c01a801a801a801a81b01a801a1a801a),
([c7,c8,c6,a0,b0,j8,c0,c5],0x100606060600000603030606030606061d0601c0001a01a1b0601a00),
([c7,c8,c6,a0,b0,d3,c0,c5],0x10000006000003b03b01b3b03b03b01f801f801f801f801f801f801b801b801b801b801b801b801b8),
([c7,c8,c6,a0,b0,c0,g0,c5],0x1000006000000301b302a030306b806b806b8000006af06af006af00),
([c7,c8,c6,a0,b0,c0,k7,c5],0x1060006006006006070602a060706061bf060601c0601a01a1b01a0601a01a0),
([c7,c8,c6,a0,b0,c0,c5,i3],0x10000600000001b00303006b906b906b900004fa1b004fa004fa00),
([c7,c8,c6,a0,b0,c0,c5,r7],0x1006000606060006060070607061bf06060601c0601a1b001a0601a00),
([c7,c8,c6,a0,b0,c0,c5,g6],0x10000600000001b0002a02a04b804b804b804b804b802a02ba1b002ba02ba02ba00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D9 : List StD := ([
([c7,c8,c6,a0,b0,c0,j5],0x10060600060702a060706060601c0601a01a0601a01a0),
([d6,c8,e0,a0,b0,c0,c5],0x100000000303005e05e05e0001b01b01b003ae0),
([c7,c8,c6,a0,b0,f9,c5],0x100000000303003b803b8000004af004af00),
([c7,c8,c9,a0,d2,c0,c5],0x10000000001b0028d061c28d061c061c01c001fc01fc01fc001fc),
([g5,c8,c9,a0,b0,c0,c5],0x1000000007007018880291888002902901b01b001b001b),
([d6,c8,c9,a0,b0,c0,c5],0x100000000700705e05e005e05e01b01b06d01b06d0),
([e8,c8,c9,a0,b0,c0,c5],0x100606000600700706060601c01c01b01a001a06d01b),
([d9,c8,c9,a0,b0,c0,c5],0x1000000000007ee04e7ee004e04e001b01b01b01b0),
([c7,c8,c6,a0,b0,n8,c5],0x1006060006007060706060601c06001a0601a00),
([c7,c8,k0,a0,b0,c0,c5],0x100606000600306006060601c01c001a0601a00),
([c7,c8,c6,g9,b0,c0,c5],0x10060600060702a060706060601c0601a01a0601a01a0),
([d6,c8,e5,a0,b0,c0,c5],0x10000000002a02a05e05e05e05e05e01b001b01b02eb0),
([c7,c8,c6,a0,f6,c0,c5],0x100000000303003f903f90000049f0049f00),
([c7,c8,p8,a0,b0,c0,c5],0x100606000600060706060601c06001a0601a00),
([c7,c8,c6,a0,e9,c0,c5],0x10000000002a02a029902990299029902990028f028f028f00),
([c7,c8,c6,n7,b0,c0,c5],0x1006060006007060706060601c06001a0601a00),
([c7,c8,i0,a0,b0,c0,c5],0x100000000303006ac06ac000004de004de00),
([c7,c8,c6,f3,b0,c0,c5],0x10000000002a02a02980298029802980298002b902b902b900),
([c7,c8,p5,a0,b0,c0,c5],0x1006060006007060706060601c06001a0601a00),
([c7,c8,f7,a0,b0,c0,c5],0x10000000002a02a03fa03fa03fa03fa03fa0029f029f029f00),
([c7,c9,n5,a0,b0,c0,c5],0x1001c01c0001c02902901e80290070070002901c0290290),
([c8,c6,a0,f2,b0,c0,c5],0x1000059059059000001b01b01b01891b5901b02ed02ed0000),
([c8,c6,a0,q1,b0,c0,c5],0x1001a01a01a01a01a0001a001b01b01a01b1a01b01a01a01a01a00),
([c8,c6,a0,i5,b0,c0,c5],0x1028028004fa00000001b01b01b01b01b07ed07ed0000),
([c7,c6,a0,e4,b0,c0,c5],0x1001c01c0001c001cb01c01cb07807807807807801d01d01d01d01d01d),
([c7,c6,d0,d4,b0,c0,c5],0x1001c01c058058058000001af01af01c05801af05805801c058058058),
([c7,c9,a0,d4,b0,c0,c5],0x1001c01c0290290290001c0000029002902901c029029029),
([c7,c6,a0,f4,b0,c0,c5],0x1001c01c0001c01cc001c01cc0188018801880188018801d01d01d01d01d01d),
([d6,c6,a0,d4,b0,c0,c5],0x1006a06a01d01d01d000002e02e02e01d02e02e02e02e000),
([e8,c6,a0,d4,b0,c0,c5],0x1001c01c01d01d01d0001c002e02e01c01d02e02e02e001d002e),
([d9,c6,a0,d4,b0,c0,c5],0x1004e04e01d01d01d000002e02e02e01d02e002e02e0002e),
([c7,c6,a0,b0,e7,c0,c5],0x10000606288028800006028e028e028e06028e01d01d01d01d01d01d),
([c7,c6,a0,b0,e3,c0,c5],0x100001ef60601ef0000601ab01ab01ab0601ab01d01d01d01d01d01d),
([c7,c9,a0,b0,d5,c0,c5],0x10060606060000606070700070290290606029029),
([d6,c6,a0,b0,d5,c0,c5],0x1001d01d0000001d003f03f01d03f03f03f03f01d03f00),
([e8,c6,a0,b0,d5,c0,c5],0x1006060606000060603f03f060603f03f01a0001a03f),
([d9,c6,a0,b0,d5,c0,c5],0x1001d01d0000001d003f03f01d03f03f003f01d03f003f),
([c8,c6,a0,b0,c0,f5,c5],0x1059000059000590001b05918901b01b01b03d805903d801c901c901b),
([c8,c6,a0,b0,c0,s6,c5],0x101a0001a01a01a001a001a01b01b1a01b01a01b01a01a01a01a01a01b),
([c8,c6,a0,b0,c0,h9,c5],0x102ba000280002800001b01b01b01b01b068d068d068d06806801b),
([c7,c8,c6,a0,d2,b0,d3,c0],0x10000062000000000003ad03ad000003ab03ab0003ab00),
([c7,c8,e5,c6,a0,b0,d3,c5],0x1000000003b003b003b000001db00000069c0069c000),
([c7,c8,g4,c9,a0,b0,c0,c5],0x10002c3d004101000000000003802c0380029001889001889006d0),
([c7,c8,e0,c9,a0,b0,c0,c5],0x10001dc3d003401000000000600380380380029007fb007fb01b06d0),
([c7,c8,h7,c9,a0,b0,c0,c5],0x100000400000000000038000029004fb004fb006d0),
([c7,c8,v9,c9,a0,b0,c0,c5],0x10000040199000000000003800380029004fc004fc001b0),
([c7,c8,c9,c6,a0,d2,c0,c5],0x1000004000790790790007900001ab001ab0790001fc001fc000),
([c7,c8,g4,c6,a0,b0,c0,c5],0x10001dc1900301dc003e003e0000000380380001d007f8007f8001890),
([c7,c8,e0,c6,d8,b0,c0,c5],0x1000192b0018010049004900004900018801880000068f0068f000),
([c7,c8,j3,c6,a0,b0,c0,c5],0x10002a1900303004c004c0000000380380001d007f9007f9001890),
([c7,c8,e0,j1,a0,b0,c0,c5],0x10001939003030000000000038038000007fc007fc01b00),
([c7,c8,C6,c6,a0,b0,c0,c5],0x1000000000000000003800001d007fa007fa001890),
([c7,c8,c9,e5,a0,b0,c0,c5],0x1000004000000000060038000290007fe007fe06d01b0),
([c7,c8,h7,c6,a0,b0,c0,c5],0x1000000007a007a00000003800001d004fb004fb001890),
([c7,c8,c9,j1,a0,b0,c0,c5],0x100000401990000000006003800380290007ff007ff01b00),
([c7,c8,v9,c6,a0,b0,c0,c5],0x1000004019900000000000380038001d004fc004fc001b0),
([c7,c8,k0,c6,a0,b0,c0,c5],0x100000000300000000060601c001d001a001a001b0),
([c7,c8,e5,j1,a0,b0,c0,c5],0x10000005a0000000000038000000188f00188f01b00),
([c7,c8,F7,c6,a0,b0,c0,c5],0x10000000000000000038000000188e00188e001890),
([c7,c8,C5,c6,a0,b0,c0,c5],0x1000000000000000003800300002a003001890),
([c7,c8,p8,c6,a0,b0,c0,c5],0x1000002a0600007000000060601c060001a001a001b0),
([c7,c8,i0,c6,a0,b0,c0,c5],0x1000192b00000303000000003800300004de003001b0),
([c7,c8,p5,c6,a0,b0,c0,c5],0x1000000007007000000060601c060001a001a001b0),
([c7,c8,f7,c6,a0,b0,c0,c5],0x10000000002a02a0000000380003800029f0029f001b0),
([c7,c8,c6,d1,a0,b0,d3,c5],0x100000000000029c040006a806a800000058900589058900),
([c7,e0,c6,E0,a0,b0,c0,c5],0x10001dc190000018b38018b018b002e00000301c0000018b0018b0001d),
([c7,c9,c6,n5,a0,b0,c0,c5],0x100000401c003801e8029003f0603f01e80070000002900290003f),
([c7,c8,c6,d0,d1,b0,c0,c5],0x1000000600006001fd0000189a0189a005800004ff004ff04ff00),
([c7,c8,c6,d0,a0,d2,c0,c5],0x10005000500050002b800002bf062bf01c01c000038803880388038800),
([c7,c8,c6,h8,a0,b0,c0,c5],0x1003d00000000001fd04001b01898018980001d0004fd004fd04fd00),
([c7,c8,c9,d0,a0,b0,c0,c5],0x101e06001006010000719907007107106060601c01c01c001a0601a01a00),
([c7,c8,c6,d0,d8,b0,c0,c5],0x100502f002f05c002f006001fd010003ef03ef03ef05800003dd03dd03dd03dd00),
([c7,c8,c6,k1,a0,b0,c0,c5],0x106e000005c0000000001b069e069e0001d0004fe004fe04fe00),
([d6,c8,c6,d0,a0,b0,c0,c5],0x1000000000003e03e03e001b01af01af006a01d003e03e03e005900),
([e8,c8,c6,d0,a0,b0,c0,c5],0x101e060010060100003e03e0603e03e06060601c01c003e01a001a01bd03e03e),
([d9,c8,c6,d0,a0,b0,c0,c5],0x100500000000003e03e001b05ca05ca004e01d00003e003e03e0),
([c7,c8,c9,d1,a0,b0,c0,c5],0x101e00040004006004040040470188b0188b00029002c802c8002c802c802c80),
([c7,c8,c6,d1,d8,b0,c0,c5],0x10002f001802f0002f0001fd040003ac03ac03ac000004ae04ae04ae04ae00),
([c7,c8,c6,l7,a0,b0,c0,c5],0x1005000000060000001b05cf05cf0001d00058800588058800),
([d6,c8,c6,d1,a0,b0,c0,c5],0x1000000000004c004c001b0780780001d004c004c04c05900),
([e8,c8,c6,d1,a0,b0,c0,c5],0x100004000400004c04c04c04c04c07ec07ec0001d004c00001a04c04c),
([d9,c8,c6,d1,a0,b0,c0,c5],0x100000000000004c001b03df03df0001d00004c004c04c0),
([c7,c8,c9,d8,a0,b0,c0,c5],0x100502f004101002f0100038900107102ea01885c2ea05c01885c0291885c05c002be02be02be02be002be),
([c7,c8,c6,g9,a0,b0,c0,c5],0x1006000060006000060701b06060601c01c0001a0601a01a00),
([d6,c8,c6,d8,a0,b0,c0,c5],0x10002b0000018010049049000490188031880001d0049049049005900),
([e8,c8,c6,d8,a0,b0,c0,c5],0x100502f004010012f0100049049004903a9033a903001d30049049000491a049049),
([d9,c8,c6,d8,a0,b0,c0,c5],0x100505000003905000490004905cb035cb0001d00004904901be0490),
([c7,c8,c6,n7,a0,b0,c0,c5],0x10060000600060001fd060701b06060601c01c0001a0601a01a00),
([c7,c8,c6,f3,a0,b0,c0,c5],0x1000000000000002a01b029802980029801d0002b9002b901892b900),
([c7,c6,d0,a0,l5,b0,c0,c5],0x1001c00001ce000601ce00000001af01c0001af005801c00580580),
([c7,c6,d1,a0,j2,b0,c0,c5],0x1000001cb018e00001cb0001c00007804000780018e00018e018e0),
([c7,e0,c6,a0,d4,b0,c0,c5],0x10001dc0018b018b00300002e00003030300002e018b02e00302e01d3),
([c7,c9,c6,a0,d4,b0,c0,c5],0x1001c00290060103401c002e02e0602902e00002903002e02902e002902e02e),
([c7,e5,c6,a0,d4,b0,c0,c5],0x100000019800300002e0002e000601980002e019802e0019802e01d198),
([c7,j1,c6,a0,d4,b0,c0,c5],0x10018a05a001b901b900303002e02e001b90005cd0601b90002e01b902e001b902e02e),
([c7,c6,d0,a0,d4,b0,c0,c5],0x1001c000060006000000001af01c001af02e005801c005801d580),
([c7,c6,d8,a0,k2,b0,c0,c5],0x100502f01cc05b05b00001cc001805c0000188010001881df005b0005b05b0),
([c7,c6,d1,a0,d4,b0,c0,c5],0x1000001cb018e00000006000078040002e0018e00018e01d18e0),
([c7,c6,d8,a0,d4,b0,c0,c5],0x100502f01cc05b05b00000018065c0000188010002e005b0005b01d5b0),
([c7,c8,c9,a0,v8,b0,c0,c5],0x1029e070707070701034070070700007070707290307004ee07071b034ee07038),
([c7,c8,c6,a0,v8,b0,c0,c5],0x1029e07070001b0007003030706000001d0000001b000),
([c7,c8,c6,a0,S0,b0,c0,c5],0x1000001b0002a00000000000000000189000),
([c7,c8,c6,a0,J5,b0,c0,c5],0x1019b019b02b5fb01b00019b000030300000000000001b000),
([c7,c8,d8,a0,u6,b0,c0,c5],0x100502f0049049019b0303049002a18071000188018801880001881df04903db04904903db049593db0),
([c7,c8,c6,a0,d7,b0,d3,c5],0x10020006000000190000192e806ae06ae000003ea03ea003ea03ea00),
([c7,c8,c6,a0,d7,d2,c0,c5],0x1019000190001900019000001903ed03ed0001c0006ad006ad06ad00),
([c7,c8,c9,a0,d7,b0,c0,c5],0x1000600002f000070001b073d06060601c01c01c001a0601a01a00),
([c7,c8,c6,a0,m6,b0,c0,c5],0x10000000100000001b0105db05db001d000058c0058c058c00),
([d6,c8,c6,a0,d7,b0,c0,c5],0x10000000190001907a0001b07a028e028e001d0007a007a059000),
([e8,c8,c6,a0,d7,b0,c0,c5],0x100000002f000000601b07a06060601c01c007a01a001ad01a07a07a),
([d9,c8,c6,a0,d7,b0,c0,c5],0x101900019000190001900001b07a07ef07ef001d04e00007a07a07a07a0),
([c7,c8,c6,a0,j0,b0,c0,c5],0x1000006001000600001b0306a906a9001d000049e0049e049e00),
([c7,c8,c9,a0,d2,b0,c0,c5],0x102006000050060500001b0706060601c01c01c001fc0606d1b01fc00),
([d6,c8,c6,a0,d2,b0,c0,c5],0x1000000000007900079001ab01ab001d06a00790079079000),
([k6,c8,c6,a0,d2,b0,c0,c5],0x10200000050050500001b0038b038b0004800000079079079),
([e8,c8,c6,a0,d2,b0,c0,c5],0x102000000500605000601b006060601c01c001a801a001a801a079079),
([d9,c8,c6,a0,d2,b0,c0,c5],0x10200000050050500001b003e803e8001d04e00007901a80790790),
([c7,c8,c6,a0,f6,b0,c0,c5],0x10050065000100060030301b003f903f9001d000049f001b049f00),
([c7,c8,c6,a0,e9,b0,c0,c5],0x100006060019d01e01e01e0002a01b002990299029901d000028f028f01b028f00),
([c7,c6,a0,d4,d7,b0,c0,c5],0x1001c000007d07d0607d02f001c0005a001c02e0028e07d07d01c07d007d0),
([c7,c6,a0,d4,d2,b0,c0,c5],0x10201c01c002004804804804805001c050018a01ab01c01ab18a04801ab04804801c0482e04804801a48),
([c7,c6,a0,d7,b0,j4,c0,c5],0x1000288000288000002f007d0000001c028e019007d001c07d07d0),
([c7,e0,c6,a0,b0,d5,c0,c5],0x10018b018b03d01dc3d001018018b01003f018b03f0003018b01dc0003f018b018b03f018b03f018b),
([c7,c9,c6,a0,b0,d5,c0,c5],0x100600060010060603f03f01e8003f07070007003f029060602903f03f),
([c7,e5,c6,a0,b0,d5,c0,c5],0x100198000001801801980003f0198003f00019800003f0198019803f019803f0198),
([c7,j1,c6,a0,b0,d5,c0,c5],0x1001b9000004b01a901b90719903f001b9000001b9001fa003f01b901b903f01b903f03f),
([c7,c6,d0,a0,b0,d5,c0,c5],0x101e06006060010060010000019901af06060101af1005806060580580),
([c7,c6,d1,a0,b0,d5,c0,c5],0x101e018e018e0000180018e004d0018e0001a9018018e0018078180018e018e0018e018e0),
([c7,c6,d8,a0,b0,d5,c0,c5],0x1019d05b05b0502f0001805b01001805b01004b01805b010103f105b05b05b05b05b05b05b),
([c7,c6,a0,d2,b0,i4,c0,c5],0x10201ef001c001ef000005004801c0500001c01ab03d004804801c01d0480),
([c7,c6,a0,d7,b0,d5,c0,c5],0x100602880060000002f0060000060603f03d007d060607d07d0),
([c7,c6,a0,d2,b0,d5,c0,c5],0x10201ef00600000005006060500060603f03d0048060601d3f0480),
([c7,c8,c6,a0,b0,F8,c0,c5],0x100006006018000605a001b0603060601c0601c0001a01a0601a00),
([c7,c8,c6,a0,b0,r9,c0,c5],0x101e006050000000303003030001d0000001890000),
([c7,c8,c6,a0,b0,w6,c0,c5],0x1020020606060500506018a030318a0603060601c0601c0001a01b0601a00),
([c7,c8,c6,a0,b0,m7,c0,c5],0x104d06004f9000000030300300001d0000001b0000),
([d6,c8,c6,a0,b0,j8,c0,c5],0x100000000000300000001d0000001b0000),
([d9,c8,c6,a0,b0,j8,c0,c5],0x10200000000003030000001d0000001b0000),
([c7,c8,c9,a0,b0,d3,c0,c5],0x10000200000000070029e069b069b01e82969b000004e804e8004e800),
([d6,c8,c6,a0,b0,d3,c0,c5],0x1000000000003b003b003b01db01db05e1db00003b005903b03b00),
([e8,c8,c6,a0,b0,d3,c0,c5],0x1000020000000003b003b068c068c038c68c00003b001a0003b03b),
([d9,c8,c6,a0,b0,d3,c0,c5],0x100002019020002020003b03b03b068e068e02cf3c68e03c03c03b003b01b803b03b03b0),
([c7,c8,c6,a0,b0,f9,c0,c5],0x1000000018000003030003b803b803b8000004af04af004af00),
([c7,c8,c6,a0,b0,n8,c0,c5],0x100006060602f00000701b06070606060601c0001a01a0601a00),
([c7,c6,a0,d4,b0,d3,c0,c5],0x10000200603c03c03c03c0000001db002e0001db03c03c03c0003c0),
([c7,c6,a0,b0,d5,d3,c0,c5],0x100003c03c03c02006000003c001db003f03c001db03c03c03c03c003c0),
([c7,c8,c6,a0,b0,c0,J4,c5],0x10000000301b0000000001bf0003000189000300),
([c7,c8,c9,a0,b0,c0,s7,c5],0x10700001b0038907007070000707071e807070070071b04ac0704ac070),
([c7,c8,c6,a0,b0,c0,s7,c5],0x1000001b002b00070706004ac0001bf00700001b0004ac00),
([c7,c8,c6,a0,b0,c0,C8,c5],0x101b019b0000019b0003ee02a0000001bf0000001b0001a9b00),
([c7,c8,a0,b0,d3,c0,p9,c5],0x103b019b03b000020007003b003001db03b01db01db0003b03b03dc03dc03b03dc0),
([c7,c8,c6,a0,b0,c0,g8,c5],0x100000001806000002a002a001bf000000189000189900),
([c7,c8,c6,a0,b0,c0,f8,c5],0x1006e06e004b004b04b0004b01b4b02a0303058a058a058a000003e903e9003e900),
([c7,c8,c6,a0,b0,c0,k8,c5],0x1001e0000000003003030001bf00000018900000),
([c7,c8,c6,d1,b0,c0,g0,c5],0x100000004d000000002a0005ce00000000189b00),
([c7,c8,c9,a0,b0,c0,g0,c5],0x100000001000019c070001069a069a069a0000069906990069900),
([c7,c8,c6,a0,b0,c0,s8,c5],0x100000003f8000000002a001bf0000001890003f800),
([d6,c8,c6,a0,b0,c0,g0,c5],0x100004a000000030000005e0000005900000),
([e8,c8,c6,a0,b0,c0,g0,c5],0x10000000000000000038c0000001a00000),
([d9,c8,c6,a0,b0,c0,g0,c5],0x1000018d00000000000002cf00000000000),
([c7,c6,a0,d4,b0,c0,g0,c5],0x1000000001bf000000003030303003001d00000),
([c7,c6,a0,b0,d5,c0,g0,c5],0x1000000000000000000000001d05d90000),
([c7,c8,c6,a0,b0,c0,j5,c5],0x10020206060605050060718a0718a02a06070606060601c0601a01b1a01a0601a01a0),
([c7,c8,c6,a0,b0,c0,n6,c5],0x1060000001ee0001e000002a001bf0000001b0001abe00),
([d6,c8,c6,a0,b0,c0,k7,c5],0x100000002b0000700007005e0006a0001b00000),
([d9,c8,c6,a0,b0,c0,k7,c5],0x100000005000000002a002cf0004e0001b00000),
([c7,c8,c6,a0,b0,c0,c5,C7],0x1000000192b01b00303000300301bf0030303001b0028002800),
([c7,c8,c9,a0,b0,c0,c5,r8],0x100001b007000419c07000700701e80070707001b00188a00188a00),
([c7,c8,c6,a0,b0,c0,c5,r8],0x100001b00700019c070600700701bf007070001b0028002800),
([c7,c8,c6,a0,b0,c0,c5,x7],0x1001b000000002fa0002a002a01bf002a00001b0028002800),
([c7,c8,c6,a0,b0,c0,c5,A0],0x1000000060000000001bf001a9d00001b0028002800),
([c7,c8,c6,a0,b0,c0,c5,A1],0x1000000191ee0004d04d0000001bf004a904a90001b0028002800),
([c7,c8,c6,a0,b0,f9,c5,i3],0x100000000000000003b8000000000000),
([c7,c8,c9,a0,b0,c0,c5,i3],0x100000000000000001e8001a9900001b00188c00188c00),
([c7,c8,c6,a0,f6,c0,c5,i3],0x100000000000000003f9000000000000),
([c7,c8,c6,d8,b0,c0,c5,i3],0x1000000192b00018010000019b0001aaf00000028002800),
([d6,c8,c6,a0,b0,c0,c5,i3],0x10000002b1900000000005e00300001b000000),
([e8,c8,c6,a0,b0,c0,c5,i3],0x1000000000000000038c00300001b000000),
([c7,c8,i0,a0,b0,c0,c5,i3],0x100000000000000006ac000000000000),
([d9,c8,c6,a0,b0,c0,c5,i3],0x100000019500000000002cf003000000280000),
([A2,c8,c6,a0,b0,c0,c5,i3],0x100000000000000001ab9000000000000),
([c7,c6,a0,d4,b0,c0,c5,i3],0x1000005001bf000000000300300002e000000),
([c7,c6,a0,b0,d5,c0,c5,i3],0x10000000050000000000300003f004ec0000),
([c7,c8,c6,a0,b0,c0,c5,C9],0x100600000004a00000001bf001abd00001b0028002800),
([c7,c8,c6,a0,d2,c0,c5,r7],0x1000000200018d0500000000601c01c00001a001a00),
([d6,c8,c6,a0,b0,c0,c5,r7],0x10000000004a00000005e00006a001b000000),
([d9,c8,c6,a0,b0,c0,c5,r7],0x100000000018d00000002cf00004e000028002800),
([c7,c8,c6,a0,b0,d3,c5,g6],0x10000000001e000019b00000189e00000028002800),
([c7,c8,c9,a0,b0,c0,c5,g6],0x10000000001e01e0000001e8001a9a00001b00188d00188d00),
([d6,c8,c6,a0,b0,c0,c5,g6],0x100000000000000005e0000001b000000),
([c7,c8,c6,a0,e9,c0,c5,g6],0x10000000000000000299000000000028f00),
([e8,c8,c6,a0,b0,c0,c5,g6],0x100000000001e00000038c0000001b000000),
([c7,c8,c6,f3,b0,c0,c5,g6],0x1000000000000000029800000000002b900),
([c7,c8,f7,a0,b0,c0,c5,g6],0x100000000000000003fa000000000029f00),
([d9,c8,c6,a0,b0,c0,c5,g6],0x1000000000020000002cf00000000002800),
([o0,c8,c6,a0,b0,c0,c5,g6],0x100000000000000001acc00000000002800),
([c7,c8,c6,a0,b0,c0,c5,a3m],0x100000000000000001bf0000001b000000),
([c7,c6,a0,d4,b0,c0,c5,g6],0x100006020068000680000002e0000002e0068000680),
([c7,c6,a0,b0,d5,c0,c5,g6],0x10000680680000001e019d01e06801e03f000680001d3f006806800680),
([c7,c8,g4,c6,d0,a0,b0,c0,c5],0x10000002c0000003e01003e000000001af010000580003e001a9c001bd0),
([c7,c8,e0,c6,d0,a0,b0,c0,c5],0x10000001dc002a00003e01001b0000060001af010018b00580003e003ae001bd0),
([c7,c8,c9,c6,d0,a0,b0,c0,c5],0x10000100600400019903e00103e101990700703e006060601c01c001c03e01a0601a01a03e03e0),
([c7,c8,e5,c6,d0,a0,b0,c0,c5],0x1000000002a00003e0001b000002a0001af000198000003e002eb001bd0),
([c7,c8,j1,c6,d0,a0,b0,c0,c5],0x10000007000000019900003ee01990019b0001af0199001b9000003e003af003e0),
([c7,c8,c6,h8,d0,a0,b0,c0,c5],0x1000000000000000000000000000580000004fd01bd00),
([c7,c8,c6,k1,d0,a0,b0,c0,c5],0x10000005c00000000000010003e0069e010005800001004fe01bd00),
([c7,c8,j3,c6,d1,a0,b0,c0,c5],0x1000002a00000004c04004c0000000078018000018e0004c001a9f001ca0),
([c7,c8,e0,c6,d1,a0,b0,c0,c5],0x100000300001dc0004c04001b000001b000780180018b0018e0004c003ae001ca0),
([c7,c8,c9,c6,d1,a0,b0,c0,c5],0x10404004000004600404c400404c404000074007807800402940018e404c02c804c02c806d2c804c04c0),
([c7,c8,e5,c6,d1,a0,b0,c0,c5],0x100000000000004001b00002a01b0007801800198000004c002eb001ca0),
([c7,c8,j1,c6,d1,a0,b0,c0,c5],0x10000000001dd000040000040019b0007801a9001b9000004c003af004c0),
([c7,c8,C6,c6,d8,a0,b0,c0,c5],0x100000000000000049001805c000001880100005b000001aab001be0),
([c7,c8,e0,c6,d8,a0,b0,c0,c5],0x100000303002a01dc00049004901b00305c001b000188010018b005b000068f03ae001be0),
([c7,c8,c9,c6,d8,a0,b0,c0,c5],0x10000040100000049049049049002b00070001880101029104905b002be002be06d2be00490),
([c7,c8,e5,c6,d8,a0,b0,c0,c5],0x1000000000000490001b0005c002a0001880180019800000002eb001be0),
([c7,c8,j1,c6,d8,a0,b0,c0,c5],0x1039000000001dd0000001b0019b0019b01b00018804b001b900000003af00490),
([c7,c8,c6,h8,d1,a0,b0,c0,c5],0x100000000000000000000000000018e0000001aa801ca00),
([c7,c8,c6,d0,d1,a0,b0,c0,c5],0x1000000000600000060000000000058018e000004ff01bd01ca00),
([c7,c8,c6,l7,d1,a0,b0,c0,c5],0x10000000000000000000004c00000018e00000058801ca00),
([c7,c8,c6,k1,d8,a0,b0,c0,c5],0x10000000005c00018000000100049001aad010005b00001001aac01be00),
([c7,c8,c6,d0,d8,a0,b0,c0,c5],0x100000105c0000001800060001003e0003ef01005805b0000103dd01bd01be00),
([c7,c8,c6,l7,d8,a0,b0,c0,c5],0x100000000000001f00000100049004eb010005b00001001aae01be00),
([c7,c8,c6,d1,d8,a0,b0,c0,c5],0x1000001801800000005c000004004c0003ac0180018e05b0000404ae01ca01be00),
([c7,c8,e0,c6,a0,d7,b0,c0,c5],0x10190190010001900031901907a03d07a07a019019019031900028e028e03d018b190007d1907a049d07a049d049d07a01ad49d0),
([c7,c8,h7,c6,a0,d7,b0,c0,c5],0x1000000000000007a0019000019000000007d00001abb0001ad0),
([c7,c8,c9,c6,a0,d7,b0,c0,c5],0x100000000003400001b03d070001b071900000290007d00006d0007a0),
([c7,c8,e5,c6,a0,d7,b0,c0,c5],0x10000000000300001b0000060190000019800000002eb0001ad0),
([c7,c8,j1,c6,a0,d7,b0,c0,c5],0x101900000000030000019000019b05fb0028e0001b905a0000003af0007a0),
([c7,c8,c6,h8,a0,d7,b0,c0,c5],0x100190000019000019000000001fd00190000007d00190001abc001ad0190),
([c7,c8,c6,d0,a0,d7,b0,c0,c5],0x100000002f0000000000003e001900005801c07d000001bd001ad00),
([c7,c8,c6,d1,a0,d7,b0,c0,c5],0x100000002f00001900606000004c0019001aa90018e007d000001ca001ad00),
([c7,c8,c6,d8,a0,d7,b0,c0,c5],0x1000010001902f02f01900002f00002f04901907a2f0189d0189d02f05b2f02f07d2f00058b02f058b058b01ad58b00),
([c7,c8,e0,c6,a0,d2,b0,c0,c5],0x100019002a100000007900079000033d00001ab03d018b3d00048007fd0007fd001a80),
([c7,c8,v9,c6,a0,d2,b0,c0,c5],0x1000000000019900007900000000000018a00480000000790),
([c7,c8,c9,c6,a0,d2,b0,c0,c5],0x1000000000603000601b000001b07000002901c00480000000790),
([c7,c8,e5,c6,a0,d2,b0,c0,c5],0x1000000000030000000002a00000019800000000001a80),
([c7,c8,j1,c6,a0,d2,b0,c0,c5],0x10000000000300001b0000606019b000001b9018a000000000790),
([c7,c8,c6,k1,a0,d2,b0,c0,c5],0x100000000001000000000007905dd0000504800000001a800),
([c7,c8,c6,d0,a0,d2,b0,c0,c5],0x10006001e00500605003d0050000601990006060601c01c01c00501a01a03e501a01a00),
([c7,c8,c6,d1,a0,d2,b0,c0,c5],0x1000000000005003d00000404000189c0189c0018e004800069f004c069f01a869f00),
([c7,c8,c6,d8,a0,d2,b0,c0,c5],0x10000013900005050050650650000500079503ec03ec0505b505048500506aa05049506aa01a86aa00),
([c7,c8,c6,a0,m6,d7,b0,c0,c5],0x1000000000000000000007a0000007d00000058c01ad000),
([c7,c8,c6,a0,m6,d2,b0,c0,c5],0x100190000000000050050000079004ab000048050000001a8000),
([c7,c8,c6,a0,d7,d2,b0,c0,c5],0x10206000000000006003d5000000060007d04801c000007a01a8000),
([c7,c8,c6,a0,d7,b0,r9,c0,c5],0x1002f000001e000000000000030190007d00000001ad00000),
([c7,c8,c6,d1,a0,b0,l6,c0,c5],0x100000002f000000000004040000018e0001c00004c0001a00),
([c7,c8,e5,c6,a0,b0,j8,c0,c5],0x1000000000005a0000302fa0000300001980000030000000),
([c7,c8,j1,c6,a0,b0,j8,c0,c5],0x10018a05a00000001dd0305a01dd01dd030001dd01dd0001dd01dd01b91dd01dd03000301dd03030303030),
([c7,c8,c6,d8,a0,b0,a3n,c0,c5],0x100502f0501f00102f01f01f00001f00001f01f0107101f01f05b1f01f05c05c00501f0491f01f01f01a1f010),
([c7,c8,c6,d1,a0,b0,j8,c0,c5],0x100000001800004d0000000000300018e00000004c00000),
([c7,c8,c6,d8,a0,b0,j8,c0,c5],0x10050180000018005c00005c000005c03030005b00000004900000),
([c7,c8,c6,a0,d2,b0,m7,c0,c5],0x10060050050000050005010005050199004ed04ed048505050500504f90795050504f900),
([c7,c8,e0,c6,a0,b0,d3,c0,c5],0x1000001902c10000003b03b003b000319000001db01db00003c00698069800698001b80),
([c7,c8,c9,c6,a0,b0,d3,c0,c5],0x10000000040300001b003b00070029e00001e800003c0006d00003b0),
([c7,c8,F7,c6,a0,b0,d3,c0,c5],0x100000000000003b000000000003800000001abf00001b80),
([c7,c8,e5,c6,a0,b0,d3,c0,c5],0x1000000002a030003b01b003b0001b000001db03800000069c02eb00001b80),
([c7,c8,j1,c6,a0,b0,d3,c0,c5],0x1000001901dd039003003b003b000019b03b0019b0001db01db00000069d069d0069d003b0),
([c7,c8,c6,d0,a0,b0,d3,c0,c5],0x1000000000006e00000003e0003b0001ce0003c00001bd0001b800),
([c7,c8,c6,l7,a0,b0,d3,c0,c5],0x10000000000000000000003b0001ac90003c002001ac80001b800),
([c7,c8,c6,d1,a0,b0,d3,c0,c5],0x10000000000000000029c04c000006a801cb0003c00058901ca0001b800),
([c7,c8,c6,d8,a0,b0,d3,c0,c5],0x10000001f100000004b6e06e003900490003b06ab06ab01cc6ab0003c003aa03aa03aa003aa01b83aa00),
([c7,c8,c6,a0,m6,b0,d3,c0,c5],0x1000000000000000000003b00001acb003c00019001aca001b8000),
([c7,c8,c6,a0,d7,b0,d3,c0,c5],0x10000190000060000000007a000006ae0288003c0001903ea01ad001b8000),
([c7,c8,c6,a0,d2,b0,d3,c0,c5],0x100000206200206200005006e0007920203b003ad03ad01ef3ad0203c20200203ab03ab0203b203ab00),
([c7,c8,c6,a0,b0,j8,d3,c0,c5],0x10000200000000000000300000003c000020003b0000),
([c7,c8,c6,d0,a0,b0,c0,g8,c5],0x100000002f060000000003e0000001ce00000001bd0000189900),
([c7,c8,c9,c6,a0,b0,c0,g0,c5],0x10000000000001b0003019c0000300301e8000300006d000000),
([c7,c8,j1,c6,a0,b0,c0,g0,c5],0x104b00000000000000300000003038000300003af000000),
([c7,c8,c6,d0,a0,b0,c0,g0,c5],0x100000001000000000000003001ce00000001bd000000),
([c7,c8,c6,d8,a0,b0,c0,s8,c5],0x104b00002f02b01801801802f000000049002f01802a1804aa04aa04aa018018018003903f803f802f03f803f80180),
([c7,c8,c6,d1,a0,b0,c0,g0,c5],0x100000001800004d000000000303001cb00000001ca000189b000),
([c7,c8,c6,d8,a0,b0,c0,g0,c5],0x104b000010000180100000000010303001cc00000001be000000),
([c7,c8,c6,a0,d7,b0,c0,g0,c5],0x100000004a000000000000000028800000001ad000000),
([c7,c8,c6,a0,j0,b0,c0,g0,c5],0x1000000000000000000000006a9000000049e000000),
([c7,c8,c6,a0,d2,b0,c0,g0,c5],0x1000018d0000000000000000001aaa01ef00000001a8000000),
([c7,c8,c6,a0,b0,d3,c0,k8,c5],0x106e01e0000000000000003b00300001f800000001b8000000),
([c7,c8,c6,a0,b0,d3,c0,g0,c5],0x106e000000000000000002a0300001f800000001b8000000),
([c7,c8,c6,a0,b0,c0,f8,g0,c5],0x1000000000000000003030000058a00000003e9000000),
([c7,c8,e0,c6,a0,b0,c0,k7,c5],0x102c0000002b02c0003902c0702c0702b02c02a02c0002c02c3802c02c01dc001dc02a02c02c02c02c02a01a2c0),
([c7,c8,j1,c6,a0,b0,c0,k7,c5],0x1018a0000000000000039000002b001dd0380002e90000000000),
([c7,c8,c6,d1,a0,b0,c0,k7,c5],0x100000002b00001ee0000002a00002a001cb00001c0004c00001a00),
([c7,c8,c6,d8,a0,b0,c0,k7,c5],0x1050000002b01f02b01f001f02b01f0001f001f02b072b01f01cc1f01f01f05c05c0050491f01f01f01f01f02b0),
([c7,c8,c6,a0,d2,b0,c0,n6,c5],0x106020020000000000000000005da01ef0000200079000000),
([c7,c8,c6,a0,b0,d3,c0,F9,c5],0x1020000002000000000000700001f8000000203b001a0000),
([c7,c8,c6,a0,b0,d3,c0,k7,c5],0x102000000000000000000700001f800000003b001a0000),
([c7,c8,c6,d0,a0,b0,c0,c5,A0],0x1000000060000000000000001ce00000003e000002800),
([c7,c8,c6,d1,a0,b0,c0,c5,A1],0x10000000004d000000000040001cb004a904d00004c0004002800),
([c7,c8,c6,d0,a0,b0,c0,c5,i3],0x100000000000000000000001ce00000003e0000000),
([c7,c8,c6,d1,a0,b0,c0,c5,i3],0x100000000000000000000001cb00000004c0000000),
([c7,c8,c6,d8,a0,b0,c0,c5,i3],0x1001800100000000000000000301cc000000049000028000),
([c7,c8,c6,a0,d7,b0,c0,c5,i3],0x10000019000000019000019000030028800000007a01900000190),
([c7,c8,c6,a0,d2,b0,c0,c5,i3],0x10000500190001ee00000000000001ef001aba050505007900280002800),
([c7,c8,c6,a0,f6,b0,c0,c5,i3],0x100000000000000000000003f900000000000000),
([c7,c8,c6,a0,b0,d3,c0,c5,i3],0x1000000000000000000030001f800000003b0000000),
([c7,c8,c6,a0,b0,f9,c0,c5,i3],0x100000000000000000000003b800000000000000),
([c7,c8,c6,d1,a0,b0,c0,c5,r7],0x100000000000000000000001cb000001c004c000001a00),
([c7,c8,c6,d8,a0,b0,c0,c5,r7],0x1002f0000000000000000000701cc001f01f001c0049000001a00),
([c7,c8,c6,a0,d7,b0,c0,c5,C9],0x10060001900000000001e000000028800000007a01900028000),
([c7,c8,c6,d0,a0,b0,c0,c5,g6],0x100001e0000000000000001e0001ce001a9e01e0068003e0001e002ba00),
([c7,c8,c6,d1,a0,b0,c0,c5,g6],0x100001e0000000000000001e0001cb0001e0068004c000002ba00),
([c7,c8,c6,d8,a0,b0,c0,c5,g6],0x1000019d000000000000000002a01cc001ab8019d00680049000002ba00),
([c7,c8,c6,f3,a0,b0,c0,c5,g6],0x100001e0000000000000000002980001e00680000002802ba00),
([c7,c8,c6,a0,d7,b0,c0,c5,g6],0x10000000000000001e00000002880000680007a00002ba000),
([c7,c8,c6,a0,d2,b0,c0,c5,g6],0x10000000000000004d00000001ef0000680200790000000),
([c7,c8,c6,a0,e9,b0,c0,c5,g6],0x1000000000001e000000000002990000680000000000),
([c7,c8,c6,a0,b0,d3,c0,c5,r7],0x1000000000000000000070001f800000003b0001a0000),
([c7,c8,c6,a0,b0,j8,c0,c5,g6],0x10000020000000000000000000068000002000000),
([c7,c8,c6,a0,b0,d3,c0,c5,g6],0x1000000000000001e000002a0001f800189e000003b002802ba0000),
([c7,c8,c6,a0,b0,c0,k7,c5,i3],0x100050000000002b00002b000000000000005000002b0),
([c7,c8,c6,a0,b0,c0,g0,c5,r7],0x10000000018d0000000000700000000000018d01a00004a0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D8 : List StD := ([
([c8,w7,a0,b0,c0,c5],0x1001a01a0001a00301a001a01a01a00),
([c8,k9,a0,b0,c0,c5],0x1000000003030078f078f000),
([c8,x9,a0,b0,c0,c5],0x1001a01a0001a0001a02a01a01a01a01a01a),
([c8,k3,a0,b0,c0,c5],0x10000000002a02a03de03de03de03de03de),
([c7,c8,c6,a0,d7,d2,d3],0x10200000000019049b000002fc002fc02fc00),
([c7,c6,a0,f4,d2,b0,c0],0x101c0200201c04801ae01c0503ec048e01c018a048e507b04801c048048048048),
([c7,c6,d8,a0,b0,e3,c0],0x1018c19d02f03ec01805b0101805b01001804b01010105b05b05b05b05b05b),
([c7,c8,c9,a0,d2,d3,c0],0x100062000000029e03cc03cc00003a803a8003a800),
([c7,c6,a0,b0,e3,d3,c0],0x10003c0003ad00000001de003eb1de03c03c03c003c0),
([c7,c6,a0,e4,d7,b0,c5],0x101c00001c07d02f01c0005a01c00059f07d01c07d07d07d0),
([c7,c6,d1,a0,b0,e7,c5],0x101e000180004d018e0001a901800180180018e0018e018e0),
([d9,c8,c6,a0,b0,c0,f8],0x10018d0000030000000003e900000),
([d6,c8,c6,a0,b0,c0,j5],0x100002b0007000700006a0000000),
([U2,c8,c6,a0,b0,c0,j5],0x1000050000002a00004e0000000),
([d9,c8,c6,a0,b0,c0,j5],0x1000050000002a00004e0000000),
([c7,c8,c9,a0,j0,c0,c5],0x10000100019c001b0105eb05eb000004ef04ef04ef00),
([e8,c8,c6,a0,j0,c0,c5],0x100000000000000000049e000),
([d6,c8,e5,a0,b0,d3,c5],0x1000000003b00001db000000000),
([c7,c8,c6,a0,e9,d3,c5],0x1000001e00019b00007ea0000028002800),
([c7,c8,c6,f3,b0,d3,c5],0x10000000019b00007e90000028002800),
([c7,c8,f7,a0,b0,d3,c5],0x1000001e00019b00007e80000028002800),
([g5,c8,g4,a0,b0,c0,c5],0x10002c3d002d403e2c0000003802c0380000006d0),
([d6,c8,g4,a0,b0,c0,c5],0x10002c1900302c0000003802c00000001890),
([d6,c8,j3,a0,b0,c0,c5],0x10002a19003030000003803800000001890),
([d6,c8,e0,d8,b0,c0,c5],0x1000192b00180100004900188000000000),
([c7,c8,c6,a0,b0,w9,c5],0x1000192b00303003003003030300028002800),
([c7,c8,c9,a0,b0,m9,c5],0x100000419c070070070070700005e8005e800),
([c7,c8,c6,a0,b0,m9,c5],0x10000019c000700700707000028002800),
([c7,c8,c9,a0,b0,f9,c5],0x10000000000007c8000005ef005ef00),
([c7,c8,c6,a0,b0,y4,c5],0x10000000000007cb0000028002800),
([c7,c8,c6,a0,f6,f9,c5],0x1000000000000000000000),
([c7,c8,c6,d8,b0,f9,c5],0x1000192b001801000019b0068b0000028002800),
([d6,c8,c6,a0,b0,f9,c5],0x1000192b0000000003000000000),
([e8,c8,c6,a0,b0,f9,c5],0x10000000000003000000000),
([c7,c8,i0,a0,b0,f9,c5],0x1000000000000000000000),
([d9,c8,c6,a0,b0,f9,c5],0x1000195000000000300000280000),
([A2,c8,c6,a0,b0,f9,c5],0x1000000000000000000000),
([c7,c8,c6,a0,b0,f9,c5],0x1000000000000000000000),
([g5,c8,c9,a0,d2,c0,c5],0x100000400007900019c8004f0000000),
([d6,c8,c9,a0,d2,c0,c5],0x10000040000790001ab001ab0000000),
([k6,c8,c9,a0,d2,c0,c5],0x10000040500000019cf004f0000000),
([e8,c8,c9,a0,d2,c0,c5],0x100000405000000601c01c0001a001a00),
([d9,c8,c9,a0,d2,c0,c5],0x10000040500000019ad004e0000000),
([g5,c8,h7,a0,b0,c0,c5],0x1000004000000038000000006d0),
([d6,c8,h7,a0,b0,c0,c5],0x100000000000038000000001890),
([c7,c8,w1,a0,f6,c0,c5],0x10000000000001a88000007dc007dc00),
([c7,c8,c9,a0,f6,c0,c5],0x100000000000019ce000007bf007bf00),
([c7,c8,c9,l4,b0,c0,c5],0x1000700410700700700707070004ad004ad00),
([c7,c8,w2,a0,e9,c0,c5],0x1000001e01e0000001a8f000007eb007eb00),
([c7,c8,c9,a0,e9,c0,c5],0x1000001e01e00000019d9000007ca007ca00),
([c7,c8,w1,a0,b0,c0,c5],0x100000000000038000007be007be00),
([c7,c8,c9,f3,b0,c0,c5],0x100000000000019d8000005fa005fa00),
([c7,c8,w2,a0,b0,c0,c5],0x1000001e01e00000038000007c9007c900),
([c7,c8,c6,a0,d2,n8,c5],0x100020018d05000000601c01c0001a001a00),
([d6,c8,c6,a0,b0,n8,c5],0x1000004a0000000006a0000000),
([d9,c8,c6,a0,b0,n8,c5],0x10000018d0000000004e00028002800),
([H8,c8,k0,a0,b0,c0,c5],0x1000000000000000000000),
([d6,c8,k0,a0,b0,c0,c5],0x1000000000000000000000),
([c7,c8,U3,a0,b0,c0,c5],0x1000000000000000000000),
([d9,c8,k0,a0,b0,c0,c5],0x1000000000000000000000),
([c7,c8,c6,n7,d2,c0,c5],0x100020018d05000000601c01c0001a001a00),
([c7,c8,p5,a0,d2,c0,c5],0x10000005000000601c01c0001a001a00),
([d6,c8,c6,g9,b0,c0,c5],0x10000000700000006a0000000),
([c7,c8,c6,l8,b0,c0,c5],0x100000000000000000007df00),
([d9,c8,c6,g9,b0,c0,c5],0x1000000000000004e0000000),
([c7,c8,c6,a0,w0,c0,c5],0x1000192b00303003003003030300028002800),
([c7,c8,c6,a0,q9,c0,c5],0x10000002fa002a002a002a0000028002800),
([c7,c8,c6,d8,f6,c0,c5],0x1000192b001801000019b007d90000028002800),
([d6,c8,c6,a0,f6,c0,c5],0x1000192b0000000003000000000),
([c7,c8,c6,a0,s2,c0,c5],0x1000191ee004d04d0000003cb03cb000028002800),
([U0,c8,c6,a0,f6,c0,c5],0x10000000000003000000000),
([e8,c8,c6,a0,f6,c0,c5],0x10000000000003000000000),
([c7,c8,i0,a0,f6,c0,c5],0x1000000000000000000000),
([d9,c8,c6,a0,f6,c0,c5],0x1000195000000000300000280000),
([A2,c8,c6,a0,f6,c0,c5],0x1000000000000000000000),
([c7,c8,c6,a0,f6,c0,c5],0x1000000000000000000000),
([d6,c8,C5,a0,b0,c0,c5],0x1000000000000000000001890),
([c7,c8,i0,d8,b0,c0,c5],0x1000192b001801000019b0019fb0000028002800),
([a46,c8,p8,a0,b0,c0,c5],0x1000000000000006a0000000),
([d6,c8,p8,a0,b0,c0,c5],0x1000000000000006a0000000),
([d6,c8,c6,a0,e9,c0,c5],0x1000000000000000000000),
([d6,c8,c6,n7,b0,c0,c5],0x1000004a0000000006a0000000),
([a3Y,c8,i0,a0,b0,c0,c5],0x1000192b00000000038000000000),
([d6,c8,i0,a0,b0,c0,c5],0x1000192b00000000038000000000),
([d6,c8,c6,f3,b0,c0,c5],0x1000000000000000000000),
([a4a,c8,p5,a0,b0,c0,c5],0x1000000000000006a0000000),
([d6,c8,p5,a0,b0,c0,c5],0x1000000000000006a0000000),
([K8,c8,f7,a0,b0,c0,c5],0x1000000000000000000000),
([d6,c8,f7,a0,b0,c0,c5],0x1000000000000000000000),
([c7,c8,y9,a0,b0,c0,c5],0x10000001e00000000000001a8d00),
([d9,c8,p8,a0,b0,c0,c5],0x1000000000000004e0000000),
([c7,c8,c6,l4,b0,c0,c5],0x100070010700700700707000028002800),
([c7,c8,c6,s1,b0,c0,c5],0x100000018002a002a002a0000028002800),
([D5,c8,c6,a0,e9,c0,c5],0x10000001e000000000000000),
([e8,c8,c6,a0,e9,c0,c5],0x10000001e000000000000000),
([c7,c8,c6,f3,e9,c0,c5],0x100000000000000000002800),
([c7,c8,f7,a0,e9,c0,c5],0x100000000000000000002800),
([d9,c8,c6,a0,e9,c0,c5],0x1000000200000000000002800),
([o0,c8,c6,a0,e9,c0,c5],0x100000000000000000002800),
([c7,c8,c6,a0,e9,c0,c5],0x100000000000000000002800),
([e8,c8,i0,a0,b0,c0,c5],0x100000000000038000000000),
([e8,c8,c6,f3,b0,c0,c5],0x1000000000000000000000),
([e8,c8,f7,a0,b0,c0,c5],0x10000001e000000000000000),
([c7,c8,c6,y7,b0,c0,c5],0x10000000000001a890000028002800),
([d9,c8,c6,n7,b0,c0,c5],0x10000018d0000000004e00028002800),
([c7,c8,c6,a0,T7,c0,c5],0x1000000000000000000000),
([c7,c8,A5,a0,b0,c0,c5],0x1000000000000380000028002800),
([c7,c8,A7,a0,b0,c0,c5],0x10001939003901a900000049a049a000028002800),
([d9,c8,i0,a0,b0,c0,c5],0x10001950000000003800000280000),
([A2,c8,i0,a0,b0,c0,c5],0x1000000000000000000000),
([c7,c8,i0,a0,b0,c0,c5],0x1000000000000000000000),
([c7,c8,f7,f3,b0,c0,c5],0x100000000000000000002800),
([d9,c8,c6,f3,b0,c0,c5],0x1000000200000000000002800),
([o0,c8,c6,f3,b0,c0,c5],0x100000000000000000002b900),
([c7,c8,c6,f3,b0,c0,c5],0x100000000000000000002800),
([c7,c8,D3,a0,b0,c0,c5],0x1000000000000380000028002800),
([d9,c8,p5,a0,b0,c0,c5],0x1000000000000004e00028002800),
([d9,c8,f7,a0,b0,c0,c5],0x1000000200000000000002800),
([o0,c8,f7,a0,b0,c0,c5],0x100000000000000000002800),
([c7,c8,f7,a0,b0,c0,c5],0x100000000000000000002800),
([c7,c8,a3W,a0,b0,c0,c5],0x1000000000000000000000),
([d6,e0,E0,a0,b0,c0,c5],0x10003be19000003800000000000001d),
([c7,c9,n5,a0,d2,c0,c5],0x1000004050004f04f00000004f004f00),
([c7,c9,G3,a0,b0,c0,c5],0x100002f00038001c0038038003801e8038029038029029038),
([g5,c9,n5,a0,b0,c0,c5],0x100000406a0038002900000000000),
([d6,c9,n5,a0,b0,c0,c5],0x100000406a0038002900000000000),
([c7,c9,a3y,a0,b0,c0,c5],0x10001c0044ca01c0038038038000000029002900),
([d9,c9,n5,a0,b0,c0,c5],0x100000404e0038002900000000000),
([c8,c6,a0,g7,b0,c0,c5],0x100004a0001003e03e03e0001a03e04c804c80000),
([c8,c9,a0,i6,b0,c0,c5],0x10000403a4010103a4010006f004ee04ee05aa02d5aa003a03a038),
([c8,e0,a0,f2,b0,c0,c5],0x10002b000000003030300000000),
([c8,c6,d1,f2,b0,c0,c5],0x106e00000000004c0002cb002a902a90000),
([c8,c9,a0,f2,b0,c0,c5],0x10000590590010401000006d590302ed02ed0002ed0),
([c8,c6,a0,m8,b0,c0,c5],0x106e0039003903900000490490049004bf04bf0000),
([c8,e5,a0,f2,b0,c0,c5],0x106e0000000030000059002ed02ed0000),
([c8,c6,a0,o5,b0,c0,c5],0x102805001a5000100003e03e03e03e03e079a079a0000),
([c8,c6,a0,y0,b0,c0,c5],0x1002800189003e028000003e03e0280079e079e0000),
([c8,c6,a0,G1,b0,c0,c5],0x10201a01a0001a0001a0004901a0001a01a01a000),
([c8,c6,a0,y1,b0,c0,c5],0x1028028019018900280280000004c0280049804980000),
([c8,k9,a0,i5,b0,c0,c5],0x10028004de00028000003000000000),
([c8,c9,a0,i5,b0,c0,c5],0x1005006d2fb0001000003890003079807980000),
([c8,c6,d8,i5,b0,c0,c5],0x10280280192b00028001801000490028049079907990000),
([c7,c6,a0,e4,b0,d3,c5],0x10020001d001c800001c800001c803c03c003c03c0),
([c7,c6,d0,e4,b0,c0,c5],0x1001c01c0001c02f000605a001c005be05805801c0580580),
([c7,c9,a0,e4,b0,c0,c5],0x1001c01c0001c02f001c01e805a0007029e02902901c0290290),
([c7,c6,a0,o6,b0,c0,c5],0x10020000607b0005cf02dd00007b03c03c003c03c0),
([d6,c6,a0,e4,b0,c0,c5],0x1000000018078007805d00005d05d05d05d000),
([e8,c6,a0,e4,b0,c0,c5],0x1001c01c00002f001c005d001c005d05d0001a005d),
([d9,c6,a0,e4,b0,c0,c5],0x10202020200203903df003df05d05d05d05d05d0005d05d005d),
([c7,c6,a0,d4,b0,f9,c5],0x100500000000003000000000),
([c7,c6,d0,d4,d2,c0,c5],0x10200207c07c07c000500078a018a00007c07c007c0),
([c7,c6,d0,f4,b0,c0,c5],0x10201c01c00201f001ae006005bf01c00005801c00580),
([d6,c6,d0,d4,b0,c0,c5],0x1006a00000000018f006a0580018f006a000),
([d9,c6,d0,d4,b0,c0,c5],0x10204e04e0058000000018f04e0000018f00018f),
([c7,c9,a0,d4,d2,c0,c5],0x10200204f04f04f0404050001fe02e18a04f04004f04f04f04f0),
([d6,e0,a0,d4,b0,c0,c5],0x10003be00000000303030000000018b),
([c7,c6,a0,d4,f6,c0,c5],0x100500000000003000000000),
([c7,c9,a0,f4,b0,c0,c5],0x10201c01c00201c02ea01ae01c02ea001fe007404002901c0290290),
([g5,c9,a0,d4,b0,c0,c5],0x1006a0029000102d406a000002902d02e0002902e0),
([d6,c9,a0,d4,b0,c0,c5],0x1006a0029000103406a00000290302e0029002e029),
([d9,c9,a0,d4,b0,c0,c5],0x10204e04e0290290290403404e0005a002903002e02e02902e02e),
([d6,c6,a0,f4,b0,c0,c5],0x10018a06a002dd06a0000019a019a0019a0019a019a019a000),
([e8,c6,a0,f4,b0,c0,c5],0x10201c01c00201c03a90401c03a90019a01c019a0019a019a0019a0019a),
([d9,c6,a0,f4,b0,c0,c5],0x102050200204e00000019a00000019a00019a),
([d6,e5,a0,d4,b0,c0,c5],0x100000019800000000198002e002e000198),
([c7,c6,a0,d4,e9,c0,c5],0x100200001ac000000000001ac0001ac0),
([c7,c6,a0,s9,b0,c0,c5],0x1002001d01d00000298000000068000680),
([c7,c6,f3,r0,b0,c0,c5],0x1002000019e0000000000019e00019e0),
([c7,i0,a0,d4,b0,c0,c5],0x100500000000003000000000),
([c7,c6,f3,d4,b0,c0,c5],0x1002000019e0000000000019e00019e0),
([c7,f7,a0,d4,b0,c0,c5],0x100200007f000000000007f0007f0),
([c6,a0,f2,d4,b0,c0,c5],0x10001d900000000000002e02e02e001d02e),
([c6,a0,q1,d4,b0,c0,c5],0x1001a00000001d00001a000001a002e0),
([c6,a0,i5,d4,b0,c0,c5],0x1005000001d00000000002e02e002e0),
([c7,c8,a0,y2,b0,c0,c5],0x1029e070700707001070705ed05ed07070005ec070705ec0),
([c8,c6,a0,p6,b0,c0,c5],0x1000000010010107a0001a07a04cc04cc0000),
([c8,c6,a0,q7,b0,c0,c5],0x100001a0002819d01e01e01e000007a05c905c90000),
([c8,c6,a0,b0,A3,c0,c5],0x102801890028007a0000000280007a807a80000),
([c7,c9,d0,a0,d5,c0,c5],0x101e060010060100007199070071071001a0601a01a0),
([e8,c6,d0,a0,d5,c0,c5],0x101e0000060100001bb01bb00031bb001a000580),
([c7,c6,a0,b0,e7,d3,c5],0x10006020001c800001900003eb1903c03c03c003c0),
([c7,c6,a0,b0,q8,c0,c5],0x100002005db018c00001900003eb1903c03c03c003c0),
([c7,c9,a0,b0,e7,c0,c5],0x10000060602f000070705e0070029029060290),
([d6,c6,a0,b0,e7,c0,c5],0x1000000018018018001aa00001aa01aa0001aa00),
([e8,c6,a0,b0,e7,c0,c5],0x100000002f0000000601aa01aa01a01a001a01aa),
([d9,c6,a0,b0,e7,c0,c5],0x10190190000001a90190000001aa00001aa001aa),
([c7,c6,a0,b0,J9,c0,c5],0x10006000000000000005d90000),
([c7,c6,a0,b0,d5,f9,c5],0x100005000000003000003ce0000),
([c7,c9,a0,b0,e3,c0,c5],0x102002028d06028d05005060707070070029029060290),
([d6,c6,a0,b0,e3,c0,c5],0x10003d18c01ab03d01ab04b004b006c06c06c0006c06c06c06c00),
([e8,c6,a0,b0,e3,c0,c5],0x1020020606060500506006c06c06006c01a06c001a06c),
([A4,c6,a0,b0,e3,c0,c5],0x102002038b02038b0500505006c06c00006c0038b006c),
([d9,c6,a0,b0,e3,c0,c5],0x10200203e80203e80500505006c06c00006c01d06c006c),
([c7,c9,a0,d2,i4,c0,c5],0x102028d000005004f050004f01df01fe004f04f004f0),
([k6,c6,a0,b0,i4,c0,c5],0x102038b0000000000004e0000000),
([d6,e0,a0,b0,d5,c0,c5],0x100003d02c3d00000003002c000000018b),
([c7,c6,a0,b0,K0,c0,c5],0x10060050000000039e000004ec0000),
([c7,c6,a0,f6,A8,c0,c5],0x100005000000003000005b80000),
([c7,c9,a0,d2,d5,c0,c5],0x102028d0000050060500003f07004f06004f0),
([g5,c9,a0,b0,d5,c0,c5],0x1000000010000700002d000000),
([d6,c9,a0,b0,d5,c0,c5],0x1000000010000700007000000),
([d9,c9,a0,b0,d5,c0,c5],0x1020000005000000002d000000),
([d6,e5,a0,b0,d5,c0,c5],0x1001980000018018019800001980003f0019803f00198),
([c7,c6,a0,f6,d5,c0,c5],0x100005000000003000005b80000),
([c7,c6,a0,b0,s0,c0,c5],0x1006806000299019d01e01e01e000000068000680),
([c7,c6,a0,e9,q0,c0,c5],0x1001ac0000019d01e01ac01e0001ac00001ac01ac001ac0),
([c7,c6,a0,e9,d5,c0,c5],0x1001ac0000019d01e01ac01e0001ac00001ac01ac001ac0),
([c7,i0,a0,b0,d5,c0,c5],0x100005000000003000004d90000),
([c7,c6,f3,b0,d5,c0,c5],0x10019e00000180019e000019e000019e019e0019e0),
([c7,f7,a0,b0,d5,c0,c5],0x1007f0000019d01e07f01e0007f00007f07f007f0),
([c6,a0,f2,b0,d5,c0,c5],0x100000000000000003f00001d0),
([c6,a0,i5,b0,d5,c0,c5],0x105f00050001d0000000003f03f003f03f0),
([c7,c8,c6,b0,y6,c0,c5],0x1000000000000000000000),
([c7,c6,a0,b0,t0,c0,c5],0x101e0060000000030300303000000),
([c7,c6,a0,b0,w8,c0,c5],0x104d06004ed00000003030030000000),
([c8,c9,a0,b0,c0,i8,c5],0x1019be000000000004ac00019f05df05df05df000),
([c8,c6,a0,b0,c0,j7,c5],0x1003b03b0019199e01904b04b004b03b03b003b03b039b039b039b02cd02cd03b),
([c8,e0,a0,b0,c0,f5,c5],0x10590190005902a19010590180100590303003d805903d803800),
([c8,c9,a0,b0,c0,f5,c5],0x10590000001059001006d5900019f03d805903d8000),
([c8,e5,a0,b0,c0,f5,c5],0x100000001800002a0000000000),
([c6,a0,d4,b0,c0,f5,c5],0x101d80000001c901d801c901c90101d801801002e01c90001c902e),
([c6,a0,b0,d5,c0,f5,c5],0x101fb0001c901c91fb000000101fb01801c90103f01c9001c9003f),
([c8,c6,a0,b0,c0,D0,c5],0x1003b03b01a01a01a0505001a003b001a03b01a01a01a01a01a03b),
([c6,a0,d4,b0,c0,s6,c5],0x101a0001a01d004dd01a001a02b0001a002e02e1a001a002e),
([c8,c6,a0,b0,d3,h9,c5],0x1000028000001e0002803b0004df04df04df000),
([c8,c9,a0,b0,c0,h9,c5],0x106d2fb000000401e01e01e00000405c805c805c8000),
([c8,k3,a0,b0,c0,h9,c5],0x1029f0280000000000000003de0000),
([c6,a0,d4,b0,c0,h9,c5],0x101d00020000006800000002e0000),
([c6,a0,b0,d5,c0,h9,c5],0x10680006806800000019d01e01e06801e003f0068003f),
([c7,c8,c6,d1,b0,g8,c5],0x100000000000000000005fc00),
([c7,c8,c6,a0,b0,o8,c5],0x100000000000000000005fe00),
([c7,c6,a0,e4,b0,g0,c5],0x100001e0000007aa030030303000000),
([c7,c8,a0,b0,c0,y3,c5],0x1070070701b007bd070007070707000705f90705f90),
([c7,c6,d4,b0,c0,k8,c5],0x10000200001bf00030000000000),
([c8,c6,a0,b0,c0,S4,c5],0x1018900000000000000000000),
([d6,c8,a0,b0,c0,c5,C7],0x1000000192b01b00303000303030000030),
([g5,c8,a0,b0,c0,c5,r8],0x100001b007000419c0700070707000000),
([d6,c8,a0,b0,c0,c5,r8],0x100001b00700019c070007070000000),
([d6,c8,a0,b0,c0,c5,x7],0x1001b000000002fa0002a000002a000),
([c7,c8,e5,c6,a0,d2,b0,d3],0x10000000000000000000000000000),
([c7,c8,c6,d1,a0,d2,b0,d3],0x100000000028b00040000000000000000),
([c7,c8,c6,a0,d7,d2,b0,d3],0x10000000000000000000000000000),
([c7,c8,c9,c6,a0,d2,d3,c0],0x100004000000000000000000000000),
([c7,c8,c6,d0,a0,d2,d3,c0],0x1001e060000000000000000000000000),
([d9,c8,c6,d8,a0,b0,d3,c0],0x100003901ee0039000001eb0001eb05cc05cc00390390003aa01eb01eb03aa01eb0),
([c7,c8,c6,a0,d7,d2,d3,c0],0x1000000000000000049b0000002fc000000),
([c7,c8,c9,a0,d2,b0,d3,c0],0x10000000000000000000000000000),
([d6,c8,c6,a0,d2,b0,d3,c0],0x10000000000000000000000000000),
([k6,c8,c6,a0,d2,b0,d3,c0],0x10002000000000000006ec00020001a200000),
([e8,c8,c6,a0,d2,b0,d3,c0],0x10000000000000000000000000000),
([d9,c8,c6,a0,d2,b0,d3,c0],0x100020000004e90000000019bd00020003ab00000),
([c7,c6,a0,d4,d2,b0,d3,c0],0x1000006000000000000000000002000),
([c7,c6,a0,d2,b0,i4,d3,c0],0x100000000600000000000000000000),
([c7,c6,a0,d2,b0,d5,d3,c0],0x10000000000000000000000000000),
([c7,c8,c6,a0,b0,w6,d3,c0],0x100000000000000000000000020000),
([c7,c8,a0,d2,b0,d3,c0,p9],0x100000000070000000000000000000),
([c7,c8,j1,c6,a0,b0,c0,f8],0x10000000000300000030003000000000),
([c7,c8,c6,a0,d2,b0,c0,f8],0x10018d000000000000007d8000000000000),
([c7,c8,e0,c6,a0,b0,c0,j5],0x100002b000390702c0702b02a02c0002c02c02c01dc001dc02a02c02c02c02a02c0),
([c7,c8,a48,c6,a0,b0,c0,j5],0x100000000003900002b001dd0002e9000000000),
([c7,c8,j1,c6,a0,b0,c0,j5],0x100000000003900002b001dd0002e9000000000),
([c7,c8,c6,d1,a0,b0,c0,j5],0x100002b0001ee000000002a000001c0000001a00),
([c7,c8,c6,K5,a0,b0,c0,j5],0x100002b02b01f002b01f00001f02b072b01f01f01f05c05c00501f01f01f01f02b0),
([c7,c8,c6,d8,a0,b0,c0,j5],0x100002b02b01f01f02b01f00001f02b072b01f01f01f05c05c00501f01f01f01f02b0),
([c7,c8,c6,a0,d2,b0,d3,n6],0x10000000001e0000000000000000000),
([c7,c8,c6,a0,b0,d3,c0,j5],0x100000000000007000000000001a0000),
([c7,c8,c6,a0,d2,d3,c0,F9],0x100000000000000000000000002000),
([c7,c8,c9,d0,a0,d7,c0,c5],0x100002f0000000003e0700001c01c000000000),
([e8,c8,c6,d0,a0,d7,c0,c5],0x100002f0000000000000001c00039c001bd001ad039c0),
([c7,c8,c9,c6,a0,j0,c0,c5],0x10000000000300000030003000000000),
([c7,c8,U1,c6,g9,b0,c0,c5],0x1000000001fd02c000000002c02c0001c0002c0001a0),
([c7,c8,e0,c6,g9,b0,c0,c5],0x1000000001fd02c000000002c02c0001c0002c0001a0),
([c7,c8,j1,c6,g9,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d0,d1,b0,d3,c5],0x10000000000000000000000000000),
([c7,c8,c6,h8,a0,b0,d3,c5],0x10000000000000000000000000000),
([c7,c8,c9,d1,a0,b0,d3,c5],0x100400400000000000000000040000040),
([c7,c8,c6,d1,d8,b0,d3,c5],0x1000006e00000003ee0400007cd000000040000),
([d6,c8,c6,d1,a0,b0,d3,c5],0x1000002ec000000029c04000078c000000029c0000),
([e8,c8,c6,d1,a0,b0,d3,c5],0x10000400000000000000000029c0000029c0),
([d9,c8,c6,d1,a0,b0,d3,c5],0x1000002ec000000029c04000079f000000029c002800),
([c7,c8,c6,f3,a0,b0,d3,c5],0x1000000000000000000000000028000),
([c7,c8,c6,d0,d1,d2,c0,c5],0x10000006b0000000000019dc06b07c000006b0000),
([c7,c8,c9,d0,d1,b0,c0,c5],0x100000000000000000001c000000000),
([c7,c8,c6,d0,l7,b0,c0,c5],0x1000000000000000000058000000000),
([c7,c8,c6,k1,d1,b0,c0,c5],0x10000000000000000000000000000),
([d6,c8,c6,d0,d1,b0,c0,c5],0x1000000000000000005be0058000003da002cb00),
([e8,c8,c6,d0,d1,b0,c0,c5],0x1006b00000000000000000580003da0001a003da0),
([d9,c8,c6,d0,d1,b0,c0,c5],0x10000000000000000019af0058000003da0000),
([c7,c8,c6,d0,a0,b0,y4,c5],0x1000000000000000000000000002800),
([c7,c8,c6,d0,a0,b0,f9,c5],0x10000000000000000000000000000),
([c7,c8,c6,d1,a0,b0,f9,c5],0x10000000000000000000000000000),
([c7,c8,c6,d8,a0,b0,f9,c5],0x10000000000000003000000000028000),
([c7,c8,c6,h8,a0,d2,c0,c5],0x10000000000000000019db03d00000040000),
([c7,c8,c9,k1,a0,d2,c0,c5],0x100000010000000007906fd000504f0000001fc00),
([c7,c8,c9,d0,a0,d2,c0,c5],0x100005005004000003e070060601c01c01c01c0501a0501a01a00),
([c7,c8,c6,d0,d8,d2,c0,c5],0x1000000600000000004cf04cf0507c0000050000),
([d6,c8,c6,d0,a0,d2,c0,c5],0x10000003fc0000000000078a00000002b80000),
([k6,c8,c6,d0,a0,d2,c0,c5],0x100050506b05004000000007cc07cc050505000002b80502b802b8),
([e8,c8,c6,d0,a0,d2,c0,c5],0x10000506b050040000000060601c01c01c0038801a038801a038802b802b8),
([d9,c8,c6,d0,a0,d2,c0,c5],0x104e90000050000000000019b905000000388002800),
([d6,c8,g4,d0,a0,b0,c0,c5],0x10000002c000000000001af0100000103e0001bd0),
([d6,c8,e0,d0,a0,b0,c0,c5],0x1000000002a0000000001af00000010005901bd0),
([c7,c8,c9,h8,a0,b0,c0,c5],0x100400400000000000000002900400006d040),
([c7,c8,c6,h8,d8,b0,c0,c5],0x100000000000004000019da02f00000040000),
([c7,c8,c6,a3K,a0,b0,c0,c5],0x10000000000000001b0000000000000),
([d6,c8,c6,h8,a0,b0,c0,c5],0x1000000000000040000199f03d000001904dc005900),
([e8,c8,c6,h8,a0,b0,c0,c5],0x10040040000000000000000004dc000018904dc0),
([d9,c8,c6,h8,a0,b0,c0,c5],0x100000000000004000019ae03d0000004dc002800),
([c7,c8,c6,h8,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d0,a0,f6,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,d0,d8,b0,c0,c5],0x100502f0001f0040000007001f01f01f05c05c05c0501f01f01f01f010),
([c7,c8,c9,k1,a0,b0,c0,c5],0x10000001f0000000001b01f0005c0290000006d00),
([g5,c8,c9,d0,a0,b0,c0,c5],0x1000010000400070003e703e00006a06a06a000010100),
([d6,c8,c9,d0,a0,b0,c0,c5],0x10001cd01000040000007000006a06a06a001001059100),
([d9,c8,c9,d0,a0,b0,c0,c5],0x1005005000040000002ce000004e04e04e001e00000),
([d6,c8,c6,d0,d8,b0,c0,c5],0x10000000000000100005bf010580000102ff0000),
([e8,c8,c6,d0,d8,b0,c0,c5],0x100502f0001f004000001f02ff001f01f01f05c05c002ff01f001a03dd02ff02ff),
([d9,c8,c6,d0,d8,b0,c0,c5],0x100000000000005000019b805058000002ff002800),
([d6,c8,e5,d0,a0,b0,c0,c5],0x1000000000000000001af00019800003e005901bd0),
([c7,c8,c6,A6,a0,e9,c0,c5],0x100000000000001e00001a9801e001ac00001e0028f00),
([c7,c8,c6,d0,a0,e9,c0,c5],0x100000000000001e000019df01e001ac00001e0028f00),
([d6,c8,c6,k1,a0,b0,c0,c5],0x10000000000000001b000000000005900),
([k6,c8,c6,k1,a0,b0,c0,c5],0x10000000000000001b01a8b000500000001a800),
([e8,c8,c6,k1,a0,b0,c0,c5],0x10000000000000001b01f0005c000000018900),
([d9,c8,c6,k1,a0,b0,c0,c5],0x10000000000000001b0000000000018900),
([c7,c8,c6,k1,a0,b0,c0,c5],0x10000000000000001b0000000000000),
([c7,c8,c6,A6,f3,b0,c0,c5],0x10000000000000000000019e0000002b900),
([c7,c8,c6,d0,f3,b0,c0,c5],0x1000000000000000000058019e0000002b900),
([c7,c8,A5,d0,a0,b0,c0,c5],0x1000000000000000000000000002800),
([c7,c8,i0,d0,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,A6,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,f7,d0,a0,b0,c0,c5],0x100000000000001e000019de01e007f00001e0029f00),
([c7,c8,c6,K2,a0,b0,n8,c5],0x1000000000000000000001c0000001a00),
([c7,c8,c6,d1,a0,b0,n8,c5],0x1000000000000000000001c0000001a00),
([c7,c8,c6,d8,a0,b0,n8,c5],0x10000000000000007001f01f001c0000001a00),
([c7,c8,c9,d1,a0,d2,c0,c5],0x1040004000400400004c00707bc07bc00404f4040405ea0405ea01fc5ea040),
([c7,c8,c9,d8,a0,d2,c0,c5],0x1000004050040600000003ca03ca050404f40005ee005ee01fc5ee00),
([c7,c8,c6,n7,a0,d2,c0,c5],0x10000018d05000500000000601c01c0000001a000),
([d6,c8,j3,d1,a0,b0,c0,c5],0x1000002a00000000000078018000001804c0001ca0),
([d6,c8,e0,d1,a0,b0,c0,c5],0x10000000002c0000000078000000180005901ca0),
([c7,c8,c6,d1,g9,b0,c0,c5],0x1000000000000000000001c0000001a00),
([d6,c8,e0,d8,a0,b0,c0,c5],0x1000000002a02c0000001b0018800000010005901be0),
([c7,c8,c6,K5,g9,b0,c0,c5],0x100000000000001f007001f01f001c00001f001a00),
([c7,c8,c6,d1,a0,s2,c0,c5],0x1000004d00000000400003cb04d0000004002800),
([c7,c8,c6,d1,a0,f6,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,d1,d8,b0,c0,c5],0x104040000000400000007bb07bb02f0404040405e90405e905e9040),
([c7,c8,c9,l7,a0,b0,c0,c5],0x100400000000000007000002900400006d00),
([g5,c8,c9,d1,a0,b0,c0,c5],0x10404004000004004040040407ae07ae00402940404c04c00404004c),
([d6,c8,c9,d1,a0,b0,c0,c5],0x1040400400000400000007807800402940404c002c804059402c80),
([e8,c8,c9,d1,a0,b0,c0,c5],0x1004004000000000000000029004c00001a02c80),
([d9,c8,c9,d1,a0,b0,c0,c5],0x1040400400040040000002ce079c079c004029404001e04c00404c0),
([c7,c8,C3,d1,a0,b0,c0,c5],0x10000400000000000000001c00400001a040),
([c7,c8,k0,d1,a0,b0,c0,c5],0x10000000000000000000000000000),
([d6,c8,c6,d1,d8,b0,c0,c5],0x100000000000004000078b018000001802df02cb000),
([e8,c8,c6,d1,d8,b0,c0,c5],0x1040000000040000402df0078e078e02f0404002df02b000402df02df),
([d9,c8,c6,d1,d8,b0,c0,c5],0x10390000000000004000019ba00000002df002800),
([d6,c8,e5,d1,a0,b0,c0,c5],0x100000000000000000018001980000005901ca0),
([c7,c8,c6,d1,a0,e9,c0,c5],0x100000000000001e000001e001ac00000028f00),
([c7,c8,c6,K2,n7,b0,c0,c5],0x1000000000000000000001c0000001a00),
([c7,c8,c6,d1,n7,b0,c0,c5],0x1000000000000000000001c0000001a00),
([d6,c8,c6,l7,a0,b0,c0,c5],0x10000000000000001b000000000005900),
([e8,c8,c6,l7,a0,b0,c0,c5],0x10000000000000001b000000078d00001a00),
([d9,c8,c6,l7,a0,b0,c0,c5],0x100000000000004001b006dc0500000078d0018900),
([c7,c8,c6,l7,a0,b0,c0,c5],0x10000000000000001b0000000000000),
([c7,c8,p8,d1,a0,b0,c0,c5],0x100002b00000000000000001c0000001a00),
([c7,c8,c6,d1,f3,b0,c0,c5],0x1000000000000000000000000002800),
([c7,c8,c6,K2,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,A7,d1,a0,b0,c0,c5],0x10000039000000004000049a01a90000004002800),
([c7,c8,i0,d1,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,p5,d1,a0,b0,c0,c5],0x1000000000000000000001c0000001a00),
([c7,c8,f7,d1,a0,b0,c0,c5],0x100000000000001e000001e007f00000029f00),
([c7,c8,c6,d1,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d8,a0,f6,c0,c5],0x10000000000000003000000000028000),
([c7,c8,c9,T1,a0,b0,c0,c5],0x100400100000000000000002900400006d070),
([g5,c8,c9,d8,a0,b0,c0,c5],0x100000401000000000710019bf010102910000010100),
([d6,c8,c9,d8,a0,b0,c0,c5],0x100000401000000000700188010102910001001059100),
([e8,c8,c9,d8,a0,b0,c0,c5],0x100000401f00000000071001f01f05c05c0001f001f01f00),
([d9,c8,c9,d8,a0,b0,c0,c5],0x10000040500400000000019ac05040294000400102be00),
([c7,c8,c9,l4,a0,b0,c0,c5],0x100000410700407000700707007070102910004ad004ad06d4ad00),
([c7,c8,c9,f3,a0,b0,c0,c5],0x10000000000000000000029000005fa06d00),
([c7,c8,c6,T1,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a3H,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,g9,d8,b0,c0,c5],0x100000000000001f070001f01f01c000001f01a000),
([c7,c8,a3X,d8,a0,b0,c0,c5],0x10000000000000007001f01f001c0000001a00),
([c7,c8,k0,d8,a0,b0,c0,c5],0x100000000000000030000000000000),
([c7,c8,c6,K5,a0,b0,c0,c5],0x100000000000001f001b001f01f0000001f0000),
([d6,c8,c6,g9,a0,b0,c0,c5],0x100000000000000000006a00000005900),
([c7,c8,c6,l8,a0,b0,c0,c5],0x100000000000000000000000007df000),
([d9,c8,c6,g9,a0,b0,c0,c5],0x100000000000000000004e00000002800),
([d6,c8,e5,d8,a0,b0,c0,c5],0x10000000000000002a0018801800198000180005901be0),
([c7,c8,c6,d8,a0,e9,c0,c5],0x10000000000000002a0019fe019d001ac00000028f00),
([c7,c8,c6,f3,a0,e9,c0,c5],0x10000000000000000001e001ac0000028028f00),
([c7,c8,c6,d8,n7,b0,c0,c5],0x10000000000000007001f01f001c0000001a00),
([c7,c8,p8,d8,a0,b0,c0,c5],0x1000002b01f0000000007001f01f05c05c0001f001f01f00),
([c7,c8,c6,d8,f3,b0,c0,c5],0x10000000000000002a0019e9018000000002800),
([c7,c8,i0,d8,a0,b0,c0,c5],0x10000000000000003000000000028000),
([c7,c8,p5,d8,a0,b0,c0,c5],0x10000000000000007001f01f001c0000001a00),
([c7,c8,f7,d8,a0,b0,c0,c5],0x10000000000000002a0019fd019d007f00000029f00),
([c7,c8,c6,d8,a0,b0,c0,c5],0x10000000000000001b0000000000000),
([d6,c8,c6,n7,a0,b0,c0,c5],0x1000004a000000000000006a000010005900),
([d6,c8,c6,f3,a0,b0,c0,c5],0x100000000000000000018000000005900),
([c7,c8,c6,l4,a0,b0,c0,c5],0x1000001070000001fd00701b00707000000028000),
([c7,c8,c6,s1,a0,b0,c0,c5],0x1000000180000001fd002a01b002a018000000028000),
([e8,c8,c6,f3,a0,b0,c0,c5],0x1000000000000000000000000001a00),
([c7,c8,c6,y7,a0,b0,c0,c5],0x1000000000000000000000000028000),
([d9,c8,c6,n7,a0,b0,c0,c5],0x10000018d000000000000004e0000002802800),
([c7,c8,f7,f3,a0,b0,c0,c5],0x10000000000000000001e007f0000028029f00),
([d9,c8,c6,f3,a0,b0,c0,c5],0x100000020000000000004d00000002802800),
([o0,c8,c6,f3,a0,b0,c0,c5],0x10000000000000000001e00000002802ba00),
([c7,c8,c6,f3,a0,b0,c0,c5],0x1000000000000000000000000028000),
([c7,c9,n5,d1,a0,b0,c0,c5],0x100400400000600400002900000004000029004),
([c7,c9,n5,d8,a0,b0,c0,c5],0x100000405c0000002f02ea01bc01bc0000070001bc001bc01bc00),
([c8,c6,d0,a0,x8,b0,c0,c5],0x1000002ac03e000000000000101bd00006cf010000),
([c8,c6,d1,a0,J6,b0,c0,c5],0x1000000400004c00000000401ca00006d80180000),
([c8,c6,d0,a0,f2,b0,c0,c5],0x10000003e000000000000101bd000000000),
([c8,c6,d8,a0,G0,b0,c0,c5],0x1000002bd01000000010000010003db006ce010000),
([c8,c6,d1,a0,f2,b0,c0,c5],0x1000000000000000000401ca000000000),
([c8,c6,d8,a0,f2,b0,c0,c5],0x10000001000000000000101be001b0000000),
([c8,c6,d0,a0,y0,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,d1,a0,S1,b0,c0,c5],0x100004000400004000000004c004c0000000),
([c8,c6,d8,a0,S2,b0,c0,c5],0x10000001be0000000000001f00049001f01f0000),
([c8,c6,d1,a0,q1,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,d8,a0,q1,b0,c0,c5],0x10000001be0000000000001f0001b0000000),
([c8,c6,d1,a0,y1,b0,c0,c5],0x1000000400000000000040000049801a90000),
([c8,c6,d0,a0,i5,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,d1,a0,i5,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,d8,a0,i5,b0,c0,c5],0x1000000100000000000010001b0000000),
([c8,c6,a0,o5,i5,b0,c0,c5],0x100280049f00028000028000000003e000000000),
([c8,c6,a0,S3,i5,b0,c0,c5],0x10000000000000000000000000000),
([c7,c6,d0,a0,T3,b0,c0,c5],0x1003d900001ce02f0001ce00001ce00000001903d9000001d03d9),
([c7,c6,h8,a0,F5,b0,c0,c5],0x10000000000000000000000000001d0),
([c7,g4,c6,a0,l5,b0,c0,c5],0x1000001900000001af01dc000000000001dc00001d),
([c7,c6,d0,a0,l5,d2,c0,c5],0x1000003d907c000502bf00050000000000050000),
([c7,c6,d0,d1,l5,b0,c0,c5],0x10000000006060000060000000000000),
([c7,c6,d0,a0,a3J,b0,c0,c5],0x10000000001f01ce004a001ce00001c0000001c0001d0),
([c7,c6,k1,a0,T4,b0,c0,c5],0x10000000000000000000001df0000001d0),
([c7,c6,h8,a0,l5,b0,c0,c5],0x10000000000000000000000000001d0),
([c7,c6,d0,d8,l5,b0,c0,c5],0x1000002f03ef000060000060005c0000005c0000),
([d6,c6,d0,a0,l5,b0,c0,c5],0x1000003d90000058000000006a00000100000),
([c7,c6,k1,a0,l5,b0,c0,c5],0x10000000000000000000001af0000001d0),
([d9,c6,d0,a0,l5,b0,c0,c5],0x1000003d9000005ca000000004e0000000000),
([c7,c6,d1,a0,j2,b0,d3,c5],0x10000000000000000000000000000),
([c7,e5,c6,a0,d4,b0,d3,c5],0x1000000000000000002e00000000000),
([c7,c6,d1,a0,d4,b0,d3,c5],0x10000000000000000000000000000),
([c7,e0,c6,a0,e4,b0,c0,c5],0x101c80007b002c01803007803905d005d003037800780005d018b05d018b018b05d018b),
([c7,G2,c6,a0,e4,b0,c0,c5],0x10000000030003900005d039000078005d0000001d),
([c7,c9,c6,a0,e4,b0,c0,c5],0x10000006003001e805a00005d05a00070005d0000005d),
([c7,e5,c6,a0,e4,b0,c0,c5],0x10000000030003905d0005d07e000078005d0000001d),
([c7,j1,c6,a0,e4,b0,c0,c5],0x101c8005a02dd001dd00305a005d03905a0390390003900005d01b905d01b901b905d05d),
([c7,c6,d0,a0,e4,b0,c0,c5],0x1000000602f0001ce01800060000005be05d000005801d0),
([c7,c6,d8,a0,T8,b0,c0,c5],0x10002f04eb001f01801802f0001801801cc00002f001801df1803905b02f05b05b05b018),
([c7,c6,d8,a0,e4,b0,c0,c5],0x101c8002f07b001f01807ab02f07ab0018018000002f001805d1803905b02f05b05b05b018),
([c7,j3,c6,a0,j2,b0,c0,c5],0x1000007804ce007e000048f040000000000048f00001d),
([c7,c6,d0,d1,j2,b0,c0,c5],0x10000000001c0000001c000000000005800),
([c7,c6,h8,a0,j2,b0,c0,c5],0x10000000000000000000000000001d0),
([c7,c6,d1,a0,a3P,b0,c0,c5],0x1000000000000001cb00000000000001d0),
([c7,c6,l7,a0,a3R,b0,c0,c5],0x100000000000001c000000001df0000001d0),
([c7,c9,d1,a0,j2,b0,c0,c5],0x100400000400004001c00000000404000002904),
([c7,c6,d1,d8,j2,b0,c0,c5],0x1000003ac01da000000000000400000040000),
([d6,c6,d1,a0,j2,b0,c0,c5],0x1000007800000000000004000001800000),
([e8,c6,d1,a0,j2,b0,c0,c5],0x10000000400004000000000048f0000000),
([c7,c6,l7,a0,j2,b0,c0,c5],0x100000000000001c0000000048f0000001d0),
([d9,c6,d1,a0,j2,b0,c0,c5],0x1000003df000000004e0000040000000000),
([c7,g4,c6,d0,d4,b0,c0,c5],0x10000002c00000018f01dc0000000000018f000058),
([c7,e0,c6,d0,d4,b0,c0,c5],0x10000002c007e000018f01dc00000006000018f000058),
([c7,e5,c6,d0,d4,b0,c0,c5],0x1000000000000000000000000000058),
([c7,j1,c6,d0,d4,b0,c0,c5],0x1000005a01dd00000002e9000002e900000018f000018f),
([c7,c6,h8,d0,d4,b0,c0,c5],0x1000000000000000000000000000580),
([c7,c6,k1,d0,d4,b0,c0,c5],0x1000002f01f0000000000005c00018f0005c000580),
([c7,c9,c6,a0,d4,d2,c0,c5],0x100004f004f00000029d029d04f029d00029d000004f0004f00),
([c7,g4,c9,a0,d4,b0,c0,c5],0x10000002fd00101dc000389000000000002fd0002fd0029),
([c7,e0,c9,a0,d4,b0,c0,c5],0x10000004a800301dc0002b000000000004a800030029),
([c7,h7,c9,a0,d4,b0,c0,c5],0x100000000000000000002900000000029),
([c7,v9,c9,a0,d4,b0,c0,c5],0x1000005a038a0002e900000000002903a00038a00038a002e),
([c7,e0,c6,a0,f4,b0,c0,c5],0x1007b0007b02c003000019a00000301f05e0000000001d),
([c7,a3r,c6,a0,f4,b0,c0,c5],0x1005000000000000000201f0000000000),
([c7,c9,c6,a0,f4,b0,c0,c5],0x1001c00000001c00019a019a019a019a001fe007000029000290019a),
([c7,e5,c6,a0,f4,b0,c0,c5],0x100000000000019a0000001f00000000001d),
([c7,j1,c6,a0,f4,b0,c0,c5],0x103b9018a0002dd01dd0000019a0000005cd0000000000019a),
([c7,e0,c6,d8,k2,b0,c0,c5],0x1000001802fe0018000029b0000000029b00000000),
([c7,C6,c6,a0,k2,b0,c0,c5],0x100000000000000000000000000001d),
([c7,g4,c6,a0,d4,b0,c0,c5],0x10000002c003000018f0000000000000000),
([c7,e0,c6,d8,d4,b0,c0,c5],0x1000001803007e0000188000000002e00000000),
([c7,j3,c6,a0,d4,b0,c0,c5],0x10000078030030000780000000000000000),
([c7,e0,j1,a0,d4,b0,c0,c5],0x1000003901df0030000390000000000000000),
([c7,C6,c6,a0,d4,b0,c0,c5],0x10000000000000000000000000000),
([c7,c9,e5,a0,d4,b0,c0,c5],0x100000000000000000000060000002902e),
([c7,h7,c6,a0,d4,b0,c0,c5],0x10000000000000000000000000000),
([c7,c9,j1,a0,d4,b0,c0,c5],0x1000005a04ea0002e90000002d0000006004ea0004ea02e0),
([c7,v9,c6,a0,d4,b0,c0,c5],0x10000039038a0002e90000000000000038a00038a00),
([c7,e5,j1,a0,d4,b0,c0,c5],0x1000003901df0000000000000000000002e0),
([c7,F7,c6,a0,d4,b0,c0,c5],0x10000000000000000000000000000),
([c7,f7,c6,a0,d4,b0,c0,c5],0x10000000000000000000000000000),
([c7,c6,d0,a0,d4,d2,c0,c5],0x10000007c000500005000000000005007c00),
([c7,c6,d0,d1,d4,b0,c0,c5],0x100000000060000006000000000005800),
([c7,c6,d0,a0,f4,b0,c0,c5],0x1001c0000001ae01f01ce001ae00600001c0000001c005801d0),
([c7,c6,d0,d8,k2,b0,c0,c5],0x1000002f01f0000000001c0005c003bf00005c005800),
([c7,c6,k1,a0,k2,b0,c0,c5],0x1000001801f0000000000005c00029b0005c0001d0),
([c7,c6,h8,a0,d4,b0,c0,c5],0x10000000000000000000000000000),
([c7,c6,d0,d8,d4,b0,c0,c5],0x1000002f01f00000000060005c0018f00005c005800),
([d6,c6,d0,a0,d4,b0,c0,c5],0x10000000000000000006a00000100001d80),
([c7,c6,k1,a0,d4,b0,c0,c5],0x1000001801f0000000000005c0002e0005c0000),
([d9,c6,d0,a0,d4,b0,c0,c5],0x10000000000000000004e0000000000),
([c7,c6,d1,a0,f4,b0,c0,c5],0x1001ae0000001ae000001f00000400000040001d0),
([c7,c6,d1,d8,k2,b0,c0,c5],0x1000001801da000000000000400000040000),
([c7,c6,l7,a0,k2,b0,c0,c5],0x100000000000001c0000000029b0000001d0),
([c7,c9,d8,a0,k2,b0,c0,c5],0x1004002ea02f01bc00405c02ea0005c0000001bc0010401bc05c001bc01bc01),
([d6,c6,d8,a0,k2,b0,c0,c5],0x10000018000000018000000100018800100000),
([e8,c6,d8,a0,k2,b0,c0,c5],0x100003a902f000405c00005c000005c000329b002b00000),
([d9,c6,d8,a0,k2,b0,c0,c5],0x103900003900000003904e00000400029b0000001d0),
([c7,c9,d1,a0,d4,b0,c0,c5],0x1004004000400000060000000004000002904),
([c7,c6,d1,d8,d4,b0,c0,c5],0x1000003ac01da000000000000400000040000),
([d6,c6,d1,a0,d4,b0,c0,c5],0x1000007800000000000004000001800001d80),
([e8,c6,d1,a0,d4,b0,c0,c5],0x1000040004000000000000000000001a0),
([c7,c6,l7,a0,d4,b0,c0,c5],0x100000000000006000000002e0000000),
([d9,c6,d1,a0,d4,b0,c0,c5],0x1000003df000000000000040000000000),
([c7,c9,d8,a0,d4,b0,c0,c5],0x1004002ea02f01bc00405c00005c0000001bc0070401bc05c001bc0291bc01),
([d6,c6,d8,a0,d4,b0,c0,c5],0x10000018000000000000010002e00100001d80),
([e8,c6,d8,a0,d4,b0,c0,c5],0x100003a902f000405c00005c000005c0003002b00001a0),
([c7,c6,f3,a0,r0,b0,c0,c5],0x10000000000000000000000000019e01d0),
([d9,c6,d8,a0,d4,b0,c0,c5],0x1039000039000000000000040002e0000001d0),
([c7,c6,f3,a0,d4,b0,c0,c5],0x10000000000000000000000000019e00),
([c7,c6,a0,a3p,e4,b0,c0,c5],0x100200001c0000000000000000200001d00),
([c7,c6,a0,o6,e4,b0,c0,c5],0x10000000001c0000001cb000005d0020003c01d00),
([c7,c6,a0,a3s,f4,b0,c0,c5],0x10048000201f00200000000001c0000001c0000),
([c7,c6,a0,o6,f4,b0,c0,c5],0x10020200020001c20000204eb04eb000203eb019a200203c02003c03c02dd),
([c7,c8,c6,a0,a3D,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,a3F,b0,c0,c5],0x10019b05fb000019b0000305dc010100000000000000),
([c7,c8,d8,a0,K3,b0,c0,c5],0x100502f000019b02f01010010710700188018801010101df1049068a049049068a05968a0),
([c7,c8,k1,a0,a3L,b0,c0,c5],0x10000000000002a0000000001df000000590),
([c7,c8,c9,a0,S9,b0,c0,c5],0x1004000000000000000002900040006d000),
([c7,c8,c6,a0,S9,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,a0,a3A,b0,c0,c5],0x10000000000000000000290000006d000),
([c7,c8,c9,a0,v8,d2,c0,c5],0x1029e0000407000000070000701fe04f7040007b90007b900),
([c7,c8,g4,a0,v8,b0,c0,c5],0x1000003a03e003a0000000003a02d0000000019c900),
([c7,c8,c9,a0,T0,b0,c0,c5],0x1029e0000000070000070007070294040007b80007b800),
([c7,c8,h7,a0,v8,b0,c0,c5],0x10000000000000000038070000000000),
([c7,c8,c9,a0,T2,b0,c0,c5],0x100000010001000000003a02d0293a03a0007ba0003a7ba00),
([d9,c8,c9,a0,v8,b0,c0,c5],0x100000400002ce000000003802d0292d02d00040002d00),
([c7,c8,c6,a0,T0,b0,c0,c5],0x103900000000000001b00000000000000),
([c7,c8,e5,a0,v8,b0,c0,c5],0x100000000000000000380690000000000),
([c7,c8,d8,a0,y2,b0,c0,c5],0x1000000490000002f0700005ed0100000010005ec0),
([c7,c9,a0,d4,v8,b0,c0,c5],0x100400403a02e04029e03a07000700000003a002d03a02d02e2d002d02d),
([c7,c8,c6,a0,a3G,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,l7,a0,a3S,b0,c0,c5],0x100000000000007000000001df000000590),
([c7,c8,c9,a0,S0,b0,c0,c5],0x100000000000000000000000006d000),
([c7,c8,c6,a0,a3E,b0,c0,c5],0x1000000000000001b00000000000000),
([c7,c8,c9,a0,J5,b0,c0,c5],0x10000001000000000003a02d003a0003a0003a00),
([c7,c8,e5,a0,J5,b0,c0,c5],0x10000005dc00000000000380690000000000),
([c7,c8,d0,d8,u6,b0,c0,c5],0x1000000100070000007005bf01003bf00002ff0000),
([c7,c8,k1,a0,u6,b0,c0,c5],0x10000000000002a0000000001ff0000003db0),
([c7,c8,d1,d8,u6,b0,c0,c5],0x10000002f0000000002a0078b0180000002df002cb00),
([c7,c8,l7,a0,u6,b0,c0,c5],0x1000000100000007000019f8010001ff00019ef0003db0),
([c7,d8,a0,k2,u6,b0,c0,c5],0x10000001001801ff000000001803c900000029b00001ff),
([c7,d8,a0,d4,u6,b0,c0,c5],0x10000001001803000000007e07000000300001d8),
([c7,c8,c6,a0,d7,d2,d3,c5],0x1000006000000019000049b049b0201902001902fc0202fc02fc0190),
([c7,c8,c9,a0,d7,b0,d3,c5],0x1002000000000000000000002000000),
([d6,c8,c6,a0,d7,b0,d3,c5],0x100190000000002e800001900000002e8000000),
([e8,c8,c6,a0,d7,b0,d3,c5],0x1002000000000000000000002e8000000),
([d9,c8,c6,a0,d7,b0,d3,c5],0x1001900000000002e8020007a907a902019020003ea02e8028002e80),
([c7,c8,c6,a0,e9,b0,d3,c5],0x10000000000000000000000000000),
([c7,c6,a0,d4,d7,b0,d3,c5],0x100200060020000000000000002000000),
([c7,c8,c6,a0,K6,b0,f9,c5],0x10019000001900000003000000001900000190),
([c7,c8,c6,a0,d7,b0,f9,c5],0x10019000001900000003000000001900000190),
([c7,c8,c9,a0,m6,d2,c0,c5],0x100000000005000079006fe0004f05000001fc000),
([c7,c8,c9,a0,d7,d2,c0,c5],0x1020000000004500000060004f01c000001fc000),
([d6,c8,c6,a0,d7,d2,c0,c5],0x10190000000000000019019a8000000000000),
([k6,c8,c6,a0,d7,d2,c0,c5],0x10200000000040000001a8a0000200000000),
([e8,c8,c6,a0,d7,d2,c0,c5],0x1020000000004000000600001c000001a801a00),
([d9,c8,c6,a0,d7,d2,c0,c5],0x101900000000000000019bc00002000002801900),
([d6,c8,e0,a0,d7,b0,c0,c5],0x101901900100019000190190190190190028e028e03d019001907a01907a059190049d0),
([c7,c8,c6,a0,K6,f6,c0,c5],0x10019000001900000003000000001900000190),
([c7,c8,c6,a0,d7,f6,c0,c5],0x100000001900000003000000001900000190),
([c7,c8,c9,a0,m6,b0,c0,c5],0x1000000000000001b00000290000006d000),
([d6,c8,h7,a0,d7,b0,c0,c5],0x100000000000190000190000000000001ad0),
([g5,c8,c9,a0,d7,b0,c0,c5],0x100000000002d40700003d000029000000000),
([d6,c8,c9,a0,d7,b0,c0,c5],0x10000000001cd0340700001900002900000059000),
([d9,c8,c9,a0,d7,b0,c0,c5],0x1020000000002d40000000002904e00000000),
([d6,c8,c6,a0,m6,b0,c0,c5],0x1000000000000001b01000000000059000),
([k6,c8,c6,a0,m6,b0,c0,c5],0x10000000005000001b004da00005000001a8000),
([e8,c8,c6,a0,m6,b0,c0,c5],0x1000000000000001b00000000000189000),
([d9,c8,c6,a0,m6,b0,c0,c5],0x1000000000000001b006dd0000500000189000),
([c7,c8,c6,a0,m6,b0,c0,c5],0x1000000000000001b00000000000000),
([d6,c8,e5,a0,d7,b0,c0,c5],0x1000000000030000019000019800000059001ad0),
([c7,c8,c6,a0,K6,b0,c0,c5],0x1001900000190000000000000001900000190),
([c7,c8,c6,a0,d7,e9,c0,c5],0x100000000001e00000000000000028000),
([c7,c8,c6,y7,d7,b0,c0,c5],0x10019000000000000000000001900028000),
([c7,c8,i0,a0,d7,b0,c0,c5],0x10019000001900000003000000001900000190),
([c7,c8,c6,f3,d7,b0,c0,c5],0x1000000000000000000019e0000002b9000),
([c7,c8,D3,a0,d7,b0,c0,c5],0x100000000001e00000000000000028000),
([c7,c8,f7,a0,d7,b0,c0,c5],0x100000000001e0000000007f00000029f000),
([c7,c8,c6,a0,d2,b0,f9,c5],0x100019001ee0000000000007db050505000280002800),
([c7,c8,c6,a0,f6,b0,f9,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,a3w,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,a3I,b0,c0,c5],0x10000000003ee0000003d0000000000000),
([c7,c8,c6,a0,j0,d2,c0,c5],0x1000000000000000019ed0000500000000),
([c7,c8,c6,d1,j0,b0,c0,c5],0x10000000000000000019e800000000000),
([c7,c8,c9,a0,j0,b0,c0,c5],0x10000000000000000000290000006d000),
([c7,c8,c6,a0,T6,b0,c0,c5],0x1000000000000001b0019ec0000100000000),
([c7,c8,c6,a0,A9,b0,c0,c5],0x10050000010000003000000000000000),
([d6,c8,c6,a0,j0,b0,c0,c5],0x1000000000000000000000000059000),
([c7,c8,c6,a0,T9,b0,c0,c5],0x10000000000000000000000000000),
([e8,c8,c6,a0,j0,b0,c0,c5],0x10000000000000000000000000189000),
([d9,c8,c6,a0,j0,b0,c0,c5],0x1000000000000000000000000028000),
([c7,c8,c6,a0,j0,b0,c0,c5],0x10000000000000000000000000000),
([d6,c8,e0,a0,d2,b0,c0,c5],0x100019002a100000000033d0001ab03d03d000000001a80),
([c7,c8,c9,a0,d2,a3C,c0,c5],0x10000000007030000070004f01df018a0000000790),
([c7,c8,c6,a0,d2,f6,c0,c5],0x100019001ee00000000000019dd050505000280002800),
([g5,c8,c9,a0,d2,b0,c0,c5],0x100000000002d00001b000002906a00000000),
([d6,c8,c9,a0,d2,b0,c0,c5],0x10000000000300001b000002906a00000000),
([k6,c8,c9,a0,d2,b0,c0,c5],0x1000000000502d0000000004e04e000000500),
([d9,c8,c9,a0,d2,b0,c0,c5],0x1000000000502d0000000002904e000000500),
([c7,c8,w1,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,a0,f6,b0,c0,c5],0x1000000000000000000029000000000),
([c7,c8,w2,a0,e9,b0,c0,c5],0x10000000001e01e000000000000000000),
([c7,c8,c9,a0,e9,b0,c0,c5],0x10000000001e000000000029000000000),
([c7,c8,U3,a0,d2,b0,c0,c5],0x10003d00390000000000001a8c0505050007de0007de00),
([c7,c8,c6,l8,d2,b0,c0,c5],0x1020000000000000005b90000200000000),
([d6,c8,e5,a0,d2,b0,c0,c5],0x10000000000300002a00000198000000001a80),
([c7,c8,c6,a0,d2,e9,c0,c5],0x100000000004d0000000000200000000),
([c7,c8,y9,a0,d2,b0,c0,c5],0x100000000001a90000000000200000000),
([c7,c8,i0,a0,d2,b0,c0,c5],0x100019003900000000000019ff050505000280002800),
([c7,c8,c6,f3,d2,b0,c0,c5],0x100000000004d00000000019e0200000000),
([c7,c8,f7,a0,d2,b0,c0,c5],0x100000000001a90000000007f0200000000),
([c7,c8,c6,a0,w0,b0,c0,c5],0x1000192b00190000300030003003010103000280002800),
([c7,c8,c6,a0,q9,b0,c0,c5],0x10000000002fa0000000000000000000),
([c7,c8,c6,d8,f6,b0,c0,c5],0x1000192b001900001010000019b007d9010101000280002800),
([d6,c8,c6,a0,f6,b0,c0,c5],0x1000192b00190000000000003000000100000),
([c7,c8,c6,a0,s2,b0,c0,c5],0x1000191ee0000004d000000003cb03d03d0000280002800),
([U0,c8,c6,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([e8,c8,c6,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,i0,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([d9,c8,c6,a0,f6,b0,c0,c5],0x1000195001900000000000030000002800000),
([A2,c8,c6,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,f6,b0,c0,c5],0x10000000000000000000000000000),
([d6,c8,c6,a0,e9,b0,c0,c5],0x10000000000000000000000000000),
([D5,c8,c6,a0,e9,b0,c0,c5],0x10000000001e01e000000000000000000),
([e8,c8,c6,a0,e9,b0,c0,c5],0x10000000001e0000000000000000000),
([c7,c8,c6,f3,e9,b0,c0,c5],0x1000000000000000000019e000000000),
([c7,c8,f7,a0,e9,b0,c0,c5],0x100000000000000000007f000000000),
([d9,c8,c6,a0,e9,b0,c0,c5],0x100000000020000000000020000002800),
([o0,c8,c6,a0,e9,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,e9,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,T7,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,a0,f2,d7,b0,c0,c5],0x1000000000000000000001ad00199b000000),
([c8,c6,a0,i5,d7,b0,c0,c5],0x10019000001ad000019000000001b07a00000000),
([c8,c6,a0,f2,d2,b0,c0,c5],0x100000000000000000001b01a800199c000000),
([c8,c6,a0,D4,d2,b0,c0,c5],0x100000001a00504f905005000005005007dd07dd050505050),
([c8,c6,a0,i5,d2,b0,c0,c5],0x10001900001a800501a8280280000000500280079b079b05050050),
([c7,c6,a0,d4,d7,d2,c0,c5],0x102000002020201ed01ed000000000000201ed0201ed001ed0),
([c7,c6,a0,e4,d7,b0,c0,c5],0x10020000000606000000000000207d001d000),
([c7,c6,a0,d4,m6,b0,c0,c5],0x1000000050000000000002e0005000000),
([c7,c6,a0,f4,d7,b0,c0,c5],0x10202005000020020001c000001c019a000207d01c07d007d0),
([d6,c6,a0,d4,d7,b0,c0,c5],0x1000000000000000048b00000048b0001d8000),
([d9,c6,a0,d4,d7,b0,c0,c5],0x10202005000202007d0004e000004e02e0000048b000048b),
([c7,c6,a0,d4,j0,b0,c0,c5],0x10050010005000000060000302e0030000000),
([c7,c6,a0,e4,d2,b0,c0,c5],0x10201c02005002002020001c01801ef0001c039000204801c05d20480480),
([c7,c6,a0,f4,d2,b0,c0,c5],0x10201c02002000201c04805001c001ef018a001c0000504801c019a50048018a),
([d6,c6,a0,d4,d2,b0,c0,c5],0x1000000018a000480006a00029d006a029d0480029d0029d029d000),
([k6,c6,a0,d4,d2,b0,c0,c5],0x1020020050050204804800050500004e02e000020004805029d),
([d9,c6,a0,d4,d2,b0,c0,c5],0x1020020050050200480004e000004e000002048048005029d),
([c7,c6,a0,d4,f6,b0,c0,c5],0x1005006000500001000600000000000000),
([c7,c6,a0,d4,e9,b0,c0,c5],0x10020060002001ac00000000000002000000),
([c7,c8,c6,a0,d2,b0,d3,g6],0x10000000000000000000000000000),
([c8,c6,a0,d7,b0,J7,c0,c5],0x10000000000000001910001ad000190000000),
([c8,c6,a0,d7,b0,A3,c0,c5],0x10000000000000001e0000000000000),
([c7,c9,c6,d0,a0,d5,c0,c5],0x1000010060000019901bb0601010199070070001bb01a0601a01a01bb01bb),
([c7,e0,c6,a0,b0,e7,c0,c5],0x10190190002c02c0180180318001901aa01aa0001801803180190001aa018b018b01aa018b01aa018b),
([c7,c9,c6,a0,b0,e7,c0,c5],0x100000601e80003000000070705e0019000000001aa),
([c7,S6,c6,a0,b0,e7,c0,c5],0x100000000180180000000000018000000001d),
([c7,e5,c6,a0,b0,e7,c0,c5],0x10000000018030000000000018000000001d),
([c7,j1,c6,a0,b0,e7,c0,c5],0x10190190000001a9030000001900000000000001aa),
([c7,c6,d0,a0,b0,e7,c0,c5],0x10000001ce02f00000000000000190000001d0),
([c7,c6,S7,a0,b0,e7,c0,c5],0x1000000018000019000000000018019000001d018),
([c7,c6,d1,a0,b0,e7,c0,c5],0x101e0000001800001900600001800001801a9018e00001d018),
([c7,c6,d8,a0,b0,e7,c0,c5],0x101c8018c0001f01cc01801801802f0010180000002f01801aa18005b05b02f05b05b018),
([c7,c6,a0,d2,b0,t7,c0,c5],0x1004ab001c000001ef0000000000000000000),
([c7,c6,a0,d2,b0,e7,c0,c5],0x1020200600000000000000000000001aa00),
([c7,c6,a0,b0,q8,e7,c0,c5],0x100000000002880000000001aa00019003c01d000),
([c7,c6,a0,d7,b0,j4,d3,c5],0x1000019000060000000000000019000000),
([c7,h7,c6,a0,b0,j4,c0,c5],0x1000000000000000019000019000000001d),
([c7,c6,h8,a0,b0,j4,c0,c5],0x100001900019000019000000000019019000001d019),
([c7,c6,a0,d7,b0,a42,c0,c5],0x10000190000028800000000000001900001d00),
([c7,c6,a0,m6,b0,a44,c0,c5],0x1000000000000000000001df0000001d00),
([c7,c6,a0,d7,d2,j4,c0,c5],0x101901900000190000001ed00190000000000000),
([c7,c6,a0,m6,b0,j4,c0,c5],0x10000000000000000000028e0000001d00),
([d6,c6,a0,d7,b0,j4,c0,c5],0x100000000000000019000000190000000),
([d9,c6,a0,d7,b0,j4,c0,c5],0x101901900000190000007d00190000000000000),
([c7,c6,a0,j0,b0,T5,c0,c5],0x1004a0000000000000000000000001d00),
([c7,e5,c6,a0,b0,d5,d3,c5],0x100000000000000028c003f00000000000),
([c7,c6,d1,a0,b0,d5,d3,c5],0x10000000000000000000000000000),
([c7,c6,a0,d7,b0,d5,d3,c5],0x10020020000000000000000002000000),
([c7,e0,c6,a0,b0,e3,c0,c5],0x101de001900001000006c000002033d0000018b00018b001d),
([c7,c9,c6,a0,b0,e3,c0,c5],0x10000060010030006c06c006c070701ab000002900029006c),
([c7,a3v,c6,a0,b0,e3,c0,c5],0x101de0018c00004b0019900006c00005dc0000001b90001b9006c),
([c7,e5,c6,a0,b0,e3,c0,c5],0x10000000180030006c0006c0003d00000198000198001d),
([c7,j1,c6,a0,b0,e3,c0,c5],0x101de001900004b003006c006c00001fa06000001b90001b9006c),
([c7,c9,c6,a0,d2,i4,c0,c5],0x10000000004f00000000001ab000000000),
([c7,v9,c6,a0,b0,i4,c0,c5],0x10000000002e90199000000000000000000),
([c7,g4,c9,a0,b0,d5,c0,c5],0x1000002c00002fd010070002d000000002fd0002fd0029),
([c7,e0,c9,a0,b0,d5,c0,c5],0x1000002c00004a801007000000000004a80004a80029),
([c7,h7,c9,a0,b0,d5,c0,c5],0x10000000000000007000000000000029),
([c7,v9,c9,a0,b0,d5,c0,c5],0x100000000038a019900000000002d00000000),
([c7,c9,c6,a0,d2,d5,c0,c5],0x1000000000600000000003f000000000),
([c7,g4,c6,a0,b0,d5,c0,c5],0x100019002c00002c0001bb0001bb000000002c0002c001d),
([c7,e0,c6,d8,b0,d5,c0,c5],0x1002fe0180000002fe0001ec0001ec000001ec0002fe0002fe00),
([c7,j3,c6,a0,b0,d5,c0,c5],0x10001800000048d00078000780000000048d00048d001d),
([c7,e0,j1,a0,b0,d5,c0,c5],0x1000190000005d80001a9000000000005d80005d800),
([c7,C6,c6,a0,b0,d5,c0,c5],0x100000000000000000000000000001d),
([c7,c9,e5,a0,b0,d5,c0,c5],0x100000000000000000000700000002903f),
([c7,h7,c6,a0,b0,d5,c0,c5],0x100000000000000000000000000001d),
([c7,c9,j1,a0,b0,d5,c0,c5],0x10000000004ea0199000002d0000000000000),
([c7,v9,c6,a0,b0,d5,c0,c5],0x100000000038a0199000000000000000000),
([c7,e5,j1,a0,b0,d5,c0,c5],0x10000000001df000000690000000000003f0),
([c7,F7,c6,a0,b0,d5,c0,c5],0x100000000000000000000000000001d),
([c7,C5,c6,a0,b0,d5,c0,c5],0x100000000000000000000000000001d),
([c7,i0,c6,a0,b0,d5,c0,c5],0x10001800000000039e000000000004d900000),
([c7,f7,c6,a0,b0,d5,c0,c5],0x10000000000000000000000000000),
([c7,c6,d0,a0,b0,e3,c0,c5],0x100002bf0602bf0500500503d050000006006c0505805060580580),
([c7,c6,D1,a0,b0,e3,c0,c5],0x10004a00005b0050005005dd000005006c50505b050505b05b04b),
([c7,c6,d1,a0,b0,e3,c0,c5],0x100018c000018000050054d03d00000006c0018e00018e018e0),
([c7,c6,d8,a0,b0,e3,c0,c5],0x1019d0018c03ec1f001cc00050500505b05004b0005006c50505b050505b05b04b),
([c7,c6,d0,a0,d2,i4,c0,c5],0x1002bf0001e00506b07c05003d07c0500000199000507c07c0507c07c0),
([c7,c6,k1,a0,b0,i4,c0,c5],0x1005dd00000005c0000000000001ab0000001d0),
([c7,c6,d0,d1,b0,d5,c0,c5],0x100006b000000000000000000000000),
([c7,c6,d0,a0,d2,d5,c0,c5],0x1002bf0001e00506b0605003d005000060199000507c060507c07c0),
([c7,c6,h8,a0,b0,d5,c0,c5],0x1003d003d0002f0000000000000003d000001d03d),
([c7,c6,d0,d8,b0,d5,c0,c5],0x100502f0501f00001f0002f0001f0001f010100501f01f01f01f01f01),
([d6,c6,d0,a0,b0,d5,c0,c5],0x100000001000003d00001af0001af00100100001fb10),
([c7,c6,k1,a0,b0,d5,c0,c5],0x100500000001f0000000000003f0000001d0),
([d9,c6,d0,a0,b0,d5,c0,c5],0x10050050005000003d00000001bb00001e00000),
([c7,c9,d1,a0,b0,d5,c0,c5],0x100000002f00000000000000000000290),
([c7,c6,d1,d8,b0,d5,c0,c5],0x1001da0180000001da00001da02f0180001da02f0180001da01da02f01da01da018),
([d6,c6,d1,a0,b0,d5,c0,c5],0x10001800001800000003d0078018000018001800001fb180),
([e8,c6,d1,a0,b0,d5,c0,c5],0x100000002f000000000000000000001a0),
([c7,c6,l7,a0,b0,d5,c0,c5],0x100500000000000000000003f05000001d0),
([d9,c6,d1,a0,b0,d5,c0,c5],0x10001a90000000050003d0000000001e00001a90),
([c7,c9,d8,a0,b0,d5,c0,c5],0x100502f0501f0002f01bc010001bc010000000710501bc01bc01f01bc01bc01),
([d6,c6,d8,a0,b0,d5,c0,c5],0x1004b01800000180010000001880180010018800100001fb10),
([e8,c6,d8,a0,b0,d5,c0,c5],0x100502f000002f001f0000000001f003f1ec001f00001f0),
([d9,c6,d8,a0,b0,d5,c0,c5],0x100500000000500500000005001ec0019d00005b0),
([c7,c6,f3,a0,b0,d5,c0,c5],0x10000000180019e00000000000004d000019e01d018),
([c7,d8,a0,u6,b0,d5,c0,c5],0x10050180000001ff0101fa01801ff0101ec00101ff070001ec01ff01ff01ec01ec01ff01fb1ff),
([c7,c6,a0,d7,b0,e3,c0,c5],0x1020003ed0603ed05002002f00003d0000606c00207d020607d07d03d),
([c7,c6,a0,d7,d2,i4,c0,c5],0x10203ed000000000001ed003d0000000000000),
([c7,c6,a0,m6,b0,i4,c0,c5],0x1004ab0000000000000000001ab0000001d00),
([d6,c6,a0,d2,b0,i4,c0,c5],0x1001ab000000000004800000001ab03d0000000),
([k6,c6,a0,d2,b0,i4,c0,c5],0x10038b000000000004805000000000000050),
([d9,c6,a0,d2,b0,i4,c0,c5],0x1003e8000000000004805000000000000050),
([c7,c6,a0,d7,d2,d5,c0,c5],0x10203ed000000000006003d0000000000000),
([c7,c6,a0,m6,b0,d5,c0,c5],0x10050000000000000000003f0000001d00),
([d6,c6,a0,d7,b0,d5,c0,c5],0x1003d00000000000003d0000003d000001fb00),
([d9,c6,a0,d7,b0,d5,c0,c5],0x1020200000000000003d0000000000000),
([c7,c6,a0,f6,b0,A8,c0,c5],0x10050050000000100000000000000000),
([c7,c6,a0,j0,b0,d5,c0,c5],0x10050000000000000000000000001d00),
([c7,c6,a0,e9,b0,q0,c0,c5],0x10020000000000001e00000000000000),
([d6,c6,a0,d2,b0,d5,c0,c5],0x1001ab0000000000000000003f03d0000000),
([k6,c6,a0,d2,b0,d5,c0,c5],0x10038b0000000000005000000000000050),
([d9,c6,a0,d2,b0,d5,c0,c5],0x1003e80000000000005000000000000050),
([c7,c6,a0,f6,b0,d5,c0,c5],0x10050050000000100000000000000000),
([c7,c6,a0,e9,b0,d5,c0,c5],0x10020000000000001e00000000000000),
([c7,c6,a0,b0,q8,e3,c0,c5],0x10000000004ab04ab018c018c04a02000018c06c20200203c0203c0203c018c),
([c7,c8,a0,m6,b0,a45,c0,c5],0x10000000000000003000001df0000005900),
([c7,c8,c6,d0,d1,l6,c0,c5],0x100000000000000000001c0000001a000),
([c7,c8,c6,h8,a0,l6,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,d1,a0,l6,c0,c5],0x10040040004000000004000001c00400001a040),
([c7,c8,c6,l7,a0,D2,c0,c5],0x10000000000000007000001c0000001a00),
([c7,c8,c6,d1,a0,D2,c0,c5],0x1000000000000000000001c0000001a00),
([c7,c8,c6,d8,a0,D2,c0,c5],0x100000000000001f007001f01f001c00001f001a00),
([c7,c8,c6,a0,b0,F8,d3,c5],0x100000000000000000000002000000),
([c7,c8,c6,a0,b0,a3M,c0,c5],0x100000000000001b0000000005000000),
([c7,c8,c6,a0,b0,K7,c0,c5],0x1000000018000000000000000000000),
([d6,c8,c6,a0,b0,F8,c0,c5],0x10000000000030000000000000590000),
([d9,c8,c6,a0,b0,F8,c0,c5],0x102050000000000000000000000280000),
([c7,c8,c6,h8,b0,r9,c0,c5],0x10019001900019000000001900000001900000190),
([c7,c8,c6,d0,b0,r9,c0,c5],0x10010050000000000303000580000000000),
([c7,c8,c6,a0,b0,a43,c0,c5],0x10000000018001000301030000000000000),
([c7,c8,c6,d1,b0,r9,c0,c5],0x1001800000190000000030000000000000),
([c7,c8,c9,a0,b0,r9,c0,c5],0x10010050000000003a0010002900002d006d0002d0),
([c7,c8,c6,a0,b0,K4,c0,c5],0x100007da00000000000190000000000000),
([c7,c8,c6,m6,b0,y6,c0,c5],0x100000000000000030000000000000),
([c7,c8,c6,d7,b0,y6,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d2,b0,y6,c0,c5],0x100001900500000000006ee0050000000000),
([c7,c8,c6,a0,b0,i7,c0,c5],0x1028b00007ce002a800000004007cf07cf00000068900068900),
([c7,c8,c6,d0,d2,m7,c0,c5],0x100606b006b0000000050199005af05af07c5050500505ff050505ff03fc0),
([c7,c8,c6,k1,b0,m7,c0,c5],0x10000001000000010006ed0010000000000),
([c7,c8,c6,d0,b0,m7,c0,c5],0x100005ff000000000030000580000000000),
([d6,c8,c6,a0,b0,w6,c0,c5],0x100000000000300300000000004b00000),
([a3N,c8,c6,a0,b0,w6,c0,c5],0x10200500000000000000000000200000),
([d9,c8,c6,a0,b0,w6,c0,c5],0x10200500000000000000000000200000),
([c7,c8,c9,a0,d2,m7,c0,c5],0x10060000050001000503005ae05ae04f50505050505f8050505f800),
([c7,c8,c9,a0,b0,m7,c0,c5],0x100005f80001000000000002900002d000002d0),
([c7,c8,c6,d8,b0,m7,c0,c5],0x100018000000000001030000000000000),
([d6,c8,e5,a0,b0,j8,c0,c5],0x1000000000002fa00003000198000030000300),
([c7,c8,c6,a0,b0,a3O,c0,c5],0x100000000000000000000002000000),
([c7,c8,c6,a0,e9,a4e,c0,c5],0x100200000000000000001ac00002000000),
([c7,c8,c6,f3,b0,a4d,c0,c5],0x1002000000000000000019e00002000000),
([c7,c8,c6,a0,e9,j8,c0,c5],0x100200000000000000001ac00002000000),
([c7,c8,c6,f3,b0,j8,c0,c5],0x1002000000000000000019e00002000000),
([c7,c8,f7,a0,b0,j8,c0,c5],0x100200000000000000007f00002000000),
([c7,c6,a0,b0,e7,t0,c0,c5],0x1000601e0000000000000001800180001d0000),
([c7,c6,a0,b0,e3,w8,c0,c5],0x10060004d0000504ed050005050000199050004ec06c0000),
([c7,c8,c6,a0,b0,d3,f9,c5],0x100000000000003000000000000000),
([c7,c8,c6,a0,b0,d3,n8,c5],0x100000000000007000000000001a0000),
([d6,c8,e0,a0,b0,d3,c0,c5],0x1000001902c1000000031900001db01db0000019059190001b80),
([c7,c8,c9,a0,d2,d3,c0,c5],0x100000206004040000190003cc03cc028d3cc02020003a803a8003a800),
([g5,c8,c9,a0,b0,d3,c0,c5],0x100000000402d00007000000000000000),
([d6,c8,c9,a0,b0,d3,c0,c5],0x1000000004030000700000000000590000),
([e8,c8,c9,a0,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([d9,c8,c9,a0,b0,d3,c0,c5],0x1000002000402d4000019000079d079d020200004e80000),
([c7,c8,k0,a0,b0,d3,c0,c5],0x100000000000003000000000000000),
([c7,c8,c6,U6,b0,d3,c0,c5],0x10000200000000070000000002001a0000),
([c7,c8,c6,g9,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([d6,c8,e5,a0,b0,d3,c0,c5],0x1000000000300001b00001db000000059006e01b80),
([c7,c8,c6,a0,f6,d3,c0,c5],0x100000000000003000000000000000),
([c7,c8,U5,a0,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([c7,c8,p8,a0,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([c7,c8,c6,a0,e9,d3,c0,c5],0x10000000001e00002a00007ea00000028028f0000),
([c7,c8,c6,n7,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([c7,c8,i0,a0,b0,d3,c0,c5],0x100000000000003000000000000000),
([c7,c8,c6,f3,b0,d3,c0,c5],0x100000000000002a00007e90000002802b90000),
([c7,c8,p5,a0,b0,d3,c0,c5],0x100000000000007000000000001a0000),
([c7,c8,f7,a0,b0,d3,c0,c5],0x10000000001e00002a00007e800000028029f0000),
([c7,c8,c6,a0,b0,d3,c0,c5],0x100000000000001b000000000000000),
([c7,c9,n5,a0,b0,d3,c0,c5],0x1000000000000038000007000000290000),
([c7,c8,c6,a0,b0,w9,c0,c5],0x100000192b0190030000303003003030180300028028002800),
([c7,c8,c9,a0,b0,m9,c0,c5],0x100000000419c040007070070070000005e806d0000),
([c7,c8,c6,a0,b0,m9,c0,c5],0x10000000019c0000701b0070070000002800000),
([c7,c8,c9,a0,b0,f9,c0,c5],0x1000000000000000007c80000005ef06d0000),
([c7,c8,c6,a0,b0,y4,c0,c5],0x1000000000000000007cb0000002800000),
([c7,c8,c6,a0,f6,f9,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d8,b0,f9,c0,c5],0x100000192b019001801800000019b0068b068b01801800028028002800),
([d6,c8,c6,a0,b0,f9,c0,c5],0x100000192b019000000000003030000018059180000),
([e8,c8,c6,a0,b0,f9,c0,c5],0x100000000000000000300000001a0000),
([c7,c8,i0,a0,b0,f9,c0,c5],0x10000000000000000000000000000),
([d9,c8,c6,a0,b0,f9,c0,c5],0x1000001950190000000000030300000280280000),
([A2,c8,c6,a0,b0,f9,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,b0,f9,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,d2,n8,c0,c5],0x1000002020018d00000000060601c01c0001a01a001a00),
([d6,c8,c6,a0,b0,n8,c0,c5],0x1000000004a000000000000000059004a00),
([d9,c8,c6,a0,b0,n8,c0,c5],0x10000000018d0000000000004e000280280000),
([c8,c6,a0,f2,b0,d3,c0,c5],0x100000006e002cc0006e00003b06e03b001b82cc004c904c904c90000),
([c8,c6,a0,q1,b0,d3,c0,c5],0x100000002000000000001b0000000000),
([c8,c6,a0,i5,b0,d3,c0,c5],0x100000001b800002800000001b0000000000),
([c7,c6,a0,o6,b0,d3,c0,c5],0x10000000000000001f800000002003c0000),
([c7,c6,a0,e4,b0,d3,c0,c5],0x10000000003c0000000005d0000203c01d0000),
([c7,c6,d0,d4,b0,d3,c0,c5],0x10000200020000000000018f0000200580000),
([c7,c9,a0,d4,b0,d3,c0,c5],0x1000020002000000000000000200290000),
([c7,c6,a0,f4,b0,d3,c0,c5],0x10000202050003c0000202003b90019a202000203c03c02003c0),
([d6,c6,a0,d4,b0,d3,c0,c5],0x100000000000000002ad002e00002ad001d80000),
([e8,c6,a0,d4,b0,d3,c0,c5],0x100000002000000000002e00002ad001a0000),
([d9,c6,a0,d4,b0,d3,c0,c5],0x100002020502020203c0390020200002ad02000003c02ad0002ad),
([c7,c6,a0,d4,b0,f9,c0,c5],0x100000001ae000018000000300000000000),
([c7,c8,a0,U4,b0,d3,c0,c5],0x10000200700070000000005e00003b00590000),
([c7,c6,a0,b0,q8,d3,c0,c5],0x100000000001f800000000000019003c0000),
([c7,c6,a0,b0,e7,d3,c0,c5],0x10000003c0000000000001aa00001903c01d0000),
([c7,c6,a0,b0,e3,d3,c0,c5],0x100000203c03ad02026000050001de006c200200203c03c020203c0),
([c7,c9,a0,b0,d5,d3,c0,c5],0x10000200020000000000070000200290000),
([d6,c6,a0,b0,d5,d3,c0,c5],0x1000000000000000028c003f000028c001fb0000),
([e8,c6,a0,b0,d5,d3,c0,c5],0x100002000000000000003f000028c001a0000),
([d9,c6,a0,b0,d5,d3,c0,c5],0x10000203c1903c19002020000503c000028c03c0200028c03c03c028c0028c),
([c7,c6,a0,b0,d5,f9,c0,c5],0x1000000000001800000030000003ce01d0000),
([c7,c8,c6,a0,D2,d3,c0,c5],0x1000000000000070000000002001a0000),
([c7,c8,c6,b0,y6,d3,c0,c5],0x10000000000000300000000019000000),
([c7,c8,c6,a0,d2,d3,c0,r7],0x10000000000000000000000000000),
([c8,c6,d0,a0,b0,c0,f5,c5],0x100000100102ac00002ac0190003e01bd2ac001010105bd05bd05bd010101c910),
([c8,c6,d1,a0,b0,c0,f5,c5],0x1000000018000000019004c01ca0001801800039801801801c9180),
([c8,c6,d8,a0,b0,c0,f5,c5],0x104b000010002bd01801002bd00004901be2bd018010104904cb04cb04cb010101c910),
([c8,c6,a0,d7,b0,c0,f5,c5],0x10190000000000000019001ad000019000001c900),
([c8,c6,a0,d2,b0,c0,f5,c5],0x1000000000000000001a80001b00199d00001c900),
([c8,c6,a0,b0,j8,c0,f5,c5],0x104b0004b00000000000030000000001c9000),
([c8,c6,a0,b0,d3,c0,J8,c5],0x103b000000000002cc001003b0003dc0019000019a9000),
([c8,c6,a0,b0,d3,c0,f5,c5],0x103b0000000000000003b01b8001b00190000000),
([c8,c6,d1,a0,b0,c0,s6,c5],0x100000002b00000000004c00000000004dd0),
([c8,c6,d8,a0,b0,c0,s6,c5],0x10500001be0001f02b01f0002b00001f001f004901f01f01f01f02b04dd2b0),
([c8,c6,a0,d2,b0,c0,y8,c5],0x101a020000001a8000000000000007880000020),
([c8,c6,a0,b0,d3,c0,a3o,c5],0x103b0000000000000000003b0000001a000),
([c8,c6,a0,b0,d3,c0,s6,c5],0x103b0000000000000000001b000000000),
([c8,c6,d0,a0,b0,c0,h9,c5],0x1000001e000000000000001e0000019aa01e00680),
([c8,c6,d1,a0,b0,c0,h9,c5],0x1000001e000000000000001e0000001e00680),
([c8,c6,S5,a0,b0,c0,h9,c5],0x1000001e000000000000001e0000001e00680),
([c8,c6,d8,a0,b0,c0,h9,c5],0x101be000019d000000000000004001b00019ab019d00680),
([c8,c6,a0,d7,b0,c0,h9,c5],0x101ad00000000000000000000000006800),
([c8,c6,a0,q7,b0,c0,h9,c5],0x1028f000000000001e000000000005c90006800),
([c8,c6,a0,d2,b0,c0,h9,c5],0x101a80280000001a80000000000000028000068020),
([c8,c6,a0,b0,j8,c0,h9,c5],0x10000200000000000000000000068000),
([c8,c6,a0,b0,d3,c0,h9,c5],0x101b80000000000000000001b000004df0000),
([c7,c8,c6,d0,d1,b0,g8,c5],0x1000000000000000000000000005fc00),
([c7,c8,c6,h8,a0,b0,g8,c5],0x10000000000000000000000000000),
([c7,c8,c6,k1,a0,b0,o8,c5],0x10000000000000002a000000000005fe00),
([c7,c8,c6,d0,a0,b0,o8,c5],0x1000000000000000000000000005fe00),
([c7,c8,c6,d1,a0,b0,g8,c5],0x100000000000000000000000005fc000),
([c7,c8,c6,d8,a0,b0,o8,c5],0x100000000000001002a0019fa0100000010019f900),
([c7,c8,c6,a0,d7,b0,g8,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,d2,b0,o8,c5],0x100000000000000007890000500000000),
([c7,c8,c9,a0,b0,c0,a3z,c5],0x1000000000000000000000006d00000),
([c7,c8,c6,a0,b0,c0,a3x,c5],0x10000000000001b0000000000000000),
([c7,c8,c9,a0,b0,c0,J4,c5],0x1000000000000000000000006d00000),
([c7,c6,a0,b0,d5,c0,J4,c5],0x10000200000000000000000001d00000),
([c7,c8,c6,a0,b0,c0,j5,a49],0x1000000002b0002b000000000000500002b0),
([c7,c8,c9,a0,b0,c0,K1,c5],0x1000000038903a000707000007070701fe00005de005de00),
([c7,c8,c6,a0,b0,c0,K1,c5],0x100000002b00007070000000701fe0000005de00),
([c7,c8,g4,a0,b0,c0,s7,c5],0x1000003e0003a0000000003803807038900007af007af00),
([c7,c8,e0,a0,b0,c0,s7,c5],0x1000001b000000000000380380702b00007ac007ac00),
([c7,c8,c9,a0,b0,c0,a3B,c5],0x100000000000000000000000019cb0000),
([c7,c8,c9,a0,d2,c0,s7,c5],0x1000000004000000700028d0001fe00000000),
([c7,c8,h7,a0,b0,c0,s7,c5],0x10000000000000000003800000019ca0000),
([d9,c8,c9,a0,b0,c0,s7,c5],0x10000000040000000000005a00000038900),
([c7,c9,a0,d4,b0,c0,s7,c5],0x101fe0001fe0001fe000003a000070000038905a02e00000),
([c7,c6,a0,d4,b0,c0,s7,c5],0x101fe0000001fe00000000070600002b0000000),
([c7,c8,a0,b0,d3,c0,y3,c5],0x10000000190000000000007000190005f9000),
([c7,c8,d1,a0,b0,d3,p9,c5],0x100000003ee0000029c0300000000029c029c00000),
([c7,c8,l7,a0,b0,c0,p9,c5],0x100000000000000700000001df01a8e000003dc0),
([c7,c8,e0,a0,b0,c0,C8,c5],0x1000003d0000000000003803801a903900007ad007ad00),
([c7,c8,c9,a0,b0,c0,C8,c5],0x10000000000000000000000000000),
([c7,c8,a0,d7,b0,d3,p9,c5],0x100001900000700000000000002e8000000),
([c7,c8,a0,m6,b0,c0,p9,c5],0x10000000000000003000001df0000003dc00),
([c7,c6,a0,d4,b0,c0,C8,c5],0x102e0000005cd0000000003bd00000390000000),
([c7,c6,a0,b0,d5,c0,C8,c5],0x103f0001fa000000000000000001a90000000),
([c7,a0,d4,b0,d3,c0,p9,c5],0x10000000000020000000030002ad0001d8000),
([c7,a0,b0,d5,d3,c0,p9,c5],0x100000002000000070000000028c0001fb000),
([c7,c8,c6,a0,b0,c0,n9,c5],0x10000000000002a000000000005fd0005fd00),
([c7,c8,c6,a0,b0,c0,y5,c5],0x100000002f000000000000000000000),
([c7,c8,c9,a0,b0,c0,g8,c5],0x1000000000000000000000006d00000),
([c7,c6,a0,l5,b0,c0,g8,c5],0x106e0000004a01ce00006000000000001d00000),
([c7,c6,d0,d4,b0,c0,g8,c5],0x100000001ae0600000000018f0000005800000),
([c7,c6,a0,d4,b0,c0,g8,c5],0x100000001ae06000060000000007e0000000),
([c7,c6,a0,b0,d5,c0,g8,c5],0x1000000000000000000000001d00000),
([c7,c8,c6,d1,b0,c0,f8,c5],0x1006e06e00004d000002a0000005ab0000068800068800),
([c7,c8,c9,a0,b0,c0,f8,c5],0x1000004b0000000700004f804f804f80000049904990049900),
([d6,c8,c6,a0,b0,c0,f8,c5],0x10000000000030300000000000594b00000),
([e8,c8,c6,a0,b0,c0,f8,c5],0x10000000000003000000000001a4b00000),
([d9,c8,c6,a0,b0,c0,f8,c5],0x1000018d000000003000000000003e900000),
([c7,c8,c6,a0,b0,c0,f8,c5],0x100000000000030000000000000000),
([c7,c6,a0,d4,b0,c0,f8,c5],0x1000001004b04b00000000303000030000000),
([c7,c8,c6,d1,b0,d3,k8,c5],0x106e0000000000000000000002ec000002ec0),
([c7,c8,c6,l7,b0,c0,k8,c5],0x100000000000000000000002000000),
([c7,c8,c6,d1,b0,c0,k8,c5],0x10000000000000000000000000000),
([c7,c8,c9,a0,b0,c0,k8,c5],0x100000001000000003a00000002d06d00002d0),
([c7,c8,c6,d8,b0,c0,k8,c5],0x10000010000000001030000000000000),
([c7,c8,c9,a0,j0,c0,g0,c5],0x103cf00000000000000005eb0000004ef00000),
([c7,c8,c6,a0,b0,c0,a3T,c5],0x1000018d00000000000000000018d000004a0),
([c7,c8,c6,d1,b0,d3,g0,c5],0x106e000000000000000000000000000),
([c7,c8,c6,a0,b0,d3,s8,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,b0,n8,a4c,c5],0x1000018d000000007000000000018d01a00004a0),
([c7,c8,c9,d1,b0,c0,g0,c5],0x100000000000000000019cc0000000000),
([c7,c8,c9,a0,b0,c0,s8,c5],0x1000000000000000000000006d00000),
([c7,c8,c9,a0,d2,c0,g0,c5],0x1000000000000000019cd028d0000001fc00000),
([g5,c8,c9,a0,b0,c0,g0,c5],0x10000000000019c00002d0300002d0000003a00),
([d6,c8,c9,a0,b0,c0,g0,c5],0x10000000000019c0000303000030005900000),
([e8,c8,c9,a0,b0,c0,g0,c5],0x1000000000000000000000001a00000),
([d9,c8,c9,a0,b0,c0,g0,c5],0x10000000000000000300002d00000000),
([c7,c8,c6,a0,b0,n8,g0,c5],0x1000018d000000007000000000018d01a00004a0),
([c7,c8,c6,n7,b0,c0,a4b,c5],0x1000018d000000001fd000000000018d01a00004a0),
([c7,c8,c6,n7,b0,c0,g0,c5],0x1000018d000000001fd000000000018d01a00004a0),
([c7,c8,p5,a0,b0,c0,g0,c5],0x1000000000000000000000001a00000),
([c7,c9,n5,a0,b0,c0,g0,c5],0x1000000000004ca038000000000002900000),
([c7,c6,a0,e4,b0,c0,g0,c5],0x100000000000007aa0000030003001d00000),
([c7,c6,d1,j2,b0,c0,g0,c5],0x10000000005ce004d00000000007e0000000),
([c7,c6,d0,d4,b0,c0,g0,c5],0x100000001ae01ce00000000000003005800000),
([c7,c6,a0,k2,b0,c0,s8,c5],0x100000004aa01cc00000000029b00001803901d0000018),
([c7,c6,a0,d4,b0,c0,s8,c5],0x100000004aa000000000000007e0000000),
([c7,c6,d1,d4,b0,c0,g0,c5],0x100000001ae01cb05ce004d000000000030000000),
([c7,c9,a0,d4,b0,c0,g0,c5],0x100000001ae01e80000000003a0000102d029000002d),
([c7,c6,a0,f4,b0,c0,g0,c5],0x104b0001ae050001cc000001ae01ae000001ae003001d00000),
([c7,c6,a0,b0,d5,c0,f8,c5],0x100004b04b06e000000000003f4b0000003cd03cd0000),
([c7,c6,a0,b0,e7,c0,g0,c5],0x106e00000000000000000000001d00000),
([c7,c6,a0,b0,d5,c0,s8,c5],0x1000000000000000000000001d00000),
([c7,c6,a0,b0,e3,c0,g0,c5],0x104b00004b00050000000000000001d05d90000),
([c7,c6,d1,b0,d5,c0,g0,c5],0x10000000000000000000000000000),
([c7,c9,a0,b0,d5,c0,g0,c5],0x1000000000000000000000002900000),
([c7,c6,d4,b0,d3,c0,k8,c5],0x100000000000201f8000000030002000000),
([c7,c6,a0,f4,b0,c0,a3t,c5],0x100002020000000000000040000004000),
([c7,c8,a0,b0,c0,f8,a3U,c5],0x1030000302a0030700030302a00303030304b03030305919ee02a03030),
([d6,c8,c6,a0,b0,c0,j5,c5],0x100000002b0000707000000006a0000006e00),
([U2,c8,c6,a0,b0,c0,j5,c5],0x100000005050000000000004e000000500),
([d9,c8,c6,a0,b0,c0,j5,c5],0x10000000500000000000004e000000500),
([c7,c8,c6,a0,b0,c0,a3Z,c5],0x100000002b0000000000000005000002b0),
([c7,c8,c6,a0,b0,d3,n6,c5],0x10000000001e0000000000000000000),
([d6,c8,e0,a0,b0,c0,k7,c5],0x102c0000002b02c0002b02c02a02c002c02c3802c02c03be03be02a02c02a02c02b02c0),
([c7,c8,c6,a0,b0,f9,a41,c5],0x1050000002b0000000000000005000002b0),
([c7,c8,c6,a0,b0,f9,k7,c5],0x1050000002b0000000000000005000002b0),
([c7,c8,c9,a0,d2,c0,n6,c5],0x10602000000000000005ad028d000200000000),
([c7,c8,c9,a0,b0,c0,n6,c5],0x10000000000000000000000000000),
([c7,c8,c6,a0,f6,c0,a40,c5],0x1050000002b0000000000000005000002b0),
([c7,c8,c6,a0,f6,c0,k7,c5],0x1050000002b0000000000000005000002b0),
([c7,c8,i0,a0,b0,c0,k7,c5],0x1050000002b0000000000000005000002b0),
([c8,c6,a0,f2,b0,c0,k7,c5],0x106e0000003900000000000001a02b0000001d90),
([c8,c6,a0,i5,b0,c0,k7,c5],0x1050000004dd00002b0000000002a00000000),
([c7,c6,a0,d4,b0,c0,n6,c5],0x1060000002000000000000000000000),
([c7,c6,a0,b0,i4,c0,n6,c5],0x1060005da01ef00000000001e0000000000000),
([c7,c6,a0,b0,d5,c0,n6,c5],0x100005da000000000001e0000000000000),
([c7,c6,a0,d5,d3,c0,F9,c5],0x10000000201f800000000000700020001a000),
([c7,c6,a0,b0,e3,c0,S8,c5],0x106802000000200019d02004d00020002002026c068020206803d),
([c7,c8,c6,a0,b0,c0,j5,i3],0x1000000002b0002b000000000000500002b0),
([c7,c6,a0,b0,d5,c0,c5,C7],0x100180039e00180100003f00030000300030005f0005f0),
([c7,c9,a0,d4,b0,c0,c5,r8],0x100002e0002de005a02de0100070000700002e002de0002de0),
([c7,c6,a0,d4,b0,c0,c5,r8],0x100002e000005a0700000060070000000000),
([c7,c6,a0,d4,b0,c0,c5,x7],0x1002e00000007e03bd000000007e0000000000),
([c7,c6,a0,b0,d5,c0,c5,x7],0x1003f000000000180003bd00000000000000),
([c7,c6,a0,l5,b0,c0,c5,A0],0x100000001ce0000600000000000000000),
([c7,c6,d0,d4,b0,c0,c5,A0],0x10000000600000000000000018f000000),
([c7,c6,a0,d4,b0,c0,c5,A0],0x1000000060000600000000000000000),
([c7,c8,c6,g9,b0,c0,c5,a47],0x10000000000000000000000000000),
([c7,c8,c6,g9,b0,c0,c5,i3],0x10000000000000000000000000000),
([c7,c6,a0,j2,b0,c0,c5,A1],0x100000001cb004a902af0004d00000040000004000),
([c7,c6,a0,d4,b0,c0,c5,A1],0x10000000004a902af0004d000000000000000),
([c7,c6,a0,e4,b0,c0,c5,i3],0x100000001cb0000018000030000005d000000),
([c7,c6,d0,d4,b0,c0,c5,i3],0x100000001ce00000000000000018f000000),
([c7,c9,a0,d4,b0,c0,c5,i3],0x100000001e80000000000000002e000000),
([c7,c6,a0,f4,b0,c0,c5,i3],0x1001ae005050000000000000000019a000000),
([c7,c6,d8,k2,b0,c0,c5,i3],0x1001800100000180000000000000000000),
([c7,c6,d8,d4,b0,c0,c5,i3],0x100180010001cc00180000000000000000000),
([c7,c6,a0,b0,d5,c0,c5,A0],0x10000000000000000000000000000),
([c7,c6,a0,b0,e7,c0,c5,i3],0x1000000000000180000180000001aa000000),
([c7,c6,a0,b0,d5,c0,c5,A1],0x100002af001903d00000002af00000000002af0002af0),
([c7,c6,a0,b0,e3,c0,c5,i3],0x1000000050000000000000006c004ec0000),
([c7,c9,a0,b0,d5,c0,c5,i3],0x10000000000000000000000000000),
([c7,c6,d8,b0,d5,c0,c5,i3],0x1001800001801000000000000001fa0005f0005f0),
([c8,c6,a0,b0,c0,f5,c5,i3],0x10048c00180001001000000000000000303000),
([c7,c6,a0,e4,b0,c0,c5,a3q],0x1001d000000000001e0000000005d0200000),
([c8,c6,a0,b0,c0,s6,c5,i3],0x10000000000000000000000000000),
([c8,c6,a0,f2,b0,c0,c5,r7],0x1004a000000039a0000000000000000000),
([c7,c6,a0,d4,b0,c0,c5,C9],0x100600000000000000000000000000),
([c8,c6,a0,f2,b0,c0,c5,g6],0x10000000000000000000000000000),
([c8,c6,a0,q1,b0,c0,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,d4,b0,d3,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,e4,b0,c0,c5,g6],0x100000000000000000000005d000000),
([c7,c6,d0,d4,b0,c0,c5,g6],0x1000000000000000000000018f000000),
([c7,c9,a0,d4,b0,c0,c5,g6],0x100000000000000000000002e000000),
([c7,c6,a0,f4,b0,c0,c5,g6],0x100002020000000000000000019a000000),
([d6,c6,a0,d4,b0,c0,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,d4,e9,c0,c5,g6],0x10000000000000000000000000000),
([e8,c6,a0,d4,b0,c0,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,s9,b0,c0,c5,g6],0x10000000000029800000000000000000),
([c7,c6,f3,r0,b0,c0,c5,g6],0x10000000298000000000000000000000),
([c7,c6,f3,d4,b0,c0,c5,g6],0x10000000298000000000000000000000),
([d9,c6,a0,d4,b0,c0,c5,g6],0x10000200000068000000000000000000),
([c7,f7,a0,d4,b0,c0,c5,g6],0x10000000000000000000000000000),
([o0,c6,a0,d4,b0,c0,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,b0,j4,c0,c5,C9],0x1006002880000190000000000000001900000),
([c7,c6,a0,b0,d5,c0,c5,C9],0x10000000000000000000000000000),
([c7,c6,a0,b0,e7,c0,c5,a3u],0x1006000000000001e01e000000001aa000000),
([c7,c6,a0,b0,e7,c0,c5,g6],0x100000000000001e01e000000001aa000000),
([c7,c6,a0,b0,d5,d3,c5,g6],0x10000000000000000000000000000),
([c7,c6,a0,b0,e3,c0,c5,g6],0x1000000020000019d004d000000006c0068000680),
([c7,c9,a0,b0,d5,c0,c5,g6],0x10000000000000001e0000000000000),
([d6,c6,a0,b0,d5,c0,c5,g6],0x1000000000001800000000000000000),
([c7,c6,a0,b0,s0,c0,c5,g6],0x1000000029900001e00000000000000000),
([e8,c6,a0,b0,d5,c0,c5,g6],0x10000000000000001e0000000000000),
([c7,c6,a0,e9,q0,c0,c5,g6],0x1000029900000001e00000000000000000),
([c7,c6,a0,e9,d5,c0,c5,g6],0x1000029900000001e00000000000000000),
([c7,c6,f3,b0,d5,c0,c5,g6],0x10000000000000000000000000000),
([d9,c6,a0,b0,d5,c0,c5,g6],0x1000000000004d0006800000000000005f0),
([c7,f7,a0,b0,d5,c0,c5,g6],0x1000000000001e00000000000000000),
([o0,c6,a0,b0,d5,c0,c5,g6],0x1000000000001e00000000000000000),
([c8,c6,a0,b0,c0,f5,c5,r7],0x10000000000010039a000000000000000),
([c7,c8,e0,c6,a0,d2,b0,d3,c0],0x100190002c0000000000000000000000000000000),
([c7,c8,c6,d8,a0,d2,b0,d3,c0],0x1000001f0000000000000000003ec0000000001eb0000),
([c7,c8,c9,c6,d0,a0,d7,c0,c5],0x100000030000000000003e0000001c00000000001cd039c0),
([c7,c8,c9,c6,d0,d1,b0,c0,c5],0x1000000000000000000000000000000000003da0),
([c7,c8,v9,c6,d0,a0,d2,c0,c5],0x10000001990000000000000019b0000199018a00000000002b80),
([c7,c8,c9,c6,d0,a0,d2,c0,c5],0x100000030000000000000000001c01c00000000002b80),
([c7,c8,h7,c9,d0,a0,b0,c0,c5],0x1000000000000000000000000000000000000),
([c7,c8,c9,e5,d0,a0,b0,c0,c5],0x1000000000000000000000000000000000003e0),
([c7,c8,c6,d8,a0,d7,b0,d3,c5],0x10000000000000000000002e8000000000000000),
([c7,c8,c6,d1,a0,d2,b0,d3,c5],0x10000000000000028b000040000000000000029c0000),
([c7,c8,c6,d0,a0,d7,d2,c0,c5],0x1000000000050000000000000007c01c0000039c00000),
([c7,c8,c6,d1,a0,d7,d2,c0,c5],0x100000000000007ce000000000019eb00001ed000000000),
([c7,c8,c6,d8,a0,d7,d2,c0,c5],0x1000000000000007da0000000019fc000001ed000000000),
([d6,c8,c6,d0,a0,d7,b0,c0,c5],0x10000000000000000001cd00019000000000039c02ac0000),
([d9,c8,c6,d0,a0,d7,b0,c0,c5],0x1000000000000000000000000004e0000039c00000),
([d6,c8,c6,d1,a0,d7,b0,c0,c5],0x1000000000000000000000190059f0000000002cb0000),
([d9,c8,c6,d1,a0,d7,b0,c0,c5],0x10000000000000000000000019bb00007d00000001900),
([d6,c8,c6,d8,a0,d7,b0,c0,c5],0x100000000000000000000190000000000002bd0000),
([d9,c8,c6,d8,a0,d7,b0,c0,c5],0x10000000000000000000000000007d0000001901ad00),
([c7,c8,c6,d0,d1,d2,b0,c0,c5],0x10000000000000000000000006b007c000006b03da0000),
([d6,c8,c6,d0,a0,d2,b0,c0,c5],0x1000000000000000000000000006a000002b800000),
([c7,c8,c9,d1,a0,d2,b0,c0,c5],0x100000000000004000000000000004f0000404c0000),
([c7,c8,c6,d1,d8,d2,b0,c0,c5],0x1000000000000002a800004000019ea0001da00000002df0000),
([d6,c8,c6,d1,a0,d2,b0,c0,c5],0x1000000000000000000400000000048000000000),
([k6,c8,c6,d1,a0,d2,b0,c0,c5],0x10000000006b0000400000400000000048000000000),
([e8,c8,c6,d1,a0,d2,b0,c0,c5],0x10000000006b000040000040000000004800000001a00),
([d9,c8,c6,d1,a0,d2,b0,c0,c5],0x100000000000000000040000000004800000002800),
([c7,c8,c6,l8,a0,d2,b0,c0,c5],0x1000000000000000000000000002048000000000),
([d6,c8,c6,d8,a0,d2,b0,c0,c5],0x1000000000000000000000048e0000048000000000),
([c7,c8,c6,f3,a0,d2,b0,c0,c5],0x1000000000000004d0000000000002048000000000),
([c7,c8,c6,d1,a0,s2,b0,c0,c5],0x1000000000000000000404000004d000000040002800),
([c7,e0,c6,a0,d4,d7,b0,c0,c5],0x100000000000000000002e00000000000000000),
([c7,c6,d1,a0,j2,d2,b0,c0,c5],0x1000000000000000000000000400000000000480),
([c7,e0,c6,a0,d4,d2,b0,c0,c5],0x100000007b00000000000000000030000000000048),
([c7,e5,c6,a0,d4,d2,b0,c0,c5],0x100000000000000000000000007e0000000000048),
([c7,c6,d1,a0,d4,d2,b0,c0,c5],0x100000001ae00000000000000000400000000000480),
([c7,c8,c6,a0,T2,d2,b0,c0,c5],0x100000000019b00000000000000000480000000000),
([c7,e5,c6,d0,a0,b0,d5,c0,c5],0x1000000000000000000000000000000001bb0000),
([c7,c9,c6,d1,a0,b0,d5,c0,c5],0x1000000000000000000000000000000000000),
([c7,c6,d1,a0,d2,b0,i4,c0,c5],0x1000000000000006b00004803d00000000000000000),
([c7,c6,d1,a0,d2,b0,d5,c0,c5],0x1000000000000006b000003d00000000000000000),
([c7,c8,c6,a0,d2,b0,K7,c0,c5],0x100000019000000006b0000000005ba048000000000000),
([c7,c8,h7,c6,a0,b0,r9,c0,c5],0x100000000000000000000190000000000000000),
([c7,c8,c6,a0,d7,d2,r9,c0,c5],0x100000000001e00000190000000001ed000000000000),
([d6,c8,c6,a0,d7,b0,r9,c0,c5],0x100000000000000019000000190000000000001000),
([d9,c8,c6,a0,d7,b0,r9,c0,c5],0x1000000000000000190000000007d0000000001e000),
([c7,c8,j3,c6,a0,b0,l6,c0,c5],0x100000000000000400000000004ce000000000000),
([c7,c8,c6,d1,a0,b0,a3Q,c0,c5],0x100000000000000000004000000001c00000001a00),
([c7,c8,c6,d1,a0,b0,i7,c0,c5],0x100000000000000000040400000000000000068900),
([d6,c8,c6,d1,a0,b0,l6,c0,c5],0x100000000000000000040400000000000000000),
([d9,c8,c6,d1,a0,b0,l6,c0,c5],0x1000000000000000000404000000004e000000000),
([c7,c8,e5,c6,a0,b0,w6,c0,c5],0x1000000000000000000000000000000000000),
([c7,c8,c9,c6,a0,d2,m7,c0,c5],0x100000000000000000003000004f000000000000),
([c7,c8,c6,d1,a0,b0,w6,c0,c5],0x100000000000004d00000000000000000000000),
([c7,c8,c6,a0,d2,b0,i7,c0,c5],0x1028b00000000000006b000000000048000000000000),
([c7,c8,c6,a0,d7,d2,m7,c0,c5],0x10000000001904d000000003d0000001ed000000000000),
([d6,c8,c6,a0,d2,b0,m7,c0,c5],0x1000000000000003fc0000003000048000000000000),
([c7,c8,c6,d0,a0,d2,d3,c0,c5],0x10000000000000000002b80000002bf0020004e90000000),
([c7,c8,c6,d0,d8,b0,d3,c0,c5],0x100000000000002f000002ff0000003ef000000000000),
([d6,c8,c6,d0,a0,b0,d3,c0,c5],0x10000000000000000003e00000000000002ac0002cc00),
([d9,c8,c6,d0,a0,b0,d3,c0,c5],0x100004e9000000000000003e00000000203c000000000),
([c7,c8,c6,d1,d8,b0,d3,c0,c5],0x10000000000000000002df000007cd03ac00000390000000),
([d6,c8,c6,d1,a0,b0,d3,c0,c5],0x10000000000000000004c0000078c000000002cb006e000),
([d9,c8,c6,d1,a0,b0,d3,c0,c5],0x1000000039000000000004c0000079f00003c00000002800),
([c7,c8,c9,d8,a0,b0,d3,c0,c5],0x1000000004010000000007bd00029e0002ea00000002be00000),
([d6,c8,c6,d8,a0,b0,d3,c0,c5],0x1000000000000000000490003b000188000001eb002bd0002cc00),
([e8,c8,c6,d8,a0,b0,d3,c0,c5],0x10000000040000000000490003b0003a9000001eb001f00000),
([d9,c8,c6,d8,a0,b0,d3,c0,c5],0x1000000000000000000490003b05cc005cb0003c0000002801b800),
([c7,e0,c6,a0,d4,b0,d3,c0,c5],0x1000000001c807b0000000002e0000003000000000000),
([c7,j1,c6,a0,d4,b0,d3,c0,c5],0x100000003b901c802dd000030002ad002e0000002e0000000000002ad),
([c7,c6,d8,a0,k2,b0,d3,c0,c5],0x10000000007b00000000000000029b00003eb0390000000),
([c7,c6,d8,a0,d4,b0,d3,c0,c5],0x1000000001c807b00000000000000018800002ad0390000000),
([c7,c8,d8,a0,u6,b0,d3,c0,c5],0x1000000000490000300002a0300000018800003eb01eb0000002cc0),
([d6,c8,c6,a0,d2,b0,d3,c0,c5],0x100000190000000000000003b0000000000000000),
([c7,c8,c6,a0,d2,b0,f9,c0,c5],0x10000019019001e01ee000000000000007db000000028000000),
([c7,e0,c6,a0,b0,d5,d3,c0,c5],0x100001de0190190002c0000000003f0000003000000018b00000),
([c7,j1,c6,a0,b0,d5,d3,c0,c5],0x100001de0190190001dd0000000000000003f00000000000028c),
([c7,c6,d8,a0,b0,d5,d3,c0,c5],0x1000001c8018c0001f0000000000000001ec000028c0005b00000),
([c7,c8,c9,d1,a0,b0,c0,s7,c5],0x10000000000000000000000000000004c06f800000),
([c7,c8,d8,a0,b0,d3,c0,p9,c5],0x100000000000003ee030003b00300000018800001eb0002bd0000),
([c7,c8,c6,d0,a0,b0,c0,n9,c5],0x1000000000000000003e00000000006e00000005fd00),
([c7,c8,g4,c6,a0,b0,c0,g8,c5],0x10000000000003e000000000002c0000000000000),
([c7,c8,c6,d0,a0,d2,c0,g8,c5],0x1000000000000000000000002bf0000000000000),
([d6,c8,c6,d0,a0,b0,c0,g8,c5],0x10000000000000000000000000000002ac000000),
([d9,c8,c6,d0,a0,b0,c0,g8,c5],0x1000000000000000000000000000000000000),
([c7,c8,c9,c6,a0,b0,c0,f8,c5],0x10000000000000000070000000000000000000),
([c7,c8,c6,d0,a0,b0,c0,f8,c5],0x1000000000000000003e0000000000000000000),
([c7,c8,c6,d1,a0,b0,c0,f8,c5],0x1000000000004d0000004c0000000000000000688000),
([c7,c8,c6,a0,d7,b0,c0,f8,c5],0x1000000000000000000000000000000000000),
([c7,c8,c6,a0,j0,b0,c0,f8,c5],0x100000000000000000003cf00000000000000000),
([c7,c8,c6,a0,d2,b0,c0,f8,c5],0x1000018d0000000000000000007d800000000000000),
([c7,c8,e5,c6,a0,b0,d3,k8,c5],0x10000000000003b0000003000000000000000000),
([c7,c8,c6,d8,a0,b0,d3,s8,c5],0x10000000000000000000002a00000000390000000),
([c7,c8,c6,d0,a0,d2,c0,g0,c5],0x1000000000000000000000000000000000000),
([c7,c8,c6,a0,d2,b0,c0,k8,c5],0x100000500001e0000000000000000002000000000),
([c7,c6,a0,d4,d2,b0,c0,g0,c5],0x100000500010001ae01ef00000000000000000048000000),
([c7,c8,c6,d8,b0,d3,c0,k8,c5],0x10000000000000000000300000000001ee0000000),
([d6,c8,c6,a0,b0,d3,c0,k8,c5],0x100000000000002ec0000003000000000002cc0010000),
([d9,c8,c6,a0,b0,d3,c0,k8,c5],0x1000000000001ee002ec0200000300000000200001e00000),
([c7,c8,c9,a0,b0,c0,f8,g0,c5],0x1000000003cf000000000019c000004f80000000499000000),
([c7,c8,e0,c6,a0,b0,c0,j5,c5],0x100000002b000039000002b0000002c0000001c02a0000001a0),
([c7,c8,c6,d1,a0,b0,c0,j5,c5],0x100000002b00001ee01ee0000000000000001c00000001a00),
([c7,c8,c6,d0,a0,d2,c0,n6,c5],0x10601e000000006b00001ee0000000002bf001e0200002b8000000),
([c7,c8,c6,a0,b0,m7,c0,n6,c5],0x1000000004d001ee000006b001a9003900000000000000000),
([c7,c8,c6,a0,b0,c0,f8,a3V,c5],0x1000000018d0000000000070000000000018d0000000),
([c7,c8,c6,a0,b0,l6,c0,c5,A1],0x1000000000000000000004000002af00000000000),
([c7,c8,c6,a0,b0,c0,f8,c5,r7],0x10000000018d000000000039a00000000000018d000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D7 : List StD := ([
([c7,c6,d0,f4,d2,c0],0x1020207c01ae050018ec018a0007c07c007c0),
([c7,c9,a0,f4,d2,c0],0x1020204f01ae0503ca01fe018a040404f04f04f04f0),
([c7,c6,a0,b0,u7,c5],0x104d05ba0000030303000000),
([c8,c6,a0,G6,c0,c5],0x1000000000000000),
([d6,c8,a0,b0,w9,c5],0x1000192b003030030303000030),
([g5,c8,a0,b0,m9,c5],0x100000419c0700707000000),
([d6,c8,a0,b0,m9,c5],0x10000019c000707000000),
([d6,c8,a0,w0,c0,c5],0x1000192b003030030303000030),
([d6,c8,a0,q9,c0,c5],0x10000002fa002a00002a000),
([g5,c8,l4,b0,c0,c5],0x10007004107007070700000),
([d6,c8,l4,b0,c0,c5],0x100070010700707000000),
([d6,c8,s1,b0,c0,c5],0x100000018002a00002a000),
([c8,k3,a0,b0,d3,c5],0x1000001e0003b00006db000),
([c8,z0,a0,b0,c0,c5],0x100000000000038000),
([c8,B2,a0,b0,c0,c5],0x100000000000038000),
([c8,B3,a0,b0,c0,c5],0x10002a19006906900000048a048a00),
([c8,k9,d8,b0,c0,c5],0x1000192b0018010000490018d9000),
([c8,B1,a0,b0,c0,c5],0x1000001e01e00000038000),
([c8,D6,a0,b0,c0,c5],0x100000000000038000),
([c8,a4B,a0,b0,c0,c5],0x1000000000000000),
([w7,a4u,a0,b0,c0,c5],0x100000000380000000),
([c8,g4,i6,b0,c0,c5],0x10001e93d003a03e3a0000003803800),
([w7,a0,d4,b0,c0,c5],0x1001a00000001a00001a00),
([k9,a0,d4,b0,c0,c5],0x100500000000003000),
([x9,a0,d4,b0,c0,c5],0x1001a005a8001a01001a00001a0069),
([k3,a0,d4,b0,c0,c5],0x100200007f000000000),
([e0,f2,d4,b0,c0,c5],0x10001e9000000003030300),
([c6,a0,g7,d5,c0,c5],0x100004a00000001bb0000),
([c6,a0,o5,d5,c0,c5],0x105f000500000001bb01bb001bb0),
([c6,a0,b0,G5,c0,c5],0x1004b000001018010101aa001c9001aa),
([c6,a0,b0,B0,c0,c5],0x100680000019d01e01e01e000001aa),
([k9,a0,b0,d5,c0,c5],0x100005000000003000),
([k3,a0,b0,d5,c0,c5],0x1007f0000019d01e07f01e0007f00),
([c7,c6,b0,B4,c0,c5],0x100002000300000000),
([c8,h7,a0,b0,i8,c5],0x1000004000000038000),
([c6,a0,e4,b0,f5,c5],0x102aa000000102aa01039805d01c90005d),
([c7,c6,e4,b0,k8,c5],0x100200000300000000),
([c7,c8,c6,d0,d1,d2,d3],0x10006b000000000000006b0000),
([c7,c8,c6,h8,a0,d2,d3],0x10000000000000000040000),
([c7,c8,c9,d1,a0,d2,d3],0x10000028b000000000000400040),
([d9,c8,c6,d1,d8,b0,d3],0x100000004bb0400018ea0000004bb002800),
([c7,c9,c6,a0,f4,d2,c0],0x10006000029a029a029a029a0029a00004f0004f00),
([c7,c6,d0,a0,f4,d2,c0],0x1000601ae0500050000000005007c00),
([c7,c8,c9,a0,d7,d2,d3],0x1000000000000000000000),
([d6,c8,c6,a0,d7,d2,d3],0x100000000001900000000000),
([k6,c8,c6,a0,d7,d2,d3],0x100000040000019990002001900000),
([e8,c8,c6,a0,d7,d2,d3],0x1000000000000000000000),
([d9,c8,c6,a0,d7,d2,d3],0x10000000000018eb0002002fc00000),
([c7,c8,c6,l8,d2,b0,d3],0x1000000000000000000000),
([d6,c8,e5,a0,d2,b0,d3],0x1000000000000000000000),
([c7,c8,c6,a0,d2,e9,d3],0x1000000000000000000000),
([c7,c8,y9,a0,d2,b0,d3],0x1000001e0000000000000000),
([c7,c8,c6,f3,d2,b0,d3],0x1000000000000000000000),
([c7,c8,f7,a0,d2,b0,d3],0x1000000000000000000000),
([c7,c6,a0,d4,d7,d2,d3],0x10000000000000000020000),
([c7,c6,a0,e4,d2,b0,d3],0x10000000000000000002000),
([c7,c6,a0,f4,d7,d2,c0],0x1000202060200000000001ed0201ed001ed02bb),
([c7,c6,a0,o6,d2,b0,c0],0x10000000000000000002000),
([d6,c6,a0,f4,d2,b0,c0],0x102bb00006a0006a00006a029a029a07b0029a029a007b0),
([k6,c6,a0,f4,d2,b0,c0],0x1020500204e000500004e000020004805029a),
([d9,c6,a0,f4,d2,b0,c0],0x1020500204e0004e00004e00002048048005029a),
([c7,c6,a0,d2,b0,e7,d3],0x1000000000000000000000),
([c7,c6,a0,d7,d2,j4,d3],0x1000000000000000000000),
([c7,e5,c6,a0,b0,e3,d3],0x100000000001ea003d000000000),
([c7,c6,d1,a0,b0,e3,d3],0x1000002d900028b0000000001ba00001ba),
([c7,c6,a0,d7,b0,e3,d3],0x100049b0000000000000020000),
([c7,c6,a0,d7,d2,i4,d3],0x1000000000000000000000),
([c7,c6,a0,d7,d2,d5,d3],0x1000000000000000000000),
([c7,e0,c6,d8,b0,e3,c0],0x1000002fe001cf0001cf001001cf002fe0002fe00),
([c7,c6,d0,d8,b0,e3,c0],0x1001f04cf001f002f02f001f000101001f0501f01f01f01),
([c7,c6,d1,d8,b0,e3,c0],0x1018c00001da0002a802f0180002f018001da028902f01da01da018),
([c7,c6,l7,a0,b0,e3,c0],0x10000000000000000050000),
([c7,c9,d8,a0,b0,e3,c0],0x1001f03ca02f0101001bc010000007101bc0501f01bc01bc01),
([d6,c6,d8,a0,b0,e3,c0],0x10000180010000018048e010048e01000010),
([e8,c6,d8,a0,b0,e3,c0],0x100002f001f00000001f001cf01f00001f0),
([A4,c6,d8,a0,b0,e3,c0],0x1018c000289005050000005001cf019d00005b0),
([d9,c6,d8,a0,b0,e3,c0],0x1018c000289005050000005001cf019d00005b0),
([c7,d8,a0,u6,b0,e3,c0],0x10000001018010101cf0101ff03c90001ff01cf01cf01cf01ff01ff),
([c7,c6,d8,b0,e3,w8,c0],0x10180000100000000010104d800004d80),
([c7,c8,c6,a0,d2,d3,n8],0x1000000000000000000000),
([g5,c8,c9,a0,d2,d3,c0],0x10000400000000000000000),
([d6,c8,c9,a0,d2,d3,c0],0x10000400000000000000000),
([k6,c8,c9,a0,d2,d3,c0],0x100004000020000198a0020001a20000),
([e8,c8,c9,a0,d2,d3,c0],0x1000000000000000000000),
([d9,c8,c9,a0,d2,d3,c0],0x100004000019000018e90020003a80000),
([c7,c8,c6,U6,d2,d3,c0],0x10000000000000000002000),
([c7,c8,U5,a0,d2,d3,c0],0x1000000000000000000000),
([c7,c8,c6,n7,d2,d3,c0],0x1000000000000000000000),
([c7,c8,p5,a0,d2,d3,c0],0x1000000000000000000000),
([c7,c9,n5,a0,d2,d3,c0],0x1000000000000000000000),
([c8,c6,a0,m8,b0,d3,c0],0x10038f00390003900003901eb001eb039058f058f000390),
([c8,c6,a0,G1,b0,d3,c0],0x1000000000000000000000),
([c7,c6,d0,d4,d2,d3,c0],0x100060000000000000002000),
([c7,c9,a0,d4,d2,d3,c0],0x100060000000000000002000),
([d9,c6,a0,f4,b0,d3,c0],0x100205000002020003ba0200003c03ba0003ba),
([c7,c8,a0,U4,d2,d3,c0],0x10007000000000000000000),
([c7,c9,a0,b0,e3,d3,c0],0x10000003cc00000070000002000),
([d6,c6,a0,b0,e3,d3,c0],0x100000001ba0000001ea001de0001ea000),
([e8,c6,a0,b0,e3,d3,c0],0x10000000000000000001ea000),
([A4,c6,a0,b0,e3,d3,c0],0x100200202001ba0500001ea002001ea03c006ec001ea),
([d9,c6,a0,b0,e3,d3,c0],0x100200202001ba0500001ea002001ea03c03c01ea001ea),
([c7,c9,a0,d2,i4,d3,c0],0x10000060000000000000000),
([c7,c9,a0,d2,d5,d3,c0],0x1000000000000000000000),
([c8,c6,d8,a0,b0,c0,j7],0x10000101801000001eb018010101eb04bd04bd0101010),
([c8,c6,a0,d2,b0,c0,j7],0x1001900000002d800000059e059900000),
([c8,c6,d8,a0,b0,c0,D0],0x100002b02b01f002b000001f001eb01f01f01f02b02b0),
([c8,c6,a0,d2,b0,d3,y8],0x10000000001e000000000000),
([c8,c6,a0,d2,b0,d3,h9],0x1000000000000000000000),
([c7,c6,a0,e4,d7,d2,c5],0x100002006000000000020201ed01ed01ed04cd),
([c7,c6,a0,e4,m6,b0,c5],0x10000000000000000500000),
([c7,c6,a0,o6,d7,b0,c5],0x102000000000000000200000),
([d6,c6,a0,e4,d7,b0,c5],0x104cd000000000048800000488002aa000),
([d9,c6,a0,e4,d7,b0,c5],0x1020500204e0004e00004e000004880000488),
([c7,c6,a0,e4,j0,b0,c5],0x10501000000000030003000000),
([c7,c8,c9,a0,d2,c0,K1],0x1000000070070070001fe0000000),
([c7,c8,a0,d2,d3,c0,y3],0x1000000700000007000000200),
([c7,c8,a0,d7,d2,d3,p9],0x1000000000000000000000),
([c7,a0,b0,e3,d3,c0,p9],0x10000001df000700000000001ea00),
([c7,c6,d1,a0,b0,q8,c5],0x1000018c00000000000018c0000018c),
([c7,c6,d0,d1,b0,e7,c5],0x1006b0000000000000000000),
([c7,c9,d1,a0,b0,e7,c5],0x100002f00000000000000000),
([c7,c6,d1,d8,b0,e7,c5],0x1018c00000001da000002f018003c801da02f01da01da018),
([d6,c6,d1,a0,b0,e7,c5],0x1018c00018000000059f018000180018000180),
([e8,c6,d1,a0,b0,e7,c5],0x100002f00000000000000001a0),
([c7,c6,l7,a0,b0,e7,c5],0x10000000000000000500000),
([d9,c6,d1,a0,b0,e7,c5],0x1018c0003c8000500000000001e0001a90),
([c7,c8,c9,a0,d2,c0,f8],0x1000000000006fc0000000000),
([d9,c8,c9,a0,b0,c0,f8],0x100000006df000030002d0049900000),
([c7,c6,a0,b0,e3,c0,f8],0x1000000002890004b0005ac003cd03cd0000),
([c7,c6,a0,b0,e3,u7,c5],0x10004d0005ba0500505000199050003ce0000),
([c7,c6,d1,b0,e7,t0,c5],0x103c800000000000000000000),
([d6,c8,e0,a0,b0,c0,j5],0x100002b0002b02a02c002c02c02c03be03be02a02a02c02b02c0),
([c7,c8,c6,a0,b0,f9,j5],0x100002b000000000000500002b0),
([c7,c8,c6,a0,f6,c0,j5],0x100002b000000000000500002b0),
([c7,c8,a5r,a0,b0,c0,j5],0x100002b000000000000500002b0),
([c7,c8,i0,a0,b0,c0,j5],0x100002b000000000000500002b0),
([c8,c6,a0,f2,b0,c0,j5],0x100003900000000001a02b000001d90),
([c8,c6,a0,a5q,b0,c0,j5],0x100005a90002b00000002a0000000),
([c8,c6,a0,i5,b0,c0,j5],0x100005a90002b00000002a0000000),
([c7,c8,c9,a0,d2,d3,n6],0x1000000000000000000000),
([c7,c6,a0,e3,d3,c0,F9],0x100000000000007000000200),
([c7,c6,a0,b0,e3,d3,S8],0x10000000000000000002000),
([c8,c6,d0,a0,p6,c0,c5],0x1001990010010000039c001010106cb06cb0101010),
([c8,c6,d0,a0,q7,c0,c5],0x100000000000001e000018e801e000),
([c7,c8,c9,d1,j0,c0,c5],0x100000000000018fd000000000),
([c7,c8,c9,a0,T6,c0,c5],0x10000000001b0018ff00010000000),
([c7,c8,c9,a0,A9,c0,c5],0x1000010000003a0000002d00002d0),
([g5,c8,c9,a0,j0,c0,c5],0x1000000019c0002d030002d00005903a00),
([d6,c8,c9,a0,j0,c0,c5],0x10000000000030002d0000000),
([c7,c8,c9,a0,T9,c0,c5],0x1000000000000000000000),
([e8,c8,c9,a0,j0,c0,c5],0x10000000000000000006d000),
([d9,c8,c9,a0,j0,c0,c5],0x10000000000030002d0000000),
([c7,c8,c9,a0,j0,c0,c5],0x1000000000000000000000),
([c7,c9,n5,a0,j0,c0,c5],0x10000000500000000000000),
([c7,c8,c6,l8,b0,d3,c5],0x1000000000000000000000),
([c7,c9,G3,a0,b0,d3,c5],0x1004db0000000000700004db00000),
([d6,c8,U1,g9,b0,c0,c5],0x10000000000002c02c00002a02c001a0),
([d6,c8,e0,g9,b0,c0,c5],0x10000000000002c02c00002a02c001a0),
([c7,c8,c6,g9,b0,f9,c5],0x1000000000000000000000),
([c7,c8,c9,l8,d2,c0,c5],0x102000000000059c00020000000),
([c7,c8,c9,l8,b0,c0,c5],0x1000000000000000000000),
([c7,c8,c6,g9,f6,c0,c5],0x1000000000000000000000),
([c7,c8,a5p,g9,b0,c0,c5],0x1000000000000000000000),
([c7,c8,i0,g9,b0,c0,c5],0x1000000000000000000000),
([c7,c9,G3,a0,d2,c0,c5],0x104db0000004db000400000000000),
([c8,B2,d0,a0,b0,c0,c5],0x1000000000000000000000),
([c8,k9,d0,a0,b0,c0,c5],0x1000000000000000000000),
([c8,k3,d0,a0,b0,c0,c5],0x100000000000001e000018de01e007f0),
([g5,c8,l4,a0,b0,c0,c5],0x1000004107004030007070101000000),
([d6,c8,l4,a0,b0,c0,c5],0x10000010700000070700001000590),
([d6,c8,s1,a0,b0,c0,c5],0x1000000180000002a01800002a000590),
([c8,V0,d1,a0,b0,c0,c5],0x100004000000004c004c0000000),
([c8,w7,d1,a0,b0,c0,c5],0x1000000000000000000000),
([c8,B3,d1,a0,b0,c0,c5],0x1000002a000000004000048a01a9000),
([c8,k9,d1,a0,b0,c0,c5],0x1000000000000000000000),
([c8,w7,d8,a0,b0,c0,c5],0x10000000000000001b000000),
([c8,k9,d8,a0,b0,c0,c5],0x10000000000000001b000000),
([c8,x9,d1,a0,b0,c0,c5],0x100002b00000000000000005a80),
([c8,k3,d1,a0,b0,c0,c5],0x100000000000001e000001e007f0),
([c8,k3,S5,a0,b0,c0,c5],0x100000000000001e000001e007f0),
([c8,x9,d8,a0,b0,c0,c5],0x1000002b01f0000000002a001f01f0105a810),
([c8,k3,d8,a0,b0,c0,c5],0x10000000000000002a0018df019d007f0),
([c8,c6,a0,g7,d7,c0,c5],0x1059d00000000000000018be00000),
([c8,c6,a0,o5,d7,c0,c5],0x100000001900000000000000),
([c8,c6,a0,g7,d2,c0,c5],0x10000000000000003bc018bf00003bc0),
([c8,e0,a0,g7,b0,c0,c5],0x1003bc003902a00100003003e303e0000000),
([c8,G4,a0,g7,b0,c0,c5],0x10000000003a0019c00003e04c8000010),
([c8,c6,d1,g7,b0,c0,c5],0x10000000004ba000000018ba00000),
([c8,c9,a0,g7,b0,c0,c5],0x1000000000006f00003e000001d90),
([c8,c6,a0,a4f,b0,c0,c5],0x100000000000000039018bd0000390),
([c8,e5,a0,g7,b0,c0,c5],0x10000000006900000004c800000),
([c8,g4,a0,x8,b0,c0,c5],0x1000002ac03e0001e9000000006cf01000),
([c8,c6,d1,f2,b0,d3,c5],0x1000006ca000000029c04000018bc0000),
([c8,e5,a0,f2,b0,d3,c5],0x1000002cc00000003b000004c90000),
([c8,c9,a0,a59,b0,c0,c5],0x10040040000000400001000000),
([c8,c9,d0,i6,b0,c0,c5],0x10049c01cd049c000040000003e000001d901d901d9),
([c8,c9,a0,i6,d2,c0,c5],0x10000000040000079000018fa004040),
([c8,g4,a0,i6,b0,c0,c5],0x1000003a03e003a03a000000003a02d000),
([c8,c9,d1,i6,b0,c0,c5],0x104040040000040000018f8006ef06ef0040404),
([c8,c9,a0,L2,b0,c0,c5],0x1000000004049c0000000018f9004040),
([c8,c9,a0,a5a,b0,c0,c5],0x1000000004010000000018fb0101010),
([c8,h7,a0,i6,b0,c0,c5],0x100000000000000000380000),
([c9,n5,a0,i6,b0,c0,c5],0x100000000401d900038003a02d000000),
([c8,j3,a0,J6,b0,c0,c5],0x10000004000000000006d8018000),
([c8,c6,a0,f2,b0,n8,c5],0x1000002f80000000000000000),
([c8,c9,a0,f2,d2,c0,c5],0x100000000000001b000000040),
([c8,j3,d1,f2,b0,c0,c5],0x1000002cb0000000000002a9018000),
([c8,e0,d1,f2,b0,c0,c5],0x10000000001e9000000000000),
([c8,g4,a0,f2,b0,c0,c5],0x1000002ac03e0003a000000003a02d000),
([c8,e0,a0,m8,b0,c0,c5],0x103900002a039000000001b0000000),
([c8,e0,d8,G0,b0,c0,c5],0x1000002bd01000100000049006ce01000),
([c8,j3,a0,f2,b0,c0,c5],0x1000002cb0000690000000038069000),
([c8,e0,d8,f2,b0,c0,c5],0x100000010001e90000001b000000),
([c8,c6,a0,a4g,b0,c0,c5],0x1000039000000000001000001d90),
([c8,c6,g9,a4q,b0,c0,c5],0x1000000000000001a0000000),
([c8,c9,d1,f2,b0,c0,c5],0x104000400000400000002a9000040),
([c8,c6,d1,m8,b0,c0,c5],0x10390000000000004000018bb0000),
([c8,e5,d1,f2,b0,c0,c5],0x1000000000000000000000),
([c8,c9,a0,m8,b0,c0,c5],0x10000000040000000004bf00040),
([c8,h7,a0,f2,b0,c0,c5],0x1000000000000000000000),
([c8,p8,a0,a5o,b0,c0,c5],0x1000000000000000000001d90),
([c8,e5,a0,m8,b0,c0,c5],0x103900000000000002a0004bf0000),
([c8,c6,g9,f2,b0,c0,c5],0x1000000000000001a0000000),
([c8,c6,a0,f2,e9,c0,c5],0x1000000000000000000000),
([c8,c6,a0,a4h,b0,c0,c5],0x1000000000000000000000),
([c8,c6,n7,a4r,b0,c0,c5],0x1000002ef0000000000000000),
([c8,p8,a0,f2,b0,c0,c5],0x1000000000000000000001d90),
([c8,p5,a0,a5u,b0,c0,c5],0x1000000000000000000000),
([c8,c6,a0,a4i,b0,c0,c5],0x1000000000000000000000),
([c8,c6,f3,a4t,b0,c0,c5],0x1000000000000000000000),
([c8,c6,n7,f2,b0,c0,c5],0x1000002ef0000000000000000),
([c8,f7,a0,a5w,b0,c0,c5],0x1000000000000000000000),
([c8,c6,f3,f2,b0,c0,c5],0x1000000000000000000000),
([c8,p5,a0,f2,b0,c0,c5],0x1000000000000000000000),
([c8,f7,a0,f2,b0,c0,c5],0x1000000000000000000000),
([c9,n5,a0,f2,b0,c0,c5],0x10000000000000003a000000),
([c8,c6,a0,a4G,b0,c0,c5],0x10280280000028000000404006e806e803d04040),
([c8,c6,a0,o5,d2,c0,c5],0x100000002800000005006da06da0505050),
([c8,z0,a0,o5,b0,c0,c5],0x10050050001000000003e000000),
([c8,k9,a0,o5,b0,c0,c5],0x1002800280002800000000000000),
([c8,c9,a0,o5,b0,c0,c5],0x1005000001000000003bb000000),
([c8,c6,d8,o5,b0,c0,c5],0x1002801900000010000101018dd06d906d90101010),
([c8,c9,a0,y0,b0,c0,c5],0x1002fb000002fb000000003bb000000),
([c8,c6,d0,D4,d2,c0,c5],0x100000000000000000198f05000),
([c8,c6,k1,D4,b0,c0,c5],0x10000000000000001b000000),
([c8,c9,a0,D4,d2,c0,c5],0x10000000000000000019890504040),
([c8,c6,a0,a5x,e9,c0,c5],0x1000000000000000000000),
([c8,c6,a0,q1,e9,c0,c5],0x1000000000000000000000),
([c8,c6,a0,a4w,b0,c0,c5],0x1000000000000000000000),
([c8,c6,f3,a4A,b0,c0,c5],0x1000000000000000000000),
([c8,c6,f3,q1,b0,c0,c5],0x1000000000000000000000),
([c8,f7,a0,q1,b0,c0,c5],0x1000000000000000000000),
([c8,k9,a0,S3,b0,c0,c5],0x1000000000000000000000),
([c8,c9,a0,y1,b0,c0,c5],0x102fb02fb006d00402fb00000002fb006de06de03d00404),
([c8,c9,a0,i5,d2,c0,c5],0x10000000000000000018dc050040),
([c8,c6,a0,a4C,b0,c0,c5],0x100001a000100000000000000),
([c8,z0,a0,i5,b0,c0,c5],0x1000000000000000000000),
([c8,c6,g9,a4H,b0,c0,c5],0x1000000000000000000000),
([c8,c9,d8,i5,b0,c0,c5],0x100000010000000000018db010010),
([c8,c6,g9,i5,b0,c0,c5],0x1000000000000000000000),
([c8,p8,a0,i5,b0,c0,c5],0x1000000000000000000000),
([c9,n5,a0,i5,b0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,l5,b0,y4,c5],0x1000000000000000000000),
([d6,g4,a0,l5,b0,c0,c5],0x10000019000000000000102d0001d),
([c7,A5,a0,l5,b0,c0,c5],0x1000000000000000000000),
([c6,a0,x8,l5,b0,c0,c5],0x1000000000000000000001d0),
([c6,a0,y0,l5,b0,c0,c5],0x1000000000000000000000),
([c7,c9,a0,d4,j0,c0,c5],0x10010050000000002e00102d000002d),
([c7,c6,d0,e4,b0,d3,c5],0x100200000000000000200000),
([c7,c9,a0,e4,b0,d3,c5],0x100200000000000000200000),
([d6,c6,a0,e4,b0,d3,c5],0x1000000000002da00001c802da02aa0001c80),
([e8,c6,a0,e4,b0,d3,c5],0x100000000000000002da00000),
([d9,c6,a0,e4,b0,d3,c5],0x10020500003902020002da0200003c02da0002da),
([d6,e5,a0,d4,b0,d3,c5],0x10000000000002e000000000),
([c7,c6,a0,d4,e9,d3,c5],0x1000000000000000000000),
([c7,c6,a0,s9,b0,d3,c5],0x1000000000000000000000),
([c7,c6,f3,r0,b0,d3,c5],0x1000000000000000000000),
([c7,c6,f3,d4,b0,d3,c5],0x1000000000000000000000),
([c7,f7,a0,d4,b0,d3,c5],0x1000000000000000000000),
([c7,c9,a0,d4,b0,m9,c5],0x1000000000000000000000),
([c7,c6,a0,d4,b0,m9,c5],0x1000000000000000000000),
([c7,c6,a0,V6,b0,f9,c5],0x100000001800000000000000),
([c7,c6,a0,e4,b0,f9,c5],0x100000001800000000000000),
([c7,c6,d0,e4,d2,c0,c5],0x1020050200200006000000207c0207c07c0),
([c7,c6,d0,o6,b0,c0,c5],0x100200000000000000200000),
([d6,c6,d0,e4,b0,c0,c5],0x10000000028a0003ff000003ff00000),
([d9,c6,d0,e4,b0,c0,c5],0x1020204e02004e00489000004e000003ff0003ff),
([c7,c9,a0,e4,d2,c0,c5],0x10200502002000028d0005d0700204f0204f04f0),
([d6,e0,a0,e4,b0,c0,c5],0x101c80007b002c01800003078300780001800180018b),
([d6,G2,a0,e4,b0,c0,c5],0x100000000690003900007805d00001801d),
([c7,c6,a0,e4,f6,c0,c5],0x100000001800000000000000),
([c7,c6,a0,e4,a4O,c0,c5],0x1000000001e00000000200000),
([c7,c9,a0,o6,b0,c0,c5],0x1002000000000000700200000),
([g5,c9,a0,e4,b0,c0,c5],0x1000000002d0005a000005d00000),
([d6,c9,a0,e4,b0,c0,c5],0x1000000002d0005a000005d00000),
([d9,c9,a0,e4,b0,c0,c5],0x1020204e02004e002d04e000002ce00005d0005d),
([d6,c6,a0,o6,b0,c0,c5],0x10000000000039d00007b039d00007b0),
([e8,c6,a0,o6,b0,c0,c5],0x1000000000000000039d0001a00),
([d9,c6,a0,o6,b0,c0,c5],0x1002020002000206dc0002039d000039d03c0039d),
([d6,e5,a0,e4,b0,c0,c5],0x1000000000007e000078000001801d),
([c7,c6,a0,V6,b0,c0,c5],0x100000001800000000000000),
([c7,c6,a0,e4,e9,c0,c5],0x1000000000000000000000),
([c7,i0,a0,e4,b0,c0,c5],0x100000001800000000000000),
([c7,a4N,a0,e4,b0,c0,c5],0x1000000001e00000000200000),
([c7,c6,f3,e4,b0,c0,c5],0x1000000000000000000000),
([c7,f7,a0,e4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,d0,d4,b0,y4,c5],0x1000000000000000000000),
([c7,c6,d0,d4,b0,f9,c5],0x1000000000000000000000),
([c7,c6,a0,d4,b0,y4,c5],0x1000000000000000000000),
([c7,c9,a0,d4,b0,f9,c5],0x1000000000000000000000),
([c7,c6,a0,f4,b0,f9,c5],0x10050000000000000000000),
([c7,c6,d8,k2,b0,f9,c5],0x100000180000000000000000),
([c7,c6,d8,d4,b0,f9,c5],0x100000180000000000000000),
([d6,j3,a0,j2,b0,c0,c5],0x1000007804ce006900000000018048f0001d),
([c7,c6,a0,j2,s2,c0,c5],0x1000003cb02ae004d000004000004000),
([c7,A7,a0,j2,b0,c0,c5],0x10000049a02c90039000004000004000),
([c7,c6,f3,j2,b0,c0,c5],0x1000000000000000000000),
([c7,c6,d0,f4,d2,c0,c5],0x10200002060000000000005000),
([d6,c6,d0,d4,d2,c0,c5],0x10000007c0000000000006cc000),
([k6,c6,d0,d4,d2,c0,c5],0x102005050207c000000000002007c0506cc),
([d9,c6,d0,d4,d2,c0,c5],0x1020000207c0000000000007c000),
([d6,g4,d0,d4,b0,c0,c5],0x10000002c000000000001018f00058),
([d6,e0,d0,d4,b0,c0,c5],0x1000000007e00000000010001d8058),
([c7,c6,d0,d4,f6,c0,c5],0x1000000000000000000000),
([d6,c6,d0,f4,b0,c0,c5],0x1006a000000000006a000006a000),
([d9,c6,d0,f4,b0,c0,c5],0x10204e0002000000004e000004e000),
([d6,e5,d0,d4,b0,c0,c5],0x100000000000000000000058),
([c7,c6,A6,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c6,d0,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c6,d0,s9,b0,c0,c5],0x1000000000000000000000),
([c7,c6,A6,r0,b0,c0,c5],0x1000000000000000000000),
([c7,A5,d0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,i0,d0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,A6,d4,b0,c0,c5],0x1000000000000000000000),
([c7,f7,d0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c9,a0,V4,b0,c0,c5],0x100200000000000000200000),
([c7,c6,a0,V4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,a4I,b0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,a4K,b0,c0,c5],0x1007b00000000000400000000),
([c7,c6,a0,a4L,b0,c0,c5],0x1000000000000000000000),
([c7,c9,a0,f4,d2,c0,c5],0x102000020603ca00000000004f0004f0),
([g5,c9,a0,d4,d2,c0,c5],0x100004f004f000000029d000000040),
([d6,c9,a0,d4,d2,c0,c5],0x100004f004f000000029d000000040),
([k6,c9,a0,d4,d2,c0,c5],0x1020004f0204f00000000000200040),
([d9,c9,a0,d4,d2,c0,c5],0x1020004f0204f00000000000400040),
([g5,g4,a0,d4,b0,c0,c5],0x10000002fd002d018f00000000000029),
([d6,g4,a0,d4,b0,c0,c5],0x10000002c002d00000000010000),
([d6,e0,a0,f4,b0,c0,c5],0x1007b0007b02c000000005e0004b00001d),
([d6,e0,d8,k2,b0,c0,c5],0x1000001800018000000029b0010000),
([d6,j3,a0,d4,b0,c0,c5],0x10000078048d0069000000000180000),
([d6,e0,d8,d4,b0,c0,c5],0x100000180007e00000002e0010001d80),
([c7,c6,a0,a4R,b0,c0,c5],0x100001c00000000000000000),
([c7,c6,a0,d4,q9,c0,c5],0x1000007e02dc0000002dc000000000),
([c7,c6,l8,a5t,b0,c0,c5],0x1000000000000000000000),
([c7,w1,a0,d4,f6,c0,c5],0x1000000000000000000000),
([c7,c9,a0,d4,f6,c0,c5],0x1000000000000000000000),
([c7,c6,a0,f4,f6,c0,c5],0x10050000000000000000000),
([c7,c6,d8,k2,f6,c0,c5],0x100000180000000000000000),
([c7,c6,a0,d4,s2,c0,c5],0x1000003cb02ae004d0000000000000),
([c7,c6,d8,d4,f6,c0,c5],0x100000180000000000000000),
([g5,c9,a0,f4,b0,c0,c5],0x1006a00000006a000007400000040),
([d6,c9,a0,f4,b0,c0,c5],0x1006a00000006a00000700000040),
([d9,c9,a0,f4,b0,c0,c5],0x10204e000200004e00000000400040),
([g5,h7,a0,d4,b0,c0,c5],0x100000000000000000000029),
([d6,h7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c9,a0,G7,b0,c0,c5],0x100000000070007000002de0002de0),
([c7,c9,l4,G9,b0,c0,c5],0x1000005a02bc00070007000002bc0002bc0),
([c7,w2,a0,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c9,a0,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c9,l4,d4,b0,c0,c5],0x1000005a02bc00070007000002bc0002bc0),
([c7,c9,a0,s9,b0,c0,c5],0x1000000000000000000000),
([c7,c9,f3,r0,b0,c0,c5],0x1000000000000000000000),
([c7,w1,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c9,f3,d4,b0,c0,c5],0x1000000000000000000000),
([c7,w2,a0,d4,b0,c0,c5],0x1000000000000000000000),
([d6,e5,a0,f4,b0,c0,c5],0x10000000000000000000001d),
([c7,c6,a0,f4,e9,c0,c5],0x10020000000000000000000),
([c7,i0,a0,f4,b0,c0,c5],0x10050000000000000000000),
([c7,c6,f3,f4,b0,c0,c5],0x10020000000000000000000),
([c7,f7,a0,f4,b0,c0,c5],0x10020000000000000000000),
([d6,c6,a0,d4,e9,c0,c5],0x1000000000000000000000),
([d6,c6,a0,s9,b0,c0,c5],0x1000000000000000000000),
([d6,c6,f3,r0,b0,c0,c5],0x1000000000000000000000),
([d6,c6,f3,d4,b0,c0,c5],0x1000000000000000000000),
([K8,f7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([d6,f7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,i0,d8,k2,b0,c0,c5],0x100000180000000000000000),
([c7,c6,f3,k2,b0,c0,c5],0x1000000000000000000000),
([c7,c6,l8,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,G7,b0,c0,c5],0x10000000000007000000000),
([c7,c6,a0,V5,b0,c0,c5],0x10000000000003bd000000000),
([c7,c6,l4,G9,b0,c0,c5],0x1000005a02bc0000001fd000000000),
([c7,c6,s1,W9,b0,c0,c5],0x1000007e0399000000399000000000),
([c7,c6,a0,a4J,b0,c0,c5],0x1000000000000000000000),
([D5,c6,a0,d4,e9,c0,c5],0x1000000000000000000000),
([e8,c6,a0,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c6,a0,s9,e9,c0,c5],0x1000000000000000000000),
([c7,c6,f3,r0,e9,c0,c5],0x1000000000000000000000),
([c7,c6,f3,d4,e9,c0,c5],0x1000000000000000000000),
([d9,c6,a0,d4,e9,c0,c5],0x10000001ac000000000000000),
([c7,f7,a0,d4,e9,c0,c5],0x1000000000000000000000),
([o0,c6,a0,d4,e9,c0,c5],0x1000000000000000000000),
([c7,c6,a0,d4,e9,c0,c5],0x1000000000000000000000),
([e8,c6,a0,s9,b0,c0,c5],0x1000000000000000000000),
([e8,c6,f3,r0,b0,c0,c5],0x1000000000000000000000),
([e8,c6,f3,d4,b0,c0,c5],0x1000000000000000000000),
([e8,f7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,a4Q,b0,c0,c5],0x1000000000000000000000),
([c7,c6,y7,a5n,b0,c0,c5],0x1000000000000000000000),
([c7,i0,d8,d4,b0,c0,c5],0x100000180000000000000000),
([c7,y9,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,l4,d4,b0,c0,c5],0x1000005a070000001fd000000000),
([c7,c6,s1,d4,b0,c0,c5],0x1000007e03990000001fd000000000),
([d9,c6,a0,s9,b0,c0,c5],0x1000000000000000000000),
([c7,f7,a0,s9,b0,c0,c5],0x1000000000000000000000),
([o0,c6,a0,s9,b0,c0,c5],0x1000000000000000000000),
([d9,c6,f3,r0,b0,c0,c5],0x100000019e000000000000000),
([c7,f7,f3,r0,b0,c0,c5],0x1000000000000000000000),
([o0,c6,f3,r0,b0,c0,c5],0x1000000000000000000000),
([c7,c6,f3,r0,b0,c0,c5],0x1000000000000000000000),
([c7,c6,y7,d4,b0,c0,c5],0x1000000000000000000000),
([c7,A5,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,A7,a0,d4,b0,c0,c5],0x10000049a02c900390000000000000),
([d9,c6,f3,d4,b0,c0,c5],0x100000019e000000000000000),
([c7,f7,f3,d4,b0,c0,c5],0x1000000000000000000000),
([o0,c6,f3,d4,b0,c0,c5],0x1000000000000000000000),
([c7,c6,f3,d4,b0,c0,c5],0x1000000000000000000000),
([c7,D3,a0,d4,b0,c0,c5],0x1000000000000000000000),
([d9,f7,a0,d4,b0,c0,c5],0x10000007f000000000000000),
([o0,f7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c7,f7,a0,d4,b0,c0,c5],0x1000000000000000000000),
([c6,a0,f2,e4,b0,c0,c5],0x101c80007b00039000002a9002a9005d018001801d05d),
([c6,a0,q1,e4,b0,c0,c5],0x10000000200000000000000),
([c6,a0,i5,e4,b0,c0,c5],0x100000001d0000180000000005d0),
([c6,a0,J6,j2,b0,c0,c5],0x1000000000000000000001d0),
([c6,d1,f2,j2,b0,c0,c5],0x1000002a900000000000004000),
([c6,a0,g7,d4,b0,c0,c5],0x1003bc007b0003900000018f0018f018f001d9001a1018f),
([c6,d0,x8,d4,b0,c0,c5],0x10000000038e018f0000000001d900580),
([c9,a0,i6,d4,b0,c0,c5],0x1004004000403a01d905aa00401d90000003a0293a0),
([c6,d0,f2,d4,b0,c0,c5],0x100000000018f0000000001d900580),
([c6,a0,f2,f4,b0,c0,c5],0x1007b0007b00007b0000000004001d0),
([c6,a0,G0,k2,b0,c0,c5],0x100000180006bb010000000001000),
([c6,d1,f2,d4,b0,c0,c5],0x1000002a900000000000004000),
([c9,a0,f2,d4,b0,c0,c5],0x1004004000401d801d9000401d90000003a0291d80),
([c6,a0,m8,d4,b0,c0,c5],0x10390000390000390000000004000),
([e5,a0,f2,d4,b0,c0,c5],0x10000018069000000000000000),
([c6,a0,S1,j2,b0,c0,c5],0x10000000400000000000000),
([c6,a0,y1,j2,b0,c0,c5],0x100000498000040000000004000),
([c6,a0,o5,d4,b0,c0,c5],0x10050050001a000010000000000),
([c6,d0,y0,d4,b0,c0,c5],0x1000000000000000000000),
([c6,a0,y0,d4,b0,c0,c5],0x1000000000000000000000),
([c6,a0,q1,f4,b0,c0,c5],0x1001f00000001d0000000001f000),
([c6,a0,S2,k2,b0,c0,c5],0x1000000000000000000000),
([c6,a0,G1,d4,b0,c0,c5],0x100000200001a0000000001a000),
([c6,a0,y1,d4,b0,c0,c5],0x100000498000040000000004000),
([c6,d0,i5,d4,b0,c0,c5],0x1000000000000000000000),
([c6,a0,i5,f4,b0,c0,c5],0x1005000000050000000004000),
([c6,d8,i5,k2,b0,c0,c5],0x1000001800001000000000100029b),
([c9,a0,i5,d4,b0,c0,c5],0x1004004000290000100000000003a),
([c6,d8,i5,d4,b0,c0,c5],0x100000180000100000000010002e),
([c6,a0,g7,U7,b0,c0,c5],0x100004ca00000000000000000),
([c9,a0,i6,W7,b0,c0,c5],0x1004004000403a01d9000401d90000003a0293a0),
([c6,a0,e4,a4n,b0,c0,c5],0x1000018ce01c9000000000005d0001d0018),
([c6,a0,o5,V1,b0,c0,c5],0x1005005000000010000000006bc0),
([c6,a0,G1,a4v,b0,c0,c5],0x100000200001a0000000001a000),
([c6,a0,e4,a4y,b0,c0,c5],0x10000200000000000000000),
([c6,a0,e4,a4E,b0,c0,c5],0x100001d00000000000000000),
([c7,c8,a0,y2,d2,c0,c5],0x1029e00000000007070500000000),
([d9,c8,a0,y2,b0,c0,c5],0x10000000000002ce02ce00000000),
([c8,c9,i5,v8,b0,c0,c5],0x10000000003bb000000003a02d03a00),
([c7,a0,k2,y2,b0,c0,c5],0x100000029b002f03c90000000003c9000),
([c7,a0,d4,y2,b0,c0,c5],0x10000002e002f03c90000000003c9000),
([c7,c9,a0,a5c,b0,c0,c5],0x100400400000000003a0380380000038),
([c7,c9,a0,a5d,b0,c0,c5],0x1000000000000000000000),
([c7,a0,o6,a4M,b0,c0,c5],0x100000000070000005e039d00000),
([c8,c6,a0,q7,b0,d3,c5],0x100280000000000000000000),
([c8,k9,a0,d7,b0,c0,c5],0x100190000019000000030000000),
([c8,D6,a0,d7,b0,c0,c5],0x100000000001e00000000000),
([c8,k3,a0,d7,b0,c0,c5],0x10000000000690000000007f00),
([c8,c6,a0,p6,d2,c0,c5],0x10000000000000003d018cd000018a0),
([c8,e0,a0,p6,b0,c0,c5],0x1003d02a03d0001001010103d0101004cc04cc01010101),
([c8,U9,a0,p6,b0,c0,c5],0x100000000010105a00001000000),
([c8,c9,a0,p6,b0,c0,c5],0x1000000000103a019f00001000000),
([c8,c6,a0,a4l,b0,c0,c5],0x10000000001990000003d018cc00005a0),
([c8,e5,a0,p6,b0,c0,c5],0x1000000000069000003d000000),
([c8,c6,a0,q7,d2,c0,c5],0x102800000000000000028000020),
([c8,B1,a0,q7,b0,c0,c5],0x10000000001e01e00000000000),
([c8,c9,a0,q7,b0,c0,c5],0x10000000001e000000000000),
([c8,k3,a0,q7,b0,c0,c5],0x100000000000000000007f00),
([c8,c6,a0,G6,b0,c0,c5],0x1000000000000000000000),
([d6,c8,a0,w0,b0,c0,c5],0x1000192b001900003000301010300100030),
([d6,c8,a0,q9,b0,c0,c5],0x10000000002fa000000000000),
([c8,a5s,a0,d2,b0,c0,c5],0x10003d002a000000000000199a0505050),
([c8,k9,a0,d2,b0,c0,c5],0x100019002a00000000000018da0505050),
([c8,H0,a0,d2,b0,c0,c5],0x1000000000069000000000020),
([c8,k3,a0,d2,b0,c0,c5],0x10000000000690000000007f020),
([c6,a0,d4,p6,b0,c0,c5],0x10018a005a00018a000000100048b0001a001),
([c6,a0,d4,q7,b0,c0,c5],0x1002001a000200000000000000),
([c7,c6,d4,A9,b0,c0,c5],0x100500000500000000000000),
([c8,h7,a0,b0,J7,c0,c5],0x10000000000019000019000000),
([c8,c9,a0,b0,A3,c0,c5],0x1000000000000000000000),
([c6,a0,d4,b0,A3,c0,c5],0x1000000000000000000000),
([c7,c9,d0,a0,e7,c0,c5],0x100002f00000000701af070000000),
([e8,c6,d0,a0,e7,c0,c5],0x100002f000000000000001a001d0),
([c7,c9,d0,d1,d5,c0,c5],0x1000000000000000000000),
([e8,c6,d0,d1,d5,c0,c5],0x1006b000000000000000001a00),
([c7,c9,d0,a0,e3,c0,c5],0x10000500505005007001af0706c0501a0501a01a0),
([e8,c6,d0,a0,e3,c0,c5],0x10000506b0000000000001a000580),
([c7,c9,k1,a0,i4,c0,c5],0x1006fd00005c0000000001ab000000),
([c7,c9,d0,d8,d5,c0,c5],0x100502f0001f00000000700501f01f01f01f01),
([g5,c9,d0,a0,d5,c0,c5],0x100001000000070002d01bb00002d010),
([d6,c9,d0,a0,d5,c0,c5],0x1002ab01cd0101cd0000000002d0001002d010),
([c7,c9,k1,a0,d5,c0,c5],0x100500001f0000000003f000000),
([d9,c9,d0,a0,d5,c0,c5],0x100500500000000002d0001e0000),
([e8,c6,d0,d8,d5,c0,c5],0x100502f0000000000018d80001f0001f0),
([c7,c9,a0,b0,e7,d3,c5],0x1000020000000070000200000),
([d6,c6,a0,b0,e7,d3,c5],0x10000000000039f000019039f00006e0),
([e8,c6,a0,b0,e7,d3,c5],0x1000000000000000039f01a0000),
([d9,c6,a0,b0,e7,d3,c5],0x100000001c805000039f0020003c0039f0039f),
([c7,c6,a0,b0,V9,f9,c5],0x100000001800000000000000),
([c7,c6,a0,b0,e7,f9,c5],0x100000001800000000000000),
([c7,c9,a0,b0,q8,c0,c5],0x1000020000000005e000200000),
([d6,c6,a0,b0,q8,c0,c5],0x10000000018c0002db00001902db00004a0),
([e8,c6,a0,b0,q8,c0,c5],0x100000000000000002db001a000),
([A4,c6,a0,b0,q8,c0,c5],0x10000004da018c018c0200006eb0200003c04da006eb),
([d9,c6,a0,b0,q8,c0,c5],0x10000006dd018c018c01900002db0200003c02db002db),
([c7,c9,a0,d2,t7,c0,c5],0x1006fe000028d000000000000000),
([k6,c6,a0,b0,t7,c0,c5],0x1004da00000000000000001a000),
([d6,e0,a0,b0,e7,c0,c5],0x10190190002c02c0180000180180180190001801800018b),
([c7,c6,a0,b0,V9,c0,c5],0x100000001800000000000000),
([c7,c6,a0,f6,a5m,c0,c5],0x100000001800000000000000),
([c7,c9,a0,d2,e7,c0,c5],0x102020000000000000000000),
([g5,c9,a0,b0,e7,c0,c5],0x10000000002d0070000000000),
([d6,c9,a0,b0,e7,c0,c5],0x10000000002d01cd07000019000000),
([d9,c9,a0,b0,e7,c0,c5],0x1020200000002d000000000000),
([d6,S6,a0,b0,e7,c0,c5],0x10000000018069000000180000001d),
([d6,e5,a0,b0,e7,c0,c5],0x10000000018069000000180000001d),
([c7,c6,a0,f6,e7,c0,c5],0x100000001800000000000000),
([c7,c6,a0,e9,e7,c0,c5],0x1000000001e01e000000000000),
([c7,c6,a52,b0,e7,c0,c5],0x1000000000000000000000),
([c7,i0,a0,b0,e7,c0,c5],0x100000001800000000000000),
([c7,c6,f3,b0,e7,c0,c5],0x1000000000000000000000),
([c7,a51,a0,b0,e7,c0,c5],0x1000000001e01e000000000000),
([c7,f7,a0,b0,e7,c0,c5],0x1000000001e01e000000000000),
([c6,a0,f2,b0,e7,c0,c5],0x106e04a000006e00000000000001d0),
([c6,a0,i5,b0,e7,c0,c5],0x100000001d0000180000000001aa0),
([c7,d8,a0,K3,d5,c0,c5],0x100501800001fa01802ca0100102ca07001ec02ca02ca01ec02ca01fb2ca),
([d6,h7,a0,b0,j4,c0,c5],0x100000000000190000190000001d),
([c7,c6,a0,e9,j4,c0,c5],0x1000000000000000000000),
([c7,c6,y7,b0,j4,c0,c5],0x10000190000000000001900000),
([c7,D3,a0,b0,j4,c0,c5],0x1000000000000000000000),
([c6,a0,b0,J7,j4,c0,c5],0x100000000000000000001d001),
([c6,a0,b0,A3,j4,c0,c5],0x1000000000000000000000),
([c6,a0,p6,b0,U8,c0,c5],0x10018a000000000000100000001),
([c6,a0,q7,b0,V3,c0,c5],0x10020000000000001e0000000),
([c7,c6,a0,b0,a4S,c0,c5],0x1000000000000000000000),
([c7,c6,a0,b0,a4T,c0,c5],0x1001df00000000000001a9000000),
([c7,c6,a0,b0,G8,c0,c5],0x1004a0000000000000000000),
([c7,c6,a0,b0,a4W,c0,c5],0x1000000004a000004a04a0003cd03cd000),
([c7,c6,d1,b0,J9,c0,c5],0x1004a0000000000000000000),
([c7,c9,a0,b0,J9,c0,c5],0x1004a0000000000000000000),
([c7,c6,a0,b0,a4X,c0,c5],0x1000000000000000000000),
([c7,c9,a0,j0,T5,c0,c5],0x1004a0000000000000000000),
([d6,e5,a0,b0,d5,d3,c5],0x10000000000003f000000000),
([c7,c6,a0,b0,s0,d3,c5],0x1000000000000000000000),
([c7,c6,a0,e9,q0,d3,c5],0x1000000000000000000000),
([c7,c6,a0,e9,d5,d3,c5],0x1000000000000000000000),
([c7,c6,f3,b0,d5,d3,c5],0x1000000000000000000000),
([c7,f7,a0,b0,d5,d3,c5],0x1000000000000000000000),
([c7,c6,a0,b0,d5,w9,c5],0x100018000000300030003005f0005f0),
([c7,c6,a0,b0,W0,c0,c5],0x100000000001e00000000000),
([c7,c6,a0,b0,d5,y4,c5],0x1000000000000000000000),
([c7,c6,a0,b0,e3,f9,c5],0x1000000000000000003ce0000),
([c7,c9,a0,b0,d5,f9,c5],0x1000000000000000000000),
([c7,c6,d8,b0,d5,f9,c5],0x1000180000000000001fa005f0005f0),
([c7,c9,a0,j0,d5,c0,c5],0x10050000000000000000000),
([d6,e0,a0,b0,e3,c0,c5],0x101de0019000000000033d00004b00001d),
([g5,c9,a0,b0,e3,c0,c5],0x100000001002d00700700000000),
([d6,c9,a0,b0,e3,c0,c5],0x100000001002d02ab07001ab00000000),
([A4,c9,a0,b0,e3,c0,c5],0x10200200005002d050000000200050),
([d9,c9,a0,b0,e3,c0,c5],0x10200200005002d050000000200050),
([d6,e5,a0,b0,e3,c0,c5],0x1000000018006900003d000000001d),
([c7,W4,a0,b0,e3,c0,c5],0x1000000000000000004d90000),
([c7,c6,L1,b0,e3,c0,c5],0x10200000018004d000002002019e0202019e03d),
([c7,c6,a0,f6,e3,c0,c5],0x1000000000000000005b80000),
([c7,W5,a0,b0,e3,c0,c5],0x1000000019d001a9000000007f0007f0),
([c7,c6,a0,e9,e3,c0,c5],0x1000000019d004d000000001ac0001ac0),
([c7,i0,a0,b0,e3,c0,c5],0x1000000000000000004d90000),
([c7,c6,f3,b0,e3,c0,c5],0x1000000018004d0000000019e00019e0),
([c7,f7,a0,b0,e3,c0,c5],0x1000000019d001a9000000007f0007f0),
([g5,c9,a0,d2,i4,c0,c5],0x10000000004f0000018fc0000000),
([d6,c9,a0,d2,i4,c0,c5],0x10000000004f000001ab0000000),
([k6,c9,a0,d2,i4,c0,c5],0x10000000004f0000000000050),
([d9,c9,a0,d2,i4,c0,c5],0x10000000004f0000000000050),
([c7,c6,l8,b0,i4,c0,c5],0x1005b90000000000000000000),
([c7,y9,a0,b0,i4,c0,c5],0x100000000001e00000000000),
([c7,c6,a0,e9,i4,c0,c5],0x1000000000000000000000),
([g5,g4,a0,b0,d5,c0,c5],0x1000002c00002fd01bb00000000002d029),
([d6,g4,a0,b0,d5,c0,c5],0x100019002c00002c0000000010002d01d),
([d6,j3,a0,b0,d5,c0,c5],0x10001800000048d00000000180006901d),
([d6,e0,d8,b0,d5,c0,c5],0x1000180000000000001ec00100010),
([c7,c6,a0,b0,V7,c0,c5],0x10001800000000039e00039e005f0005f0),
([c7,c6,a0,b0,V8,c0,c5],0x1000000000000000000000),
([c7,c6,a0,w0,W6,c0,c5],0x100018000000300030003005f0005f0),
([c7,c6,a0,q9,X0,c0,c5],0x10000000002dc000000000000),
([c7,c9,a0,b0,K0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,b0,a4U,c0,c5],0x1000000000000000000000),
([c7,c6,a0,b0,a4V,c0,c5],0x1000000000000000002af0002af0),
([c7,c6,d8,b0,K0,c0,c5],0x1000180000000000001fa005f0005f0),
([c7,w1,a0,f6,A8,c0,c5],0x1000000000000000000000),
([c7,c9,a0,f6,A8,c0,c5],0x1000000000000000000000),
([c7,w1,a0,b0,A8,c0,c5],0x1000000000000000000000),
([c7,c6,a0,s2,a5g,c0,c5],0x1000190000002ae000000002ae0002ae0),
([c7,c6,d8,f6,A8,c0,c5],0x1000180000000000001fa005f0005f0),
([g5,c9,a0,d2,d5,c0,c5],0x1000000000000003f0000000),
([d6,c9,a0,d2,d5,c0,c5],0x1000000000000003f0000000),
([k6,c9,a0,d2,d5,c0,c5],0x10000000000000000000050),
([d9,c9,a0,d2,d5,c0,c5],0x10000000000000000000050),
([g5,h7,a0,b0,d5,c0,c5],0x100000000000000000000029),
([d6,h7,a0,b0,d5,c0,c5],0x10000000000000000000001d),
([c7,w1,a0,f6,d5,c0,c5],0x1000000000000000000000),
([c7,c9,a0,f6,d5,c0,c5],0x1000000000000000000000),
([c7,c9,a0,b0,s0,c0,c5],0x100000000001e00000000000),
([c7,w2,a0,e9,q0,c0,c5],0x100000000001e00000000000),
([c7,c9,a0,e9,q0,c0,c5],0x1000000000000000000000),
([c7,w2,a0,b0,q0,c0,c5],0x100000000001e00000000000),
([c7,w2,a0,e9,d5,c0,c5],0x100000000001e00000000000),
([c7,c9,a0,e9,d5,c0,c5],0x1000000000000000000000),
([c7,w1,a0,b0,d5,c0,c5],0x1000000000000000000000),
([c7,c9,f3,b0,d5,c0,c5],0x1000000000000000000000),
([c7,w2,a0,b0,d5,c0,c5],0x100000000001e00000000000),
([c7,a56,a0,b0,s0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,b0,a4Z,c0,c5],0x1000000000000000000000),
([d6,c6,a0,b0,s0,c0,c5],0x1000000000000000000000),
([d6,c6,a0,e9,q0,c0,c5],0x1000000000000000000000),
([d6,c6,a0,e9,d5,c0,c5],0x1000000000000000000000),
([d6,c6,f3,b0,d5,c0,c5],0x1000000000000000000000),
([K8,f7,a0,b0,d5,c0,c5],0x1000000000000000000000),
([d6,f7,a0,b0,d5,c0,c5],0x1000000000000000000000),
([c7,c6,l8,b0,d5,c0,c5],0x1005b90000000000000000000),
([c7,c6,a0,w0,d5,c0,c5],0x100018000000300030003005f0005f0),
([c7,c6,a0,q9,d5,c0,c5],0x10000000002dc000000000000),
([c7,c6,d8,f6,d5,c0,c5],0x1000180000000000001fa005f0005f0),
([c7,c6,a0,s2,d5,c0,c5],0x1000190000002ae000000002ae0002ae0),
([e8,c6,a0,b0,s0,c0,c5],0x100000000001e00000000000),
([a55,c6,a0,b0,s0,c0,c5],0x1000000000000000000000),
([D5,c6,a0,e9,q0,c0,c5],0x100000000001e00000000000),
([e8,c6,a0,e9,q0,c0,c5],0x1000000000000000000000),
([c7,c6,f3,b0,s0,c0,c5],0x1000000000000000000000),
([d9,c6,a0,b0,s0,c0,c5],0x1000000000000000000005f0),
([c7,f7,a0,b0,s0,c0,c5],0x1000000000000000000000),
([o0,c6,a0,b0,s0,c0,c5],0x1000000000000000000000),
([D5,c6,a0,e9,d5,c0,c5],0x100000000001e00000000000),
([e8,c6,a0,e9,d5,c0,c5],0x1000000000000000000000),
([e8,c6,f3,b0,d5,c0,c5],0x1000000000000000000000),
([e8,f7,a0,b0,d5,c0,c5],0x100000000001e00000000000),
([c7,c6,f3,e9,q0,c0,c5],0x1000000000000000000000),
([d9,c6,a0,e9,q0,c0,c5],0x10000000001ac000000000005f0),
([c7,f7,a0,e9,q0,c0,c5],0x1000000000000000000000),
([o0,c6,a0,e9,q0,c0,c5],0x1000000000000000000000),
([c7,c6,a0,e9,q0,c0,c5],0x1000000000000000000000),
([c7,i0,d8,b0,d5,c0,c5],0x1000180000000000001fa005f0005f0),
([c7,y9,a0,b0,d5,c0,c5],0x100000000001e00000000000),
([c7,c6,s1,b0,d5,c0,c5],0x1000000000399000000000000),
([c7,c6,f3,e9,d5,c0,c5],0x1000000000000000000000),
([d9,c6,a0,e9,d5,c0,c5],0x10000000001ac000000000005f0),
([c7,f7,a0,e9,d5,c0,c5],0x1000000000000000000000),
([o0,c6,a0,e9,d5,c0,c5],0x1000000000000000000000),
([c7,c6,a0,e9,d5,c0,c5],0x1000000000000000000000),
([c7,c6,y7,b0,d5,c0,c5],0x1000000000000000000000),
([c7,A5,a0,b0,d5,c0,c5],0x1000000000000000000000),
([c7,A7,a0,b0,d5,c0,c5],0x1000190000002c9000000002c90002c90),
([d9,c6,f3,b0,d5,c0,c5],0x100000000019e000000000005f0),
([c7,f7,f3,b0,d5,c0,c5],0x1000000000000000000000),
([o0,c6,f3,b0,d5,c0,c5],0x1000000000000000000000),
([c7,c6,f3,b0,d5,c0,c5],0x1000000000000000000000),
([c7,D3,a0,b0,d5,c0,c5],0x1000000000000000000000),
([d9,f7,a0,b0,d5,c0,c5],0x10000000007f000000000005f0),
([o0,f7,a0,b0,d5,c0,c5],0x1000000000000000000000),
([c7,f7,a0,b0,d5,c0,c5],0x1000000000000000000000),
([c6,a0,g7,b0,d5,c0,c5],0x1000000000000000000001a0),
([c6,a0,f2,b0,e3,c0,c5],0x10004a00004b004b00000006c006c001d0),
([c9,a0,i6,b0,d5,c0,c5],0x100000000002d00002d006f0000292d02d),
([c6,d1,f2,b0,d5,c0,c5],0x100000000000000000000018),
([c9,a0,f2,b0,d5,c0,c5],0x1000000000000002d006f00002902d),
([c6,a0,m8,b0,d5,c0,c5],0x1004b06e00000000000001ec00001ec0),
([e5,a0,f2,b0,d5,c0,c5],0x10000000000000690000000069),
([c6,a0,o5,b0,d5,c0,c5],0x100500500000001000000001bb00),
([c6,a0,y0,b0,d5,c0,c5],0x1005f005f00000005f0000000000),
([c6,a0,W2,b0,e3,c0,c5],0x100000001d001d05050050500000500),
([c6,a0,i5,b0,e3,c0,c5],0x100000001d001d0505f00000000500),
([c6,a0,y1,b0,d5,c0,c5],0x105f05f01900001d0003d05f000000003d05f0),
([c9,a0,i5,b0,d5,c0,c5],0x1005005000290000100000000002d),
([c6,d8,i5,b0,d5,c0,c5],0x1005f018000000010000000001001ec),
([c6,a0,p6,b0,d5,c0,c5],0x10018a00000000000010000001a01),
([c6,a0,q7,b0,d5,c0,c5],0x10020000000000001e0000000),
([c6,a0,b0,A3,d5,c0,c5],0x1005f0000000000000000000),
([c7,c6,d8,b0,e3,c0,i3],0x10180001000000000001fa005f0005f0),
([c7,c6,a0,b0,e3,d3,g6],0x1000000000000000000000),
([c6,a0,b0,e7,a4o,c0,c5],0x100190000000000180000001d00018),
([c6,a0,b0,e7,a4F,c0,c5],0x1001d00000000001e000000000),
([c7,a0,b0,q8,a50,c0,c5],0x100000000005e00003002db00000),
([c7,c8,c9,d0,r9,c0,c5],0x100100000003a00003bf0002d00002d0),
([c7,c8,c6,d0,i7,c0,c5],0x10000000006b000198e06b000006b000),
([c7,c8,c9,k1,m7,c0,c5],0x1000000000100198c00100000000),
([c7,c8,c9,d0,m7,c0,c5],0x100000000000003bf0002d00002d0),
([c7,c8,c9,a0,i7,c0,c5],0x1040004000004006fb06fb004040406fa0406fa040),
([c8,c6,a0,b0,a4j,c0,c5],0x1005a00000000030000000000),
([c8,c6,a0,b0,a4D,c0,c5],0x1000000000000000000000),
([c7,c8,c9,d2,y6,c0,c5],0x100000000000198d00500000000),
([c7,c8,c9,b0,y6,c0,c5],0x1000000000000000000000),
([c8,k3,a0,b0,j8,c0,c5],0x100200000000000000007f000),
([c7,c6,a0,o6,K9,c0,c5],0x10000000000000070020001a00),
([c7,c6,a0,b0,u7,c0,c5],0x101e00000018000003000000000),
([c7,c6,d0,b0,t0,c0,c5],0x100000000000000303000000),
([c7,c6,S7,b0,t0,c0,c5],0x1001900000190000000018000000),
([c7,c6,a0,b0,z1,c0,c5],0x1000000006ea0003003003000000),
([c7,c6,d1,b0,t0,c0,c5],0x1006ea0000019000000003000000),
([c7,c9,a0,b0,t0,c0,c5],0x100000000000003a00102d000002d),
([c7,c6,a0,b0,a4Y,c0,c5],0x10000000000000001804d0000018),
([c7,c6,a0,b0,a4P,c0,c5],0x100002000000000000200000),
([c7,c6,a0,b0,L0,c0,c5],0x1000000001e001e000000200000),
([c7,c6,a0,b0,D7,c0,c5],0x1028b02af04d0004d02a804d04d00004d0004d02af04d04d02af04d),
([c7,c6,d0,b0,w8,c0,c5],0x100005af0001000000030000000),
([c7,c6,D1,b0,w8,c0,c5],0x10004a00000006ed0000101004d80004d80),
([c7,c9,a0,b0,w8,c0,c5],0x100005ae00010000000002d000002d),
([c7,c6,d8,b0,w8,c0,c5],0x100018000000010000103000000),
([c7,c6,b0,q8,B4,c0,c5],0x1000000000000003001900000),
([c7,c6,b0,e7,B4,c0,c5],0x1000000000000000000000),
([c7,c6,b0,e3,B4,c0,c5],0x100000000006ee0000199020018ee0000),
([d6,c8,a0,b0,w9,c0,c5],0x100000192b0190030000303018030018059180030),
([g5,c8,a0,b0,m9,c0,c5],0x100000000419c040007000000000),
([d6,c8,a0,b0,m9,c0,c5],0x10000000019c0000700000059000),
([c8,w7,a0,b0,d3,c0,c5],0x10000000000000300000000),
([c8,k9,a0,b0,d3,c0,c5],0x10000000000000300000000),
([c8,x9,a0,b0,d3,c0,c5],0x100000000000001b00000000),
([c8,k3,a0,b0,d3,c0,c5],0x10000000006900001b00006db0000),
([c7,a0,b0,a54,d3,c0,c5],0x10000000007000000028c001fb000),
([c7,c6,a0,K9,d3,c0,c5],0x1000000000000070002001a000),
([c7,c6,b0,B4,d3,c0,c5],0x1000000000000030001900000),
([c8,c9,d1,a0,b0,i8,c5],0x104040040038d000400406f80040405bc05bc0040404),
([c8,c9,a0,d7,b0,i8,c5],0x103d000000005bb04019f000019000000),
([c8,c9,a0,b0,c0,z2,c5],0x10000003d003a0400019000006f906f9000),
([c8,c9,a0,b0,c0,a5b,c5],0x10000000004000000000000),
([c8,g4,a0,b0,c0,i8,c5],0x1000001019003a040000000038038000),
([c8,c9,a0,d2,c0,i8,c5],0x10000000004000001b0000000),
([c8,h7,a0,b0,c0,i8,c5],0x1000000000400000000038000),
([c9,n5,a0,b0,c0,i8,c5],0x100000000040001a03800000000),
([c9,a0,d4,b0,c0,i8,c5],0x10000000000003a040005a0290000),
([c9,a0,b0,d5,c0,i8,c5],0x1000000000000000019f0290000),
([c8,k0,a0,b0,c0,a5f,c5],0x1000000000000000000000),
([c8,e0,a0,b0,c0,j7,c5],0x1000059e03d001000003190000039b039b04b04b0),
([c8,c9,a0,b0,c0,j7,c5],0x10000000103a0000190000039b039b000),
([c8,e5,a0,b0,c0,j7,c5],0x10000000180690002a03b000000000),
([c6,a0,d4,b0,c0,j7,c5],0x1000005a004b04b02cd02cd0104b00002ad02ad0002cd04b),
([c8,e5,a0,b0,d3,J8,c5],0x1000000002cc000003b00000000),
([c8,c6,a0,b0,c0,a4k,c5],0x1000001000000000000303000),
([c8,c6,a0,b0,f9,a4p,c5],0x1000001000000000000303000),
([c8,c6,a0,b0,c0,a4m,c5],0x1000000000000000000000),
([c8,c6,a0,b0,n8,a4s,c5],0x1000000002f80000000000000),
([c8,e5,a0,b0,d3,f5,c5],0x100000000000001b00000000),
([c8,g4,a0,b0,c0,f5,c5],0x10000010002ac0000000002ac03801010),
([c8,j3,a0,b0,c0,f5,c5],0x1000003d02a002cb0000000002cb0380180180),
([c8,e0,d8,b0,c0,f5,c5],0x102bd000010002bd000000049002bd04cb01010),
([c8,c6,a0,b0,f9,f5,c5],0x1000001000000000000303000),
([c8,c9,a0,d2,c0,f5,c5],0x1000000000000001b0000000),
([c8,h7,a0,b0,c0,f5,c5],0x1000000000000000000000),
([c8,c6,a0,b0,n8,f5,c5],0x1000000002f80000000000000),
([c8,k0,a0,b0,c0,f5,c5],0x1000000000000000000000),
([c8,i0,a0,b0,c0,a5k,c5],0x100000100000000000038038000),
([c8,c6,a0,f6,c0,f5,c5],0x1000001000000000000303000),
([c8,p5,a0,b0,c0,a5v,c5],0x1000000000000000000000),
([c8,c6,n7,b0,c0,f5,c5],0x1000000002ef0000000000000),
([c8,i0,a0,b0,c0,f5,c5],0x100000100000000000048c038000),
([c8,p5,a0,b0,c0,f5,c5],0x1000000000000000000000),
([e0,E0,a0,b0,c0,f5,c5],0x100000100000001d803800000000),
([c9,n5,a0,b0,c0,f5,c5],0x10000000000001a000000000),
([c6,a0,e4,b0,c0,f5,c5],0x100000000000003980005d01d000018),
([c6,d0,d4,b0,c0,f5,c5],0x100000000000038e000018f05800001),
([e0,a0,d4,b0,c0,f5,c5],0x104b00001004b01d8018001000100301d80180100),
([c9,a0,d4,b0,c0,f5,c5],0x10000000000001d800005a02900001),
([c6,a0,f4,b0,c0,f5,c5],0x104b000018a0000000000019a01c900019a04b),
([e5,a0,d4,b0,c0,f5,c5],0x100000000000000007e0000018),
([c6,a0,b0,d5,c0,j7,c5],0x100004b04b0190000010002cd0028c028c002cd004b),
([c6,a0,b0,e7,c0,f5,c5],0x10190000000000001800001d000018),
([c6,a0,b0,e3,c0,f5,c5],0x104b00004b00018a0001000006c01c9006c004b),
([e0,a0,b0,d5,c0,f5,c5],0x104b0004b01fb018001000100000101fb0180010),
([c9,a0,b0,d5,c0,f5,c5],0x10000000000000001019f02900001),
([e5,a0,b0,d5,c0,f5,c5],0x100000000000000000000018),
([c6,a0,d4,b0,c0,D0,c5],0x100001a01a005050201a02b0001a000001a00),
([c8,c6,a0,b0,c0,a4x,c5],0x1000000000000000000000),
([c8,c6,a0,b0,f9,a4z,c5],0x1000000000000000000000),
([c8,c6,a0,b0,f9,s6,c5],0x1000000000000000000000),
([c8,c9,a0,d2,c0,y8,c5],0x101a000000000000000000020),
([c8,c6,a0,f6,c0,a5l,c5],0x1000000000000000000000),
([c8,c6,a0,f6,c0,s6,c5],0x1000000000000000000000),
([c8,i0,a0,b0,c0,s6,c5],0x1000000000000000000000),
([c6,a0,e4,b0,c0,s6,c5],0x10200000000000000000000),
([c6,a0,f4,b0,c0,s6,c5],0x1050001f01d0000000001f0001f001f00),
([c6,a0,b0,i4,c0,y8,c5],0x101a00078801a0000000000000000),
([c6,a0,b0,e3,c0,W3,c5],0x10680200068000200019d000000200020),
([c8,c9,a0,b0,d3,h9,c5],0x1000000000000000000000),
([c8,c9,a0,d2,c0,h9,c5],0x101fc000000000000000000040),
([c8,B1,a0,b0,c0,h9,c5],0x1000000001e000000000380000),
([c8,k0,a0,b0,c0,h9,c5],0x1000000000000000000000),
([c9,n5,a0,b0,c0,h9,c5],0x100000000000038000000000),
([c6,a0,d4,b0,d3,h9,c5],0x1000000000000000000000),
([c6,a0,e4,b0,c0,h9,c5],0x101d00000000000000000000),
([c6,a0,V2,b0,c0,h9,c5],0x1000000000000000000000),
([c6,d0,d4,b0,c0,h9,c5],0x1000000000000000000000),
([c9,a0,d4,b0,c0,h9,c5],0x10290004000400000000000000),
([c6,a0,f4,b0,c0,h9,c5],0x101d00020200000000000000400),
([k3,a0,d4,b0,c0,h9,c5],0x1000000000000000000000),
([c6,a0,b0,e7,c0,h9,c5],0x101d0000000000001e00000000),
([c6,a0,b0,B0,c0,h9,c5],0x106800068000000001e000000000),
([c6,a0,b0,d5,d3,h9,c5],0x100005f00000000000000000),
([c6,a0,b0,e3,c0,h9,c5],0x106805f00068000200019d0000005f00020),
([c9,a0,b0,d5,c0,h9,c5],0x10290002000000000001e000000),
([k3,a0,b0,d5,c0,h9,c5],0x107f0005f000000001e000000000),
([c7,c8,c9,a0,d7,g8,c5],0x103cf00000000000000000000),
([c7,c8,c6,d1,b0,n9,c5],0x1000000002a0000000000000),
([c7,c8,c6,d1,b0,y5,c5],0x1000000000000000000000),
([c7,c8,c9,d1,b0,g8,c5],0x1000000000000000000000),
([c7,c8,c9,a0,d2,o8,c5],0x1000000000006c900050000000),
([c7,c8,c9,a0,b0,o8,c5],0x1000000000000000000000),
([c7,c6,a0,T3,b0,g8,c5],0x106e00000000000000000000),
([c7,c6,d1,l5,b0,g8,c5],0x1000000000000000000000),
([c7,c6,a0,T4,b0,o8,c5],0x1000000000000000000000),
([c7,c6,a0,l5,b0,o8,c5],0x1000000000000000000000),
([c7,c6,d0,e4,b0,g8,c5],0x100000000000000028a04890000028a),
([c7,c6,a0,e4,b0,g8,c5],0x101c8000000000000007e000000),
([c7,c6,d1,j2,b0,g8,c5],0x1000000000000000000000),
([c7,c6,h8,d4,b0,g8,c5],0x1000000000000000000000),
([c7,c6,d0,d4,b0,o8,c5],0x1000000000000000000000),
([c7,c6,d1,d4,b0,g8,c5],0x1000000000000000000000),
([c7,c6,a0,k2,b0,o8,c5],0x1000000000000000000000),
([c7,c6,a0,d4,b0,o8,c5],0x1000000000000000000000),
([c7,c6,a0,e4,b0,f8,c5],0x1000100000006e903030003000000),
([c7,c6,d0,e4,b0,g0,c5],0x10000000000000003000000),
([c7,c9,a0,e4,b0,g0,c5],0x1000000000000000102d000002d),
([c7,c6,a0,T8,b0,s8,c5],0x1000000000000000180390000018),
([c7,c6,a0,e4,b0,s8,c5],0x10000000000000007e000000),
([c7,c8,a0,d2,c0,y3,c5],0x10700000000007070702020006ff006ff0),
([d9,c8,a0,b0,c0,y3,c5],0x10000000000002ce02ce02ce02000000),
([c7,a0,d4,b0,c0,y3,c5],0x1000020002000000000200000),
([c8,c9,a0,b0,h9,s7,c5],0x1000000000000000000000),
([c7,a0,e4,b0,d3,p9,c5],0x1000000000000030002da002aa000),
([c7,a0,o6,b0,c0,p9,c5],0x100000000007000005e018ed00000),
([c7,a0,b0,e7,d3,p9,c5],0x1000000000000000039f00000),
([c7,a0,b0,q8,c0,p9,c5],0x100000000005e000030018ef00000),
([c7,c6,a0,b0,e7,g8,c5],0x106e00000000000000000000),
([c7,c6,a0,b0,i4,o8,c5],0x1007890000000000000000000),
([c7,c6,d1,b0,d5,g8,c5],0x1000000000000000000000),
([c7,c6,a0,b0,d5,o8,c5],0x10050000000000000000000),
([c7,c6,d1,b0,e7,g0,c5],0x106e00000000000000000000),
([c7,c6,a0,b0,t7,n6,c5],0x10000000001e000000000000),
([c7,c6,a0,b0,e7,n6,c5],0x10000000001e000000000000),
([c7,c8,c6,b0,m7,o8,c5],0x1000000000000000000000),
([c7,c6,d4,b0,c0,y5,c5],0x1000020002000000000200000),
([c7,c9,a0,d5,c0,g8,c5],0x1000000000000000000000),
([c7,c8,a0,X3,c0,f8,c5],0x10002a007000302a003030304b0303059199802a03030),
([c7,c6,e4,b0,d3,k8,c5],0x100000000000003000200000),
([c7,c6,o6,b0,c0,k8,c5],0x10000000000000000200000),
([c7,c6,e4,b0,c0,k8,c5],0x1000000000000000000000),
([c7,c9,d4,b0,c0,k8,c5],0x10000200020000000002d00000),
([c7,c6,f4,b0,c0,k8,c5],0x1000020500000000020000000),
([c7,c8,c6,D2,c0,k8,c5],0x10000000000000000200000),
([c8,c9,a0,b0,c0,a57,c5],0x1000005900000019c00003a03a00003a0),
([c8,c9,a0,b0,c0,S4,c5],0x106d00000000000000000000),
([c8,k9,a0,b0,c0,k7,c5],0x1050000002b00000000000000),
([c7,c9,a0,i4,c0,n6,c5],0x1060005ad028d0000000000000000),
([c7,c9,a0,d5,c0,n6,c5],0x100005ad00000000000000000),
([d6,a0,b0,d5,c0,c5,C7],0x100180039e00180100003f00039e000010003),
([c8,a0,b0,c0,f5,c5,C7],0x10048c00180001001001b0048c0000048c030103),
([c8,a0,i6,b0,c0,c5,r8],0x100001b0000019c06f000000006f06f00),
([c8,a0,f2,b0,c0,c5,r8],0x100001b0000039a06f000000006f06f00),
([g5,a0,d4,b0,c0,c5,r8],0x100002e0002de005a02de01000700005a000),
([d6,a0,d4,b0,c0,c5,r8],0x100002e000005a02de000000005a000),
([c8,a0,f2,b0,c0,c5,x7],0x1001b0000000000000000000),
([d6,a0,d4,b0,c0,c5,x7],0x1002e00000007e03bd000000007e000),
([d6,a0,b0,d5,c0,c5,x7],0x1003f000000000180003bd0000000),
([c8,a0,b0,c0,i8,c5,r8],0x100000001b0019f019f00019c04000019f019f019f05a),
([c8,a0,b0,c0,f5,c5,r8],0x100000001b0019f0010039a0000039a019f019f05a),
([c7,c8,c6,d8,a0,d7,d2,d3],0x10000000000000000000000000000),
([d9,c8,c6,d8,a0,d7,b0,d3],0x10000000000000000000000000000),
([c7,c8,c6,d1,d8,d2,b0,d3],0x10000000006bf00040000000000004bb0000),
([d6,c8,c6,d1,a0,d2,b0,d3],0x100000000000040000000000000000),
([k6,c8,c6,d1,a0,d2,b0,d3],0x1000006b0004000040000000000000000),
([d9,c8,c6,d1,a0,d2,b0,d3],0x10000000000004000000000000002800),
([c7,e5,c6,a0,f4,d2,b0,c0],0x1000000000000000000000000000048),
([c7,c8,c6,d0,d8,d2,d3,c0],0x1000000000000000004cf00000000000),
([d6,c8,c6,d0,a0,d2,d3,c0],0x10000000000000000000000000000),
([k6,c8,c6,d0,a0,d2,d3,c0],0x100006b000400000000000020001e01a00000),
([d9,c8,c6,d0,d8,b0,d3,c0],0x10000000000000000000000000000),
([c7,c8,c9,d8,a0,d2,d3,c0],0x1000040000000000029e003ca00000000000),
([d9,c8,c9,d8,a0,b0,d3,c0],0x10000400000000000000000002be00000),
([d6,c8,e0,a0,d2,b0,d3,c0],0x100190002c00000000000000000000000),
([c7,c6,D1,a0,b0,e3,d3,c0],0x100000002d9000000000000001ea0000000),
([c7,c6,d8,a0,b0,e3,d3,c0],0x1000001f0000000000001cf00001ea005b00000),
([d9,c6,d8,a0,b0,d5,d3,c0],0x1001c8018c000000000000000000005b00000),
([c7,e0,c6,a0,e4,d7,b0,c5],0x10000000000000000000000000000),
([c7,c9,c6,d1,a0,b0,e7,c5],0x10000000000000000000000000000),
([c7,c6,d1,a0,d2,b0,t7,c5],0x10000000006b000480028b00000000000000),
([c7,c6,d1,a0,d2,b0,e7,c5],0x10000000006b0000000000000000000),
([c7,c8,c6,d0,a0,d2,c0,n9],0x10000000000000000000000000000),
([d9,c8,c6,d0,a0,b0,c0,n9],0x10000000000000000000000000000),
([c7,c8,c6,d0,a0,d2,c0,f8],0x10000000000000000000000000000),
([c7,c6,a0,d4,d2,b0,c0,f8],0x100000007b000000000000000000000),
([g5,c8,c9,d0,a0,d7,c0,c5],0x10000002d0000000000002d000005bb0101cd000),
([d9,c8,c9,d0,a0,d7,c0,c5],0x10000002d0000000000002d04e000000000),
([c7,c8,c9,d0,d1,d2,c0,c5],0x100000000000000000001c000000000),
([g5,c8,c9,d0,d1,b0,c0,c5],0x10000000000000000000000038d00000),
([d6,c8,c9,d0,d1,b0,c0,c5],0x10000000000000000001cd0000000000),
([d9,c8,c9,d0,d1,b0,c0,c5],0x100000000000000000004e000000000),
([g5,c8,c9,d0,a0,d2,c0,c5],0x10000002d00000003e000002d06a00000049c000),
([d6,c8,c9,d0,a0,d2,c0,c5],0x10000002d0000000000003bf06a000000000),
([c7,c8,c9,a5e,a0,d2,c0,c5],0x100000030000000000003bf018a00000000198b0),
([c7,c8,y9,d0,a0,d2,c0,c5],0x101e000001a90000000000001e02000000000),
([g5,c8,h7,d0,a0,b0,c0,c5],0x10000000000000000000000000000),
([c7,c8,c9,l8,a0,d2,c0,c5],0x100000000040000000000204f00000000),
([c8,c6,d1,a0,g7,b0,c0,c5],0x10000000000000000000000000000),
([c7,g4,c6,d0,e4,b0,c0,c5],0x10000002c0028a002c000000000000000000),
([c7,e0,c6,d0,e4,b0,c0,c5],0x10000002c007e002c000000000000000000),
([c7,c9,c6,a0,e4,d2,c0,c5],0x10000000000000000005d0000000000),
([c7,g4,c9,a0,e4,b0,c0,c5],0x10000002c001002c0000700000000000000),
([c7,e0,c9,a0,e4,b0,c0,c5],0x10000002c003002c0000700000000000000),
([c7,g4,c6,a0,e4,b0,c0,c5],0x10000002c00300000000000000000000),
([c7,c6,d0,a0,e4,d2,c0,c5],0x10000001e000000000000000000007c00),
([d6,c6,d0,a0,e4,b0,c0,c5],0x100000000000000000000000100002aa0),
([d9,c6,d0,a0,e4,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,a0,f2,d7,b0,d3,c5],0x1000000038f0059d0000000000000000000),
([c8,c6,d1,a0,p6,b0,c0,c5],0x10000000000000000000003d0018ca00000),
([c8,c9,a0,i6,d7,b0,c0,c5],0x100000000003a0001cd0400000003d00002d000),
([c8,e0,a0,f2,d7,b0,c0,c5],0x10000000000000000000000000000),
([c8,c6,a0,m8,d7,b0,c0,c5],0x1038f0000000004a000000000000000000),
([c8,c6,a0,D4,d7,d2,c0,c5],0x1000000000000000000003d00000000),
([c8,c9,a0,i6,d2,b0,c0,c5],0x1000000000000049c03a000001b0000002d000),
([c8,e0,a0,f2,d2,b0,c0,c5],0x10000000003bc0390000000003000000000),
([c8,c6,a0,m8,d2,b0,c0,c5],0x1000000000000000000000018c8000000),
([c8,c6,a0,X1,d2,b0,c0,c5],0x10000000002800006b0000040000000000),
([d6,c6,a0,d4,d7,d2,c0,c5],0x100000002bb04cd00000000000000000000),
([d6,e0,a0,d4,d7,b0,c0,c5],0x100000000000000000000000001d8000),
([d6,c6,a0,f4,d7,b0,c0,c5],0x1002bb000000000000000000000006cd000),
([c6,a0,f2,d4,d7,b0,c0,c5],0x10000000000000000000000000000),
([d6,c6,a0,e4,d2,b0,c0,c5],0x10004cd00000000000000005d000000000),
([c7,c6,a0,j2,s2,b0,c0,c5],0x10000000002ae0000000004040000040000),
([d6,e0,a0,d4,d2,b0,c0,c5],0x100000007b000000000000300000000048),
([d6,e5,a0,d4,d2,b0,c0,c5],0x100000000000000000007e00000000048),
([c7,c6,a0,d4,q9,b0,c0,c5],0x10000000002dc0000000000000000000),
([c7,c6,a0,d4,s2,b0,c0,c5],0x10000000002ae0000000000000000000),
([c6,a0,f2,d4,d2,b0,c0,c5],0x100000007b0000003bc03900000000004000480),
([c7,c9,c6,d0,a0,e7,c0,c5],0x100000030000000000001af0000000001cd0),
([c7,c9,c6,d0,d1,d5,c0,c5],0x10000000000000000000000000001cd0),
([c7,c9,c6,d0,a0,e3,c0,c5],0x1000010030000000000000000000002ab0),
([c7,h7,c9,d0,a0,d5,c0,c5],0x10000000000000000000000000000),
([c7,c9,e5,d0,a0,d5,c0,c5],0x100000000000000000000000000001bb),
([c7,g4,c9,a0,b0,e7,c0,c5],0x1000002c02c0001000701af000000000000000),
([c7,e0,c9,a0,b0,e7,c0,c5],0x1000002c02c0003000705e000000000000000),
([c7,c6,d0,a0,d2,t7,c0,c5],0x10000002bf006b00000000000000000000),
([c7,c6,d0,a0,d2,e7,c0,c5],0x10000001e006b00000000000000000000),
([d6,c6,d0,a0,b0,e7,c0,c5],0x100000000000000000001cd00190000000),
([d9,c6,d0,a0,b0,e7,c0,c5],0x10000000000000000000000000000),
([d9,c6,d8,a0,b0,e7,c0,c5],0x101c8018c0000003c80000504d00000000000001801d0),
([c7,c6,d1,a0,b0,e3,d3,c5],0x1000000000000028b0000000001ba000000),
([c7,c6,d1,d8,b0,d5,d3,c5],0x100018c0000000000000000000000000),
([d6,c6,d1,a0,b0,d5,d3,c5],0x1001ba018c0000000000000000000000000),
([d9,c6,d1,a0,b0,d5,d3,c5],0x1001ba018c0000000000000000000000005f0),
([c7,c6,d0,d1,b0,e3,c0,c5],0x100000000000000000000000006b000),
([c7,c6,D1,d1,b0,e3,c0,c5],0x102d9004a0000002a800000020000000000000),
([d6,c6,d0,a0,b0,e3,c0,c5],0x1000000010000000000002ab000000003fd0),
([c7,c9,d1,a0,b0,e3,c0,c5],0x100000002f00000000000000000000290),
([c7,c6,d1,d8,b0,e3,c0,c5],0x100018c00000000002a8000000000289000000),
([d6,c6,d1,a0,b0,e3,c0,c5],0x101ba0018c0000180000004d000000000000003fd0),
([e8,c6,d1,a0,b0,e3,c0,c5],0x100000002f0006b0004d000000000000001a0),
([A4,c6,d1,a0,b0,e3,c0,c5],0x101ba0018c000028900005004d000000000000000),
([d9,c6,d1,a0,b0,e3,c0,c5],0x101ba0018c000028900005004d000000000000005f0),
([c7,c6,L1,a0,b0,e3,c0,c5],0x10000000180000004d000000000000019e01d0),
([c7,c6,f3,a0,b0,e3,c0,c5],0x10000000180000004d000000000000019e01d0),
([d6,c6,d0,a0,d2,i4,c0,c5],0x10000000007c0000000000000000000),
([c7,c9,d1,a0,d2,i4,c0,c5],0x100000000000004f000000000000000),
([d6,c6,d0,d1,b0,d5,c0,c5],0x100000000000000000001cd000000000),
([d9,c6,d0,d1,b0,d5,c0,c5],0x10000000000000000000000000000),
([d6,c6,d0,a0,d2,d5,c0,c5],0x10000000000000000000000000000),
([d6,e5,d0,a0,b0,d5,c0,c5],0x100000000000000000000000001bb000),
([c7,c9,d1,a0,d2,d5,c0,c5],0x10000000000000000000000000000),
([g5,c9,d1,a0,b0,d5,c0,c5],0x10000000000000000000000000000),
([d6,c9,d1,a0,b0,d5,c0,c5],0x100000000001cd000000000000000000),
([d9,c9,d1,a0,b0,d5,c0,c5],0x10000000000000000000000000003d0),
([d9,c6,d1,d8,b0,d5,c0,c5],0x10028903c80000000000000000000000005f0),
([c7,c8,c9,a0,d2,K7,c0,c5],0x10000004000000000006be04f0000000000),
([d6,c8,h7,a0,b0,r9,c0,c5],0x1000000000000000190000000000000),
([d6,c8,c6,a0,b0,K4,c0,c5],0x1000000000000000190000000000000),
([d9,c8,c6,a0,b0,K4,c0,c5],0x10000000000000000000000000000),
([c7,c8,c6,d0,b0,i7,c0,c5],0x100000000000000000006b0000006b000),
([d6,c8,j3,a0,b0,l6,c0,c5],0x10000000000000000004ce0000000000),
([c7,c8,c9,a0,d2,i7,c0,c5],0x1028b000000000000000004f00000004000),
([c7,c8,c9,a0,b0,i7,c0,c5],0x100000000000000000000000004000),
([c7,c8,a5i,a0,b0,i7,c0,c5],0x10000000003906b0000400001a90000000000),
([c7,c8,c6,l8,b0,i7,c0,c5],0x1000000000000039000000000000000),
([c7,c8,c6,a0,s2,i7,c0,c5],0x100000000000000400002ae0000000000),
([d6,c8,c6,a0,b0,i7,c0,c5],0x100000000000000400000000000000),
([k6,c8,c6,a0,b0,i7,c0,c5],0x100000000006b0000400000000000000),
([e8,c8,c6,a0,b0,i7,c0,c5],0x100000000006b0000400000000000000),
([a5h,c8,c6,a0,b0,i7,c0,c5],0x100000000006b0000400000000000000),
([d9,c8,c6,a0,b0,i7,c0,c5],0x100000000000000400000000000000),
([c7,c8,c6,a0,b0,i7,c0,c5],0x100000000000000400000000000000),
([c7,c8,c6,a0,s2,l6,c0,c5],0x100000000000000400002ae0000000000),
([c7,c8,A7,a0,b0,l6,c0,c5],0x100000000000000400002c90000000000),
([c8,c6,d1,f2,b0,l6,c0,c5],0x100000000004ba0000000004000000000),
([c8,c6,a0,y1,b0,l6,c0,c5],0x10000000000400000000404000000000),
([c7,c6,a0,j2,b0,i7,c0,c5],0x1000000000000000000404000000000),
([c7,c6,a0,d4,b0,i7,c0,c5],0x100000000000000000004000000000),
([d6,c8,e5,a0,b0,w6,c0,c5],0x10000000000000000000000000000),
([g5,c8,c9,a0,d2,m7,c0,c5],0x100000000000000300004f0000000000),
([d6,c8,c9,a0,d2,m7,c0,c5],0x100000000000000300004f0000000000),
([c7,c6,a0,b0,i4,i7,c0,c5],0x10000028b00000000006b0000000000000),
([c7,c6,a0,b0,d5,i7,c0,c5],0x10000000000000006b0000000000000),
([c7,c6,a0,b0,e3,u7,c0,c5],0x1000001e04d00000180004a0000000003ce01d0000),
([c7,c6,a0,d2,b0,L3,c0,c5],0x100048000001e00000000000000000000),
([c7,c6,a0,d2,b0,t0,c0,c5],0x1000000001e00000000000000000000),
([c7,c6,a0,b0,e7,z1,c0,c5],0x10000000000003c8001900000000000000),
([c7,c6,a0,b0,e3,D7,c0,c5],0x1028b00000000002a800202a8000000000004d000),
([c7,c6,a0,b0,i7,X2,c0,c5],0x100000000004d000006b00001a9000000000),
([c8,c6,a0,g7,b0,d3,c0,c5],0x10000059d00004a0000000000000000000),
([c8,c9,a0,i6,b0,d3,c0,c5],0x1000000000000403a000006f0000000000),
([c8,e0,a0,f2,b0,d3,c0,c5],0x10000000390000000000030000000000),
([c8,c9,a0,f2,b0,d3,c0,c5],0x100000000000040000006f0000000000),
([d6,e0,a0,d4,b0,d3,c0,c5],0x1000000001c807b00000000030000001d80000),
([d6,c6,a0,f4,b0,d3,c0,c5],0x100000000000000000019a00003ba006cd0000),
([c6,a0,f2,d4,b0,d3,c0,c5],0x1000000001c807b003900000000000002e0000),
([d6,c6,a0,b0,e3,d3,c0,c5],0x100000000000000001ea006c00001ea003fd0000),
([d6,e0,a0,b0,d5,d3,c0,c5],0x100001de0190190002c00000000030000001fb0000),
([c6,a0,f2,b0,d5,d3,c0,c5],0x1000006e04a0000000000000000000000),
([c7,c6,a0,b0,e3,f9,c0,c5],0x100000000000180000000000003ce01d0000),
([c8,c9,d0,a0,b0,c0,i8,c5],0x100000105bb00038d00004000000000000000),
([c8,c9,d1,a0,b0,c0,i8,c5],0x100000000000000000040000005bc0000),
([c8,c9,a58,a0,b0,c0,i8,c5],0x100000000000004c0000040000000000),
([c8,c9,d8,a0,b0,c0,i8,c5],0x1000000000400000000000019f0000000),
([c8,c6,d0,a0,b0,c0,j7,c5],0x100002d801990010000058d0000000000000002cd0),
([c8,c6,d1,a0,b0,c0,j7,c5],0x10000000180000000000000000018cb0002cd0),
([c8,c6,a0,d2,b0,c0,j7,c5],0x1000000000000000000003b0059900002cd00),
([c8,c6,d1,a0,b0,d3,J8,c5],0x1000000006ca000000000000000018cf0000),
([c8,c6,d1,a0,b0,d3,f5,c5],0x10000000000000000000000000000),
([c8,c6,d0,d1,b0,c0,f5,c5],0x100000000000000000000000018c90000),
([c8,c6,d0,a0,d2,c0,f5,c5],0x102d8000019900000000000000000000000),
([c8,e5,d0,a0,b0,c0,f5,c5],0x10000000000000000000000000000),
([c8,c9,d1,a0,b0,c0,f5,c5],0x10000000000000000000000003980000),
([c8,e0,a0,d2,b0,c0,f5,c5],0x1059e00003d0003d02a00000000000300000000),
([c6,a0,d4,d2,b0,c0,f5,c5],0x10000018a0005a000000000000000480002e00),
([c8,c6,d1,a0,b0,c0,D0,c5],0x100000002b000000000000000000005a90),
([c8,c6,d0,a0,d2,c0,y8,c5],0x101a01e000000000000000000000000200),
([c7,c8,c6,a0,d7,b0,n9,c5],0x100000000000003cf000000000000000),
([c7,c6,a0,e4,d2,b0,g0,c5],0x10005001000001e000000000000000000),
([c7,c8,c9,a0,b0,c0,n9,c5],0x10000003cf00000070000000000000000),
([c7,c6,d0,d4,b0,c0,n9,c5],0x1000000007b00000000018f00000000000),
([c7,c6,a0,d4,b0,c0,n9,c5],0x1000000007b01c8000000002e00000000000),
([c7,c8,c6,a0,d2,c0,y5,c5],0x100000000000000000000200000000),
([d6,c8,c6,a0,b0,c0,y5,c5],0x10000000000000000000000000000),
([d9,c8,c6,a0,b0,c0,y5,c5],0x100000000000000000000200000000),
([d6,c8,g4,a0,b0,c0,g8,c5],0x1000000000000000002c0000002ac00000),
([c7,g4,c6,d4,b0,c0,g8,c5],0x1000000002c028a0000000000000000000),
([c7,c6,d0,d4,d2,c0,g8,c5],0x100000001ae0600000000000000000000),
([d6,c6,d0,d4,b0,c0,g8,c5],0x100000000028a0000000000000038e00000),
([d9,c6,d0,d4,b0,c0,g8,c5],0x10000000004890000000000000000000),
([c7,c6,a0,b0,d5,c0,n9,c5],0x1000004a06e0000000000000000000000),
([c7,c6,a0,b0,e3,c0,g8,c5],0x1000004a0000000000000000001d00000),
([c7,c6,a0,b0,e3,c0,a53,c5],0x10000000000002000000000001d00000),
([c7,c8,c9,d1,b0,c0,f8,c5],0x100000000000000000018fe0000000000),
([c7,c8,c9,a0,d2,c0,f8,c5],0x1000000000000700006fc000000000000),
([g5,c8,c9,a0,b0,c0,f8,c5],0x100000000000070000000000019c00000),
([d6,c8,c9,a0,b0,c0,f8,c5],0x100000000000070000000000000000),
([e8,c8,c9,a0,b0,c0,f8,c5],0x100000000000070000000000000000),
([d9,c8,c9,a0,b0,c0,f8,c5],0x10000000000002ce0000300000006d00000),
([c7,c8,c9,a0,b0,c0,f8,c5],0x100000000000070000000000000000),
([c7,c8,c6,a0,b0,n8,f8,c5],0x1000018d000000002f8000000000018d000000),
([c7,c8,a5j,a0,b0,c0,f8,c5],0x100000000000070000000000000000),
([c7,c8,c6,n7,b0,c0,f8,c5],0x1000018d000000002ef000000000018d000000),
([c7,c8,p5,a0,b0,c0,f8,c5],0x100000000000039a0000000000000000),
([c7,c9,n5,a0,b0,c0,f8,c5],0x1000000000004ca000000700000000000),
([c7,c6,a0,e4,b0,c0,f8,c5],0x100000000000006e900005d00000000000),
([c7,c6,d1,j2,b0,c0,f8,c5],0x10000000005ab004d00000000000000000),
([c7,c6,d0,d4,b0,c0,f8,c5],0x10000000000000000018f00000000000),
([c7,c6,d1,d4,b0,c0,f8,c5],0x10000000005ab004d00000000000000000),
([c7,c9,a0,d4,b0,c0,f8,c5],0x100000100040000000007000002d000000),
([c7,c8,a0,X3,b0,c0,f8,c5],0x100000700070000000005e004b0000003000),
([d6,c8,e5,a0,b0,d3,k8,c5],0x10000000000000300000000002cc00000),
([c7,c8,c9,a0,d2,c0,k8,c5],0x100000000000000000000200000000),
([c7,c6,d0,d4,d2,c0,g0,c5],0x100000001ae000000000000000000000),
([c7,c9,a0,d4,d2,c0,g0,c5],0x1000001001ae028d0000000000000004f00000),
([c7,c6,d1,b0,d5,c0,f8,c5],0x1000028904a06e0000000000000000000000),
([c7,c9,a0,b0,d5,c0,f8,c5],0x100005ac04a000000000000700000000000),
([c7,c6,a0,b0,e3,c0,s8,c5],0x1000000000000000000000001d00000),
([c7,c6,d1,b0,e3,c0,g0,c5],0x1028900004a0000000004d00000000000000),
([c7,c9,a0,b0,e3,c0,g0,c5],0x105ac00004a00050000000000000002900000),
([c7,c8,a0,b0,c0,f8,W8,c5],0x10000000030000000000700006df0019880000),
([d6,c8,e0,a0,b0,c0,j5,c5],0x100000002b00002b000002c0000002a000001a0),
([c7,c8,c9,a0,m7,c0,n6,c5],0x100000400000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D6 : List StD := ([
([c7,c6,a0,o6,d7,d2],0x10000000000020000),
([c7,c6,d8,b0,e3,u7],0x100000000010104be0004be0),
([c7,c8,c9,l8,d2,d3],0x1000000000000000),
([c7,c9,G3,a0,d2,d3],0x1000000000000000),
([c8,c6,d1,m8,b0,d3],0x100000004bb0400018a80000),
([c8,e5,a0,m8,b0,d3],0x100000001eb000058f038f000),
([c7,c6,d0,e4,d2,d3],0x10000000000002000),
([c7,c9,a0,e4,d2,d3],0x10000000000002000),
([c7,c6,d0,o6,d2,c0],0x10000000000002000),
([c7,c9,a0,o6,d2,c0],0x10000000000002000),
([d6,c6,d0,f4,d2,c0],0x10000000000006ba000),
([k6,c6,d0,f4,d2,c0],0x105020000000002007c0506ba),
([d9,c6,d0,f4,d2,c0],0x100200000000007c000),
([g5,c9,a0,f4,d2,c0],0x10000000029a04002bb00040),
([d6,c9,a0,f4,d2,c0],0x10000000029a0002bb00040),
([k6,c9,a0,f4,d2,c0],0x1002000000000200040),
([d9,c9,a0,f4,d2,c0],0x1002000000000400040),
([c8,c6,a0,q7,d2,d3],0x1000000000000000),
([c8,H0,a0,d2,b0,d3],0x1000001e0000000000),
([c8,k3,a0,d2,b0,d3],0x1000000000000000),
([c7,c9,d0,d8,e3,c0],0x10001f000000001f0501f01f01),
([e8,c6,d0,d8,e3,c0],0x100000000018ab001f0001f0),
([c7,c9,a0,d2,e7,d3],0x1000000000000000),
([c7,d8,a0,K3,e3,c0],0x100001801010102ca07002ca01cf01cf02ca02ca),
([d6,e5,a0,b0,e3,d3],0x1000000003d0000001ba0),
([c7,c6,L1,b0,e3,d3],0x10000000000002000),
([c7,W5,a0,b0,e3,d3],0x1000000000000000),
([c7,c6,a0,e9,e3,d3],0x1000000000000000),
([c7,c6,f3,b0,e3,d3],0x1000000000000000),
([c7,f7,a0,b0,e3,d3],0x1000000000000000),
([c7,c6,d8,b0,e3,f9],0x100000000001fa05f0005f0),
([d6,e0,d8,b0,e3,c0],0x1000000001001cf0100010),
([c7,W4,d8,b0,e3,c0],0x10000000000106c80006c80),
([c7,c6,d8,f6,e3,c0],0x100000000001fa05f0005f0),
([c7,i0,d8,b0,e3,c0],0x100000000001fa05f0005f0),
([c6,a0,m8,b0,e3,c0],0x104a00000028900002ee01cf02ee01cf0),
([c6,d8,W2,b0,e3,c0],0x1000000100000001001cf),
([c6,d8,i5,b0,e3,c0],0x1000000100000001001cf),
([c8,c9,a0,d2,c0,z2],0x10000040019000018b90000),
([c8,e0,d8,b0,c0,j7],0x1000000010001eb04bd04bd01010),
([c8,c9,a0,d2,c0,j7],0x100000001900005990000),
([c6,a0,f4,b0,c0,j7],0x1005a000004b00598003ba03b903fe03ba04b),
([c6,a0,b0,e3,c0,j7],0x1000000000001ea01de01ea01de04b),
([c6,a0,f4,b0,c0,D0],0x1001f00000001f00001f00),
([c8,c9,a0,d2,d3,y8],0x1000000000000000),
([c6,a0,b0,e3,d3,W3],0x1000000000000000),
([c8,c9,a0,d2,d3,h9],0x1000000000000000),
([c6,a0,b0,e3,d3,h9],0x1000000000000000),
([c7,c9,a0,e4,j0,c5],0x101000000000102d00002d),
([c6,a0,e4,p6,b0,c5],0x1018a05a000000100048800001),
([c7,c6,e4,A9,b0,c5],0x10500000000000000),
([c7,c9,d0,d1,e7,c5],0x1000000000000000),
([e8,c6,d0,d1,e7,c5],0x100000000000001a00),
([c7,c6,l8,b0,t7,c5],0x1000000000000000),
([c7,c6,l8,b0,e7,c5],0x1000000000000000),
([c6,d1,f2,b0,e7,c5],0x104a0006e0000000000018),
([c7,c6,d1,b0,G8,c5],0x104a00000000000000),
([c8,c9,a0,b0,c0,X8],0x1000000019c0003a03a0003a0),
([c7,c6,d0,b0,u7,c5],0x10018ad004a000003000000),
([c7,c6,D1,b0,u7,c5],0x100000018af0004a04a004be004be0),
([c7,c9,a0,b0,u7,c5],0x1006be00100000002d00002d),
([c7,c6,d8,b0,u7,c5],0x10000004a00010300000),
([c8,a5R,a0,b0,c0,j5],0x100002b00000000000),
([c8,k9,a0,b0,c0,j5],0x100002b00000000000),
([c8,a5I,a0,G6,c0,c5],0x1000000000000000),
([c8,c9,a0,G6,c0,c5],0x1000000000000000),
([c8,a5M,g9,b0,c0,c5],0x1000000000000000),
([c8,k9,g9,b0,c0,c5],0x1000000000000000),
([c8,a0,i6,b0,m9,c5],0x10000019c06f0000006f06f00),
([c8,l4,X7,b0,c0,c5],0x100000106f0000006f06f00),
([c8,a0,X7,b0,c0,c5],0x10000000000006f06f00),
([c8,l4,i6,b0,c0,c5],0x100000106f0000006f06f00),
([c8,a0,f2,b0,m9,c5],0x1000002f806f0000006f06f00),
([c8,a0,f2,q9,c0,c5],0x1000000000000000),
([c8,a0,a5y,b0,c0,c5],0x10000000000006f06f00),
([c8,l4,a5E,b0,c0,c5],0x1000002ef06f0000006f06f00),
([c8,s1,a5G,b0,c0,c5],0x1000000000000000),
([c8,a0,a5z,b0,c0,c5],0x1000000000000000),
([c8,l4,f2,b0,c0,c5],0x1000002ef06f0000006f06f00),
([c8,s1,f2,b0,c0,c5],0x1000000000000000),
([c6,d0,d4,p6,c0,c5],0x1005a0018a000000038e00001),
([c6,d0,d4,q7,c0,c5],0x1000000000000000),
([B2,a0,l5,b0,c0,c5],0x1000000000000000),
([c7,c9,d4,A9,c0,c5],0x10000500000002d0000),
([k3,a0,d4,b0,d3,c5],0x1000000000000000),
([g5,a0,d4,b0,m9,c5],0x1000000000000000),
([d6,a0,d4,b0,m9,c5],0x1000000000000000),
([w7,a0,e4,b0,c0,c5],0x1000000000000000),
([k9,a0,e4,b0,c0,c5],0x1000000018000003000),
([a5H,a0,e4,b0,c0,c5],0x1000000000000000),
([a5K,a0,e4,b0,c0,c5],0x100000000690000000),
([x9,a0,e4,b0,c0,c5],0x1000000000000000),
([k3,a0,e4,b0,c0,c5],0x1000000000000000),
([k3,a0,V2,b0,c0,c5],0x1000000000000000),
([V0,a0,j2,b0,c0,c5],0x1000000000000000),
([B3,a0,j2,b0,c0,c5],0x10000048a02c9006900000400),
([B2,d0,d4,b0,c0,c5],0x1000000000000000),
([k9,d0,d4,b0,c0,c5],0x1000000000000000),
([k3,d0,d4,b0,c0,c5],0x1000000000000000),
([d6,a0,d4,q9,c0,c5],0x1000007e02dc0000007e000),
([g5,a0,G7,b0,c0,c5],0x100000000070005a000),
([g5,l4,G9,b0,c0,c5],0x1000005a02bc00070005a000),
([g5,l4,d4,b0,c0,c5],0x1000005a02bc00030005a000),
([d6,a0,G7,b0,c0,c5],0x10000000000005a000),
([d6,a0,V5,b0,c0,c5],0x10000000000007e000),
([d6,l4,G9,b0,c0,c5],0x1000005a02bc0000001000),
([d6,s1,W9,b0,c0,c5],0x1000007e03990000007e000),
([d6,l4,d4,b0,c0,c5],0x1000005a02bc0000001000),
([d6,s1,d4,b0,c0,c5],0x1000007e03990000007e000),
([z0,a0,d4,b0,c0,c5],0x1000000000000000),
([B2,a0,d4,b0,c0,c5],0x1000000000000000),
([w7,a0,f4,b0,c0,c5],0x1001f0000000000000),
([k9,a0,f4,b0,c0,c5],0x10050000000000000),
([k9,d8,k2,b0,c0,c5],0x10000018000000000029b),
([B3,a0,d4,b0,c0,c5],0x10000048a02c900690000000),
([k9,d8,d4,b0,c0,c5],0x1000001800000000002e),
([B1,a0,d4,b0,c0,c5],0x1000000000000000),
([D6,a0,d4,b0,c0,c5],0x1000000000000000),
([x9,a0,f4,b0,c0,c5],0x1001f00000001f000000),
([k3,a0,f4,b0,c0,c5],0x10020000000000000),
([e0,f2,e4,b0,c0,c5],0x102ec0007b001e90390000302a93002a90),
([j3,f2,j2,b0,c0,c5],0x1000002a906900690000000),
([e0,g7,d4,b0,c0,c5],0x1003fc007b0003907e0003001e90018f),
([g4,x8,d4,b0,c0,c5],0x10000001e90038e018f000000),
([g4,i6,d4,b0,c0,c5],0x10000003a003a018f000000),
([g4,f2,d4,b0,c0,c5],0x10000003a0038e018f000000),
([e0,f2,f4,b0,c0,c5],0x1007b0007b01e90007b000002ed0),
([e0,G0,k2,b0,c0,c5],0x100000180006bb01000000),
([j3,f2,d4,b0,c0,c5],0x1000002a906900690000000),
([e0,m8,d4,b0,c0,c5],0x10390000390007e0390000002e),
([G4,a0,U7,b0,c0,c5],0x10000400000000000),
([c9,a0,a5N,b0,c0,c5],0x1002dd002dd00000005a00007b),
([g4,i6,W7,b0,c0,c5],0x10000003a003a018f000000),
([z0,a0,V1,b0,c0,c5],0x10040040001000000006bc),
([c8,i5,y2,b0,c0,c5],0x10000000003bb0003bb03bb00),
([c7,c9,a0,G8,c0,c5],0x1004a0000000000000),
([c7,c9,a0,a5Q,c0,c5],0x1000000000000000),
([c7,c9,a0,W0,c0,c5],0x1000000000000000),
([c7,c9,l8,i4,c0,c5],0x10059c0000000000000),
([c7,c9,l8,d5,c0,c5],0x10059c0000000000000),
([c6,a0,g7,e7,c0,c5],0x106e04a0000000000000),
([c6,a0,o5,e7,c0,c5],0x100000001800000000),
([c6,a0,g7,e3,c0,c5],0x10004a000000003fd003fd00),
([G4,a0,g7,d5,c0,c5],0x10000000003a0019c00001bb),
([c6,d1,g7,d5,c0,c5],0x100000000000000018),
([c9,a0,g7,d5,c0,c5],0x1000000000006f00001bb),
([e5,a0,g7,d5,c0,c5],0x10000000006900000069),
([c9,d0,i6,d5,c0,c5],0x1002ab01cd02ab00000000001bb0),
([c6,a0,o5,e3,c0,c5],0x100000005f000000050),
([z0,a0,o5,d5,c0,c5],0x10050050001000000001bb),
([c9,a0,o5,d5,c0,c5],0x1005000001000000002d),
([c6,d8,o5,d5,c0,c5],0x1005f018000000000001018ac),
([k9,a0,b0,e7,c0,c5],0x100000001800000000),
([a5L,a0,b0,e7,c0,c5],0x1000000001e069000000),
([k3,a0,b0,e7,c0,c5],0x1000000001e069000000),
([c9,a0,b0,a5O,c0,c5],0x1001f90000001f903a01f9019f00001f9),
([c6,a0,b0,a5A,c0,c5],0x100000001004b002db04bc02db01f904b),
([e0,a0,b0,G5,c0,c5],0x1004b000001000010180318a9010),
([c9,a0,b0,G5,c0,c5],0x1001f900000003a01019f00001),
([e5,a0,b0,G5,c0,c5],0x1004bc00000006900000018),
([c6,a0,b0,B0,d3,c5],0x1000000000000000),
([c9,a0,b0,B0,c0,c5],0x10029000000001e00000),
([a5J,a0,b0,B0,c0,c5],0x1007f0000000000000),
([k3,a0,b0,B0,c0,c5],0x1007f0000000000000),
([D6,a0,b0,j4,c0,c5],0x1000000000000000),
([U9,a0,b0,U8,c0,c5],0x10050000000000000),
([B1,a0,b0,V3,c0,c5],0x1002000000001e00000),
([k3,a0,b0,d5,d3,c5],0x1000000000000000),
([d6,a0,b0,d5,w9,c5],0x100018000000300010003),
([d6,a0,b0,V7,c0,c5],0x10001800000000010003),
([d6,a0,b0,V8,c0,c5],0x1000000000000000),
([d6,a0,w0,W6,c0,c5],0x100018000000300010003),
([d6,a0,q9,X0,c0,c5],0x10000000002dc000000),
([d6,a0,w0,d5,c0,c5],0x100018000000300010003),
([d6,a0,q9,d5,c0,c5],0x10000000002dc000000),
([d6,s1,b0,d5,c0,c5],0x1000000000399000000),
([X4,a0,b0,e3,c0,c5],0x1000000000000000),
([k9,a0,b0,e3,c0,c5],0x1000000000000000),
([X5,a0,b0,e3,c0,c5],0x1000000019d0069000000),
([k3,a0,b0,e3,c0,c5],0x1000000019d0069000000),
([H0,a0,b0,i4,c0,c5],0x100000000006900000),
([z0,a0,b0,d5,c0,c5],0x1000000000000000),
([B2,a0,b0,d5,c0,c5],0x1000000000000000),
([B3,a0,b0,d5,c0,c5],0x1000190000002c9000000),
([k9,d8,b0,d5,c0,c5],0x1000180000000000001ec),
([B1,a0,b0,d5,c0,c5],0x100000000001e00000),
([D6,a0,b0,d5,c0,c5],0x1000000000000000),
([g4,i6,b0,d5,c0,c5],0x1000001e900003a01bb00000),
([c7,c9,d0,t0,c0,c5],0x1002ab00000003a002d00002d),
([c7,c6,d0,L0,c0,c5],0x1000001e00000020000),
([c7,c9,d0,w8,c0,c5],0x10000100000002d00002d),
([c7,c9,a0,L0,c0,c5],0x1000001e00000020000),
([c7,c9,b0,B4,c0,c5],0x10000200000002d0000),
([c9,a0,e4,b0,i8,c5],0x1000000003a0005a000028a),
([h7,a0,d4,b0,i8,c5],0x1000000000000000),
([c6,a0,e4,b0,j7,c5],0x10005a0000104b0002da02da0004b),
([c6,d0,e4,b0,f5,c5],0x1000000003fb0003ff00001),
([e0,a0,e4,b0,f5,c5],0x104b0010000100100302aa0103980),
([G2,a0,e4,b0,f5,c5],0x1000000002aa000390000398),
([c9,a0,e4,b0,f5,c5],0x1000000002aa0005a00001),
([e5,a0,e4,b0,f5,c5],0x1000000000007e0000398),
([c9,a0,b0,e7,i8,c5],0x106bd00000000028a019f000019),
([h7,a0,b0,d5,i8,c5],0x1000000000000000),
([c8,a0,b0,m9,X9,c5],0x10000000019c04000000),
([c8,a0,b0,c0,X9,c5],0x1000000000000000),
([c8,a0,b0,m9,i8,c5],0x10000000019c04000000),
([c8,l4,b0,c0,i8,c5],0x10000019f019f0010400019f019f019f05a),
([c8,a0,b0,c0,a5B,c5],0x1000000000000000),
([c8,a0,b0,w9,a5D,c5],0x1000001000300003030103),
([c8,a0,b0,c0,a5C,c5],0x1000000000000000),
([c8,a0,b0,m9,a5F,c5],0x1000000002f80000000),
([c8,a0,b0,w9,f5,c5],0x1000001000300003030103),
([c8,a0,b0,m9,f5,c5],0x1000000002f80000000),
([c8,a0,w0,c0,f5,c5],0x1000001000300003030103),
([c8,l4,b0,c0,f5,c5],0x10000019f0002ef00002ef019f019f01),
([c6,a0,b0,t7,y8,c5],0x1000000000000000),
([c7,c6,e4,b0,y5,c5],0x100200000000020000),
([c7,c9,e4,b0,k8,c5],0x10020000000002d0000),
([c8,a0,b0,h9,y3,c5],0x1000000000000000),
([c7,c9,a0,e7,g8,c5],0x106e00000000000000),
([c7,c9,d1,d5,g8,c5],0x1000000000000000),
([c7,c9,a0,i4,o8,c5],0x1006c90000000000000),
([c7,c9,a0,d5,o8,c5],0x10050000000000000),
([c7,c9,a0,t7,n6,c5],0x10000001e000000000),
([c7,c9,a0,e7,n6,c5],0x10000001e000000000),
([c7,c8,c9,m7,o8,c5],0x1000000000000000),
([c7,c6,K9,c0,k8,c5],0x10000000000020000),
([c8,c6,a0,X1,d2,b0,d3],0x100000280006b00004000000000),
([d6,e5,a0,f4,d2,b0,c0],0x100000000000000000000048),
([c7,c6,d1,d8,b0,e3,d3],0x1000000006bf0000000000000),
([d9,c6,d1,d8,b0,d5,d3],0x1018c00000000000000000005f0),
([c7,c6,a0,d2,b0,z1,c0],0x1000000000000000000000),
([c7,c6,a0,b0,i7,Y1,c0],0x10000004d00006b0001a900000000),
([c8,c9,a0,i6,d2,d3,c0],0x10000000400000000000000),
([c8,c9,a0,L2,b0,d3,c0],0x10000000400000000000000),
([c8,c9,a0,m8,b0,d3,c0],0x10000000400000000000000),
([c6,a0,f2,b0,e3,d3,c0],0x1000000000001ba000001ba00000),
([c6,a0,m8,b0,d5,d3,c0],0x1006e04a000000000000038f00000),
([c8,c9,d8,a0,b0,c0,z2],0x10000040000000000000000),
([c6,a0,d4,d2,b0,c0,j7],0x100000000000002d800000000),
([c6,a0,f4,d2,b0,c0,f5],0x10018a005a00000000000048002bb000),
([c7,c6,a0,e4,d2,b0,f8],0x1000000002f900002f9000000000),
([d6,e0,a0,e4,d7,b0,c5],0x10000000000000000002aa000),
([c6,a0,f2,e4,d7,b0,c5],0x1000000000000000000000),
([c7,c9,c6,d0,d1,e7,c5],0x1000000000000000000001cd0),
([c7,c9,d1,a0,d2,t7,c5],0x1000000004f028b000000000000),
([d6,c6,d0,d1,b0,e7,c5],0x100000000000001cd00000000),
([d9,c6,d0,d1,b0,e7,c5],0x1000000000000000000000),
([c7,c9,d1,a0,d2,e7,c5],0x1000000000000000000000),
([g5,c9,d1,a0,b0,e7,c5],0x1000000000000000001f90059b00),
([d6,c9,d1,a0,b0,e7,c5],0x10000001cd000000000000000),
([d9,c9,d1,a0,b0,e7,c5],0x1000000000000000000000),
([c7,c6,d0,d4,d2,c0,n9],0x100007b059a0000000000000000),
([d9,c6,d0,d4,b0,c0,n9],0x1000004890000000000000000),
([c7,c6,a0,b0,e3,c0,n9],0x1000000002d90000000000000),
([c7,c6,d0,d4,d2,c0,f8],0x1000002f90000000000000000),
([c7,c9,a0,d4,d2,c0,f8],0x10000402f90000000000000000),
([c7,c6,a0,b0,e7,i7,c5],0x1000000000018ae00000000000),
([c7,c8,a0,d2,c0,f8,W8],0x10000000000007000000000),
([c7,c6,a0,b0,i7,Y0,c5],0x10000004d00006b0001a900000000),
([c8,c6,d0,d1,p6,c0,c5],0x10000000000000000018aa0000),
([c8,e5,d0,a0,p6,c0,c5],0x1000000000000000000000),
([c8,H0,d0,a0,d2,c0,c5],0x101e0000069000000000000690200),
([c8,e0,a0,g7,d7,c0,c5],0x1000000000000000000000),
([c8,c6,d1,g7,b0,d3,c5],0x1000004a0000000000000000),
([c8,e5,a0,g7,b0,d3,c5],0x1000004a0000000000000000),
([c8,j3,d1,g7,b0,c0,c5],0x1000002a00004ba02a0000000018000),
([c8,e0,d1,g7,b0,c0,c5],0x1000002a00001e901e900000000000),
([c8,j3,a0,g7,b0,c0,c5],0x1000002a00006900000000069000),
([c6,a0,g7,d4,d7,c0,c5],0x1000000000000000000000),
([d6,c6,d0,e4,d2,c0,c5],0x1000000000000000000000),
([d6,g4,d0,e4,b0,c0,c5],0x10000002c0028a002c000000010000),
([d6,e0,d0,e4,b0,c0,c5],0x10000002c007e002c000000010002aa0),
([g5,c9,a0,e4,d2,c0,c5],0x100000000000005d0000002dd00),
([d6,c9,a0,e4,d2,c0,c5],0x100000000000005d00000000),
([g5,g4,a0,e4,b0,c0,c5],0x10000002c002d002c000000028a007b00),
([d6,g4,a0,e4,b0,c0,c5],0x10000002c002d00000000010000),
([c6,a0,g7,e4,b0,c0,c5],0x1000000000000000000000),
([c6,d0,x8,e4,b0,c0,c5],0x1000000003fb0000000000000),
([c9,a0,i6,e4,b0,c0,c5],0x1000000003a0000000000000),
([c6,d0,f2,e4,b0,c0,c5],0x1000000000000000000000),
([c9,a0,f2,e4,b0,c0,c5],0x1000000002aa0000000000000),
([c6,d1,g7,j2,b0,c0,c5],0x1000000000000000000000),
([c6,d1,g7,d4,b0,c0,c5],0x1000000000000000000000),
([e5,a0,g7,d4,b0,c0,c5],0x100000069000000000000000),
([c9,a0,i6,X6,b0,c0,c5],0x1000000003a0000000000000),
([e0,f2,d4,d7,b0,c0,c5],0x1000000000000000000000),
([d6,a0,d4,q9,b0,c0,c5],0x10000000002dc000000000000),
([e0,f2,d4,d2,b0,c0,c5],0x100000007b0000003fc03900000300),
([g5,c9,d0,a0,e7,c0,c5],0x10000002d0000000000028a01f901cd00),
([d9,c9,d0,a0,e7,c0,c5],0x10000002d000000000000000),
([c7,c9,d0,d1,e3,c0,c5],0x1000000000000000000000),
([g5,c9,d0,d1,d5,c0,c5],0x10000000000000000038d0000),
([d9,c9,d0,d1,d5,c0,c5],0x1000000000000000000000),
([g5,c9,d0,a0,e3,c0,c5],0x100001002d0000070030000002ab00),
([g5,h7,d0,a0,d5,c0,c5],0x1000000000000000000000),
([g5,g4,a0,b0,e7,c0,c5],0x1000002c02c0002d000000001901f9000),
([c9,a0,i6,b0,e7,c0,c5],0x10000000003a00059b001cd0000000),
([c6,d1,f2,b0,d5,d3,c5],0x1001ba04a000000000000000000),
([e5,a0,f2,b0,d5,d3,c5],0x1001ba0000038f00000000000000),
([c6,a0,g7,b0,e3,c0,c5],0x1000000000000000000000),
([c9,a0,i6,b0,e3,c0,c5],0x100000002ee0000003a02ab006f003000),
([c6,d1,f2,b0,e3,c0,c5],0x101ba004a00002890000004d00000000),
([c9,a0,f2,b0,e3,c0,c5],0x100000002ee0000003a0006f00000),
([e5,a0,f2,b0,e3,c0,c5],0x101ba0000002ee0000006900000000),
([c9,a0,i6,d2,i4,c0,c5],0x1000000000000000000018b800),
([c9,a0,i6,d2,d5,c0,c5],0x100000000000000000003f00),
([c9,d1,i6,b0,d5,c0,c5],0x100059b000000000000000000),
([c9,a0,L2,b0,d5,c0,c5],0x1002ee0000000000002ab0000000),
([h7,a0,i6,b0,d5,c0,c5],0x1000000000000000000000),
([c6,d1,m8,b0,d5,c0,c5],0x10028906e000000000000000000),
([c9,a0,m8,b0,d5,c0,c5],0x1002ee0000000000000000000),
([e5,a0,m8,b0,d5,c0,c5],0x1038f02ee0000000000000000000),
([c6,a0,a5P,b0,e3,c0,c5],0x101ba0000001d00002890000000000),
([c7,c8,c9,d0,i7,c0,c5],0x1000000000000000000000),
([c7,c8,c9,l8,i7,c0,c5],0x1000000000000000000000),
([c8,B3,a0,b0,l6,c0,c5],0x100000000000000400002c9000),
([c8,j3,f2,b0,l6,c0,c5],0x10000000002a04ba0000000069000),
([c8,c9,i6,d2,m7,c0,c5],0x10000000000000030000000),
([c7,c9,a0,i4,i7,c0,c5],0x10000028b0000000000000000),
([c7,c9,a0,d5,i7,c0,c5],0x1000000000000000000000),
([c7,c6,d0,b0,z1,c0,c5],0x1000000000000002ab0000000),
([c7,c6,d0,d2,L3,c0,c5],0x10007c000000000000000000),
([c7,c6,d0,d2,t0,c0,c5],0x1000000000000000000000),
([c7,c9,a0,b0,z1,c0,c5],0x100000000002ab00070002d00000),
([c7,c9,a0,d2,L3,c0,c5],0x10004f001e0000000000000000),
([c7,c9,a0,d2,t0,c0,c5],0x1000001e0000000000000000),
([c7,c6,d0,b0,D7,c0,c5],0x1000000002a8000000000004d00),
([c7,c9,a0,b0,D7,c0,c5],0x1000000000000000000000),
([c7,c9,a0,i7,X2,c0,c5],0x1000000000000000000000),
([c8,a0,i6,b0,m9,c0,c5],0x10000000019c0000000006f0000),
([c8,a0,f2,b0,m9,c0,c5],0x1000000002f80000000006f0000),
([e0,f2,d4,b0,d3,c0,c5],0x1000000002ec07b003900000003000),
([c6,a0,g7,d5,d3,c0,c5],0x1000006e04a0004a000000000000),
([c8,h7,d0,a0,b0,i8,c5],0x1000000000000000000000),
([c6,a0,e4,d2,b0,f5,c5],0x100018a005a000000000000005d00),
([c9,d1,a0,b0,d5,i8,c5],0x10001f9000000038d00000000000),
([c9,a0,d4,b0,c0,z2,c5],0x100000003fe000003a000000000),
([c8,l4,a0,b0,c0,i8,c5],0x1000000001040000400000005a0),
([c9,a0,d4,d2,c0,i8,c5],0x100000002bb0000000000002e00),
([g4,a0,d4,b0,c0,i8,c5],0x100000000028a0003a000000000),
([c9,a0,f4,b0,c0,i8,c5],0x103fe0002bb000000000000000019f0),
([c9,a0,b0,d5,c0,z2,c5],0x100001de01f906bd000000000000000),
([c9,d0,a0,d5,c0,i8,c5],0x1000001f9028a00038d000000000000),
([c9,a0,b0,e3,c0,i8,c5],0x101de00001f90000000000019f00000),
([g4,a0,b0,d5,c0,i8,c5],0x1000001f9019000000000000000),
([c6,a0,e4,b0,c0,j7,c5],0x1000000000000000000000),
([c6,d0,d4,b0,c0,j7,c5],0x100002d805a005980000058d000000000),
([c9,a0,d4,b0,c0,j7,c5],0x100000003fe000003a000000000),
([e5,a0,d4,b0,c0,j7,c5],0x100000003b9000006900007e00000),
([c6,d0,d4,d2,c0,f5,c5],0x102d800005a0000000000000000),
([c6,d0,f4,b0,c0,f5,c5],0x10598000018a0000000000000000),
([c9,a0,d4,d2,c0,f5,c5],0x100000002bb0000000000002e00),
([c9,a0,f4,b0,c0,f5,c5],0x103fe0002bb000000000000000019f0),
([e5,a0,f4,b0,c0,f5,c5],0x103b900000000000000000000),
([c9,a0,b0,d5,c0,j7,c5],0x100001de01f90000000000000000),
([e5,a0,b0,d5,c0,j7,c5],0x100001de04bc0000000000000000),
([c9,a0,b0,e3,c0,f5,c5],0x101de00001f90000000000019f00000),
([e5,a0,b0,e3,c0,f5,c5],0x101de00004bc0000000000000000),
([c7,c8,c9,d1,b0,n9,c5],0x1000000000000000000000),
([c7,c6,d0,e4,b0,n9,c5],0x10059a0000000000000048900000),
([c7,c6,d0,e4,d2,g8,c5],0x1059a000001e000000000000000),
([c7,c6,d0,e4,b0,f8,c5],0x1002f90000000000000000000),
([c7,c9,a0,e4,b0,f8,c5],0x1002f90100000000000002d00000),
([c7,c6,d0,e4,d2,g0,c5],0x102f9000001e000000000000000),
([c7,c9,a0,e4,d2,g0,c5],0x102f90010001e000000000000000),
([c7,c6,d1,b0,d5,n9,c5],0x1002d904a000000000000000000),
([c7,c6,d1,b0,e3,g8,c5],0x102d9004a0000002a8000000000000),
([d6,g4,d4,b0,c0,g8,c5],0x1000000002c028a0000000038e0000),
([c7,c9,a0,d5,c0,n9,c5],0x1000004a06e0000007000000000),
([c7,c9,a0,e3,c0,g8,c5],0x1000004a0000000000000000),
([c8,c9,a0,b0,c0,X8,c5],0x10000000000019c000003a00000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D5 : List StD := ([
([c6,d8,o5,e3,c0],0x100000000010189f),
([X5,a0,b0,e3,d3],0x10000000000),
([k3,a0,b0,e3,d3],0x10000000000),
([X4,d8,b0,e3,c0],0x100000000001cf),
([k9,d8,b0,e3,c0],0x100000000001cf),
([c6,d0,e4,p6,c5],0x105a0000003fb0001),
([c7,c9,e4,A9,c5],0x100000002d000),
([c7,c9,l8,t7,c5],0x10000000000),
([c7,c9,l8,e7,c5],0x10000000000),
([c7,c9,d1,G8,c5],0x104a000000000),
([c6,d1,g7,e7,c5],0x104a00000000018),
([c7,c9,d0,u7,c5],0x1004a000002d0002d),
([c6,d1,m8,b0,d5,d3],0x104a00000000000000),
([c7,c6,d0,d2,z1,c0],0x1000000000000000),
([c7,c9,a0,d2,z1,c0],0x1000000000000000),
([c7,c9,a0,i7,Y1,c0],0x1000000000000000),
([c6,a0,g7,e3,d3,c0],0x100000001ba00001ba0000),
([c6,a0,e4,d2,b0,j7],0x1000000002d800004b9000),
([c9,a0,d4,d2,c0,z2],0x10000058e0000000000),
([c9,a0,d4,d2,c0,j7],0x1000004b90000000000),
([c6,d0,f4,d2,c0,f5],0x1005a0000000000000),
([c6,a0,g7,e4,d7,c5],0x1000000000000000),
([e0,f2,e4,d7,b0,c5],0x1000000000000000),
([g5,c9,d0,d1,e7,c5],0x100000000000038d000),
([d9,c9,d0,d1,e7,c5],0x1000000000000000),
([c7,c9,a0,e3,c0,n9],0x1000002d900700000000),
([c7,c9,a0,e7,i7,c5],0x1000000000000000),
([c7,c9,a0,i7,Y0,c5],0x1000000000000000),
([e0,g7,d4,d7,c0,c5],0x1000000000000000),
([e0,g7,e4,b0,c0,c5],0x10000001e9007e006f00000),
([g4,x8,e4,b0,c0,c5],0x10000001e9003fb0000000),
([g4,i6,e4,b0,c0,c5],0x10000001e9003a0000000),
([g4,f2,e4,b0,c0,c5],0x10000001e9003fb0000000),
([j3,g7,j2,b0,c0,c5],0x100000069007e0000000),
([j3,g7,d4,b0,c0,c5],0x100000069007e0000000),
([g4,i6,X6,b0,c0,c5],0x10000001e9003a0000000),
([c6,d1,g7,d5,d3,c5],0x1001ba04a004a0000000000),
([e5,a0,g7,d5,d3,c5],0x1001ba0004a0000000000),
([G4,a0,g7,e3,c0,c5],0x10000000003a0019c0000),
([c6,d1,g7,e3,c0,c5],0x101ba004a0000004d000000),
([c9,a0,g7,e3,c0,c5],0x10000000003a006f0000),
([e5,a0,g7,e3,c0,c5],0x101ba0000000069000000),
([g4,i6,b0,e7,c0,c5],0x1000001e903a0003a000000),
([c7,c9,d0,D7,c0,c5],0x1000002a80000000000),
([c9,a0,e4,b0,z2,c5],0x10058e0000003a0000000),
([c9,a0,e4,d2,i8,c5],0x1058e0000000000005d00),
([c6,d0,e4,b0,j7,c5],0x1002d805a0000058d0000000),
([G2,a0,e4,b0,j7,c5],0x10000000069000390000),
([c9,a0,e4,b0,j7,c5],0x1004b90000003a0000000),
([e5,a0,e4,b0,j7,c5],0x100000000690007e0000),
([c6,d0,e4,d2,f5,c5],0x102d8005a000000000000),
([c9,a0,e4,d2,f5,c5],0x104b90000000000005d00),
([h7,d0,a0,d5,i8,c5],0x1000000000000000),
([c7,c9,d1,d5,n9,c5],0x1002d904a000000000000),
([c7,c9,d1,e3,g8,c5],0x102d9004a0002a8000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D4 : List StD := ([
([e0,g7,e4,d7,c5],0x10000006f0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D3 : List StD := []
theorem b19_I3 : LevelN false b19_T 3 b19_D3 := by intro s h; cases h
theorem b19_C4x0:lv false b19_T b19_t 3 b19_D3 b19_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I4 : LevelN false b19_T 4 b19_D4 := levelStep b19_B b19_W b19_I3 (chunks 24 b19_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C4x0
  ))
theorem b19_C5x0:lv false b19_T b19_t 4 b19_D4 b19_D5 0:=lF (by decide +kernel)
theorem b19_C5x1:lv false b19_T b19_t 4 b19_D4 b19_D5 1:=lF (by decide +kernel)
theorem b19_C5x2:lv false b19_T b19_t 4 b19_D4 b19_D5 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I5 : LevelN false b19_T 5 b19_D5 := levelStep b19_B b19_W b19_I4 (chunks 24 b19_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C5x0
  · exact b19_C5x1
  · exact b19_C5x2
  ))
theorem b19_C6x0:lv false b19_T b19_t 5 b19_D5 b19_D6 0:=lF (by decide +kernel)
theorem b19_C6x1:lv false b19_T b19_t 5 b19_D5 b19_D6 1:=lF (by decide +kernel)
theorem b19_C6x2:lv false b19_T b19_t 5 b19_D5 b19_D6 2:=lF (by decide +kernel)
theorem b19_C6x3:lv false b19_T b19_t 5 b19_D5 b19_D6 3:=lF (by decide +kernel)
theorem b19_C6x4:lv false b19_T b19_t 5 b19_D5 b19_D6 4:=lF (by decide +kernel)
theorem b19_C6x5:lv false b19_T b19_t 5 b19_D5 b19_D6 5:=lF (by decide +kernel)
theorem b19_C6x6:lv false b19_T b19_t 5 b19_D5 b19_D6 6:=lF (by decide +kernel)
theorem b19_C6x7:lv false b19_T b19_t 5 b19_D5 b19_D6 7:=lF (by decide +kernel)
theorem b19_C6x8:lv false b19_T b19_t 5 b19_D5 b19_D6 8:=lF (by decide +kernel)
theorem b19_C6x9:lv false b19_T b19_t 5 b19_D5 b19_D6 9:=lF (by decide +kernel)
theorem b19_C6x10:lv false b19_T b19_t 5 b19_D5 b19_D6 10:=lF (by decide +kernel)
theorem b19_C6x11:lv false b19_T b19_t 5 b19_D5 b19_D6 11:=lF (by decide +kernel)
theorem b19_C6x12:lv false b19_T b19_t 5 b19_D5 b19_D6 12:=lF (by decide +kernel)
theorem b19_C6x13:lv false b19_T b19_t 5 b19_D5 b19_D6 13:=lF (by decide +kernel)
theorem b19_C6x14:lv false b19_T b19_t 5 b19_D5 b19_D6 14:=lF (by decide +kernel)
theorem b19_C6x15:lv false b19_T b19_t 5 b19_D5 b19_D6 15:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN false b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 24 b19_D6 16 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  · exact b19_C6x1
  · exact b19_C6x2
  · exact b19_C6x3
  · exact b19_C6x4
  · exact b19_C6x5
  · exact b19_C6x6
  · exact b19_C6x7
  · exact b19_C6x8
  · exact b19_C6x9
  · exact b19_C6x10
  · exact b19_C6x11
  · exact b19_C6x12
  · exact b19_C6x13
  · exact b19_C6x14
  · exact b19_C6x15
  ))
theorem b19_C7x0:lv false b19_T b19_t 6 b19_D6 b19_D7 0:=lF (by decide +kernel)
theorem b19_C7x1:lv false b19_T b19_t 6 b19_D6 b19_D7 1:=lF (by decide +kernel)
theorem b19_C7x2:lv false b19_T b19_t 6 b19_D6 b19_D7 2:=lF (by decide +kernel)
theorem b19_C7x3:lv false b19_T b19_t 6 b19_D6 b19_D7 3:=lF (by decide +kernel)
theorem b19_C7x4:lv false b19_T b19_t 6 b19_D6 b19_D7 4:=lF (by decide +kernel)
theorem b19_C7x5:lv false b19_T b19_t 6 b19_D6 b19_D7 5:=lF (by decide +kernel)
theorem b19_C7x6:lv false b19_T b19_t 6 b19_D6 b19_D7 6:=lF (by decide +kernel)
theorem b19_C7x7:lv false b19_T b19_t 6 b19_D6 b19_D7 7:=lF (by decide +kernel)
theorem b19_C7x8:lv false b19_T b19_t 6 b19_D6 b19_D7 8:=lF (by decide +kernel)
theorem b19_C7x9:lv false b19_T b19_t 6 b19_D6 b19_D7 9:=lF (by decide +kernel)
theorem b19_C7x10:lv false b19_T b19_t 6 b19_D6 b19_D7 10:=lF (by decide +kernel)
theorem b19_C7x11:lv false b19_T b19_t 6 b19_D6 b19_D7 11:=lF (by decide +kernel)
theorem b19_C7x12:lv false b19_T b19_t 6 b19_D6 b19_D7 12:=lF (by decide +kernel)
theorem b19_C7x13:lv false b19_T b19_t 6 b19_D6 b19_D7 13:=lF (by decide +kernel)
theorem b19_C7x14:lv false b19_T b19_t 6 b19_D6 b19_D7 14:=lF (by decide +kernel)
theorem b19_C7x15:lv false b19_T b19_t 6 b19_D6 b19_D7 15:=lF (by decide +kernel)
theorem b19_C7x16:lv false b19_T b19_t 6 b19_D6 b19_D7 16:=lF (by decide +kernel)
theorem b19_C7x17:lv false b19_T b19_t 6 b19_D6 b19_D7 17:=lF (by decide +kernel)
theorem b19_C7x18:lv false b19_T b19_t 6 b19_D6 b19_D7 18:=lF (by decide +kernel)
theorem b19_C7x19:lv false b19_T b19_t 6 b19_D6 b19_D7 19:=lF (by decide +kernel)
theorem b19_C7x20:lv false b19_T b19_t 6 b19_D6 b19_D7 20:=lF (by decide +kernel)
theorem b19_C7x21:lv false b19_T b19_t 6 b19_D6 b19_D7 21:=lF (by decide +kernel)
theorem b19_C7x22:lv false b19_T b19_t 6 b19_D6 b19_D7 22:=lF (by decide +kernel)
theorem b19_C7x23:lv false b19_T b19_t 6 b19_D6 b19_D7 23:=lF (by decide +kernel)
theorem b19_C7x24:lv false b19_T b19_t 6 b19_D6 b19_D7 24:=lF (by decide +kernel)
theorem b19_C7x25:lv false b19_T b19_t 6 b19_D6 b19_D7 25:=lF (by decide +kernel)
theorem b19_C7x26:lv false b19_T b19_t 6 b19_D6 b19_D7 26:=lF (by decide +kernel)
theorem b19_C7x27:lv false b19_T b19_t 6 b19_D6 b19_D7 27:=lF (by decide +kernel)
theorem b19_C7x28:lv false b19_T b19_t 6 b19_D6 b19_D7 28:=lF (by decide +kernel)
theorem b19_C7x29:lv false b19_T b19_t 6 b19_D6 b19_D7 29:=lF (by decide +kernel)
theorem b19_C7x30:lv false b19_T b19_t 6 b19_D6 b19_D7 30:=lF (by decide +kernel)
theorem b19_C7x31:lv false b19_T b19_t 6 b19_D6 b19_D7 31:=lF (by decide +kernel)
theorem b19_C7x32:lv false b19_T b19_t 6 b19_D6 b19_D7 32:=lF (by decide +kernel)
theorem b19_C7x33:lv false b19_T b19_t 6 b19_D6 b19_D7 33:=lF (by decide +kernel)
theorem b19_C7x34:lv false b19_T b19_t 6 b19_D6 b19_D7 34:=lF (by decide +kernel)
theorem b19_C7x35:lv false b19_T b19_t 6 b19_D6 b19_D7 35:=lF (by decide +kernel)
theorem b19_C7x36:lv false b19_T b19_t 6 b19_D6 b19_D7 36:=lF (by decide +kernel)
theorem b19_C7x37:lv false b19_T b19_t 6 b19_D6 b19_D7 37:=lF (by decide +kernel)
theorem b19_C7x38:lv false b19_T b19_t 6 b19_D6 b19_D7 38:=lF (by decide +kernel)
theorem b19_C7x39:lv false b19_T b19_t 6 b19_D6 b19_D7 39:=lF (by decide +kernel)
theorem b19_C7x40:lv false b19_T b19_t 6 b19_D6 b19_D7 40:=lF (by decide +kernel)
theorem b19_C7x41:lv false b19_T b19_t 6 b19_D6 b19_D7 41:=lF (by decide +kernel)
theorem b19_C7x42:lv false b19_T b19_t 6 b19_D6 b19_D7 42:=lF (by decide +kernel)
theorem b19_C7x43:lv false b19_T b19_t 6 b19_D6 b19_D7 43:=lF (by decide +kernel)
theorem b19_C7x44:lv false b19_T b19_t 6 b19_D6 b19_D7 44:=lF (by decide +kernel)
theorem b19_C7x45:lv false b19_T b19_t 6 b19_D6 b19_D7 45:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN false b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 24 b19_D7 46 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  · exact b19_C7x1
  · exact b19_C7x2
  · exact b19_C7x3
  · exact b19_C7x4
  · exact b19_C7x5
  · exact b19_C7x6
  · exact b19_C7x7
  · exact b19_C7x8
  · exact b19_C7x9
  · exact b19_C7x10
  · exact b19_C7x11
  · exact b19_C7x12
  · exact b19_C7x13
  · exact b19_C7x14
  · exact b19_C7x15
  · exact b19_C7x16
  · exact b19_C7x17
  · exact b19_C7x18
  · exact b19_C7x19
  · exact b19_C7x20
  · exact b19_C7x21
  · exact b19_C7x22
  · exact b19_C7x23
  · exact b19_C7x24
  · exact b19_C7x25
  · exact b19_C7x26
  · exact b19_C7x27
  · exact b19_C7x28
  · exact b19_C7x29
  · exact b19_C7x30
  · exact b19_C7x31
  · exact b19_C7x32
  · exact b19_C7x33
  · exact b19_C7x34
  · exact b19_C7x35
  · exact b19_C7x36
  · exact b19_C7x37
  · exact b19_C7x38
  · exact b19_C7x39
  · exact b19_C7x40
  · exact b19_C7x41
  · exact b19_C7x42
  · exact b19_C7x43
  · exact b19_C7x44
  · exact b19_C7x45
  ))
theorem b19_C8x0:lv false b19_T b19_t 7 b19_D7 b19_D8 0:=lF (by decide +kernel)
theorem b19_C8x1:lv false b19_T b19_t 7 b19_D7 b19_D8 1:=lF (by decide +kernel)
theorem b19_C8x2:lv false b19_T b19_t 7 b19_D7 b19_D8 2:=lF (by decide +kernel)
theorem b19_C8x3:lv false b19_T b19_t 7 b19_D7 b19_D8 3:=lF (by decide +kernel)
theorem b19_C8x4:lv false b19_T b19_t 7 b19_D7 b19_D8 4:=lF (by decide +kernel)
theorem b19_C8x5:lv false b19_T b19_t 7 b19_D7 b19_D8 5:=lF (by decide +kernel)
theorem b19_C8x6:lv false b19_T b19_t 7 b19_D7 b19_D8 6:=lF (by decide +kernel)
theorem b19_C8x7:lv false b19_T b19_t 7 b19_D7 b19_D8 7:=lF (by decide +kernel)
theorem b19_C8x8:lv false b19_T b19_t 7 b19_D7 b19_D8 8:=lF (by decide +kernel)
theorem b19_C8x9:lv false b19_T b19_t 7 b19_D7 b19_D8 9:=lF (by decide +kernel)
theorem b19_C8x10:lv false b19_T b19_t 7 b19_D7 b19_D8 10:=lF (by decide +kernel)
theorem b19_C8x11:lv false b19_T b19_t 7 b19_D7 b19_D8 11:=lF (by decide +kernel)
theorem b19_C8x12:lv false b19_T b19_t 7 b19_D7 b19_D8 12:=lF (by decide +kernel)
theorem b19_C8x13:lv false b19_T b19_t 7 b19_D7 b19_D8 13:=lF (by decide +kernel)
theorem b19_C8x14:lv false b19_T b19_t 7 b19_D7 b19_D8 14:=lF (by decide +kernel)
theorem b19_C8x15:lv false b19_T b19_t 7 b19_D7 b19_D8 15:=lF (by decide +kernel)
theorem b19_C8x16:lv false b19_T b19_t 7 b19_D7 b19_D8 16:=lF (by decide +kernel)
theorem b19_C8x17:lv false b19_T b19_t 7 b19_D7 b19_D8 17:=lF (by decide +kernel)
theorem b19_C8x18:lv false b19_T b19_t 7 b19_D7 b19_D8 18:=lF (by decide +kernel)
theorem b19_C8x19:lv false b19_T b19_t 7 b19_D7 b19_D8 19:=lF (by decide +kernel)
theorem b19_C8x20:lv false b19_T b19_t 7 b19_D7 b19_D8 20:=lF (by decide +kernel)
theorem b19_C8x21:lv false b19_T b19_t 7 b19_D7 b19_D8 21:=lF (by decide +kernel)
theorem b19_C8x22:lv false b19_T b19_t 7 b19_D7 b19_D8 22:=lF (by decide +kernel)
theorem b19_C8x23:lv false b19_T b19_t 7 b19_D7 b19_D8 23:=lF (by decide +kernel)
theorem b19_C8x24:lv false b19_T b19_t 7 b19_D7 b19_D8 24:=lF (by decide +kernel)
theorem b19_C8x25:lv false b19_T b19_t 7 b19_D7 b19_D8 25:=lF (by decide +kernel)
theorem b19_C8x26:lv false b19_T b19_t 7 b19_D7 b19_D8 26:=lF (by decide +kernel)
theorem b19_C8x27:lv false b19_T b19_t 7 b19_D7 b19_D8 27:=lF (by decide +kernel)
theorem b19_C8x28:lv false b19_T b19_t 7 b19_D7 b19_D8 28:=lF (by decide +kernel)
theorem b19_C8x29:lv false b19_T b19_t 7 b19_D7 b19_D8 29:=lF (by decide +kernel)
theorem b19_C8x30:lv false b19_T b19_t 7 b19_D7 b19_D8 30:=lF (by decide +kernel)
theorem b19_C8x31:lv false b19_T b19_t 7 b19_D7 b19_D8 31:=lF (by decide +kernel)
theorem b19_C8x32:lv false b19_T b19_t 7 b19_D7 b19_D8 32:=lF (by decide +kernel)
theorem b19_C8x33:lv false b19_T b19_t 7 b19_D7 b19_D8 33:=lF (by decide +kernel)
theorem b19_C8x34:lv false b19_T b19_t 7 b19_D7 b19_D8 34:=lF (by decide +kernel)
theorem b19_C8x35:lv false b19_T b19_t 7 b19_D7 b19_D8 35:=lF (by decide +kernel)
theorem b19_C8x36:lv false b19_T b19_t 7 b19_D7 b19_D8 36:=lF (by decide +kernel)
theorem b19_C8x37:lv false b19_T b19_t 7 b19_D7 b19_D8 37:=lF (by decide +kernel)
theorem b19_C8x38:lv false b19_T b19_t 7 b19_D7 b19_D8 38:=lF (by decide +kernel)
theorem b19_C8x39:lv false b19_T b19_t 7 b19_D7 b19_D8 39:=lF (by decide +kernel)
theorem b19_C8x40:lv false b19_T b19_t 7 b19_D7 b19_D8 40:=lF (by decide +kernel)
theorem b19_C8x41:lv false b19_T b19_t 7 b19_D7 b19_D8 41:=lF (by decide +kernel)
theorem b19_C8x42:lv false b19_T b19_t 7 b19_D7 b19_D8 42:=lF (by decide +kernel)
theorem b19_C8x43:lv false b19_T b19_t 7 b19_D7 b19_D8 43:=lF (by decide +kernel)
theorem b19_C8x44:lv false b19_T b19_t 7 b19_D7 b19_D8 44:=lF (by decide +kernel)
theorem b19_C8x45:lv false b19_T b19_t 7 b19_D7 b19_D8 45:=lF (by decide +kernel)
theorem b19_C8x46:lv false b19_T b19_t 7 b19_D7 b19_D8 46:=lF (by decide +kernel)
theorem b19_C8x47:lv false b19_T b19_t 7 b19_D7 b19_D8 47:=lF (by decide +kernel)
theorem b19_C8x48:lv false b19_T b19_t 7 b19_D7 b19_D8 48:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN false b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 24 b19_D8 49 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  · exact b19_C8x1
  · exact b19_C8x2
  · exact b19_C8x3
  · exact b19_C8x4
  · exact b19_C8x5
  · exact b19_C8x6
  · exact b19_C8x7
  · exact b19_C8x8
  · exact b19_C8x9
  · exact b19_C8x10
  · exact b19_C8x11
  · exact b19_C8x12
  · exact b19_C8x13
  · exact b19_C8x14
  · exact b19_C8x15
  · exact b19_C8x16
  · exact b19_C8x17
  · exact b19_C8x18
  · exact b19_C8x19
  · exact b19_C8x20
  · exact b19_C8x21
  · exact b19_C8x22
  · exact b19_C8x23
  · exact b19_C8x24
  · exact b19_C8x25
  · exact b19_C8x26
  · exact b19_C8x27
  · exact b19_C8x28
  · exact b19_C8x29
  · exact b19_C8x30
  · exact b19_C8x31
  · exact b19_C8x32
  · exact b19_C8x33
  · exact b19_C8x34
  · exact b19_C8x35
  · exact b19_C8x36
  · exact b19_C8x37
  · exact b19_C8x38
  · exact b19_C8x39
  · exact b19_C8x40
  · exact b19_C8x41
  · exact b19_C8x42
  · exact b19_C8x43
  · exact b19_C8x44
  · exact b19_C8x45
  · exact b19_C8x46
  · exact b19_C8x47
  · exact b19_C8x48
  ))
theorem b19_C9x0:lv false b19_T b19_t 8 b19_D8 b19_D9 0:=lF (by decide +kernel)
theorem b19_C9x1:lv false b19_T b19_t 8 b19_D8 b19_D9 1:=lF (by decide +kernel)
theorem b19_C9x2:lv false b19_T b19_t 8 b19_D8 b19_D9 2:=lF (by decide +kernel)
theorem b19_C9x3:lv false b19_T b19_t 8 b19_D8 b19_D9 3:=lF (by decide +kernel)
theorem b19_C9x4:lv false b19_T b19_t 8 b19_D8 b19_D9 4:=lF (by decide +kernel)
theorem b19_C9x5:lv false b19_T b19_t 8 b19_D8 b19_D9 5:=lF (by decide +kernel)
theorem b19_C9x6:lv false b19_T b19_t 8 b19_D8 b19_D9 6:=lF (by decide +kernel)
theorem b19_C9x7:lv false b19_T b19_t 8 b19_D8 b19_D9 7:=lF (by decide +kernel)
theorem b19_C9x8:lv false b19_T b19_t 8 b19_D8 b19_D9 8:=lF (by decide +kernel)
theorem b19_C9x9:lv false b19_T b19_t 8 b19_D8 b19_D9 9:=lF (by decide +kernel)
theorem b19_C9x10:lv false b19_T b19_t 8 b19_D8 b19_D9 10:=lF (by decide +kernel)
theorem b19_C9x11:lv false b19_T b19_t 8 b19_D8 b19_D9 11:=lF (by decide +kernel)
theorem b19_C9x12:lv false b19_T b19_t 8 b19_D8 b19_D9 12:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I9 : LevelN false b19_T 9 b19_D9 := levelStep b19_B b19_W b19_I8 (chunks 24 b19_D9 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C9x0
  · exact b19_C9x1
  · exact b19_C9x2
  · exact b19_C9x3
  · exact b19_C9x4
  · exact b19_C9x5
  · exact b19_C9x6
  · exact b19_C9x7
  · exact b19_C9x8
  · exact b19_C9x9
  · exact b19_C9x10
  · exact b19_C9x11
  · exact b19_C9x12
  ))
theorem b19_C10x0:lv false b19_T b19_t 9 b19_D9 b19_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I10 : LevelN false b19_T 10 b19_D10 := levelStep b19_B b19_W b19_I9 (chunks 24 b19_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C10x0
  ))
theorem b19_C11x0:lv false b19_T b19_t 10 b19_D10 b19_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I11 : LevelN false b19_T 11 b19_D11 := levelStep b19_B b19_W b19_I10 (chunks 24 b19_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C11x0
  ))
theorem b19_L : LowN false b19_R b19_T 12 := lowSearch b19_B b19_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b19_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b19_T
theorem graph_proper : proper graph := (baseOK_ok b19_B).prop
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
  have b := baseOK_ok b19_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b19_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b19_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282362880186118374504208329357656064 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.and, [17, 13]⟩]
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
  exact excludes b19_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b10_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109681__k12

theorem PEqualNP.Outside.V_meta_109681__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880186118374504208329357656064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880186118374504208329357656064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109681__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109681__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109681__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109681__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
