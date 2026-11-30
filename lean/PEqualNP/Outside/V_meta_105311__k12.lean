import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105311__k12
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
  bif Nat.blt i 266 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 267 then (match t.seps[i-266]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 287 then (match t.kws[i-267]? with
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
  | i::l,c => bif Nat.blt i 266 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 267 then (match t.seps[i-266]? with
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
    cases h1 : Nat.blt i 266
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 267
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-266]? with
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
      cases h1 : Nat.blt i 266
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 267
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 287
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-267]? with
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
          cases hg : t.seps[i-266]? with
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
    (fun i _ ih c => bi (Nat.blt i 266)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 267)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 266))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 266)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 267)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 266))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 266 = i - 266 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-266]? <;> rfl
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
  bi (Nat.blt i 287) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 287
  · have g : ¬ i < 287 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 266 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 267 = false := by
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

def c8:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c6:=0xcccccccccccccccccccccccccccccccc
def b0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c5:=0xffff0000ffff0000ffff0000ffff0000
def a0:=0xffffffff00000000ffffffff00000000
def c7:=0xffffffffffffffff0000000000000000
def z4:=oA c6 c8
def z5:=oO c6 c8
def z8:=oD c6 c8
def z6:=oD c8 c6
def z9:=oA b0 c8
def A0:=oO b0 c8
def A2:=oD b0 c8
def A1:=oD c8 b0
def e0:=oA b0 c6
def g4:=oO b0 c6
def i4:=oD b0 c6
def i3:=oD c6 b0
def H2:=oA c0 c8
def H3:=oO c0 c8
def A3:=oD c0 c8
def v5:=oD c8 c0
def p6:=oA c0 c6
def H4:=oO c0 c6
def A5:=oD c0 c6
def A4:=oD c6 c0
def p7:=oA c0 b0
def i0:=oO c0 b0
def A7:=oD c0 b0
def A6:=oD b0 c0
def f6:=oO c5 c8
def d5:=oD c8 c5
def t9:=oA c5 c6
def i5:=oO c5 c6
def r6:=oD c6 c5
def u2:=oA c5 b0
def e5:=oO c5 b0
def r7:=oD b0 c5
def d6:=oA c5 c0
def d0:=oO c5 c0
def R7:=oA a0 c8
def h7:=oA a0 c6
def d1:=oO a0 c6
def e9:=oD a0 c6
def k1:=oD c6 a0
def f5:=oA a0 b0
def d7:=oO a0 b0
def f2:=oD a0 b0
def k2:=oD b0 a0
def u3:=oA a0 c0
def h9:=oO a0 c0
def u4:=oA a0 c5
def d2:=oO a0 c5
def m7:=oD a0 c5
def c9:=oA c7 c8
def i7:=oA c7 c6
def j1:=oA c7 b0
def x7:=oO c7 b0
def e3:=oA c7 c0
def f3:=oO c7 c0
def e4:=oA c7 c5
def f4:=oO c7 c5
def g0:=oA c7 a0
def k9:=oO c7 a0
def x8:=oA z4 c7
def L0:=oD z5 z4
def H7:=oO z8 b0
def H8:=oD b0 z8
def H5:=oO z6 b0
def H6:=oD b0 z6
def l7:=oA z9 c7
def J2:=oO z9 z6
def J3:=oD A0 z8
def L1:=oD A0 z9
def I1:=oO A2 c6
def I2:=oD c6 A2
def J1:=oD z5 A2
def H9:=oO A1 c6
def I0:=oD c6 A1
def J4:=oO A1 z4
def y0:=oO e0 c0
def p8:=oO e0 c5
def i6:=oO e0 a0
def v6:=oD a0 e0
def R8:=oO e0 c7
def A8:=oO g4 c5
def v7:=oO g4 a0
def p9:=oD a0 g4
def w6:=oD g4 e0
def s0:=oO i4 c5
def s1:=oO i4 a0
def B0:=oD a0 i4
def r8:=oO i3 c5
def r9:=oO i3 a0
def A9:=oD a0 i3
def I3:=oO H2 c6
def I4:=oD c6 H2
def I5:=oO H2 b0
def I6:=oD b0 H2
def B8:=oA H2 c7
def J9:=oO H2 z4
def K7:=oO H2 z9
def I7:=oA H3 c6
def I8:=oD H3 c6
def I9:=oA H3 b0
def J0:=oD H3 b0
def J5:=oA H3 z5
def K3:=oA H3 A0
def K0:=oO A3 z8
def K8:=oO A3 A2
def J6:=oO v5 z6
def K4:=oO v5 A1
def J7:=oO p6 b0
def J8:=oD b0 p6
def y1:=oO p6 c5
def R9:=oO p6 a0
def S0:=oO p6 c7
def i8:=oO p6 e0
def K1:=oA H4 b0
def K2:=oD H4 b0
def K5:=oA H4 g4
def K9:=oO A5 i4
def K6:=oO A4 i3
def u5:=oO p7 c5
def S5:=oO p7 a0
def S6:=oO p7 c7
def S7:=oA i0 c5
def C5:=oO i0 c5
def C2:=oA i0 c7
def N6:=oD d5 i4
def N1:=oD d5 i3
def y2:=oO t9 c0
def S1:=oO t9 a0
def S2:=oO t9 c7
def j4:=oO t9 e0
def v8:=oD i5 b0
def L2:=oA i5 a0
def q0:=oO i5 a0
def B1:=oD i5 a0
def L3:=oD a0 i5
def M6:=oD i5 e0
def v9:=oO r6 a0
def s4:=oD r6 a0
def L4:=oD a0 r6
def u6:=oO u2 c0
def S8:=oO u2 a0
def S9:=oO u2 c7
def w1:=oD e5 c6
def T0:=oA e5 c0
def L6:=oA e5 a0
def q3:=oO e5 a0
def B2:=oD e5 a0
def L7:=oD a0 e5
def C3:=oA e5 c7
def M7:=oD e5 e0
def k5:=oA e5 i0
def w2:=oO r7 a0
def s5:=oD r7 a0
def L8:=oD a0 r7
def n9:=oO d6 a0
def T7:=oA d6 c7
def y4:=oO d6 c7
def W2:=oO d6 e0
def y5:=oO d0 a0
def j2:=oA d0 c7
def C6:=oO d0 c7
def V7:=oO d0 e0
def q8:=oA R7 c7
def k8:=oO R7 z4
def g5:=oO R7 z9
def q1:=oO h7 b0
def w0:=oD b0 h7
def y3:=oO h7 c0
def j3:=oO h7 c5
def S3:=oO h7 c7
def j0:=oO h7 e0
def w7:=oD d5 h7
def m8:=oO h7 t9
def X5:=oO h7 d6
def X1:=oO h7 d0
def s2:=oD d1 c8
def i9:=oA d1 b0
def f7:=oD d1 b0
def j5:=oD d1 c5
def q4:=oA d1 g4
def q5:=oD d1 i4
def q6:=oD d1 i3
def n5:=oA d1 f6
def O7:=oD d1 f6
def O6:=oA d1 d5
def w4:=oD d1 d5
def B4:=oD d1 r6
def O5:=oA d1 e5
def s8:=oD d1 h7
def q2:=oO e9 b0
def k3:=oO e9 c5
def f8:=oO e9 i4
def L5:=oO k1 c5
def w3:=oO k1 i3
def g6:=oO f5 c0
def e6:=oO f5 c5
def q9:=oO f5 c7
def w9:=oD d5 f5
def n0:=oO f5 u2
def u7:=oO f5 d6
def p0:=oO f5 d0
def s3:=oD d7 c8
def T1:=oA d7 c0
def T2:=oA d7 c5
def j6:=oD d7 c5
def T3:=oA d7 c7
def q7:=oD d7 i4
def n6:=oA d7 f6
def P6:=oD d7 f6
def P5:=oA d7 d5
def w5:=oD d7 d5
def O1:=oA d7 i5
def B6:=oD d7 r7
def t7:=oD d7 f5
def k4:=oO f2 c5
def L9:=oO k2 c5
def y6:=oO u3 c5
def T8:=oO u3 c7
def f9:=oO u3 d6
def C7:=oA h9 c5
def l0:=oA h9 c7
def T9:=oO h9 c7
def y8:=oA h9 d0
def U0:=oO u4 c7
def m9:=oD d2 c6
def n4:=oD d2 b0
def h8:=oD d2 c0
def l5:=oA d2 c7
def U1:=oO d2 c7
def M2:=oO d2 e0
def M8:=oD d2 e0
def N7:=oO d2 i4
def O0:=oD d2 i4
def N2:=oO d2 i3
def N5:=oD d2 i3
def O4:=oD d2 h7
def P1:=oD d2 e9
def P4:=oD d2 f5
def Q0:=oD d2 f2
def M0:=oO m7 c6
def M1:=oO m7 b0
def M9:=oO m7 e0
def k7:=oO c9 b0
def d3:=oO c9 c0
def B9:=oA c9 c5
def d4:=oO c9 c5
def x9:=oO c9 a0
def C4:=oO c9 z9
def l8:=oO c9 H2
def V0:=oO c9 p6
def V2:=oO c9 p7
def D4:=oO c9 i0
def V1:=oO c9 t9
def V3:=oO c9 u2
def D9:=oO c9 e5
def g9:=oO c9 d6
def k6:=oO c9 d0
def m0:=oO c9 R7
def r5:=oO c9 f5
def V4:=oA c9 d7
def V5:=oO c9 u3
def U7:=oO c9 h9
def V6:=oO c9 u4
def U9:=oO c9 d2
def C0:=oO i7 c0
def C1:=oO i7 c5
def S4:=oO i7 a0
def l4:=oO i7 p6
def l6:=oO i7 t9
def n7:=oO j1 c0
def n8:=oO j1 c5
def T4:=oO j1 a0
def C8:=oO j1 p7
def C9:=oO j1 u2
def E9:=oO j1 d6
def Z1:=oO j1 d0
def o9:=oO j1 f5
def T5:=oA x7 c0
def T6:=oA x7 c5
def j7:=oA x7 i0
def j8:=oA x7 e5
def o0:=oO e3 c6
def d8:=oO e3 c5
def g7:=oO e3 a0
def W3:=oO e3 e0
def a06:=oO e3 e5
def e8:=oO e3 d6
def X6:=oO e3 h7
def a08:=oO e3 d1
def Y7:=oO e3 f5
def U2:=oO e3 u3
def a07:=oO e3 d2
def e7:=oA f3 c5
def y7:=oA f3 a0
def Y3:=oA f3 e5
def d9:=oA f3 d0
def E2:=oA f3 d1
def Y5:=oO f3 f5
def o6:=oA f3 h9
def a0a:=oA f3 d2
def o5:=oO e4 c6
def g8:=oO e4 a0
def W4:=oO e4 e0
def a0g:=oO e4 i0
def X7:=oO e4 h7
def a0i:=oO e4 d1
def Y8:=oO e4 f5
def a0h:=oO e4 h9
def U3:=oO e4 u4
def l9:=oA f4 c8
def y9:=oA f4 a0
def Y1:=oA f4 i0
def E3:=oA f4 d1
def Y6:=oO f4 f5
def a01:=oA f4 h9
def o8:=oA f4 d2
def W7:=oO g0 p6
def X0:=oO g0 t9
def F0:=oO g0 d6
def Z9:=oO g0 d0
def U4:=oO x8 c0
def U5:=oO x8 c5
def j9:=oO x8 p6
def k0:=oO x8 t9
def X8:=oO x8 R7
def D0:=oO l7 c0
def D1:=oO l7 c5
def U6:=oO l7 p7
def U8:=oO l7 u2
def F5:=oO l7 d6
def Z2:=oO l7 R7
def z2:=oO l7 f5
def Q6:=oA J2 d1
def Q7:=oA J4 d7
def V8:=oA y0 c7
def M3:=oD p8 a0
def V9:=oA p8 c7
def s6:=oA i6 c8
def M4:=oD i6 c5
def M5:=oO v6 c5
def W0:=oA R8 c8
def x5:=oD A8 e0
def P2:=oA A8 d1
def O2:=oA A8 d7
def N0:=oD v7 c5
def Q3:=oA v7 f6
def B3:=oO p9 c5
def x6:=oO p9 e0
def N8:=oD s0 a0
def P7:=oD d1 s0
def B7:=oO s0 e9
def N9:=oO B0 c5
def N3:=oD r8 a0
def O8:=oD d7 r8
def B5:=oO r8 f2
def N4:=oO A9 c5
def D2:=oA I5 x7
def z0:=oO B8 c5
def D3:=oO B8 a0
def E0:=oO B8 d6
def a0s:=oO y1 c9
def W5:=oA R9 c7
def a09:=oO R9 i7
def a0k:=oO R9 x8
def W6:=oA S0 c8
def F1:=oO i8 t9
def u8:=oA i8 e5
def a0M:=oO i8 e4
def a0m:=oO i8 x8
def a0u:=oO u5 c9
def X9:=oA S6 c8
def E5:=oA S7 h9
def Y4:=oA C5 f3
def Y0:=oA C5 f4
def E4:=oA C2 h9
def a0l:=oO y2 c9
def W8:=oA S1 c7
def a0j:=oO S1 i7
def a0t:=oO S1 x8
def W9:=oA S2 c8
def x4:=oO j4 h7
def a0N:=oO j4 e3
def a0v:=oO j4 x8
def s7:=oO v8 f2
def R4:=oD J4 v8
def x3:=oA q0 b0
def s9:=oA q0 f6
def w8:=oD q0 d5
def Q2:=oO L3 i4
def O3:=oA v9 c8
def a0n:=oO u6 c9
def Y2:=oA S9 c8
def t0:=oO w1 e9
def E7:=oA T0 d2
def t8:=oA q3 f6
def x2:=oD q3 d5
def Z0:=oA q3 f4
def Q1:=oO L7 i3
def E6:=oA C3 d2
def G0:=oO k5 c9
def v2:=oO k5 e3
def v0:=oO k5 e4
def a0w:=oO k5 B8
def P3:=oA w2 c8
def Z3:=oA n9 c7
def F4:=oO n9 e3
def F3:=oO n9 e4
def Z4:=oA n9 k9
def Z5:=oA y4 c8
def a0Y:=oA y4 d0
def Z6:=oA y5 c7
def a0d:=oA y5 f3
def a03:=oA y5 f4
def Z7:=oA y5 k9
def G6:=oO j2 f5
def F2:=oA C6 c8
def Z8:=oA C6 c6
def v1:=oA C6 H3
def u9:=oA C6 f6
def a1a:=oA C6 I7
def r0:=oO q8 b0
def m5:=oO q8 c0
def m6:=oO q8 c5
def a0C:=oO q8 d6
def D6:=oO q8 u3
def E1:=oO q8 u4
def F8:=oO q8 L6
def R5:=oD k8 w6
def X2:=oA y3 c7
def X3:=oA j3 c7
def X4:=oA S3 c8
def a0y:=oO m8 x8
def Q8:=oD q0 m8
def Q5:=oA q5 f6
def p4:=oA n5 f4
def a1g:=oA n5 C6
def a0J:=oA O5 f4
def Q4:=oA q2 f6
def O9:=oA k3 c0
def P0:=oD k3 c0
def F7:=oO g6 c9
def a0P:=oO g6 e4
def a0Q:=oA g6 f4
def F9:=oO e6 c9
def a0R:=oO e6 e3
def a0S:=oA e6 f3
def E8:=oA q9 c8
def a0z:=oO n0 l7
def R1:=oD q3 n0
def a1e:=oO u7 c9
def a0V:=oO u7 e3
def a0U:=oO u7 e4
def G5:=oA p0 f3
def G4:=oA p0 f4
def Y9:=oO T3 c0
def P8:=oA k4 c0
def P9:=oD k4 c0
def a0x:=oO y6 c9
def a00:=oA T8 c8
def a0f:=oO f9 e3
def Q9:=oD q0 f9
def R0:=oO f9 s4
def R2:=oD q3 f9
def R3:=oO f9 s5
def a05:=oO C7 e4
def a02:=oO l0 c6
def a04:=oA T9 c8
def v3:=oA T9 H3
def a1b:=oA T9 I7
def a0r:=oO y8 c9
def a0b:=oA U0 c8
def a0c:=oO l5 c6
def a0e:=oA U1 c8
def v4:=oA U1 f6
def a0H:=oA M2 f6
def D7:=oA k7 e5
def D5:=oA d3 c5
def z1:=oA d3 d0
def p3:=oA d3 d1
def G3:=oO d3 e4
def a0A:=oA d3 C7
def D8:=oO B9 a0
def a0o:=oO B9 k5
def G2:=oO d4 e3
def a0E:=oA d4 q3
def a0B:=oA d4 f9
def F6:=oA D4 a0
def p5:=oA g9 c6
def a0F:=oA g9 b0
def G1:=oA g9 a0
def G9:=oA g9 d1
def z3:=oA k6 c6
def a0Z:=oO k6 R7
def a1d:=oA k6 d1
def a0D:=oO V4 c0
def a0p:=oA U7 c6
def a0q:=oA U7 b0
def a0I:=oA n7 d1
def a17:=oA a06 c6
def G8:=oA a06 i8
def a0O:=oA Y5 c5
def a19:=oA a0g c6
def G7:=oA a0g j4
def a0T:=oA Y6 c0
def a0K:=oO U4 R7
def a0L:=oO U5 R7
def a0W:=oO D0 R7
def a0X:=oO D1 R7
def a0G:=oO s6 c0
def a1f:=oA a0k U9
def R6:=oO R4 c5
def H0:=oA G0 a0
def H1:=oA G0 d7
def a18:=oA Z8 f6
def a1h:=oA v1 d1
def a1c:=oA a0y f6
def b0_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,7),(0,6)],0x5e805e805e805e805e805e805e805e8000000000000000000000000000000000be80be80be80be80be80be80be80be80000000000000000000000000000000007e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [287]
def b0_P : List Nat := []
noncomputable def b0_D5 : List StD := ([
([c8,c6,b0,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([v5,c8,c6,b0,c0],0x10000000000),
([A4,c8,c6,b0,c0],0x10000000000),
([A6,c8,c6,b0,c0],0x10000000000),
([A1,c8,c6,b0,c0],0x10000000000),
([i3,c8,c6,b0,c0],0x10000000000),
([A7,c8,c6,b0,c0],0x10000000000),
([z6,c8,c6,b0,c0],0x10000000000),
([i4,c8,c6,b0,c0],0x10000000000),
([A5,c8,c6,b0,c0],0x10000000000),
([z8,c8,c6,b0,c0],0x10000000000),
([A2,c8,c6,b0,c0],0x10000000000),
([A3,c8,c6,b0,c0],0x10000000000),
([z4,c8,c6,b0,c0],0x10000000000),
([z9,c8,c6,b0,c0],0x10000000000),
([H2,c8,c6,b0,c0],0x10000000000),
([c8,e0,c6,b0,c0],0x10000000000),
([c8,p6,c6,b0,c0],0x10000000000),
([c8,c6,z5,b0,c0],0x10000000000),
([c8,c6,p7,b0,c0],0x10000000000),
([c8,c6,b0,A0,c0],0x10000000000),
([c8,c6,b0,g4,c0],0x10000000000),
([c8,c6,b0,c0,H3],0x10000000000),
([c8,c6,b0,c0,H4],0x10000000000),
([c8,c6,b0,c0,i0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([A6,A7,c8,c6],0x1000000),
([A4,A5,c8,b0],0x1000000),
([v5,A3,c6,b0],0x1000000),
([A1,A2,c6,c0],0x1000000),
([J0,c8,c6,c0],0x1000000),
([K2,c8,c6,c0],0x1000000),
([J8,c8,c6,c0],0x1000000),
([z6,z8,b0,c0],0x1000000),
([I6,c8,c6,c0],0x1000000),
([c8,H8,c6,c0],0x1000000),
([c8,c6,H6,c0],0x1000000),
([K6,c8,b0,c0],0x1000000),
([I8,c8,b0,c0],0x1000000),
([K9,c8,b0,c0],0x1000000),
([I4,c8,b0,c0],0x1000000),
([K4,c6,b0,c0],0x1000000),
([J6,c6,b0,c0],0x1000000),
([I2,c8,b0,c0],0x1000000),
([K0,c6,b0,c0],0x1000000),
([K8,c6,b0,c0],0x1000000),
([J4,c6,b0,c0],0x1000000),
([c8,I0,b0,c0],0x1000000),
([J2,c6,b0,c0],0x1000000),
([c8,c6,I9,c0],0x1000000),
([c8,c6,K1,c0],0x1000000),
([c8,I7,b0,c0],0x1000000),
([c8,i8,b0,c0],0x1000000),
([J9,c6,b0,c0],0x1000000),
([K7,c6,b0,c0],0x1000000),
([J1,c6,b0,c0],0x1000000),
([c8,H9,b0,c0],0x1000000),
([J3,c6,b0,c0],0x1000000),
([c8,c6,H5,c0],0x1000000),
([c8,c6,H7,c0],0x1000000),
([c8,I1,b0,c0],0x1000000),
([z4,z5,b0,c0],0x1000000),
([c8,e0,g4,c0],0x1000000),
([z9,c6,A0,c0],0x1000000),
([c8,c6,I5,c0],0x1000000),
([c8,I3,b0,c0],0x1000000),
([c8,c6,J7,c0],0x1000000),
([c6,J5,b0,c0],0x1000000),
([c8,b0,K5,c0],0x1000000),
([c6,b0,K3,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([L1,c6,c0],0x1000),
([L0,b0,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  ))
theorem b0_L : LowN true b0_R b0_T 6 := lowSearch b0_B b0_I5 (by decide +kernel)
def b1_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ee000007ee000007ee000007ee0000000000000000000000000000000000001106f8001106f8001106f8001106f800000000000000000000000000000000000100780001007800010078000100780000000000000000000000000000000000004418000044180000441800004418000000000000000000000000000000000000220800002208000022080000220800))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D6 : List StD := ([
([c8,c6,b0,c0,c5],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D5 : List StD := []
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := by intro s h; cases h
theorem b1_C6x0:lv true b1_T b1_t 5 b1_D5 b1_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 24 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b2_R : List Nat := [0, 1, 2]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D3 : List StD := ([
([c8,c6,b0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xfffeeac0fffeeac0fffeeac0fffeeac0
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x550055,4,[1, 2, 4]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x3030303,4,[0, 3, 4]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0x550055,4,[1, 2, 4]),(0x3030303,4,[0, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x153e0000153e0000153e0000153e00000000000000000000000000000000000001142a0001142a0001142a0001142a0000000000000000000000000000000000001042c0001042c0001042c0001042c000000000000000000000000000000000000440c0000440c0000440c0000440c00000000000000000000000000000000000022a4000022a4000022a4000022a40))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0,1]
noncomputable def b3_D6 : List StD := ([
([c8,c6,b0,c0,c5],0x101020102010201010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D5 : List StD := []
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := by intro s h; cases h
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xfffce000fffce000fffce000fffce000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,2,18)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1ffc00001ffc00001ffc00001ffc000000000000000000000000000000000000031ce000031ce000031ce000031ce000000000000000000000000000000000000030e0000030e0000030e0000030e00000000000000000000000000000000000000c6000000c6000000c6000000c60000000000000000000000000000000000000042000000420000004200000042000))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D6 : List StD := ([
([c8,c6,b0,c0,c5],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D5 : List StD := []
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := by intro s h; cases h
theorem b4_C6x0:lv true b4_T b4_t 5 b4_D5 b4_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 24 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b5_B b0_B b0_L (by decide +kernel)
def b5_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x17f0000017f0000017f0000017f00000000000000000000000000000000000000017e0000017e0000017e0000017e00000000000000000000000000000000000000168000001680000016800000168000000000000000000000000000000000000004800000048000000480000004800000000000000000000000000000000000000280000002800000028000000280))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D6 : List StD := ([
([c8,c6,b0,c0,c5],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D5 : List StD := []
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := by intro s h; cases h
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xfff8c000fff8c000fff8c000fff8c000
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b6_B b0_B b0_L (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ff800003ff800003ff800003ff80000000000000000000000000000000000000738c0000738c0000738c0000738c000000000000000000000000000000000000070c0000070c0000070c0000070c000000000000000000000000000000000000018c0000018c0000018c0000018c0000000000000000000000000000000000000084000000840000008400000084000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D6 : List StD := ([
([c8,c6,b0,c0,c5],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D5 : List StD := []
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := by intro s h; cases h
theorem b6_C6x0:lv true b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_L : LowN true b6_R b6_T 7 := lowSearch b6_B b6_I6 (by decide +kernel)
def b7_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := []
noncomputable def b7_D3 : List StD := ([
([c8,c6,b0,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D2 : List StD := []
theorem b7_I2 : LevelN true b7_T 2 b7_D2 := by intro s h; cases h
theorem b7_C3x0:lv true b7_T b7_t 2 b7_D2 b7_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := levelStep b7_B b7_W b7_I2 (chunks 24 b7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C3x0
  ))
theorem b7_L : LowN true b7_R b7_T 4 := lowSearch b7_B b7_I3 (by decide +kernel)
def b8_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b8_B b2_B b2_L (by decide +kernel)
def b8_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D4 : List StD := ([
([c8,c6,b0,c0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
theorem b8_C4x0:lv true b8_T b8_t 3 b8_D3 b8_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 24 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_L : LowN true b8_R b8_T 5 := lowSearch b8_B b8_I4 (by decide +kernel)
def b9_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b9_B b2_B b2_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D4 : List StD := ([
([c8,c6,b0,c0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D3 : List StD := []
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := by intro s h; cases h
theorem b9_C4x0:lv true b9_T b9_t 3 b9_D3 b9_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 24 b9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  ))
theorem b9_L : LowN true b9_R b9_T 5 := lowSearch b9_B b9_I4 (by decide +kernel)
def b10_T : Nat := 0xfffffefcffc08080fffffefcffc08080
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,6,22),(5,2,34)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b10_B b1_B b1_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]) := mkSlice (w:=1) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xff00ff00ff00ff,7,[0, 4, 1, 2, 5]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xff00ff00ff00ff00,7,[0, 1, 2, 5, 4]) := mkSlice (w:=8) b10_B b5_B b5_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0xffff0000ffff,7,[3, 0, 1, 2, 5]) := mkSlice (w:=0) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0x1111111111111111,4,[2, 3, 4, 5]) := mkSlice (w:=0) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S6 : SliceN true b10_R b10_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S7 : SliceN true b10_R b10_T (0x505050505050505,4,[1, 3, 4, 5]) := mkSlice (w:=0) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S8 : SliceN true b10_R b10_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S9 : SliceN true b10_R b10_T (0xaa00aa00aa00aa,5,[4, 1, 2, 5]) := mkSlice (w:=1) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S10 : SliceN true b10_R b10_T (0xaaaa0000aaaa,5,[3, 1, 2, 5]) := mkSlice (w:=1) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S11 : SliceN true b10_R b10_T (0x303030303030303,5,[0, 3, 5, 4]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S12 : SliceN true b10_R b10_T (0xcccccccc,4,[0, 3, 4, 2]) := mkSlice (w:=2) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S13 : SliceN true b10_R b10_T (0xf0f0f0f0,4,[0, 3, 4, 1]) := mkSlice (w:=4) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S14 : SliceN true b10_R b10_T (0xff000000ff,5,[0, 1, 2, 5]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
def b10_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]),(0xff00ff00ff00ff,7,[0, 4, 1, 2, 5]),(0xff00ff00ff00ff00,7,[0, 1, 2, 5, 4]),(0xffff0000ffff,7,[3, 0, 1, 2, 5]),(0x1111111111111111,4,[2, 3, 4, 5]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x505050505050505,4,[1, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0xaa00aa00aa00aa,5,[4, 1, 2, 5]),(0xaaaa0000aaaa,5,[3, 1, 2, 5]),(0x303030303030303,5,[0, 3, 5, 4]),(0xcccccccc,4,[0, 3, 4, 2]),(0xf0f0f0f0,4,[0, 3, 4, 1]),(0xff000000ff,5,[0, 1, 2, 5])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,b10_S8,b10_S9,b10_S10,b10_S11,b10_S12,b10_S13,b10_S14,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(6,[]),(8,[]),(11,[]),(13,[]),(4,[]),(0,[]),(3,[]),(2,[]),(1,[]),(7,[]),(5,[]),(9,[]),(3,[(1,0,4)]),(14,[]),(3,[(2,0,4)]),(2,[(0,2,3)]),(3,[(0,1,2)]),(4,[(0,2,3)]),(0,[(1,0,1)]),(2,[(1,2,3)]),(3,[(1,1,2)]),(4,[(1,2,3)]),(2,[(2,2,3)]),(3,[(2,1,2)]),(4,[(2,2,3)]),(2,[(3,2,3)]),(3,[(3,1,2)]),(4,[(3,2,3)]),(0,[(1,0,3)]),(3,[(1,1,4)]),(3,[(2,1,4)]),(2,[(0,2,4)]),(3,[(0,1,3)]),(4,[(0,2,4)]),(0,[(1,0,4)]),(2,[(1,2,4)]),(3,[(1,1,3)]),(4,[(1,2,4)]),(2,[(2,2,4)]),(3,[(2,1,3)]),(4,[(2,2,4)]),(0,[(3,0,4)]),(2,[(3,2,4)]),(3,[(3,1,3)]),(4,[(3,2,4)]),(0,[(1,1,3)]),(3,[(1,2,4)]),(3,[(2,2,4)]),(2,[(0,3,4)]),(3,[(0,2,3)]),(4,[(0,3,4)]),(0,[(1,1,4)]),(2,[(1,3,4)]),(3,[(1,2,3)]),(4,[(1,3,4)]),(2,[(2,3,4)]),(3,[(2,2,3)]),(4,[(2,3,4)]),(0,[(3,1,4)]),(2,[(3,3,4)]),(3,[(3,2,3)]),(4,[(3,3,4)]),(10,[]),(0,[(1,3,4)]),(3,[(1,3,4)]),(0,[(3,3,4)]),(3,[(2,3,4)]),(11,[(1,0,3)]),(8,[(3,0,3)]),(6,[(3,0,3)]),(11,[(2,0,3)]),(2,[(0,2,3),(1,2,3)]),(3,[(0,1,2),(1,1,2)]),(4,[(0,2,3),(1,2,3)]),(2,[(2,2,3),(1,1,5)]),(2,[(2,2,3),(3,2,3)]),(3,[(2,1,2),(3,1,2)]),(4,[(2,2,3),(3,2,3)]),(2,[(3,2,3),(1,1,5)]),(3,[(1,1,4),(1,3,4)]),(2,[(0,2,4),(1,3,5)]),(3,[(0,1,3),(1,2,5)]),(4,[(0,2,4),(1,3,5)]),(2,[(0,2,4),(2,3,5)]),(3,[(0,1,3),(2,2,5)]),(4,[(0,2,4),(2,3,5)]),(2,[(0,2,4),(1,1,5)]),(3,[(0,1,3),(1,4,5)]),(2,[(1,2,4),(0,0,5)]),(3,[(1,1,3),(0,0,5)]),(4,[(1,2,4),(0,1,5)]),(3,[(1,1,3),(3,0,5)]),(2,[(1,2,4),(0,3,5)]),(3,[(1,1,3),(0,2,5)]),(4,[(1,2,4),(0,3,5)]),(0,[(1,0,4),(3,1,5)]),(2,[(1,2,4),(3,3,5)]),(3,[(1,1,3),(3,2,5)]),(4,[(1,2,4),(3,3,5)]),(2,[(1,2,4),(3,1,5)]),(2,[(2,2,4),(3,2,4)]),(3,[(2,1,3),(3,1,3)]),(4,[(2,2,4),(3,2,4)]),(3,[(1,2,4),(1,3,4)]),(2,[(0,3,4),(1,2,5)]),(3,[(0,2,3),(1,1,5)]),(4,[(0,3,4),(1,2,5)]),(2,[(0,3,4),(2,2,5)]),(3,[(0,2,3),(2,1,5)]),(4,[(0,3,4),(2,2,5)]),(2,[(0,3,4),(1,1,5)]),(3,[(0,2,3),(1,4,5)]),(2,[(1,3,4),(0,0,5)]),(3,[(1,2,3),(0,0,5)]),(4,[(1,3,4),(0,1,5)]),(3,[(1,2,3),(3,0,5)]),(2,[(1,3,4),(0,2,5)]),(3,[(1,2,3),(0,1,5)]),(4,[(1,3,4),(0,2,5)]),(0,[(1,1,4),(3,0,5)]),(2,[(1,3,4),(3,2,5)]),(3,[(1,2,3),(3,1,5)]),(4,[(1,3,4),(3,2,5)]),(2,[(1,3,4),(3,1,5)]),(2,[(2,3,4),(3,3,4)]),(3,[(2,2,3),(3,2,3)]),(4,[(2,3,4),(3,3,4)]),(0,[(1,3,4),(3,0,5)]),(0,[(1,3,4),(3,1,5)]),(0,[(1,3,4),(0,2,5)]),(4,[(3,0,4)]),(10,[(3,0,3)]),(0,[(1,3,4),(3,2,5)]),(3,[(1,3,4),(2,3,4)]),(2,[(0,2,3),(1,2,3),(3,5,6)]),(3,[(0,1,2),(1,1,2),(3,5,6)]),(4,[(0,2,3),(1,2,3),(3,5,6)]),(4,[(3,2,3),(2,2,3)]),(11,[(0,0,2)]),(6,[(1,0,2)])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(16,0),(0,30),(0,28),(14,0),(12,0)],0x10000080f7f0000010000080000000000000000000000000000000000000000010000203f7f0000010000200000000000000000000000000000000000003003f6f4f00000003003f6f4f000000000000000000000000000000000000000c00fdedcc0000000c00fdedcc0000000000000000000000000000000000000000000010000007f7f000001000000000000000000000000000000000000000000003f7e7c00000000003f7e7c00000000000000000000000000000000000000000103003c7f4000000103003c7f40000000000000000000000000000000000000000102003f400000000102003f400000000000000000000000000000000000000000103003c080800000103003c08080000000000000000000000000000000000000040c00c080800000040c00c080800000000000000000000000000000000000000204004080800000020400408080))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,287]
def b10_P : List Nat := [14,71,63,12,38,55,70,69,15,64,65,18,45,62,35,52,96,120,13,25,28,34,51,131,41,58,30,47,139,97,98,121,122,42,59,29,46,99,101,102,123,130,133,132,19,67,36,37,43,44,53,54,60,61,66,95,119,93,94,117,118,126,22,135,136,91,115,74,72,73,80,104,76,77,81,82,84,85,105,106,108,109,16,17,20,21,23,24,26,27,31,87,88,32,33,39,40,48,111,112,49,50,125,56,57,137,75,78,79,83,100,107,124,103,127,140,138,68,86,89,90,92,110,113,114,116,128,129,134]
noncomputable def b10_D9 : List StD := ([
([c8,c6,b0,c0,c5,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D8 : List StD := ([
([d5,c6,b0,c0,c5,a0],0x1001910000191000119000000),
([c6,b0,c0,c5,f6,a0],0x100002b40000002b4000042b0),
([k1,c8,c6,b0,c0,c5,a0],0x103901c81c901c81c9000000000000000000),
([k2,c8,c6,b0,c0,c5,a0],0x103a01d81d901d81d9000000000000000000),
([r6,c8,c6,b0,c0,c5,a0],0x1001bb100000001bb000000000000),
([r7,c8,c6,b0,c0,c5,a0],0x1001ca100001ca000000000000000),
([m7,c8,c6,b0,c0,c5,a0],0x1005e100005e10005e1006f3006f306f306f300015e00036f),
([i3,c8,c6,b0,c0,c5,a0],0x102c01af1b801af1b8000000000000000000),
([f2,c8,c6,b0,c0,c5,a0],0x101e06d6e06d6e000000004b04b04b00001e06d6e0004b),
([i4,c8,c6,b0,c0,c5,a0],0x102d01b91ba01b91ba000000000000000000),
([e9,c8,c6,b0,c0,c5,a0],0x101d0696a0696a000000004a04a04a00001d0696a0004a),
([c8,e0,c6,b0,c0,c5,a0],0x101c01ab1ac01ab1ac000000000000000000),
([c8,h7,c6,b0,c0,c5,a0],0x102e01be1bf01be1bf000000000000000000),
([c8,c6,f5,b0,c0,c5,a0],0x102f01cd1ce01cd1ce000000000000000000),
([c8,c6,b0,g4,c0,c5,a0],0x107f01ad1ae01ad1ae00000000000005d05d05d000),
([c8,c6,b0,c0,c5,i5,a0],0x100003b103b1000003b100003b004c04c004c04c0),
([c8,c6,b0,c0,c5,e5,a0],0x100003c103c1000003c000013c004d04d004d004d),
([c8,c6,b0,c0,c5,a0,d1],0x10050505f6805f6805f68000505f680000001f01f01f01f01f0),
([c8,c6,b0,c0,c5,a0,d7],0x10060606b6c06b6c06b6c0000000606b6c00280280280280028),
([c8,c6,b0,c0,c5,a0,d2],0x100001b101b1000001b1000011b001a301a3001a301a3031a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D7 : List StD := ([
([k2,f2,c8,c6,c0,c5],0x101cf7e0000001eb01cf7e0000000),
([k1,e9,c8,b0,c0,c5],0x104f580000001ea04f580000000),
([i3,i4,c8,c0,c5,a0],0x101dc019919a019919a000000000000),
([f7,c8,c6,c0,c5,a0],0x104e03e3f03e3f0000297029702970004e03e3f00297),
([w0,c8,c6,c0,c5,a0],0x101ef019d19e019d19e000000000000),
([w3,c8,b0,c0,c5,a0],0x101fb01a91aa01a91aa000000000000),
([f8,c8,b0,c0,c5,a0],0x1059048490484900002a1802a1802a180005904849002a18),
([c8,c6,i9,c0,c5,a0],0x107807a7b07a7b000000000000),
([c8,j0,b0,c0,c5,a0],0x107907c7d07c7d000000000000),
([c8,c6,b0,c0,j3,a0],0x102e01bc1bd01bc1bd000000000000),
([c8,c6,b0,c0,e6,a0],0x102f01cb1cc01cb1cc000000000000),
([c8,e0,g4,c0,c5,a0],0x1018c018d18e018d18e000000000000),
([c8,c6,q1,c0,c5,a0],0x101de019b19c019b19c000000000000),
([c8,b0,q4,c0,c5,a0],0x101e8019f1a8019f1a8000000000000),
([k2,f2,c8,c6,c0,c5,a0],0x101eb01cf7e0000000000000000000),
([i3,f2,c8,c6,c0,c5,a0],0x10000000070000000000000),
([f2,c8,e0,c6,c0,c5,a0],0x1000000000000000000000),
([k1,e9,c8,b0,c0,c5,a0],0x101ea04f580000000000000000000),
([i4,e9,c8,b0,c0,c5,a0],0x100000000180000000000000),
([k1,d5,c6,b0,c0,c5,a0],0x1000000003900200000003901940200),
([k2,d5,c6,b0,c0,c5,a0],0x1000003a00000200000003a01940020),
([d5,i3,c6,b0,c0,c5,a0],0x10000202c00000002c01940200000003),
([d5,f2,c6,b0,c0,c5,a0],0x10000000000001e0194000000004b),
([d5,i4,c6,b0,c0,c5,a0],0x10000000202d00002d01940020000003),
([d5,e9,c6,b0,c0,c5,a0],0x10000000000001d0194000000004a),
([e9,c8,e0,b0,c0,c5,a0],0x1000000000000000000000),
([B1,c8,c6,b0,c0,c5,a0],0x10390000000000039000000000),
([B2,c8,c6,b0,c0,c5,a0],0x103a000000000003a000000000),
([L7,c8,c6,b0,c0,c5,a0],0x10000000000001e000001e0000),
([L3,c8,c6,b0,c0,c5,a0],0x10000000000001d000001d0000),
([j5,c8,c6,b0,c0,c5,a0],0x1050051df0000000005000000000),
([j6,c8,c6,b0,c0,c5,a0],0x1060061e90000000006000000000),
([m7,c8,c6,b0,c0,a0,d2],0x1000289000000000000000000),
([p9,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([v8,c8,c6,b0,c0,c5,a0],0x10000000000002c000000000),
([f2,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([f7,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([n4,c8,c6,b0,c0,c5,a0],0x1000001e00000001e002880000000),
([w1,c8,c6,b0,c0,c5,a0],0x10000000000002d000000000),
([e9,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([f8,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([m9,c8,c6,b0,c0,c5,a0],0x1000000001d00001d0001ff000000),
([v6,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,e0,c6,b0,c0,c5,a0],0x1000001c0001c00001c019100000000),
([h8,c8,c6,b0,c5,a0,d2],0x10380380380003800038005c5b0038000101b00001b),
([d5,h7,c6,b0,c0,c5,a0],0x100000000002002e01910200000003),
([c8,c6,M0,b0,c0,c5,a0],0x100000000000050000050000),
([c8,c6,B0,b0,c0,c5,a0],0x1000000000000000000000),
([c8,c6,q5,b0,c0,c5,a0],0x1000000000000000000000),
([d5,c6,f5,b0,c0,c5,a0],0x1000000002f0191000002020000030),
([k2,c8,c6,c0,c5,e5,a0],0x100000000000003a00000000),
([r7,c8,c6,c0,c5,a0,d7],0x100001ca000000000600000000),
([i3,c8,c6,c0,c5,e5,a0],0x100000000000002c0000003c00),
([f7,c8,c6,c0,c5,a0,d1],0x1004e003e3f00000007290000000000),
([f2,c8,c6,c0,c5,a0,d7],0x1000000000000000000000),
([i4,c8,c6,c0,c5,a0,d7],0x1000000000000000000000),
([c8,c6,b0,M1,c0,c5,a0],0x100000000600000000060000),
([c8,c6,b0,A9,c0,c5,a0],0x1000000000000000000000),
([c8,c6,b0,q2,c0,c5,a0],0x1000000000000000000000),
([c8,e0,c6,c0,c5,e5,a0],0x1001c00000001c000003c00001c000),
([d5,c6,b0,g4,c0,c5,a0],0x10000207f01940200002000000005d00),
([k1,c8,b0,c0,c5,i5,a0],0x100000000000003900000000),
([r6,c8,b0,c0,c5,a0,d1],0x100001bb000000000500000000),
([i3,c8,b0,c0,c5,a0,d1],0x1000000000000000000000),
([i4,c8,b0,c0,c5,i5,a0],0x100000000000002d0000003b00),
([e9,c8,b0,c0,c5,a0,d1],0x1000000000000000000000),
([f8,c8,b0,c0,c5,a0,d7],0x100590048490000000182a0000000000),
([d5,c6,b0,c0,c5,a0,d1],0x10050019400000000050001f300000),
([d5,c6,b0,c0,c5,a0,d7],0x100600194000006000000028300000),
([f2,c6,b0,c0,c5,f6,a0],0x10004b00000000000070001e02b400),
([e9,c6,b0,c0,c5,f6,a0],0x10004a000000000000180001d02b400),
([s2,c6,b0,c0,c5,a0,d1],0x10030041fa00000000000000000),
([s3,c6,b0,c0,c5,a0,d7],0x10030041fe00000000000000000),
([c8,e0,b0,c0,c5,i5,a0],0x1001c00000001c000003b00001c000),
([c8,c6,b0,c0,c5,L5,a0],0x100000000000000000039000),
([c8,c6,b0,c0,c5,L9,a0],0x10000000000000000003a000),
([c8,c6,b0,c0,c5,r8,a0],0x1002c00002c1db0000000000002c000),
([c8,c6,b0,c0,c5,L8,a0],0x1001e01e0000000000000001e000),
([c8,c6,b0,c0,c5,k4,a0],0x10000000000000000001e000),
([c8,c6,b0,c0,c5,s0,a0],0x1002d00002d1dd0000000000002d000),
([c8,c6,b0,c0,c5,L4,a0],0x1001d01d0000000000000001d000),
([c8,c6,b0,c0,c5,k3,a0],0x10000000000000000001d000),
([c8,c6,b0,c0,c5,p8,a0],0x1001c00000000000000001c000),
([c8,c6,b0,c0,c5,L2,a0],0x1002e00000000000000002e000),
([c8,c6,b0,c0,c5,j3,a0],0x1002e00002e1bc1bd0000000000002e000),
([c8,c6,b0,c0,c5,L6,a0],0x1002f00000000000000002f000),
([c8,c6,b0,c0,c5,e6,a0],0x1002f00002f1cb1cc0000000000002f000),
([c8,c6,b0,c0,c5,A8,a0],0x10000000000000000007f000),
([c8,c6,b0,c0,c5,a0,v9],0x1005050000000000000005000),
([c8,c6,b0,c0,c5,a0,w2],0x1006060000000000000006000),
([c8,c6,b0,c0,c5,a0,r9],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,s1],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,i6],0x1000000000000000000000),
([c8,h7,b0,c0,c5,a0,d1],0x1000000000000000000000),
([c8,c6,i9,c0,c5,a0,d1],0x10078007a7b00000000000000000),
([k8,c6,b0,c0,c5,a0,d1],0x10018a001f81f9000000000000001f000),
([c8,c6,b0,c0,c5,a0,d1],0x1000000000000000000000),
([c8,c6,f5,c0,c5,a0,d7],0x1000000000000000000000),
([c8,j0,b0,c0,c5,a0,d7],0x10079007c7d00000000000000000),
([g5,c6,b0,c0,c5,a0,d7],0x10018b001fc1fd0000000000000028000),
([c8,c6,b0,c0,c5,a0,d7],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,v7],0x1000000000000000000000),
([c8,c6,b0,f9,c5,a0,d2],0x101010101b01000010000100045a001000),
([c8,c6,b0,c0,c5,a0,q0],0x100500000000000000005000),
([c8,c6,b0,c0,c5,a0,q3],0x100600000000000000006000),
([c8,c6,b0,c0,i5,a0,d2],0x10000018f00000000018f0000000),
([c8,c6,b0,c0,e5,a0,d2],0x1000001980000019800000000000),
([c8,c6,g4,c0,c5,a0,d7],0x1000000000000000000000),
([c8,c6,c0,c5,e5,a0,d7],0x100000003c000000000000600),
([c8,b0,g4,c0,c5,a0,d1],0x1000000000000000000000),
([c6,b0,g4,c0,c5,f6,a0],0x10005d00001ee007f02b400000000000),
([c8,b0,c0,c5,i5,a0,d1],0x100000003b000000000000500),
([c6,b0,c0,c5,f6,a0,d1],0x100005001f02b4000000000000500),
([c6,b0,c0,c5,f6,a0,d7],0x100006002802b4000000060000000),
([m7,c8,e0,c6,b0,c0,c5,a0],0x101c0000000000005e1000000000000000),
([s4,c8,c6,b0,c0,c5,a0,d2],0x100000000000000000000000001b1000),
([s5,c8,c6,b0,c0,c5,a0,d2],0x100000000000000000000000001b1000),
([k1,c8,c6,b0,c0,c5,a0,d2],0x100001c81c9000000000000000000000000),
([k2,c8,c6,b0,c0,c5,a0,d2],0x100001d81d9000000000000000000000000),
([j5,c8,c6,b0,c0,c5,a0,d1],0x100000000000000000000000000001f),
([j6,c8,c6,b0,c0,c5,a0,d7],0x1000000000000000000000000000028),
([i3,c8,c6,b0,c0,c5,a0,d2],0x100001af1b80000000000000000000000001a3),
([f2,c8,c6,b0,c0,c5,k4,a0],0x1000006d6e00000000000000000000000),
([v8,c8,c6,b0,c0,c5,i5,a0],0x100000000000000000000000000004c),
([f7,c8,c6,b0,c0,c5,a0,d1],0x10000000000000000000000000000),
([f2,c8,c6,b0,c0,c5,a0,d2],0x100006d6e000000000000000000000000),
([n4,c8,c6,b0,c0,c5,a0,d2],0x10000000000000000000000000000),
([i4,c8,c6,b0,c0,c5,a0,d2],0x100001b91ba0000000000000000000000001a3),
([e9,c8,c6,b0,c0,c5,k3,a0],0x100000696a00000000000000000000000),
([w1,c8,c6,b0,c0,c5,e5,a0],0x100000000000000000000000000004d),
([f8,c8,c6,b0,c0,c5,a0,d7],0x10000000000000000000000000000),
([e9,c8,c6,b0,c0,c5,a0,d2],0x10000696a000000000000000000000000),
([m9,c8,c6,b0,c0,c5,a0,d2],0x10000000000000000000000000000),
([c8,e0,c6,b0,c0,c5,a0,d2],0x100001ab1ac0000000000000001b1000000000),
([c8,h7,c6,b0,c0,c5,a0,d2],0x100001be1bf0000000000000001b10000000001a3),
([c8,m8,c6,b0,c0,c5,a0,d2],0x100000000000000000000000000001a3),
([c8,c6,f5,b0,c0,c5,a0,d2],0x100001cd1ce00000000001b100000000000001a30),
([c8,c6,n0,b0,c0,c5,a0,d2],0x10000000000000000000000000001a30),
([c8,c6,b0,g4,c0,c5,a0,d2],0x100001ad1ae000000000000000000000000),
([c8,c6,b0,c0,c5,i5,a0,d7],0x100000000000000000000004c000000),
([c8,c6,b0,c0,c5,e5,a0,d1],0x100000000000000000000004d000000),
([c8,c6,b0,c0,c5,a0,d1,d7],0x100000000000000000000001f02800000),
([c8,c6,b0,c0,c5,a0,d1,d2],0x100000005f6800000000000000001a300000),
([c8,c6,b0,c0,c5,a0,d7,d2],0x100000006b6c00000000000000001a300000),
([c8,c6,b0,c0,c5,a0,d2,q0],0x100000001b10000000000000001a3000000),
([c8,c6,b0,c0,c5,a0,d2,q3],0x100000001b10000000000000001a3000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([w6,c8,c0,c5,a0],0x101da018818901881890000000),
([k2,d5,f2,c6,c0,c5],0x1000000000000000),
([k1,d5,e9,b0,c0,c5],0x1000000000000000),
([f2,t7,c8,c6,c0,c5],0x1000000000000000),
([d5,i3,i4,c0,c5,a0],0x1000000000000000),
([e9,s8,c8,b0,c0,c5],0x1000000000000000),
([v8,i4,c8,c0,c5,a0],0x1000001ed0000000000),
([i3,w1,c8,c0,c5,a0],0x1000001dc0000000000),
([d5,f7,c6,c0,c5,a0],0x100000000000029000),
([d5,w0,c6,c0,c5,a0],0x1000000000000000),
([f7,s2,c6,c0,c5,a0],0x10000000070000000),
([d5,w3,b0,c0,c5,a0],0x1000000000000000),
([p9,c8,e0,c0,c5,a0],0x10000000070000000),
([d5,f8,b0,c0,c5,a0],0x10000000000002a000),
([Q1,c8,c6,c0,c5,a0],0x1000000004e0000000),
([f2,c8,j0,c0,c5,a0],0x1000000000000000),
([f7,k8,c6,c0,c5,a0],0x100000000290000000),
([f7,c8,c6,c0,c5,a0],0x1000000000000000),
([s7,c8,c6,c0,c5,a0],0x1000000004e0000000),
([t7,c8,c6,c0,c5,a0],0x1000000000000000),
([f2,c8,c6,c0,c5,r9],0x10000000070000000),
([i3,c8,q5,c0,c5,a0],0x10000000070000000),
([f8,s3,b0,c0,c5,a0],0x100000000180000000),
([c8,c6,q7,c0,c5,a0],0x1000000000000000),
([Q2,c8,b0,c0,c5,a0],0x100000000590000000),
([e9,c8,i9,c0,c5,a0],0x1000000000000000),
([f8,g5,b0,c0,c5,a0],0x1000000002a0000000),
([f8,c8,b0,c0,c5,a0],0x1000000000000000),
([t0,c8,b0,c0,c5,a0],0x100000000590000000),
([s8,c8,b0,c0,c5,a0],0x1000000000000000),
([e9,c8,b0,c0,c5,s1],0x100000000180000000),
([i4,c8,q2,c0,c5,a0],0x100000000180000000),
([d5,c6,i9,c0,c5,a0],0x1000000020780000000),
([d5,j0,b0,c0,c5,a0],0x1000020790000000000),
([w7,c6,b0,c0,j3,a0],0x10000000000200000),
([d5,c6,b0,c0,j3,a0],0x10000000000200000),
([w9,c6,b0,c0,e6,a0],0x10000000000200000),
([d5,c6,b0,c0,e6,a0],0x10000000000200000),
([d5,e0,g4,c0,c5,a0],0x100002018c00000200000),
([d5,c6,q1,c0,c5,a0],0x10000000000200000),
([f7,c6,c0,c5,f6,a0],0x1000290070000000000),
([k8,c6,i9,c0,c5,a0],0x1000000003d0000000),
([g5,j0,b0,c0,c5,a0],0x1000003d0000000000),
([d5,b0,q4,c0,c5,a0],0x10000000000200000),
([c8,e0,c0,c5,A8,a0],0x1000000000000018c00),
([c8,b0,q6,c0,c5,a0],0x1000000000000000),
([f8,b0,c0,c5,f6,a0],0x10002a00180000000000),
([c8,j0,c0,c5,e5,a0],0x100000000000007900),
([c8,c6,c0,c5,O2,a0],0x100000000000001de00),
([c8,c6,c0,e6,a0,d7],0x1000000000000000),
([c8,i9,c0,c5,i5,a0],0x100000000000007800),
([c8,b0,c0,c5,P2,a0],0x100000000000001e800),
([c8,b0,c0,j3,a0,d1],0x1000000000000000),
([c6,b0,c0,c5,n5,a0],0x1000000000000018a00),
([c6,b0,c0,c5,n6,a0],0x100000000018b000000),
([c8,g4,c0,c5,a0,i6],0x1000000000000000),
([c8,q1,c0,c5,a0,d1],0x1000000000000000),
([c8,q4,c0,c5,a0,d7],0x1000000000000000),
([k2,d5,f2,c6,c0,c5,a0],0x1000000000000000000000),
([d5,i3,f2,c6,c0,c5,a0],0x1000000000000000000000),
([s4,h8,c8,c6,b0,c5,a0],0x1000000000000000000000),
([s5,h8,c8,c6,b0,c5,a0],0x1000000000000000000000),
([m7,h8,c8,c6,b0,a0,d2],0x103800000000000000000000),
([h8,n4,c8,c6,b0,c5,a0],0x1000000000000000000000),
([h8,m9,c8,c6,b0,c5,a0],0x1000000000000000000000),
([h8,c8,m8,c6,b0,c5,a0],0x10000000000000005b5c000000),
([k1,d5,e9,b0,c0,c5,a0],0x1000000000000000000000),
([k2,f2,c8,c6,c0,c5,k4],0x1000000000000000000000),
([s5,n4,c8,c6,c0,c5,a0],0x1000000000000000000000),
([k2,f2,c8,c6,c0,c5,d2],0x1007e0000000000000000000),
([d5,i4,e9,b0,c0,c5,a0],0x1000000000000000000000),
([j5,f7,c8,c6,c0,c5,a0],0x1000000000000000000002970),
([d5,f2,e0,c6,c0,c5,a0],0x1000000000000000000000),
([h8,c8,c6,n0,b0,c5,a0],0x1000000000000005b5c0000000),
([n4,c8,e0,c6,c0,c5,a0],0x1000000000000000000000),
([k1,e9,c8,b0,c0,c5,k3],0x1004f580000000000000000000),
([s4,m9,c8,b0,c0,c5,a0],0x1000000000000000000000),
([k1,e9,c8,b0,c0,c5,d2],0x1004f580000000000000000000),
([j6,f8,c8,b0,c0,c5,a0],0x1000000000000000000002a180),
([O7,j5,c6,b0,c0,c5,a0],0x1000000000000000000000),
([P6,j6,c6,b0,c0,c5,a0],0x1000000000000000000000),
([O6,j5,c6,b0,c0,c5,a0],0x1000000000000000000000),
([P5,j6,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,p9,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,e9,e0,b0,c0,c5,a0],0x1000000000000000000000),
([d5,f2,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,f7,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,e9,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,f8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([d5,v6,c6,b0,c0,c5,a0],0x1000000000000000000000),
([r6,f7,c8,c0,c5,a0,d1],0x1000000000000000000000),
([j5,s2,c6,b0,c0,c5,a0],0x1000000000000000000000),
([j6,s3,c6,b0,c0,c5,a0],0x1000000000000000000000),
([f7,s2,c6,b0,c0,c5,a0],0x1000000000000000000000),
([f8,s3,c6,b0,c0,c5,a0],0x1000000000000000000000),
([r7,f8,c8,c0,c5,a0,d7],0x1000000000000000000000),
([i3,i4,c8,c0,c5,a0,d2],0x1000019919a00000000000000000),
([m9,c8,e0,b0,c0,c5,a0],0x1000000000000000000000),
([d5,f7,c6,c0,c5,a0,d1],0x100000000000000002900000),
([d5,f2,c6,c0,c5,a0,d7],0x1000000000000000000000),
([s4,c8,c6,b0,f9,c5,a0],0x1000000000000000000000),
([s5,c8,c6,b0,f9,c5,a0],0x1000000000000000000000),
([N3,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([N8,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([M3,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([B1,c8,c6,b0,c0,c5,d2],0x1000000000000000000000),
([B2,c8,c6,b0,c0,c5,d2],0x1000000000000000000000),
([P7,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([O8,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([j5,c8,c6,i9,c0,c5,a0],0x1000000000000000000000),
([j6,c8,j0,b0,c0,c5,a0],0x1000000000000000000000),
([j5,k8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([j6,g5,c6,b0,c0,c5,a0],0x1000000000000000000000),
([M4,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([j5,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([j6,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([N0,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([m7,c8,c6,b0,c0,c5,i6],0x1000000000000000000000),
([m7,c8,c6,b0,f9,a0,d2],0x10100000000000000000000),
([j5,c8,c6,b0,c0,a0,d2],0x1001df0000000000000000000),
([j6,c8,c6,b0,c0,a0,d2],0x1001e90000000000000000000),
([f7,k8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([n4,c8,c6,b0,f9,c5,a0],0x1000000000000000000000),
([P4,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([f8,g5,c6,b0,c0,c5,a0],0x1000000000000000000000),
([m9,c8,c6,b0,f9,c5,a0],0x1000000000000000000000),
([O4,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([M8,c8,c6,b0,c0,c5,a0],0x1000000000000000000000),
([v6,c8,c6,b0,c0,c5,d2],0x1000000000000000000000),
([P9,c8,c6,b0,c5,k4,a0],0x1000000000000000000000),
([P0,c8,c6,b0,c5,k3,a0],0x1000000000000000000000),
([h8,c8,c6,b0,c5,a0,q0],0x1000000000005b5c0000000000),
([h8,c8,c6,b0,c5,a0,q3],0x1000000000005b5c0000000000),
([h8,c8,c6,b0,i5,a0,d2],0x1000000000000000000000),
([h8,c8,c6,b0,e5,a0,d2],0x1000000000000000000000),
([d5,i4,c6,c0,c5,a0,d7],0x1000000000000000000000),
([d5,c6,B0,b0,c0,c5,a0],0x1000000000000000000000),
([d5,c6,q5,b0,c0,c5,a0],0x10000000000000000000030),
([c8,M9,c6,b0,c0,c5,a0],0x1000000000000000000000),
([c8,m8,c6,b0,f9,c5,a0],0x10000000000000000000005a4),
([c8,c6,P1,b0,c0,c5,a0],0x1000000000000000000000),
([c8,c6,O0,b0,c0,c5,a0],0x1000000000000000000000),
([d5,i3,b0,c0,c5,a0,d1],0x1000000000000000000000),
([d5,e9,b0,c0,c5,a0,d1],0x1000000000000000000000),
([d5,f8,b0,c0,c5,a0,d7],0x100000000000000002a00000),
([k2,c8,c6,c0,c5,k4,a0],0x1000000000000000000000),
([r7,g5,c6,c0,c5,a0,d7],0x100000003d00000000000000),
([i3,c8,c6,c0,c5,k4,a0],0x1000000000000000000000),
([f7,c8,c6,c0,c5,B5,a0],0x1000003e3f0000000000000000),
([f7,c8,c6,c0,c5,a0,d2],0x100003e3f00000000000000000),
([s7,c8,c6,c0,c5,a0,d2],0x1000000000000000000000),
([d5,c6,b0,A9,c0,c5,a0],0x1000000000000000000000),
([d5,c6,b0,q2,c0,c5,a0],0x10000000000000000000300),
([i4,g5,c6,c0,c5,a0,d7],0x1000000000000000000000),
([w0,c8,c6,c0,c5,a0,d2],0x1000019d19e00000000000000000),
([M7,c8,c6,c0,c5,e5,a0],0x1000000000000000000000),
([c8,c6,n0,b0,f9,c5,a0],0x1000000000000000000005a40),
([c8,c6,b0,Q0,c0,c5,a0],0x1000000000000000000000),
([c8,c6,b0,N5,c0,c5,a0],0x1000000000000000000000),
([c8,e0,c6,c0,c5,k4,a0],0x1000000000000000000000),
([c8,e0,c6,c0,e5,a0,d2],0x1000000000000001980000000),
([c8,c6,q7,c0,c5,a0,d7],0x1000000000000000000000),
([k1,c8,b0,c0,c5,k3,a0],0x1000000000000000000000),
([r6,k8,b0,c0,c5,a0,d1],0x100000003d00000000000000),
([i3,k8,b0,c0,c5,a0,d1],0x1000000000000000000000),
([w3,c8,b0,c0,c5,a0,d2],0x100001a91aa00000000000000000),
([i4,c8,b0,c0,c5,k3,a0],0x1000000000000000000000),
([f8,c8,b0,c0,c5,B7,a0],0x10000048490000000000000000),
([f8,c8,b0,c0,c5,a0,d2],0x10000484900000000000000000),
([t0,c8,b0,c0,c5,a0,d2],0x1000000000000000000000),
([M6,c8,b0,c0,c5,i5,a0],0x1000000000000000000000),
([N1,c6,b0,c0,c5,r8,a0],0x1000000000000000000000),
([N6,c6,b0,c0,c5,s0,a0],0x1000000000000000000000),
([w7,c6,b0,c0,c5,j3,a0],0x1000000000000000000000),
([w9,c6,b0,c0,c5,e6,a0],0x1000000000000000000000),
([d5,c6,b0,c0,c5,a0,r9],0x1000000000000000000000),
([d5,c6,b0,c0,c5,a0,s1],0x1000000000000000000000),
([d5,c6,b0,c0,c5,a0,i6],0x10000000000000000300000),
([d5,h7,b0,c0,c5,a0,d1],0x10000000200000000000000),
([d5,c6,i9,c0,c5,a0,d1],0x1000000000000000000000),
([d5,c6,b0,c0,c5,a0,d1],0x10000000000000000300000),
([d5,c6,f5,c0,c5,a0,d7],0x10000000000020000000000),
([d5,j0,b0,c0,c5,a0,d7],0x1000000000000000000000),
([d5,c6,b0,c0,c5,a0,d7],0x10000000000000000300000),
([d5,c6,b0,c0,c5,a0,v7],0x10000000000000000300000),
([p9,c6,b0,c0,c5,f6,a0],0x10000000000000007000000),
([f7,c6,b0,c0,c5,f6,a0],0x1000000000000000000000),
([f8,c6,b0,c0,c5,f6,a0],0x1000000000000000000000),
([d5,c6,g4,c0,c5,a0,d7],0x1000000000000000000000),
([c8,e0,b0,c0,c5,k3,a0],0x1000000000000000000000),
([c8,e0,b0,c0,i5,a0,d2],0x10000000000000018f0000000),
([f7,c6,c0,c5,f6,a0,d1],0x10070000000000000000000),
([f2,c6,c0,c5,f6,a0,d7],0x1000000000000000000000),
([c8,c6,b0,P8,c5,k4,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,B3,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,k4,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,B5,a0],0x1000000000000000000000),
([c8,c6,b0,O9,c5,k3,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,k3,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,B7,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,M5,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,O1,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,N9,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,O5,a0],0x1000000000000000000000),
([c8,c6,b0,c0,c5,N4,a0],0x1000000000000000000000),
([O3,c6,b0,c0,c5,a0,v9],0x1000000000000000000000),
([P3,c6,b0,c0,c5,a0,w2],0x1000000000000000000000),
([s6,c6,b0,c0,c5,a0,i6],0x1000000000000000000000),
([c8,c6,i9,c0,c5,a0,d2],0x100007a7b00000000000000000),
([c8,j0,b0,c0,c5,a0,d2],0x100007c7d00000000000000000),
([c8,c6,x3,c0,c5,a0,d2],0x1000000000000000000000),
([c8,x4,b0,c0,c5,a0,d2],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,N2],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,N7],0x1000000000000000000000),
([c8,c6,b0,c0,c5,v9,d2],0x1000000000000000000000),
([c8,c6,b0,c0,c5,w2,d2],0x1000000000000000000000),
([c8,c6,b0,c0,c5,a0,M2],0x1000000000000000000000),
([c8,c6,b0,f9,c5,a0,q0],0x100000000000000005a400000),
([c8,m8,b0,c0,c5,a0,q0],0x1000000000000000000000),
([c8,c6,b0,f9,c5,a0,q3],0x100000000000000005a400000),
([c8,c6,n0,c0,c5,a0,q3],0x1000000000000000000000),
([c8,c6,b0,c0,c5,i6,d2],0x1000000000000000000000),
([c8,c6,b0,c0,r8,a0,d2],0x100001db00000000000000000),
([c8,c6,b0,c0,s0,a0,d2],0x100001dd00000000000000000),
([c8,c6,b0,c0,p8,a0,d2],0x1000000000000000000000),
([c8,c6,b0,c0,j3,a0,d2],0x1000000000000000000000),
([c8,c6,b0,f9,i5,a0,d2],0x1000000000000000000000),
([c8,m8,b0,c0,i5,a0,d2],0x1000000000000000000000),
([c8,c6,b0,c0,e6,a0,d2],0x1000000000000000000000),
([c8,c6,b0,f9,e5,a0,d2],0x1000000000000000000000),
([c8,c6,n0,c0,e5,a0,d2],0x1000000000000000000000),
([c6,q5,b0,c0,c5,f6,a0],0x10000000000000000000070),
([d5,b0,g4,c0,c5,a0,d1],0x1000000000000000000000),
([c8,e0,g4,c0,c5,a0,d2],0x1000018d18e00000000000000000),
([c8,c6,q1,c0,c5,a0,d2],0x1000019b19c00000000000000000),
([c8,b0,q6,c0,c5,a0,d1],0x1000000000000000000000),
([e9,b0,c0,c5,f6,a0,d1],0x100000000000180000000000),
([f8,b0,c0,c5,f6,a0,d7],0x100180000000000000000000),
([c8,c6,c0,c5,B6,a0,d7],0x1000000000000000000000),
([c8,c6,c0,c5,k4,a0,d7],0x1000000000000000000000),
([c8,c6,c0,c5,s0,a0,d7],0x1000000000000000000000),
([c8,c6,c0,c5,e5,a0,i6],0x1000000000000000000000),
([c8,c6,c0,c5,e6,a0,d7],0x1000000000000000000000),
([c6,b0,q2,c0,c5,f6,a0],0x100000000000000000000018),
([c8,b0,q4,c0,c5,a0,d2],0x1000019f1a800000000000000000),
([c8,b0,c0,c5,r8,a0,d1],0x1000000000000000000000),
([c8,b0,c0,c5,B4,a0,d1],0x1000000000000000000000),
([c8,b0,c0,c5,k3,a0,d1],0x1000000000000000000000),
([c8,b0,c0,c5,i5,a0,i6],0x1000000000000000000000),
([c8,b0,c0,c5,j3,a0,d1],0x1000000000000000000000),
([c6,b0,c0,c5,w4,a0,d1],0x1000000000000000000000),
([c6,b0,c0,c5,w8,a0,d1],0x1001f00300000000000000000),
([c6,b0,c0,c5,w5,a0,d7],0x1000000000000000000000),
([c6,b0,c0,c5,x2,a0,d7],0x1002800300000000000000000),
([c6,b0,c0,c5,n5,a0,d1],0x1000000000000000000000),
([c6,i9,c0,c5,f6,a0,d1],0x1000000000000000000000),
([c6,b0,c0,c5,s9,a0,d1],0x1000018a00000000000000000),
([c6,b0,c0,c5,n6,a0,d7],0x1000000000000000000000),
([j0,b0,c0,c5,f6,a0,d7],0x1000000000000000000000),
([c6,b0,c0,c5,t8,a0,d7],0x1000018b00000000000000000),
([c6,b0,c0,c5,f6,a0,v7],0x1000000000000000000000),
([c6,g4,c0,c5,f6,a0,d7],0x1000000000000000000000),
([b0,g4,c0,c5,f6,a0,d1],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([d5,w6,c0,c5,a0],0x100000000002),
([x5,c8,c0,c5,a0],0x1000001da000001ec),
([c8,x6,c0,c5,a0],0x1000000007007),
([d5,f2,t7,c6,c0,c5],0x1000000000000000),
([d5,e9,s8,b0,c0,c5],0x1000000000000000),
([h8,s7,c8,c6,c5,a0],0x1000000000000000),
([h8,t0,c8,b0,c5,a0],0x1000000000000000),
([d5,p9,e0,c0,c5,a0],0x1000000000000000),
([d5,f2,j0,c0,c5,a0],0x1000000000000000),
([d5,f7,c6,c0,c5,a0],0x1000000000000000),
([d5,t7,c6,c0,c5,a0],0x1000000000000000),
([d5,f2,c6,c0,c5,r9],0x1000000000000000),
([j5,c8,c6,b0,f9,a0],0x1000000000000000),
([j6,c8,c6,b0,f9,a0],0x1000000000000000),
([d5,i3,q5,c0,c5,a0],0x1000000000000000),
([h8,c8,c6,x3,c5,a0],0x1000000000000000),
([h8,c8,x4,b0,c5,a0],0x1000000000000000),
([Q9,c8,c6,b0,c5,a0],0x1000000000000000),
([R2,c8,c6,b0,c5,a0],0x1000000000000000),
([h8,c8,c6,b0,j3,a0],0x1000000000000000),
([h8,c8,m8,b0,i5,a0],0x1000000000000000),
([h8,c8,c6,b0,e6,a0],0x1000000000000000),
([h8,c8,c6,n0,e5,a0],0x1000000000000000),
([d5,e9,i9,c0,c5,a0],0x1000000000000000),
([d5,f8,b0,c0,c5,a0],0x1000000000000000),
([d5,s8,b0,c0,c5,a0],0x1000000000000000),
([d5,e9,b0,c0,c5,s1],0x1000000000000000),
([d5,i4,q2,c0,c5,a0],0x1000000000000000),
([s7,c8,c6,f9,c5,a0],0x1000000000000000),
([R1,c8,c6,c0,c5,a0],0x1000000000000000),
([d5,c6,q7,c0,c5,a0],0x1000000000000000),
([Q7,c6,q7,c0,c5,a0],0x1000000000000000),
([g5,c6,q7,c0,c5,a0],0x1000000000000000),
([t0,c8,b0,f9,c5,a0],0x1000000000000000),
([Q8,c8,b0,c0,c5,a0],0x1000000000000000),
([j5,c6,b0,c0,w8,a0],0x1000000000000000),
([j6,c6,b0,c0,x2,a0],0x1000000000000000),
([j5,c6,b0,c0,s9,a0],0x1000000000000000),
([j6,c6,b0,c0,t8,a0],0x1000000000000000),
([w6,c8,c0,c5,a0,d2],0x1000018818900000000000),
([d5,b0,q6,c0,c5,a0],0x1000000000000000),
([w9,c6,c0,e6,a0,d7],0x10000000200000000),
([d5,c6,c0,e6,a0,d7],0x10000000200000000),
([f7,c6,c0,c5,w4,a0],0x1000000000000000),
([f7,c6,c0,c5,w8,a0],0x1000000000000000),
([f7,c6,c0,c5,n5,a0],0x1000000000000000),
([f2,c6,c0,c5,n6,a0],0x1000000000000000),
([f2,j0,c0,c5,f6,a0],0x1000000000000000),
([f7,c6,c0,c5,s9,a0],0x1000000000000000),
([f7,c6,c0,c5,f6,a0],0x1000000000000000),
([c8,c6,x3,f9,c5,a0],0x1000000000000000),
([c8,x4,b0,f9,c5,a0],0x1000000000000000),
([c8,c6,b0,R0,c5,a0],0x1000000000000000),
([c8,c6,b0,R3,c5,a0],0x1000000000000000),
([c8,c6,b0,f9,j3,a0],0x1000000000000000),
([c8,c6,b0,f9,e6,a0],0x1000000000000000),
([c6,Q5,b0,c0,c5,a0],0x1000000000000000),
([w7,b0,c0,j3,a0,d1],0x10000000200000000),
([d5,b0,c0,j3,a0,d1],0x10000000200000000),
([c8,e0,c0,c5,B3,a0],0x1000000000000000),
([Q6,b0,q6,c0,c5,a0],0x1000000000000000),
([d5,g4,c0,c5,a0,i6],0x100000002020000000),
([d5,q1,c0,c5,a0,d1],0x10000000200000000),
([d5,q4,c0,c5,a0,d7],0x10000000200000000),
([k8,b0,q6,c0,c5,a0],0x1000000000000000),
([f8,b0,c0,c5,w5,a0],0x1000000000000000),
([f8,b0,c0,c5,x2,a0],0x1000000000000000),
([e9,b0,c0,c5,n5,a0],0x1000000000000000),
([f8,b0,c0,c5,n6,a0],0x1000000000000000),
([e9,i9,c0,c5,f6,a0],0x1000000000000000),
([f8,b0,c0,c5,t8,a0],0x1000000000000000),
([f8,b0,c0,c5,f6,a0],0x1000000000000000),
([g5,c6,c0,c5,B6,a0],0x1000000000000000),
([c8,j0,c0,c5,k4,a0],0x1000000000000000),
([c8,c6,c0,e5,i6,d2],0x1000000000000000),
([c6,b0,Q4,c0,c5,a0],0x1000000000000000),
([k8,b0,c0,c5,B4,a0],0x1000000000000000),
([c8,i9,c0,c5,k3,a0],0x1000000000000000),
([c8,b0,c0,i5,i6,d2],0x1000000000000000),
([c6,i9,c0,c5,w4,a0],0x1000000000000000),
([j0,b0,c0,c5,w5,a0],0x1000000000000000),
([c6,i9,c0,c5,n5,a0],0x1000000000000000),
([j0,b0,c0,c5,n6,a0],0x1000000000000000),
([c6,b0,c0,c5,Q3,a0],0x1000000000000000),
([c6,i9,c0,c5,s9,a0],0x1000000000000000),
([j0,b0,c0,c5,t8,a0],0x1000000000000000),
([s6,g4,c0,c5,a0,i6],0x100000003d03d0000000),
([c8,g4,c0,c5,i6,d2],0x1000000000000000),
([c6,g4,c0,c5,n6,a0],0x1000000000000000),
([b0,g4,c0,c5,n5,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D4 : List StD := ([
([x5,R4,c0,c5,a0],0x10000000000),
([d5,x6,c0,c5,a0],0x10000000000),
([R5,x6,c0,c5,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D3 : List StD := ([
([x5,c0,R6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D2 : List StD := []
theorem b10_I2 : LevelN true b10_T 2 b10_D2 := by intro s h; cases h
theorem b10_C3x0:lv true b10_T b10_t 2 b10_D2 b10_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := levelStep b10_B b10_W b10_I2 (chunks 24 b10_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C3x0
  ))
theorem b10_C4x0:lv true b10_T b10_t 3 b10_D3 b10_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 24 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
theorem b10_C5x1:lv true b10_T b10_t 4 b10_D4 b10_D5 1:=lF (by decide +kernel)
theorem b10_C5x2:lv true b10_T b10_t 4 b10_D4 b10_D5 2:=lF (by decide +kernel)
theorem b10_C5x3:lv true b10_T b10_t 4 b10_D4 b10_D5 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  · exact b10_C5x1
  · exact b10_C5x2
  · exact b10_C5x3
  ))
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
theorem b10_C6x1:lv true b10_T b10_t 5 b10_D5 b10_D6 1:=lF (by decide +kernel)
theorem b10_C6x2:lv true b10_T b10_t 5 b10_D5 b10_D6 2:=lF (by decide +kernel)
theorem b10_C6x3:lv true b10_T b10_t 5 b10_D5 b10_D6 3:=lF (by decide +kernel)
theorem b10_C6x4:lv true b10_T b10_t 5 b10_D5 b10_D6 4:=lF (by decide +kernel)
theorem b10_C6x5:lv true b10_T b10_t 5 b10_D5 b10_D6 5:=lF (by decide +kernel)
theorem b10_C6x6:lv true b10_T b10_t 5 b10_D5 b10_D6 6:=lF (by decide +kernel)
theorem b10_C6x7:lv true b10_T b10_t 5 b10_D5 b10_D6 7:=lF (by decide +kernel)
theorem b10_C6x8:lv true b10_T b10_t 5 b10_D5 b10_D6 8:=lF (by decide +kernel)
theorem b10_C6x9:lv true b10_T b10_t 5 b10_D5 b10_D6 9:=lF (by decide +kernel)
theorem b10_C6x10:lv true b10_T b10_t 5 b10_D5 b10_D6 10:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 11 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  · exact b10_C6x1
  · exact b10_C6x2
  · exact b10_C6x3
  · exact b10_C6x4
  · exact b10_C6x5
  · exact b10_C6x6
  · exact b10_C6x7
  · exact b10_C6x8
  · exact b10_C6x9
  · exact b10_C6x10
  ))
theorem b10_C7x0:lv true b10_T b10_t 6 b10_D6 b10_D7 0:=lF (by decide +kernel)
theorem b10_C7x1:lv true b10_T b10_t 6 b10_D6 b10_D7 1:=lF (by decide +kernel)
theorem b10_C7x2:lv true b10_T b10_t 6 b10_D6 b10_D7 2:=lF (by decide +kernel)
theorem b10_C7x3:lv true b10_T b10_t 6 b10_D6 b10_D7 3:=lF (by decide +kernel)
theorem b10_C7x4:lv true b10_T b10_t 6 b10_D6 b10_D7 4:=lF (by decide +kernel)
theorem b10_C7x5:lv true b10_T b10_t 6 b10_D6 b10_D7 5:=lF (by decide +kernel)
theorem b10_C7x6:lv true b10_T b10_t 6 b10_D6 b10_D7 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 24 b10_D7 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  · exact b10_C7x1
  · exact b10_C7x2
  · exact b10_C7x3
  · exact b10_C7x4
  · exact b10_C7x5
  · exact b10_C7x6
  ))
theorem b10_C8x0:lv true b10_T b10_t 7 b10_D7 b10_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 24 b10_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  ))
theorem b10_C9x0:lv true b10_T b10_t 8 b10_D8 b10_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I9 : LevelN true b10_T 9 b10_D9 := levelStep b10_B b10_W b10_I8 (chunks 24 b10_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C9x0
  ))
theorem b10_L : LowN true b10_R b10_T 10 := lowSearch b10_B b10_I9 (by decide +kernel)
def b11_T : Nat := 0xfffffffaffffff80fff0f0f0cc000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b11_E : List (Nat × Nat × Nat) := [(0,70,71),(1,24,26),(2,32,36),(3,18,26),(4,10,26),(5,4,36),(6,7,71)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 4, 2, 5, 6]) := mkSlice (w:=1) b11_B b10_B b10_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 4, 2, 5, 6])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xf0f0a33ffff800000000000000000000000000000000000000000000000000000007a000f0f0033f0f0f0000000000000000000000000000000000000000000050000007f00000f0030f0cc000000000000000000000000000000000000000000050000007f000f000030cc00000000000000000000000000000000000000000000500000078000f0f0f00c00000000000000000000000000000000000000000000100000018000303030cc000000000000000000000000000000000000000000000a000000800010101044000000))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0]
noncomputable def b11_D10 : List StD := ([
([c8,c6,b0,c0,c5,a0,c7],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D9 : List StD := []
theorem b11_I9 : LevelN true b11_T 9 b11_D9 := by intro s h; cases h
theorem b11_C10x0:lv true b11_T b11_t 9 b11_D9 b11_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I10 : LevelN true b11_T 10 b11_D10 := levelStep b11_B b11_W b11_I9 (chunks 24 b11_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C10x0
  ))
theorem b11_L : LowN true b11_R b11_T 11 := lowSearch b11_B b11_I10 (by decide +kernel)
def b12_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b12_R : List Nat := [0, 1, 2, 3]
def b12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b12_B b2_B b2_L (by decide +kernel)
def b12_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D4 : List StD := ([
([c8,c6,b0,c0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D3 : List StD := []
theorem b12_I3 : LevelN true b12_T 3 b12_D3 := by intro s h; cases h
theorem b12_C4x0:lv true b12_T b12_t 3 b12_D3 b12_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := levelStep b12_B b12_W b12_I3 (chunks 24 b12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C4x0
  ))
theorem b12_L : LowN true b12_R b12_T 5 := lowSearch b12_B b12_I4 (by decide +kernel)
def b13_T : Nat := 0xf880f880f880f880f880f880f880f880
def b13_R : List Nat := [0, 1, 2, 3]
def b13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b13_B b2_B b2_L (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D4 : List StD := ([
([c8,c6,b0,c0],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN true b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xffffffe8ffc0c0c0ffffffe8ffc0c0c0
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,34,35),(1,4,6),(2,2,6),(3,16,24),(4,8,24),(5,3,35)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]) := mkSlice (w:=1) b14_B b3_B b3_L (by decide +kernel)
theorem b14_S1 : SliceN true b14_R b14_T (0x101010101010101,4,[3, 4, 5]) := mkSlice (w:=0) b14_B b2_B b2_L (by decide +kernel)
theorem b14_S2 : SliceN true b14_R b14_T (0x4444444444444444,5,[3, 4, 5, 2]) := mkSlice (w:=2) b14_B b12_B b12_L (by decide +kernel)
theorem b14_S3 : SliceN true b14_R b14_T (0x5050505050505050,5,[3, 4, 5, 1]) := mkSlice (w:=4) b14_B b12_B b12_L (by decide +kernel)
theorem b14_S4 : SliceN true b14_R b14_T (0xff000000ff,5,[0, 5, 1, 2]) := mkSlice (w:=0) b14_B b13_B b13_L (by decide +kernel)
theorem b14_S5 : SliceN true b14_R b14_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) b14_B b12_B b12_L (by decide +kernel)
theorem b14_S6 : SliceN true b14_R b14_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) b14_B b12_B b12_L (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]),(0x101010101010101,4,[3, 4, 5]),(0x4444444444444444,5,[3, 4, 5, 2]),(0x5050505050505050,5,[3, 4, 5, 1]),(0xff000000ff,5,[0, 5, 1, 2]),(0xff00ff00000000,5,[0, 1, 2, 4]),(0xffff00000000,5,[0, 1, 2, 3])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(0,[]),(5,[]),(2,[]),(3,[]),(6,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x3f3f2800000000003f3f280000000000000000000000000000000000000000001700283f000000001700283f00000000000000000000000000000000000000000017003f000000000017003f000000000000000000000000000000000000000000016003c0c0c00000016003c0c0c0000000000000000000000000000000000000004800c0c0c00000004800c0c0c00000000000000000000000000000000000000028004040400000002800404040))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,3,4,5,6,287]
def b14_P : List Nat := []
noncomputable def b14_D8 : List StD := ([
([c8,c6,b0,c0,c5,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D7 : List StD := ([
([d5,c6,b0,c0,c5,a0],0x1000000000000000),
([v5,c6,b0,c0,c5,a0],0x1000000000000000),
([R7,c6,b0,c0,c5,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D6 : List StD := []
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := by intro s h; cases h
theorem b14_C7x0:lv true b14_T b14_t 6 b14_D6 b14_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN true b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 24 b14_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  ))
theorem b14_C8x0:lv true b14_T b14_t 7 b14_D7 b14_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN true b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 24 b14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  ))
theorem b14_L : LowN true b14_R b14_T 9 := lowSearch b14_B b14_I8 (by decide +kernel)
def b15_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b15_B b12_B b12_L (by decide +kernel)
def b15_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000037c0000037c0000037c0000037c0000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c800000000000000000000000000000000000000480000004800000048000000480))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c8,c6,b0,c0,c5],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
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
def b16_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
def b16_Z : List SliceD := []
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  intro s h; cases h
def b16_C : List (Nat × List (Nat × Nat × Nat)) := []
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := []
noncomputable def b16_D4 : List StD := ([
([c8,c6,b0,c0,c5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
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
def b17_T : Nat := 0xfeecf000feecf000feecf000feecf000
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b17_B b8_B b8_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xeec00000eec00000eec00000eec000000000000000000000000000000000000120cf000120cf000120cf000120cf000000000000000000000000000000000001020f0001020f0001020f0001020f00000000000000000000000000000000000044c3000044c3000044c3000044c30000000000000000000000000000000000002241000022410000224100002241000))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([c8,c6,b0,c0,c5],0x10000100010001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D4 : List StD := []
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := by intro s h; cases h
theorem b17_C5x0:lv true b17_T b17_t 4 b17_D4 b17_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN true b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 24 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
theorem b17_L : LowN true b17_R b17_T 6 := lowSearch b17_B b17_I5 (by decide +kernel)
def b18_T : Nat := 0xffffffe8ffffffe8ffffffe8ffffffe8
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0xff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) b18_B b12_B b12_L (by decide +kernel)
def b18_Z : List SliceD := [(0xff00ff,5,[0, 1, 2, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1700000017000000170000001700000000000000000000000000000000000000001700000017000000170000001700000000000000000000000000000000000000016000000160000001600000016000000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := [0]
noncomputable def b18_D5 : List StD := ([
([c8,c6,b0,c0,c5],0x101010101010010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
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
def b19_T : Nat := 0xffc08000ffc08000ffc08000ffc08000
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b19_B b13_B b13_L (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc00000000000000000000000000000000000003f4080003f4080003f4080003f4080000000000000000000000000000000000003c0800003c0800003c0800003c080000000000000000000000000000000000000c0800000c0800000c0800000c080000000000000000000000000000000000000408000004080000040800000408000))
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := []
def b19_P : List Nat := [0]
noncomputable def b19_D5 : List StD := ([
([c8,c6,b0,c0,c5],0x1000000101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D4 : List StD := []
theorem b19_I4 : LevelN true b19_T 4 b19_D4 := by intro s h; cases h
theorem b19_C5x0:lv true b19_T b19_t 4 b19_D4 b19_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I5 : LevelN true b19_T 5 b19_D5 := levelStep b19_B b19_W b19_I4 (chunks 24 b19_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C5x0
  ))
theorem b19_L : LowN true b19_R b19_T 6 := lowSearch b19_B b19_I5 (by decide +kernel)
def b20_T : Nat := 0xfffffffaffffff80fff0f0f0cc000000
def b20_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b20_E : List (Nat × Nat × Nat) := [(0,70,71),(1,24,26),(2,32,36),(3,18,26),(4,10,26),(5,4,36),(6,7,71)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN false b20_R b20_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 4, 2, 5, 6]) := mkSlice (w:=1) b20_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b20_S1 : SliceN false b20_R b20_T (0xcccccccccccccccccccccccccccccccc,9,[0, 2, 5, 3, 4, 6]) := mkSlice (w:=2) b20_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b20_S2 : SliceN false b20_R b20_T (0x22222222222222222222222222222222,7,[3, 4, 2, 5, 6]) := mkSlice (w:=1) b20_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b20_S3 : SliceN false b20_R b20_T (0x50505050505050505050505050505050,6,[1, 3, 4, 6, 5]) := mkSlice (w:=4) b20_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b20_S4 : SliceN false b20_R b20_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 5, 3, 4, 6]) := mkSlice (w:=1) b20_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b20_S5 : SliceN false b20_R b20_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 6, 5]) := mkSlice (w:=5) b20_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b20_S6 : SliceN false b20_R b20_T (0x50505050000000005050505,5,[1, 3, 4, 6]) := mkSlice (w:=0) b20_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b20_S7 : SliceN false b20_R b20_T (0x11111111000000001111111100000000,5,[3, 4, 6, 2]) := mkSlice (w:=32) b20_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b20_S8 : SliceN false b20_R b20_T (0xaaaaaaaa00000000aaaaaaaa,7,[2, 1, 3, 4, 6]) := mkSlice (w:=1) b20_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b20_S9 : SliceN false b20_R b20_T (0x3030303030303030303030303030303,7,[0, 5, 3, 4, 6]) := mkSlice (w:=0) b20_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b20_S10 : SliceN false b20_R b20_T (0x330033003300330033003300330033,5,[0, 2, 4, 6, 5]) := mkSlice (w:=0) b20_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b20_S11 : SliceN false b20_R b20_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 2, 5, 6]) := mkSlice (w:=2) b20_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b20_S12 : SliceN false b20_R b20_T (0x3333000033330000333300003333,5,[0, 2, 3, 6, 5]) := mkSlice (w:=0) b20_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b20_S13 : SliceN false b20_R b20_T (0xcccc0000cccc0000cccc0000cccc,6,[0, 3, 2, 5, 6]) := mkSlice (w:=2) b20_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b20_S14 : SliceN false b20_R b20_T (0xcccccccccccccccc0000000000000000,6,[0, 2, 5, 3, 4]) := mkSlice (w:=66) b20_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b20_S15 : SliceN false b20_R b20_T (0x3030303000000000303030300000000,5,[0, 3, 4, 6]) := mkSlice (w:=32) b20_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b20_S16 : SliceN false b20_R b20_T (0xf0f0f0f000000000f0f0f0f0,7,[0, 1, 3, 4, 6]) := mkSlice (w:=4) b20_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b20_S17 : SliceN false b20_R b20_T (0xff000000ff000000ff000000ff,6,[1, 0, 6, 2, 5]) := mkSlice (w:=0) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S18 : SliceN false b20_R b20_T (0xff00ff00ff00ff0000000000000000,6,[1, 0, 2, 5, 4]) := mkSlice (w:=64) b20_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b20_S19 : SliceN false b20_R b20_T (0x5500550055005500,4,[1, 2, 5, 4]) := mkSlice (w:=8) b20_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b20_S20 : SliceN false b20_R b20_T (0xffff0000ffff0000000000000000,6,[1, 0, 2, 5, 3]) := mkSlice (w:=64) b20_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b20_S21 : SliceN false b20_R b20_T (0x5555000055550000,4,[1, 2, 5, 3]) := mkSlice (w:=16) b20_B b7_B (lower_down b7_L) (by decide +kernel)
def b20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 4, 2, 5, 6]),(0xcccccccccccccccccccccccccccccccc,9,[0, 2, 5, 3, 4, 6]),(0x22222222222222222222222222222222,7,[3, 4, 2, 5, 6]),(0x50505050505050505050505050505050,6,[1, 3, 4, 6, 5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 5, 3, 4, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 6, 5]),(0x50505050000000005050505,5,[1, 3, 4, 6]),(0x11111111000000001111111100000000,5,[3, 4, 6, 2]),(0xaaaaaaaa00000000aaaaaaaa,7,[2, 1, 3, 4, 6]),(0x3030303030303030303030303030303,7,[0, 5, 3, 4, 6]),(0x330033003300330033003300330033,5,[0, 2, 4, 6, 5]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 2, 5, 6]),(0x3333000033330000333300003333,5,[0, 2, 3, 6, 5]),(0xcccc0000cccc0000cccc0000cccc,6,[0, 3, 2, 5, 6]),(0xcccccccccccccccc0000000000000000,6,[0, 2, 5, 3, 4]),(0x3030303000000000303030300000000,5,[0, 3, 4, 6]),(0xf0f0f0f000000000f0f0f0f0,7,[0, 1, 3, 4, 6]),(0xff000000ff000000ff000000ff,6,[1, 0, 6, 2, 5]),(0xff00ff00ff00ff0000000000000000,6,[1, 0, 2, 5, 4]),(0x5500550055005500,4,[1, 2, 5, 4]),(0xffff0000ffff0000000000000000,6,[1, 0, 2, 5, 3]),(0x5555000055550000,4,[1, 2, 5, 3])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN false b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,b20_S1,b20_S2,b20_S3,b20_S4,b20_S5,b20_S6,b20_S7,b20_S8,b20_S9,b20_S10,b20_S11,b20_S12,b20_S13,b20_S14,b20_S15,b20_S16,b20_S17,b20_S18,b20_S19,b20_S20,b20_S21,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(19,[]),(18,[]),(14,[]),(17,[]),(11,[]),(20,[]),(3,[]),(13,[]),(21,[]),(4,[]),(0,[]),(1,[]),(1,[(0,0,5)]),(2,[]),(5,[]),(9,[]),(0,[(1,0,4)]),(16,[]),(15,[]),(1,[(1,1,3)]),(1,[(1,1,4)]),(1,[(1,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(1,[(1,3,4)]),(8,[]),(0,[(1,1,4)]),(1,[(1,2,3)]),(0,[(0,1,5)]),(0,[(1,1,5)]),(0,[(1,2,4)]),(1,[(1,2,4)]),(0,[(0,2,5)]),(0,[(1,2,5)]),(1,[(0,2,5)]),(0,[(1,4,5)]),(1,[(0,0,5),(1,1,6)]),(1,[(0,0,5),(1,3,6)]),(1,[(0,0,5),(1,4,6)]),(9,[(0,0,4)]),(16,[(0,0,4)]),(1,[(0,0,5),(1,1,3)]),(1,[(0,0,5),(1,1,4)]),(1,[(0,0,5),(1,3,4)]),(17,[(0,1,2)]),(11,[(0,0,4)]),(13,[(0,0,4)]),(10,[]),(12,[]),(4,[(0,2,3)]),(2,[(1,0,1)]),(4,[(1,2,3)]),(2,[(0,0,4)]),(4,[(0,2,4)]),(2,[(1,0,4)]),(4,[(1,2,4)]),(2,[(0,1,4)]),(4,[(0,3,4)]),(2,[(1,1,4)]),(4,[(1,3,4)]),(2,[(0,3,4)]),(8,[(0,1,2)]),(8,[(0,1,3)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(5,[(0,1,3)]),(5,[(1,1,3)]),(5,[(0,2,3)]),(5,[(1,2,3)]),(4,[(1,0,1)]),(17,[(1,0,4)]),(18,[(1,0,3)]),(20,[(1,0,3)]),(0,[(1,0,4),(0,1,2)]),(16,[(0,2,3)]),(0,[(1,0,4),(1,1,2)]),(16,[(1,2,3)]),(0,[(1,0,4),(0,1,5)]),(16,[(0,2,4)]),(0,[(1,0,4),(1,1,5)]),(16,[(1,2,4)]),(0,[(1,0,4),(0,2,5)]),(16,[(0,3,4)]),(0,[(1,0,4),(1,2,5)]),(16,[(1,3,4)]),(5,[(0,0,3)]),(8,[(0,1,4)]),(1,[(1,1,3),(0,5,6)]),(9,[(0,2,4)]),(9,[(0,3,4)]),(1,[(1,1,4),(0,5,6)]),(1,[(0,1,2)]),(9,[(1,2,4)]),(9,[(1,3,4)]),(1,[(1,1,2),(0,0,6)]),(1,[(1,1,2),(0,5,6)]),(1,[(0,1,5)]),(0,[(0,1,2),(1,4,6)]),(0,[(0,1,2),(0,5,6)]),(0,[(0,1,2),(1,5,6)]),(0,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(1,1,4)]),(0,[(0,1,2),(0,1,5)]),(0,[(0,1,2),(1,2,4)]),(0,[(0,1,2),(0,2,5)]),(0,[(1,1,2),(1,1,5)]),(0,[(1,1,2),(1,2,5)]),(0,[(1,1,2),(1,4,6)]),(0,[(1,1,2),(0,5,6)]),(0,[(1,1,2),(1,5,6)]),(0,[(1,1,2),(1,4,5)]),(0,[(1,1,4),(1,1,5)]),(0,[(1,1,4),(1,2,5)]),(0,[(1,1,4),(1,4,5)]),(0,[(1,1,4),(0,5,6)]),(1,[(1,2,3),(0,5,6)]),(0,[(0,1,5),(1,0,6)]),(0,[(0,1,5),(1,2,6)]),(0,[(0,1,5),(1,4,6)]),(0,[(0,1,5),(1,1,5)]),(0,[(1,1,5),(1,2,4)]),(0,[(1,1,5),(0,2,6)]),(0,[(1,2,4),(1,2,5)]),(0,[(1,2,4),(1,4,5)]),(0,[(1,2,4),(0,5,6)]),(1,[(1,2,4),(0,5,6)]),(0,[(0,2,5),(1,0,6)]),(0,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(1,4,6)]),(0,[(0,2,5),(1,2,5)]),(0,[(1,2,5),(0,1,6)]),(0,[(1,1,5),(0,0,6)]),(18,[(0,0,1)]),(1,[(0,0,5),(1,3,6),(1,3,4)]),(1,[(0,0,5),(1,3,6),(1,4,7)]),(9,[(0,0,4),(1,2,5)]),(16,[(0,0,4),(1,2,5)]),(0,[(1,1,5),(1,0,4)]),(14,[(1,0,3)]),(18,[(1,1,4)]),(0,[(1,1,5),(1,2,6)]),(0,[(1,2,5),(0,0,6)]),(20,[(0,0,1)]),(1,[(0,0,5),(1,4,6),(1,3,4)]),(9,[(0,0,4),(1,3,5)]),(16,[(0,0,4),(1,3,5)]),(0,[(1,2,5),(1,0,4)]),(14,[(1,0,4)]),(17,[(0,1,2),(1,0,4)]),(18,[(0,0,2)]),(20,[(0,0,2)]),(1,[(0,0,5),(1,3,4),(0,5,7)]),(1,[(1,1,3),(1,4,6)]),(2,[(0,0,1),(1,0,1)]),(4,[(0,2,3),(1,2,3)]),(14,[(1,3,4)]),(2,[(0,0,4),(1,1,5)]),(4,[(0,2,4),(1,3,5)]),(2,[(1,0,4),(0,1,5)]),(4,[(1,2,4),(0,3,5)]),(2,[(0,1,4),(1,0,5)]),(4,[(0,3,4),(1,2,5)]),(2,[(1,1,4),(0,0,5)]),(4,[(1,3,4),(0,2,5)]),(1,[(0,2,5),(1,3,6)]),(1,[(0,2,5),(1,4,6)]),(5,[(0,1,2),(1,1,2)]),(5,[(0,1,3),(1,2,5)]),(5,[(1,1,3),(0,2,5)]),(5,[(0,2,3),(1,1,5)]),(5,[(1,2,3),(0,1,5)]),(0,[(1,0,4),(0,1,2),(1,1,2)]),(16,[(0,2,3),(1,2,3)]),(0,[(1,0,4),(1,1,2),(1,1,5)]),(0,[(1,0,4),(1,1,2),(1,2,5)]),(1,[(1,3,4),(0,5,6)]),(8,[(0,2,4)]),(0,[(1,0,4),(0,1,5),(1,2,7)]),(16,[(0,2,4),(1,3,5)]),(0,[(1,0,4),(0,1,5),(1,4,7)]),(0,[(1,0,4),(1,1,5),(0,2,7)]),(16,[(1,2,4),(0,3,5)]),(0,[(1,0,4),(1,1,5),(0,6,7)]),(16,[(1,2,4),(0,1,5)]),(8,[(0,3,4)]),(0,[(1,0,4),(0,2,5),(1,1,7)]),(16,[(0,3,4),(1,2,5)]),(0,[(1,0,4),(0,2,5),(1,4,7)]),(0,[(1,0,4),(1,2,5),(0,1,7)]),(16,[(1,3,4),(0,2,5)]),(0,[(1,0,4),(1,2,5),(0,6,7)]),(16,[(1,3,4),(0,1,5)]),(16,[(0,1,4)]),(17,[(0,0,3)]),(9,[(0,2,3)]),(1,[(0,1,2),(1,3,6)]),(1,[(0,1,2),(1,4,6)]),(0,[(0,1,2),(1,5,6),(1,1,2)]),(0,[(0,1,2),(1,5,6),(0,1,7)]),(0,[(0,1,2),(1,5,6),(0,2,7)]),(0,[(0,1,2),(1,1,2),(1,4,7)]),(11,[(0,1,4)]),(0,[(0,1,2),(1,1,2),(0,5,7)]),(0,[(0,1,2),(0,1,5),(1,2,7)]),(0,[(0,1,2),(0,2,5),(1,1,7)]),(0,[(1,1,2),(1,1,5),(0,2,7)]),(0,[(1,1,2),(1,1,5),(0,6,7)]),(0,[(1,1,2),(1,2,5),(0,1,7)]),(0,[(1,1,2),(1,2,5),(0,6,7)]),(17,[(0,0,2)]),(0,[(1,1,4),(1,1,5),(0,2,7)]),(0,[(1,1,4),(1,2,5),(0,6,7)]),(16,[(0,2,4),(1,1,5)]),(0,[(1,1,4),(0,5,6),(1,2,7)]),(5,[(0,1,3),(1,0,5)]),(0,[(0,1,5),(1,0,6),(1,2,6)]),(0,[(0,1,5),(1,0,6),(1,4,6)]),(5,[(0,1,3),(1,4,5)]),(0,[(0,1,5),(1,2,6),(1,4,6)]),(0,[(0,1,5),(1,2,6),(0,1,7)]),(0,[(0,1,5),(1,2,6),(1,1,5)]),(0,[(0,1,5),(1,4,6),(1,0,7)]),(0,[(0,1,5),(1,1,5),(0,2,7)]),(0,[(1,1,5),(1,2,4),(0,6,7)]),(0,[(1,1,5),(0,2,6),(1,1,7)]),(0,[(1,2,4),(1,2,5),(0,1,7)]),(16,[(0,3,4),(1,1,5)]),(0,[(1,2,4),(0,5,6),(1,1,7)]),(5,[(0,2,3),(1,0,5)]),(0,[(0,2,5),(1,0,6),(1,1,6)]),(0,[(0,2,5),(1,0,6),(1,4,6)]),(5,[(0,2,3),(1,4,5)]),(0,[(0,2,5),(1,1,6),(1,4,6)]),(0,[(0,2,5),(1,1,6),(1,2,5)]),(0,[(0,2,5),(1,4,6),(1,0,7)]),(0,[(0,2,5),(1,2,5),(0,1,7)]),(0,[(1,2,5),(1,1,6)]),(9,[(1,3,4),(0,2,5)]),(20,[(1,1,4)]),(6,[(0,0,1)]),(16,[(0,0,4),(1,2,5),(0,1,6)]),(0,[(1,1,5),(1,0,4),(1,2,6)]),(0,[(1,1,5),(1,0,4),(0,6,7)]),(9,[(0,0,4),(1,2,5),(0,1,6)]),(15,[(0,0,3),(1,1,4)]),(6,[(0,0,2)]),(16,[(0,0,4),(1,3,5),(0,1,6)]),(0,[(1,2,5),(1,0,4),(0,6,7)]),(9,[(0,0,4),(1,3,5),(0,1,6)]),(15,[(0,0,3),(1,2,4)]),(11,[(0,0,4),(0,1,4)]),(4,[(1,0,1),(0,2,5)]),(4,[(1,0,1),(0,3,5)]),(0,[(1,0,4),(0,1,2),(1,1,2),(0,5,8)]),(0,[(1,0,4),(1,1,2),(1,1,5),(0,6,8)]),(0,[(1,0,4),(1,1,2),(1,2,5),(0,6,8)]),(0,[(1,0,4),(1,1,5),(1,2,7)]),(0,[(1,0,4),(1,2,5),(1,1,7)]),(9,[(0,2,3),(1,2,3)]),(0,[(0,1,2),(1,5,6),(1,1,2),(0,7,8)]),(14,[(1,0,3),(1,3,4)]),(14,[(1,0,4),(1,3,4)]),(17,[(0,1,2),(0,0,5)]),(17,[(0,1,2),(1,0,4),(0,5,6)])]
def b20_t : Tabs := (b20_C.map (mkCut false b20_Z),[],[(36,67,43,71,15,97),(56,23,51,26,29,36),(26,69,29,71,15,80),(36,67,43,71,69,97),(97,70,98,71,67,36),(26,69,29,71,23,72),(97,70,98,71,69,36),(80,15,67,26,29,71),(72,23,67,26,29,71),(71,98,70,97,67,36),(71,29,69,26,15,72),(71,29,69,26,15,80),(71,29,69,26,23,72),(97,15,67,36,51,72),(97,15,67,36,43,72),(36,67,51,71,23,97),(26,69,29,71,67,72),(56,67,43,26,29,97),(56,15,43,26,29,36),(26,67,51,72,43,80)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,56),(0,48),(33,0),(0,27),(0,13),(62,0),(0,21),(7,0),(15,0),(0,43),(0,51),(41,0),(0,5),(25,0),(17,0),(0,54),(0,46)],0x1fc002c3c3cc80fff0c00000000000000000000000000000000000000000001fc003c2c3ccff80ffc00000000000000000000000000000000000000000000000000005000000610001080000000000000000000000000000000000000000000000000500000061000800000000000000000000000000000000000000000000000000a000000f8001e0e0e04c00000000000000000000000000000000000000000000050000001800000000000000000000000000000000000000000000000003f8007878799f80fff0000000000000000000000000000000000000000000000003f80078787980fff0f00000000000000000000000000000000000000000000000000500000078000806000000000000000000000000000000000000000000000000050000007f00080806000000000000000000000000000000000000000000a000000fe00180e1e070f0cc0000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000a000000fe000e1e0e070cc0000000000000000000000000000000000000028000002f80078007990f0f0c8000000000000000000000000000000000000000000000100000061000000000000000000000000000000000000000000000000007f000a0f0f3380fff0000000000000000000000000000000000000000000007f000f0a0f33ff80ff0000000000000000000000000000000000000000000000000f0f0a33ffff800000000000000000000000000000000000000000000000000000007a000f0f0033f0f0f0000000000000000000000000000000000000000000050000007f00000f0030f0cc000000000000000000000000000000000000000000050000007f000f000030cc00000000000000000000000000000000000000000000500000078000f0f0f00c00000000000000000000000000000000000000000000100000018000303030cc000000000000000000000000000000000000000000000a000000800010101044000000))
theorem b20_W : TabsP false b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,287]
def b20_P : List Nat := [267,268,15,20,269,46,19,17,16,27,272,157,277,76,13,271,276,47,78,51,174,183,191,72,180,188,41,39,40,55,59,80,84,42,53,82,86,48,65,273,52,270,156,14,161,165,283,18,138,147,123,132,61,159,163,57,12,26,241,247,31,35,68,70,102,119,129,170,151,172,56,60,73,279,168,49,58,54,150,71,34,30,284,134,74,203,158,160,162,164,24,67,69,146,137,25,178,186,66,120,130,152,155,169,171,36,282,21,22,29,33,28,32,242,248,252,144,195,87,23,153,45,96,177,196,133,143,91,90,37,110,274,179,185,187,193,107,108,214,228,77,140,149,79,83,275,81,85,50,95,278,93,118,128,204,239,62,173,184,192,94,219,233,99,116,126,286,135,136,145,253,254,260,141,142,182,190,194,197,198,101,199,218,220,222,232,234,235,38,75,88,109,111,255,244,246,249,285,261,280,281,89,92,166,167,117,127,200,201,205,206,207,208,209,210,215,216,217,221,224,226,229,230,231,237,238,98,100,103,104,105,106,113,121,124,131,265,262,263,264,243,245,250,251,256,257,258,259,139,148,154,175,176,181,189,202,211,212,213,223,225,227,236,240,43,44,63,64,97,112,114,115,122,125]
noncomputable def b20_D11 : List StD := ([
([c8,c6,b0,c0,c5,a0,c7],0x1000000000001f01f01f01f01f079079079079079079)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D10 : List StD := ([
([c9,c6,b0,c0,c5,a0,c7],0x1000000000005c05c05c05c05c0000005c),
([c8,b0,c0,c5,a0,d1,c7],0x101f070001f07001f0700701f07070706801f068068068068),
([c8,e0,c6,b0,c0,c5,a0,c7],0x1000000000001f01f0301f300000000000000),
([c8,p6,c6,b0,c0,c5,a0,c7],0x10000000180180180180301f01f01f0303030300319000030303030379),
([c8,t9,c6,b0,c0,c5,a0,c7],0x10000000180180180180301f01f01f030303003018000030303030379),
([c8,h7,c6,b0,c0,c5,a0,c7],0x1000000018001801801f01f01f01f01f0300303019003003030003),
([c8,i7,c6,b0,c0,c5,a0,c7],0x100000001801801801801f01f030300030303019000030303003),
([c8,c6,p7,b0,c0,c5,a0,c7],0x100040040000000000018000001f000000790),
([c8,c6,u2,b0,c0,c5,a0,c7],0x100040040000000000018000001f000000790),
([c8,c6,f5,b0,c0,c5,a0,c7],0x104004004000707070000001807018018001f000000790),
([c8,c6,j1,b0,c0,c5,a0,c7],0x1040040040000000000018018018018001f0000000),
([c8,c6,b0,d6,c0,c5,a0,c7],0x1000000007000000019000001f3001bb01bb01bb01bb01bb01bb01bb),
([c8,c6,b0,u3,c0,c5,a0,c7],0x10001a001a001a001a0000707019001a0001f1a00001a01a077900),
([c8,c6,b0,e3,c0,c5,a0,c7],0x1000000001a000000019000001f3001aa01aa01aa01aa01aa01aa01aa),
([c8,c6,b0,c0,i0,c5,a0,c7],0x1070070190701900700019070190001dc180701dc1801930181dc00001901901900),
([c8,c6,b0,c0,u4,c5,a0,c7],0x10001a01a00001a001a000701907001a001f1a000001a01a7901a00),
([c8,c6,b0,c0,e4,c5,a0,c7],0x1000001a00000000019000001f30001a901a901a901a901a901a901a9),
([c8,c6,b0,c0,c5,e5,a0,c7],0x1070190700700070190019070001901dd1807019301dd180181dd00001901901900),
([c8,c6,b0,c0,c5,d0,a0,c7],0x100070000000000190007a07a07a307a07a07a01c801c801c801c801c801c801c8),
([c8,c6,b0,c0,c5,g0,a0,c7],0x101a00001a01a001a01a0070019070701da01a01a1f01da01da0701a001a01a01a001a),
([c8,c6,b0,c0,c5,a0,d7,c7],0x1019000019000190000070001f801f30701f801f800019001901900),
([c8,c6,b0,c0,c5,a0,h9,c7],0x1001a00001a0001a0047019401a04707401de01f3001de01de0401e801e8001e801a1e801a0),
([c8,c6,b0,c0,c5,a0,d2,c7],0x1001a00001a0001a0047019401a07404701df01f3001df01df0401e901e9001e901a1e901a0),
([c8,c6,b0,c0,c5,a0,c7,x7],0x100707019007019007000001901901f30070000190001901900),
([c8,c6,b0,c0,c5,a0,c7,f3],0x1001a00000000019000001f30000007d07d07d07d07d07d07d),
([c8,c6,b0,c0,c5,a0,c7,f4],0x1001a00000000019000001f30000007e07e07e07e07e07e07e),
([c8,c6,b0,c0,c5,a0,c7,k9],0x10001a0000000019404701a070701f300000028a00028a01a28a01a0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D9 : List StD := ([
([c8,i8,b0,c0,c5,a0,c7],0x1070070070019018019019030703030030030300),
([c8,j4,b0,c0,c5,a0,c7],0x1070070070019018019019030703030030030300),
([g5,c6,b0,c0,c5,a0,c7],0x1000000001a0001fb0701fb01fb0019001901900),
([c8,c6,b0,c0,e7,a0,c7],0x100000000000000006b06b06b06b06b06b),
([C4,c6,b0,c0,c5,a0,c7],0x10000000000007000079001901900),
([c8,l4,b0,c0,c5,a0,c7],0x100000001801801801800000000303030),
([l8,c6,b0,c0,c5,a0,c7],0x10000000000000000790007d00),
([c8,c6,b0,e8,c5,a0,c7],0x100000000000000006c06c06c06c06c06c),
([c8,l6,b0,c0,c5,a0,c7],0x100000001801801801800000000303030),
([l9,c6,b0,c0,c5,a0,c7],0x1000000000000000079007e000),
([c8,c6,o9,c0,c5,a0,c7],0x1000000000000000000000),
([m0,c6,b0,c0,c5,a0,c7],0x100000000000000007900000),
([c8,c6,b0,c0,c5,a0,q9],0x10001a001a0000707001a000000000),
([c8,c6,b0,c0,c5,g7,c7],0x1000000040400000000001cc01cc01cc0),
([c8,c6,b0,c0,c5,g8,c7],0x1000000040400000000001cd01cd01cd0),
([c8,c6,b0,d6,d0,a0,c7],0x1000000000000000018901890189018901890189),
([c8,c6,b0,c0,e6,a0,c7],0x101a001a001a00000701801a0180180000000),
([c8,c6,b0,c0,d8,a0,c7],0x1000000000000000018a018a018a018a018a018a),
([c8,c6,b0,g6,c5,a0,c7],0x101a001a001a00007001801a0180180000000),
([c8,c6,b0,c5,d9,a0,c7],0x1000000000000000018b018b018b018b018b018b),
([c8,c6,c0,k5,c5,a0,c7],0x10700701901900070000700190001901900190),
([c8,c6,c0,j7,c5,a0,c7],0x10700701901900070000700190001901900190),
([c8,c6,c0,c5,j8,a0,c7],0x10701901900700070000701900001900190190),
([c9,b0,c0,c5,a0,d1,c7],0x1000005c0005c00005c004a04a005c0000),
([c6,b0,c0,d3,c5,a0,c7],0x100007d00000000000003c03c03c03c03c),
([c6,b0,c0,c5,d4,a0,c7],0x1007e0000000000000003d03d03d03d03d),
([x8,c9,c6,b0,c0,c5,a0,c7],0x10000001000005c00000000005c0000000),
([l7,c9,c6,b0,c0,c5,a0,c7],0x10000000000000000000000000000),
([B8,c9,c6,b0,c0,c5,a0,c7],0x10000000000000000000000000005c0),
([B9,c9,c6,b0,c0,c5,a0,c7],0x10000000000000000000000000005c0),
([q8,c9,c6,b0,c0,c5,a0,c7],0x10000000000000000000000000005c0),
([c9,e0,c6,b0,c0,c5,a0,c7],0x100200200228000005c00000000000000000),
([c9,p6,c6,b0,c0,c5,a0,c7],0x10000000003b00005c000000000000000),
([c9,t9,c6,b0,c0,c5,a0,c7],0x100000000003b00005c00000000000000),
([c9,h7,c6,b0,c0,c5,a0,c7],0x10010010010000000000000000000000),
([c9,i7,c6,b0,c0,c5,a0,c7],0x1000000000005c00000000000000000),
([c9,c6,p7,b0,c0,c5,a0,c7],0x10000000000000000003b0000000000),
([c9,c6,u2,b0,c0,c5,a0,c7],0x100000000000000000003b000000000),
([c9,c6,f5,b0,c0,c5,a0,c7],0x1001b005000004a04a0000003b003b03b005c0000000),
([c9,c6,j1,b0,c0,c5,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,k7,c0,c5,a0,c7],0x1002002500200000000002fd002fd02fd000000000),
([c8,c6,b0,d6,c0,e4,a0,c7],0x10000000000001d000000000003d800003d80),
([c8,c6,b0,d6,e3,c5,a0,c7],0x10000000000002af000000000003ce00003ce0),
([c8,c6,b0,T7,c0,c5,a0,c7],0x1000000000000500019000001f0003cc00003cc0),
([c9,c6,b0,d6,c0,c5,a0,c7],0x100000000000058000001000028005a000001),
([c8,c6,b0,T0,c0,c5,a0,c7],0x10000000000002c00019000000002c00000),
([c9,c6,b0,u3,c0,c5,a0,c7],0x10000000000000000002a005c00000000),
([c8,c6,b0,T1,c0,c5,a0,c7],0x10000000000000000000000000000),
([c8,c6,b0,f9,c0,c5,a0,c7],0x100000000000040000000000000001e0),
([c9,c6,b0,e3,c0,c5,a0,c7],0x1006000000000050000010005c0200500079020),
([c8,c6,b0,T5,c0,c5,a0,c7],0x10000000000003e00019000000003e00000),
([c8,c6,b0,e8,c0,c5,a0,c7],0x10000000000001d00019000000006c006c006c0),
([c8,c6,b0,U2,c0,c5,a0,c7],0x10000000000004000000001f0000000480),
([c8,c6,b0,e3,c0,c5,g7,c7],0x10000000000005000000000001cc0001cc01cc0),
([c8,c6,b0,d6,c0,d0,a0,c7],0x10000000000001d0000000000018900189001890),
([c8,c6,b0,e3,c0,d8,a0,c7],0x100000000000050000000000018a00018a018a0),
([c9,c6,b0,c0,d3,c5,a0,c7],0x10000790010000000000003c000000100003c),
([c8,c6,b0,c0,y0,c5,a0,c7],0x10028000019c00000000001dc01dc03030300000000),
([c8,c6,b0,c0,y2,c5,a0,c7],0x100000000000018000007a000000000030),
([c8,c6,b0,c0,y3,c5,a0,c7],0x1001000019c000001800180018001de0000000300300),
([c8,c6,b0,c0,C0,c5,a0,c7],0x100010000000001801800000303000003003030),
([c8,c6,b0,c0,S7,c5,a0,c7],0x10000000000002c00190000000002c00000),
([c8,c6,b0,c0,u6,c5,a0,c7],0x100000000400000000000000000000),
([c8,c6,b0,c0,g6,c5,a0,c7],0x101a0101a0001001a01000070001801a01801801800000000),
([c8,c6,b0,c0,C2,c5,a0,c7],0x100070070000000703e01900070289039a003e003e0190019003e),
([c9,c6,b0,c0,i0,c5,a0,c7],0x10004a000004a00004a000004a03b4990000000000),
([c8,c6,b0,c0,n7,c5,a0,c7],0x10004019002800400000000018018018000000000),
([c9,c6,b0,c0,u4,c5,a0,c7],0x100000000000000000005c04e00000000),
([c8,c6,b0,c0,T2,c5,a0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,C7,c5,a0,c7],0x100000000000040000000000000001e0),
([c9,c6,b0,c0,e4,c5,a0,c7],0x100000006000001b000001005c002005a00790020),
([c8,c6,b0,c0,T6,c5,a0,c7],0x10000000000003f00190000000003f00000),
([c8,c6,b0,c0,e7,c5,a0,c7],0x10000000000001d00190000000006b06b0006b0),
([c8,c6,b0,c0,U3,c5,a0,c7],0x1000000000000400000001f00000000490),
([c8,c6,b0,c0,e4,c5,g8,c7],0x10000000000001b000000000001cd001cd001cd0),
([c9,c6,b0,c0,c5,d4,a0,c7],0x1007900000001000000000003d0000001003d),
([c8,c6,b0,c0,c5,p8,a0,c7],0x1000000028002ad00000001dd01dd03030300000000),
([c8,c6,b0,c0,c5,y1,a0,c7],0x100000000000018000007a000000000030),
([c8,c6,b0,c0,c5,j3,a0,c7],0x100000001002ad001800018018001df0000000030300),
([c8,c6,b0,c0,c5,C1,a0,c7],0x100000000100001800018000300300000303030),
([c8,c6,b0,d6,c5,d0,a0,c7],0x10000000000001d0000000000018900189001890),
([c8,c6,b0,c0,c5,u5,a0,c7],0x100000400000000000000000000000),
([c8,c6,b0,c0,c5,e6,a0,c7],0x101a00001a001d01a01d01d00000701801a01801801800000000),
([c8,c6,b0,c0,c5,C3,a0,c7],0x1000700000700007019003f007039b0028803f003f0019019003f),
([c9,c6,b0,c0,c5,e5,a0,c7],0x1000004a0004a00004a000004a0003b49a00000000),
([c8,c6,b0,c0,c5,n8,a0,c7],0x10019000400040280000000018018001800000000),
([c8,c6,b0,c0,c5,y8,a0,c7],0x10000000000000007001a00000000000),
([c8,c6,b0,c0,c5,y6,a0,c7],0x10000000000000070001a00000000000),
([c8,c6,b0,c0,c5,j2,a0,c7],0x100000000000020190000101f0002028b028b000028b028b),
([c8,c6,b0,c0,c5,d9,a0,c7],0x10000000000001d0000010000280018b00018b018b0),
([c9,c6,b0,c0,c5,d0,a0,c7],0x10060600000000020600001060002005a0000201fa),
([c8,c6,b0,c0,c5,d8,a0,c7],0x10000000000001d000001000020018a0018a0018a0),
([c9,c6,b0,c0,c5,g0,a0,c7],0x10000000000000000005c0000000000),
([c9,c6,b0,c0,c5,a0,x9,c7],0x100005a00050005a000000000000000000),
([c8,c6,b0,c0,c5,a0,i6,c7],0x100002aa00028c0000000001f801f00000000000),
([c8,c6,b0,c0,c5,a0,R9,c7],0x100000000000180018018018001f001de01de0000030300),
([c8,c6,b0,c0,c5,a0,S1,c7],0x100000000000180018018018001f001df01df0000030300),
([c8,c6,b0,c0,c5,a0,S4,c7],0x1000000000028000018018001f0000000030300),
([c8,c6,b0,c0,c5,a0,S5,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,S8,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,T3,c7],0x100000000005800000049d0000000001901900),
([c9,c6,b0,c0,c5,a0,d7,c7],0x1000020005000258000000000000000000),
([c8,c6,b0,c0,c5,a0,T4,c7],0x100001b000500058000000000000000000),
([c8,c6,b0,c0,c5,a0,n9,c7],0x100000000000400040400000000002cc02cc00),
([c8,c6,b0,c0,c5,a0,l0,c7],0x100000048001a00004804040001f39e0000400002cd02cd02cd0),
([c8,c6,b0,c0,c5,a0,o6,c7],0x1000002901a000000007070028c01a02900700001a01a001a),
([c9,c6,b0,c0,c5,a0,h9,c7],0x1000000000000004a04a0000000000000),
([c8,c6,b0,c0,c5,a0,g7,c7],0x10000000000040040404001f000000001cc01cc00),
([c8,c6,b0,c0,c5,a0,l5,c7],0x1000001a0000490004904004001f39f0000400002ce02ce02ce0),
([c9,c6,b0,c0,c5,a0,d2,c7],0x1000000000000004a04a0000000000000),
([c8,c6,b0,c0,c5,a0,o8,c7],0x1000000002901a0000070700201a00290700001a01a001a),
([c8,c6,b0,c0,c5,a0,g8,c7],0x10000000000040040404001f000000001cd01cd00),
([c8,c6,b0,c0,c5,a0,y5,c7],0x100000000000400000000000000388038800),
([c8,c6,b0,c0,c5,a0,c7,R8],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,S0],0x10000000000000180003000003000000303),
([c8,c6,b0,c0,c5,a0,c7,S2],0x10000000000000180003000003000000303),
([c8,c6,b0,c0,c5,a0,c7,S3],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,S6],0x10000000000000000000000000000),
([c9,c6,b0,c0,c5,a0,c7,x7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,S9],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,q9],0x10000000000000000000000000000),
([c8,c6,b0,c0,e4,a0,c7,f4],0x100000000000001b000000000003dc0003dc0),
([c8,c6,b0,e3,c5,a0,c7,f3],0x100000000000005000000000003da0003da0),
([c9,c6,b0,c0,c5,a0,c7,f3],0x10000000000000500000000000500050),
([c8,c6,b0,c0,e7,a0,c7,f3],0x1000000000000050000000006b006b0006b0),
([c8,c6,b0,c0,c5,a0,c7,y4],0x10000000000000580003000000002ed0002ed0),
([c8,l4,b0,c0,c5,a0,c7,f3],0x100000000000180050000000000018f00018f0),
([l8,c6,b0,c0,c5,a0,c7,f3],0x10000000000000500000000000100010),
([c8,c6,b0,c0,c5,a0,c7,T8],0x10000000000000000000000000000),
([c9,c6,b0,c0,c5,a0,c7,f4],0x100000000000001b000000000005a00020),
([c9,c6,b0,c0,c5,a0,c7,k9],0x10000000000000000000000000000),
([c8,c6,b0,e8,c5,a0,c7,f4],0x100000000000001b0000000006c006c0006c0),
([c8,l6,b0,c0,c5,a0,c7,f4],0x10000000000018002ae2000000000001980001980),
([l9,c6,b0,c0,c5,a0,c7,f4],0x100000000000001b00000000000200020),
([c8,c6,b0,c0,c5,a0,c7,U0],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,C6],0x1000000000000050003000000003890003890),
([c8,c6,o9,c0,c5,a0,c7,k9],0x10000000000000000000000000000),
([m0,c6,b0,c0,c5,a0,c7,k9],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,c7,T9],0x100000000000000003000000000000),
([c8,c6,b0,c0,c5,a0,c7,U1],0x100000000000000003000000000000),
([c8,c6,b0,c0,c5,h9,c7,k9],0x10000000000000040400000000004a8000),
([c8,c6,b0,c0,c5,d2,c7,k9],0x100000000000000404000000000004aa00),
([c8,c6,b0,c0,d0,a0,c7,f4],0x1000000000000019a000001000200029a029a0029a029a),
([c8,c6,b0,e4,c5,d9,a0,c7],0x10000000000001b0000000000018b00018b018b0),
([c8,c6,b0,c5,d0,a0,c7,f3],0x100000000000001d00000100020002990299002990299),
([c8,p7,b0,c0,c5,a0,d1,c7],0x10000381990000000000000000000001a800068),
([c8,u2,b0,c0,c5,a0,d1,c7],0x10000000381ad00000000000000000001a80068),
([c8,j1,b0,c0,c5,a0,d1,c7],0x1000028040050400280000000000000001a801a800),
([c8,c6,d6,c0,k5,c5,a0,c7],0x1000001e0000000000000000004f1e004f00190),
([c8,c6,e3,c0,j7,c5,a0,c7],0x100000480000000000000000001bc001bc00190),
([c8,c6,c0,e4,c5,j8,a0,c7],0x100049000000000000000000001bd01bd001900),
([c8,b0,e3,c0,o0,c5,a0,c7],0x10000000000000000050000002b900002b902b9),
([c8,b0,d6,c0,c5,a0,d1,c7],0x1001e1990000000000000028001e000702fe002fe0006802fe),
([c8,b0,e3,c0,c5,a0,d1,c7],0x10048003800290000001f0000500480384800702a8002a802a8006802a8),
([c8,b0,c0,e4,c5,o5,a0,c7],0x1000000000000000001b0000002ba0002ba002ba),
([c8,b0,c0,e4,c5,a0,d1,c7],0x100490000001f0003800290002800490070384902a9002a9006802a902a9),
([c8,b0,c0,c5,d0,a0,d1,c7],0x107a02b2800107a0290107a02900107a0290002807a02b02b3802b02b029d07a029d029d029d029d029d),
([c8,b0,c0,c5,a0,d1,h9,c7],0x100000002900005000029040001a0404000001a01a0),
([c8,b0,c0,c5,a0,d1,d2,c7],0x100000001b000029000029040001a0404000001a01a0),
([c8,b0,c0,c5,a0,d1,c7,f3],0x1000000000029000050100004c04c1ad04c00002ab02ab02ab02ab),
([c8,b0,c0,c5,a0,d1,c7,f4],0x100000000001b0000290100004d04d01994d00002ac02ac02ac02ac),
([c8,b0,c0,c5,a0,d1,c7,k9],0x1000001a00000000002800000404000001a01a0),
([c8,e0,c6,b0,d6,c0,c5,a0,c7],0x10000000000002c00019000000019c019c00019c0002800000001bb19c),
([c8,e0,c6,b0,e3,c0,c5,a0,c7],0x100000000020003e0001900019e001f00028c00019e00020019e000001aa),
([c8,h7,c6,b0,d6,c0,c5,a0,c7],0x10000000000000007000000019c000019c02c4f001000030001bb19c),
([c8,i7,c6,b0,d6,c0,c5,a0,c7],0x10000000000000001ef000000002800002c4f00000030001bb19c),
([c8,i7,c6,b0,u3,c0,c5,a0,c7],0x10000000000000001ef0000000001000400002ff003000),
([c8,h7,c6,b0,e3,c0,c5,a0,c7],0x100000000010000007000001f00000019e019e1bc0010019e0030001aa),
([c8,i7,c6,b0,e3,c0,c5,a0,c7],0x10000000000000001ef0000000000000000003000),
([c8,e0,c6,b0,c0,e4,c5,a0,c7],0x1000000000028003f0019000001f019d0002aa0019d00002000019d0001a9),
([c8,e0,c6,b0,c0,c5,d0,a0,c7],0x10020020002000004b00007a07a05905905907a005905900000200590590590001c8),
([c8,e0,c6,b0,c0,c5,a0,c7,f3],0x1000000000020007800000018f018f000028c028000000018f018f0007d),
([c8,e0,c6,b0,c0,c5,a0,c7,f4],0x1000000000020006d000000198019800002aa002800000019801980007e),
([c8,i7,c6,b0,c0,u4,c5,a0,c7],0x1000000000000001ef00000000000010400000302ff000),
([c8,h7,c6,b0,c0,e4,c5,a0,c7],0x10000000000100007000001f00000019d0019d1bd0010003019d0001a9),
([c8,i7,c6,b0,c0,e4,c5,a0,c7],0x1000000000000001ef00000000000000000030000),
([c8,p6,c6,b0,c0,c5,g0,a0,c7],0x10000002900000004000001da01da0000049b0004000002bd00001a),
([c8,h7,c6,b0,c0,c5,d0,a0,c7],0x10010010001000000700007a000000059000591cb00100590590590001c8),
([c8,i7,c6,b0,c0,c5,d0,a0,c7],0x10002ff00000000001800007a0000002800001cb0000300000),
([c8,t9,c6,b0,c0,c5,g0,a0,c7],0x10000000002900004000001da001da000049c00040000002bd0001a),
([c8,i7,c6,b0,c0,c5,g0,a0,c7],0x100000000000001ef0001da00000000000000000000),
([c8,h7,c6,b0,c0,c5,a0,c7,f3],0x10000000000100000000000000010018f7f0000018f018f0007d),
([c8,h7,c6,b0,c0,c5,a0,c7,f4],0x1000000000010000000000000000101981880000019801980007e),
([c8,c6,f5,b0,d6,c0,c5,a0,c7],0x1001d002af001d0500002c01e01e01e01e02c001d02c101d0001e0002b802c02c0002c02c02c02c02c1bb0),
([c8,c6,j1,b0,d6,c0,c5,a0,c7],0x100000000400002c0001900580002c00028000002c00000002c0),
([c8,c6,f5,b0,e3,c0,c5,a0,c7],0x100005002af0045051d003e04804804804803e003e03e05000480002b8503e03e05003e03e03e03e01aa3e0),
([c8,c6,j1,b0,e3,c0,c5,a0,c7],0x100000000400003e000190050001900050003cb0000000000),
([c8,c6,f5,b0,c0,e4,c5,a0,c7],0x1001b00041b00001d01d03f04904904904903f003f01b03f00049002b81b003f03f01b003f03f03f03f01a93f0),
([c8,c6,j1,b0,c0,e4,c5,a0,c7],0x100000400000003f00190001b0019000028003cb00000000000),
([c8,c6,f5,b0,c0,c5,d0,a0,c7],0x10050019a0001d0001d04b02b02b02b02b04b004b04b04b0002b02b80004b04b7a0004b04b04b04b01c84b0),
([c8,c6,j1,b0,c0,c5,d0,a0,c7],0x10000000000004b000005800000028018000000000000),
([c8,c6,f5,b0,c0,c5,a0,c7,f3],0x1004c001d00005001d07807804c04c04c078078001d078002c9004c000780780505007807807807d780),
([c8,c6,f5,b0,c0,c5,a0,c7,f4],0x1004d0001b001d1b00019a06d06d04d04d04d06d06d006d06d1002ae004d0006d06d01b01b006d06d06d07e6d0),
([c8,c6,j1,b0,c0,c5,a0,c7,f3],0x100000000000007800000500001800000000000000),
([c8,c6,C8,b0,c0,c5,a0,c7,f3],0x100000000000007800000500001800000000000007d0),
([c8,c6,j1,b0,c0,c5,a0,c7,f4],0x100000000000006d000001b00001800000000000000),
([c8,c6,C9,b0,c0,c5,a0,c7,f4],0x100000000000006d00000200001800000000000007e0),
([c8,c6,b0,d6,c0,k5,c5,a0,c7],0x1000001e00000001e000001e000000004f00000004f001904f0),
([c8,c6,b0,d6,c0,i0,c5,a0,c7],0x1000001e0001e00004000001e000000004f00000004f0000),
([c8,c6,b0,e3,c0,j7,c5,a0,c7],0x1000004800000004800000480000000000000001aa001901bc0),
([c8,c6,b0,e3,c0,i0,c5,a0,c7],0x1000004800000004000004800000000001dc000000000),
([c8,c6,b0,d6,c0,c5,e5,a0,c7],0x10001e001e00000004000001e00000004f00000004f00000),
([c8,c6,b0,e3,c0,c5,e5,a0,c7],0x1000480000000004000004800000048019e0001dd000000000),
([c8,c6,b0,d6,c0,c5,g0,a0,c7],0x100000000000001e000001e0007001e01e00000001bb1e0001a00),
([c8,c6,b0,d6,c0,c5,a0,d7,c7],0x10580005804f00204f005805804f0000001e0004f0019c01e0001f8005804f004f04f04f00),
([c8,c6,b0,d6,c0,c5,a0,n9,c7],0x1000000000000000002c4f00001e0000000002cc00002cc00),
([c8,c6,b0,d6,c0,c5,a0,h9,c7],0x1000000000000000002c4f0001e070000000003cd0003cd01e800),
([c8,c6,b0,d6,c0,c5,a0,d2,c7],0x1000000000000000002c4f001e0070000000003cf003cf001e900),
([c8,c6,b0,e3,c0,c5,g0,a0,c7],0x10000000000000000001bc0007004800001da00000001a00),
([c8,c6,b0,e3,c0,c5,a0,d7,c7],0x1000000020002001bc02020000480001bc0019e0480001f8200201bc001bc01bc01bc00),
([c8,c6,b0,e3,c0,c5,a0,g7,c7],0x1000000000000000003e1bc05000480000000001aa01cc0001cc00),
([c8,c6,b0,e3,c0,c5,a0,h9,c7],0x1000000000000000003e000070000001de00000001e800),
([c8,c6,b0,f9,c0,c5,a0,d2,c7],0x10290000000000000000400400400000000000001e900),
([c8,c6,b0,e3,c0,c5,a0,d2,c7],0x1000000000000000003e000070019e0290001df00000001e900),
([c8,c6,b0,c0,i0,e4,c5,a0,c7],0x1000004000490000000004900000049001dc019d0000000000),
([c8,c6,b0,c0,i0,c5,d0,a0,c7],0x1000000002b0000000002b0000002b000590000000000),
([c8,c6,b0,c0,i0,c5,a0,c7,f3],0x10000000004c0000000004c07f00018004c0018f0000007f0000),
([c8,c6,b0,c0,i0,c5,a0,c7,f4],0x10000000188004d00004d000004d018800018004d0019818800000018807e000),
([c8,c6,b0,c0,e4,c5,j8,a0,c7],0x100049000004900000000049000000000000001a90019001bd0),
([c8,c6,b0,c0,e4,c5,e5,a0,c7],0x100049000004000000000490000000001dd0000000000),
([c8,c6,b0,c0,e4,c5,g0,a0,c7],0x10000000000000000001bd007000490001da00000001a000),
([c8,c6,b0,c0,e4,c5,a0,d7,c7],0x10000200001bd02000005805800049001bd00019d049001f82000201bd001bd01bd01bd00),
([c8,c6,b0,c0,C7,c5,a0,h9,c7],0x1029000000000000000040004040000000000001e8000),
([c8,c6,b0,c0,e4,c5,a0,h9,c7],0x1000000000000000003f000700019d029001de00000001e8000),
([c8,c6,b0,c0,e4,c5,a0,g8,c7],0x1000000000000000003f1bd01b004900000000001a901cd001cd000),
([c8,c6,b0,c0,e4,c5,a0,d2,c7],0x1000000000000000003f00070000001df00000001e9000),
([c8,c6,b0,c0,c5,e5,d0,a0,c7],0x1000002b0000000000002b0000002b005900000000000),
([c8,c6,b0,c0,c5,e5,a0,c7,f3],0x100007f004c0004c0000000004c0007f018004c018f7f00000007d007f00),
([c8,c6,b0,c0,c5,e5,a0,c7,f4],0x10000004d0000000000004d000188018004d019800000000018800),
([c8,c6,b0,c0,c5,d0,C5,a0,c7],0x10002b000000000000002b0000002b05900000000190000),
([c8,c6,b0,c0,c5,d0,g0,a0,c7],0x102b000000000000000001cb000002b07a000000001a0000),
([c8,c6,b0,c0,c5,d0,a0,d7,c7],0x1000020002000020000580002b000005902b01f80000201cb001cb01cb01cb00),
([c8,c6,b0,c0,c5,d0,a0,h9,c7],0x1000000000000000004b00000059029000000001e80000),
([c8,c6,b0,c0,c5,d0,a0,d2,c7],0x1000000000000000004b00000059029000000001e90000),
([c8,c6,b0,c0,c5,d0,a0,y5,c7],0x1000000000000000004b00000059029000000003880000),
([c8,c6,b0,c0,c5,d0,a0,c7,x7],0x1002b00004000000000000000059002b01800000001cb0000),
([c8,c6,b0,c0,c5,d0,a0,c7,f3],0x1002b000000000000004b00000059001000000007d0029900),
([c8,c6,b0,c0,c5,d0,a0,c7,f4],0x1002b000000000000004b00000059001000000007e029a000),
([c8,c6,b0,c0,c5,d0,a0,c7,C6],0x1002b000000000000004b00000059001000000003890000),
([c8,c6,b0,c0,c5,d0,a0,c7,k9],0x10002b00000000000004b00070005900280000000028a49e0000),
([c8,c6,b0,c0,c5,g0,a0,c7,f3],0x100000000000000000007f00000000000000000),
([c8,c6,b0,c0,c5,g0,a0,c7,f4],0x1000000000000000000018800000000000000000),
([c8,c6,b0,c0,c5,y7,a0,c7,f3],0x10000000000000000004c04c00000000000007d0000),
([c8,c6,b0,c0,c5,y9,a0,c7,f4],0x10000000000000000004d04d00000000000007e0000),
([c8,c6,b0,c0,c5,a0,d7,c7,f3],0x10050000058007f0002000200004c00050018f04c000050507f007f07f00),
([c8,c6,b0,c0,c5,a0,d7,c7,f4],0x10020000002000580018800200004d00020019804d0000202018800188018800),
([c8,c6,b0,c0,c5,a0,l0,h9,c7],0x10000000029029000000004040000001de0000000002cd000),
([c8,c6,b0,c0,c5,a0,h9,c7,f3],0x1001a00000000000000007800000018f05000000003d903d900),
([c8,c6,b0,c0,c5,a0,h9,c7,f4],0x1002900000000000000006d1880004d0001980290000007e0049f000),
([c8,c6,b0,c0,c5,a0,l5,d2,c7],0x10000000000002902900004040000001df00000000002ce00),
([c8,c6,b0,c0,c5,a0,d2,c7,f3],0x100290000000000000000787f004c000018f0290000007d0004a900),
([c8,c6,b0,c0,c5,a0,d2,c7,f4],0x1001a00000000000000006d00000019801b000000003db03db00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D8 : List StD := ([
([c9,j9,b0,c0,c5,a0,c7],0x1001ac00001ac03b003b03b0000000001fe03b0),
([c9,i8,b0,c0,c5,a0,c7],0x10018d000018d000000000000000),
([c9,c6,b0,c0,c5,j2,a0],0x10600600600206000106000205a028b000201f9),
([c9,k0,b0,c0,c5,a0,c7],0x100001ed001ed03b003b03b000000001ff003b0),
([c9,j4,b0,c0,c5,a0,c7],0x100001ce001ce000000000000000),
([c9,c6,z2,c0,c5,a0,c7],0x1005a005005a000000000000000),
([s6,c6,b0,c0,c5,a0,c7],0x1000000000001fb0000000000),
([X8,c6,b0,c0,c5,a0,c7],0x10000001000000000000000),
([V4,c6,b0,c0,c5,a0,c7],0x100000058000000000000000),
([Z2,c6,b0,c0,c5,a0,c7],0x100000058000000000000000),
([c8,c6,b0,e8,e4,a0,c7],0x1000000001b0000000003c90003c90),
([c8,c6,b0,e3,e7,a0,c7],0x10000000050000000003bc0003bc0),
([c9,c6,b0,c0,e7,a0,c7],0x1000000005000000000500050),
([c9,l4,b0,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,b0,e8,c5,a0,c7],0x1000000001b0000000005a00020),
([c9,l6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,o9,c0,c5,a0,c7],0x1000000000000000000000),
([c8,l4,b0,c0,e7,a0,c7],0x10000000050000000001b80001b80),
([l8,c6,b0,c0,e7,a0,c7],0x1000000005000000000100010),
([c8,c6,b0,c0,e7,a0,c7],0x10000000050000000003a90003a90),
([W0,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([W6,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([W9,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([X4,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([X9,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([Y2,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([E8,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([l8,l4,b0,c0,c5,a0,c7],0x1000000000000000000000),
([Z5,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([a00,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([c8,l6,b0,e8,c5,a0,c7],0x10000000022bc0000000001ba0001ba0),
([l9,c6,b0,e8,c5,a0,c7],0x1000000001b000000000200020),
([c8,c6,b0,e8,c5,a0,c7],0x1000000001b0000000003a80003a80),
([l9,l6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([a0b,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([F2,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([m0,c6,o9,c0,c5,a0,c7],0x1000000000000000000000),
([c8,c6,b0,c0,a05,a0,c7],0x1000000000000000000000),
([a04,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([c8,c6,b0,a0f,c5,a0,c7],0x1000000000000000000000),
([a0e,c6,b0,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,b0,c0,c5,a0,q9],0x1000000000000000000000),
([E8,c6,b0,c0,c5,a0,q9],0x1000000000000000000000),
([c9,c6,b0,c0,c5,D3,c7],0x1000000000000000000000),
([c9,c6,b0,c0,c5,D8,c7],0x1000000000000000000000),
([c8,c6,b0,c0,c5,Z4,c7],0x1000000000000000000000),
([c9,c6,b0,c0,c5,g7,c7],0x10000000006000000000000),
([c8,c6,b0,c0,c5,g7,c7],0x1000000000000000000000),
([c9,c6,b0,c0,c5,g8,c7],0x10000000000600000000000),
([c8,c6,b0,c0,c5,g8,c7],0x1000000000000000000000),
([c8,c6,b0,c0,c5,Z7,c7],0x10000000400000000000000),
([c8,c6,b0,d6,j2,a0,c7],0x1000000001ab200001000202bb02bb0002bb01ae),
([c9,c6,b0,c0,z0,a0,c7],0x1000000000000000000000),
([c9,c6,b0,d6,d0,a0,c7],0x10060600000206000106002005a000202a),
([c8,c6,b0,d6,d9,a0,c7],0x1000000001d0000000003ab0003ab0),
([c8,c6,b0,d6,d8,a0,c7],0x1000000001d0000000003aa0003aa0),
([c9,c6,b0,c0,m6,a0,c7],0x1000000000000000000000),
([c9,c6,b0,c0,e6,a0,c7],0x100005001db00004a03b003b03b0000000),
([c9,c6,b0,c0,d8,a0,c7],0x10060600000506000106002005000202a),
([c8,c6,b0,e8,d8,a0,c7],0x1000000001d0000000003bb0003bb0),
([c8,c6,b0,c0,d8,a0,c7],0x10000000050000000003af0003af0),
([c8,c6,b0,e8,d0,a0,c7],0x1000000001d0000000003ae0003ae0),
([c8,c6,b0,c0,d8,g7,c7],0x10000000050000000002f80002f80),
([c9,c6,b0,z1,c5,a0,c7],0x1000000000000000000000),
([c9,c6,b0,m5,c5,a0,c7],0x1000000000000000000000),
([c9,c6,b0,g6,c5,a0,c7],0x1001000010004a003b003b03b0000000),
([c9,c6,b0,c5,d9,a0,c7],0x100606000001b06000106002005a000204e),
([c8,c6,b0,e7,d9,a0,c7],0x1000000001d0000000003bd0003bd0),
([c8,c6,b0,c5,d9,a0,c7],0x1000000001b0000000003ad0003ad0),
([c8,c6,b0,e7,d0,a0,c7],0x1000000001d0000000003ac0003ac0),
([c8,c6,b0,c5,d9,g8,c7],0x1000000001b0000000002fb0002fb0),
([c8,c6,b0,d0,a0,c7,y4],0x10000000005f00001c001c0002ee02ee02ee0),
([c8,c6,b0,d8,a0,c7,f3],0x1000000000500001c001c0002f902f902f90),
([c8,c6,b0,d9,a0,c7,f4],0x10000000001b00001c001c0002fc02fc02fc0),
([l7,c6,k7,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,D2,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,D7,c0,c5,a0,c7],0x1000000000000000000000),
([c9,c6,r0,c0,c5,a0,c7],0x1000000000000000000000),
([c6,V0,b0,c0,c5,a0,c7],0x10000000003b0000000003c000),
([c6,V1,b0,c0,c5,a0,c7],0x100000000003b0000000003d00),
([c9,c6,c0,k5,c5,a0,c7],0x10000000000004a000000000),
([c9,c6,c0,j7,c5,a0,c7],0x10004a0000000004a0600000000),
([c8,c6,e8,v2,c5,a0,c7],0x1000002f00000000000018e2f0018e00),
([c8,c6,c0,j7,c5,g7,c7],0x10000050000000000002ca002ca00),
([c8,c6,d6,k5,d0,a0,c7],0x1000002d00000000000019b2d0019b00),
([c8,c6,c0,j7,d8,a0,c7],0x100000390000000000001d8001d800),
([c9,c6,c0,c5,j8,a0,c7],0x1000000004a00004a0006000000),
([c8,c6,c0,e7,v0,a0,c7],0x10002e0000000000000018c2e018c000),
([c8,c6,c0,c5,j8,g8,c7],0x10001b000000000000002cb02cb000),
([c8,c6,c5,j8,d9,a0,c7],0x1000003a0000000000001d9001d900),
([c6,b0,V2,c0,c5,a0,c7],0x10000000000000000003b000),
([c6,b0,V3,c0,c5,a0,c7],0x100000000000000000003b00),
([c6,b0,r5,c0,c5,a0,c7],0x1001b0050000000004a04a003b003b03b00),
([c8,b0,c0,o0,c5,g7,c7],0x10000000000005000002ef00002ef),
([c8,b0,c0,o0,d8,a0,c7],0x10000000000005000003ba00003ba),
([c8,b0,c0,c5,o5,g8,c7],0x10000000000001b000002fa00002fa),
([c8,b0,c0,c5,a0,E2,c7],0x10000002900050100028e028e1ad028e0002bf02bf02bf02bf),
([c8,b0,c0,e7,a0,d1,c7],0x1000000000500002e00382e0002e8002e802e8),
([c8,b0,c0,c5,a0,E3,c7],0x10000001b0002901000298029801992980002c802c802c802c8),
([l8,b0,c0,c5,a0,d1,c7],0x10000000000100000000002ab0),
([c8,b0,e8,c5,a0,d1,c7],0x10000001b00000002f0382f00002e902e9002e9),
([l9,b0,c0,c5,a0,d1,c7],0x1000000000010000000002ac00),
([c8,o9,c0,c5,a0,d1,c7],0x10000000000280000000001a801a80),
([c8,b0,c0,c5,a0,a09,c7],0x10000000000100001801800003030),
([m0,b0,c0,c5,a0,d1,c7],0x10000000000100000000000),
([c8,b0,c0,c5,a0,a0j,c7],0x100000000002800001801800003030),
([c8,b0,c0,c5,d1,n9,c7],0x10000000000040000000000),
([c8,b0,c0,c5,d1,g7,c7],0x1000038199000000040004000003fe00),
([c8,b0,c0,c5,d1,g8,c7],0x10000000381ad0000400004000003ff0),
([c8,b0,c0,c5,g7,a08,c7],0x10000381990000000400040000048c00),
([c8,b0,c0,c5,g8,a0i,c7],0x10000000381ad00004000040000048f0),
([c8,b0,d6,d0,a0,d1,c7],0x1002d1990038199002901c000028002d0382d002be002be02be002be),
([c8,b0,c0,d8,a0,d1,c7],0x1001c39001c38002901c000050039039380028d0028d028d0028d),
([c8,b0,c5,o5,d9,a0,c7],0x10000000000001b000003c800003c8),
([c8,b0,c5,d9,a0,d1,c7],0x1001c3a001c38002901c000028003a03a380028f0028f028f0028f),
([j9,b0,c0,d3,c5,a0,c7],0x1001ac0101fe0501001ac01ac001ac01bf0501bf01bf01ac0010001bf),
([c6,b0,c0,g9,c5,a0,c7],0x1000005a0000000580000010010028),
([c6,b0,c0,V5,c5,a0,c7],0x10000000000000000002a000),
([c6,b0,e3,d3,c5,a0,c7],0x10006005060000005060200010601002),
([c6,b0,c0,v1,c5,a0,c7],0x10000003ca00000000000029e000),
([c6,b0,c0,v3,c5,a0,c7],0x100000049800000000000029e000),
([k0,b0,c0,c5,d4,a0,c7],0x1001ff01b001ed001ed010101ed01ed01be01be01be01b01ed0000101be),
([c6,b0,c0,c5,V6,a0,c7],0x1000000000000000000004e0),
([c6,b0,c0,e4,d4,a0,c7],0x10001b000006060001b020060010100602),
([c6,b0,c0,c5,u9,a0,c7],0x10000000002df0000000000029f0),
([c6,b0,c0,c5,v4,a0,c7],0x10000000002de0000000000029f0),
([c6,b0,c0,c5,k6,a0,c7],0x102de02df05006000600602de0502060602d90101060602),
([c6,b0,c0,d4,d0,a0,c7],0x100060019a00060060019a06020600106010602),
([c6,b0,c0,d4,a0,d2,c7],0x1000000000029000006a000000),
([c6,b0,d3,c5,d0,a0,c7],0x100060060001d006001d06060200106060102),
([c6,b0,d3,c5,a0,h9,c7],0x10000000000290000690000000),
([c8,c0,o0,j7,c5,a0,c7],0x10000029b0000000000003b90029b00),
([c8,c0,c5,o5,j8,a0,c7],0x100029c000000000000003bf029c000),
([b0,c0,d3,c5,a0,d1,c7],0x103c000103c00681993f903c001019903c001006903c0069069069),
([b0,c0,c5,d4,a0,d1,c7],0x103d000681ad3fa03d001ad03d000103d0010106a03d006a06a06a),
([c8,e0,c6,b0,c0,e7,a0,c7],0x1000000005d0000001b800028c000000001b80006b),
([c8,e0,c6,b0,e8,c5,a0,c7],0x1000000005e000001ba00002aa00000001ba00006c),
([c8,e0,c6,b0,d6,d0,a0,c7],0x1002001c00005b000001cf00001cf000002001cf0000189),
([c8,e0,c6,b0,c0,d8,a0,c7],0x100001c00006e000001af000028c000002001af000018a),
([c8,h7,c6,b0,c0,e7,a0,c7],0x1000000000000000000001b818c000001b80006b),
([c8,h7,c6,b0,e8,c5,a0,c7],0x1000000000000000000001ba18e00001ba00006c),
([c8,h7,c6,b0,d6,d0,a0,c7],0x1001001c00000000000000001cf19b001001cf0000189),
([c8,i7,c6,b0,d6,d0,a0,c7],0x10000000000000000028001c019b00000000),
([c8,h7,c6,b0,c0,d8,a0,c7],0x100001c00000000000000001af1d8001001af000018a),
([c8,i7,c6,b0,c0,d8,a0,c7],0x1000000000000000001c001c01d800000000),
([c8,e0,c6,b0,c5,d9,a0,c7],0x100001c00006f000001b900002aa000002001b9000018b),
([c8,h7,c6,b0,c5,d9,a0,c7],0x100001c00000000000000001b91d9001001b9000018b),
([c8,i7,c6,b0,c5,d9,a0,c7],0x1000000000000000001c001c01d900000000),
([c8,c6,f5,b0,c0,e7,a0,c7],0x100005001d05d02e02e02e05d001d05d0002e0005d05d05005d05d05d06b5d0),
([c8,c6,f5,b0,e8,c5,a0,c7],0x1001b00001d05e02f02f02f05e005e01d0002f0005e05e01b005e05e05e06c5e0),
([c8,c6,j1,b0,c0,e7,a0,c7],0x1000000005d000050000000000000000),
([c8,c6,j1,b0,e8,c5,a0,c7],0x1000000005e00001b0000000000000000),
([c8,c6,C8,b0,c0,e7,a0,c7],0x1000000005d000050000000000000006b0),
([c8,c6,C9,b0,e8,c5,a0,c7],0x1000000005e000020000000000000006c0),
([c8,c6,f5,b0,d6,d0,a0,c7],0x1001ab005f0005b02d02d02d05b005b01d0002d0005b05b0005b05b05b01895b0),
([c8,c6,j1,b0,d6,d0,a0,c7],0x1000000005b000058000002800000000000),
([c8,c6,f5,b0,c0,d8,a0,c7],0x100005001d06e03903903906e006e06e000390006e06e05006e06e06e018a6e0),
([c8,c6,j1,b0,c0,d8,a0,c7],0x1000000006e0000500000500000000000),
([c8,c6,f5,b0,c5,d9,a0,c7],0x100001b001d06f03a03a03a06f006f06f0003a0006f06f01b006f06f06f018b6f0),
([c8,c6,j1,b0,c5,d9,a0,c7],0x1000000006f00001b000002800000000000),
([c8,i7,c6,c0,k5,c5,a0,c7],0x1000000000000001ef00019c2ea001ef0000000002c),
([c8,i7,c6,c0,j7,c5,a0,c7],0x1000000000000000002ea00000000000),
([c8,i7,c6,c0,c5,j8,a0,c7],0x1000000000000000002ea00000000000),
([c8,u8,b0,d6,c0,c5,a0,c7],0x1000000018d000001fd000001e0001fd0018d0000300),
([c8,i8,b0,d6,c0,c5,a0,c7],0x10000002ad018d000001e000001e0001dc0018d004f00300),
([c8,i8,b0,e3,c0,c5,a0,c7],0x10000000001ee00028900000480001dc000019e00300),
([c8,j4,b0,d6,c0,c5,a0,c7],0x100000019c01ce000001e000001e0001dd001ce0004f0300),
([g5,c6,b0,d6,c0,c5,a0,c7],0x1000000058000001e0004f001e0001fb0058004f04f04f00),
([c8,j4,b0,e3,c0,c5,a0,c7],0x1000000000000289000004800019e0000019e0300),
([g5,c6,b0,e3,c0,c5,a0,c7],0x10000000000001c900000480001fb0000001900),
([c8,c6,b0,d6,c0,e6,a0,c7],0x100000001db040000001e01e001e0001fd001db002c02c02c00),
([c8,c6,b0,E7,c0,e6,a0,c7],0x10010000101db040000001e01e001e0001fd001db002c02c02c00),
([c8,c6,b0,e3,c0,e6,a0,c7],0x10000000040000004807001c90002ec000003e000),
([x8,c6,b0,c0,d3,c5,a0,c7],0x100000000000000000000000010000),
([c9,c6,b0,c0,U4,c5,a0,c7],0x1000000000000000000000000100003c),
([l7,c6,b0,c0,d3,c5,a0,c7],0x10000000000000000000000003990000),
([x8,c6,b0,c0,c5,d4,a0,c7],0x100000000000000000000000000100),
([c9,c6,b0,c0,D0,c5,a0,c7],0x10000000000000000000000003980000),
([c9,j9,b0,c0,d3,c5,a0,c7],0x10000001000000003b0000000000100050),
([c9,c6,b0,c0,g9,c5,a0,c7],0x100000000000000000100100005a000001),
([B9,c6,b0,c0,d3,c5,a0,c7],0x100000000000000000000000000003c),
([c9,c6,b0,c0,z1,c5,a0,c7],0x10000000000000000000000000000),
([q8,c6,b0,c0,d3,c5,a0,c7],0x10000000000000000000000001d00003c),
([c9,c6,b0,c0,m5,c5,a0,c7],0x100000000000000000000000019a0000),
([c9,c6,b0,e3,d3,c5,a0,c7],0x100000000000000000100000050000202a),
([l9,c6,b0,c0,v1,c5,a0,c7],0x10000000000000000000000003ca0000),
([m0,c6,b0,c0,v3,c5,a0,c7],0x100000000000000000000000010000),
([c8,c6,b0,c0,W2,c5,a0,c7],0x10000000000002c000000019c00028000000),
([c8,c6,b0,c0,V8,c5,a0,c7],0x10000000000003e0000039a00000000000),
([c8,c6,b0,c0,W3,c5,a0,c7],0x10000000000003e00000019e000020019e0000),
([c9,c6,b0,c0,y0,c5,a0,c7],0x1000000000000000000000000280000),
([c8,c6,b0,c0,X5,c5,a0,c7],0x100000000000000000000001000000),
([c9,c6,b0,c0,y2,c5,a0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,X2,c5,a0,c7],0x10000000000000000039e00000000000),
([c8,c6,b0,c0,X6,c5,a0,c7],0x1000000000000000000000010019e0000),
([c9,c6,b0,c0,y3,c5,a0,c7],0x100000000000000000000000010000),
([l7,c6,b0,c0,c5,d4,a0,c7],0x10000000000000000000000000039800),
([c8,c6,b0,d6,g6,c5,a0,c7],0x10000000104000001e001e001e000181fd001002c02c02c00),
([e0,c6,b0,c0,d3,c5,a0,c7],0x100000020200200000003c00000000280000),
([c8,c6,b0,c0,u7,c5,a0,c7],0x1001d00002c02af001d02c02c01e01e01e01e001e00002c0002c02c02c02c0),
([c8,c6,b0,c0,E9,c5,a0,c7],0x10000000000002c0000028001fd000000000),
([c9,c6,b0,c0,u6,c5,a0,c7],0x1000000000000000000003b00000000),
([c8,c6,b0,c0,E4,c5,a0,c7],0x1000000000000000001c900000000000),
([c8,c6,b0,e3,g6,c5,a0,c7],0x100000000401000048007001c90002892eb00003e0000),
([c8,c6,b0,c0,Y7,c5,a0,c7],0x100003e050505002af03e03e01c9048048048001c9005003e05003e03e03e03e0),
([c9,c6,b0,c0,g6,c5,a0,c7],0x1000000000100004a00000003b000010000),
([c9,c6,b0,c0,C2,c5,a0,c7],0x10000000000004a000004a00000000000),
([c8,c6,b0,e3,n7,c5,a0,c7],0x100000000400003e00000500000000000),
([c9,c6,b0,c0,n7,c5,a0,c7],0x1000000000000000000000000280000),
([c8,c6,b0,c0,i0,e7,a0,c7],0x1000002e00000002e000002e001b8000000000),
([c8,c6,b0,c0,Y1,c5,a0,c7],0x1000000004d00004d000004d0028000001880000),
([c8,c6,b0,e8,v2,c5,a0,c7],0x1000002f0002f00002f000000018e0000006c0018e0),
([c8,c6,b0,e8,i0,c5,a0,c7],0x1000002f000400002f000000018e0000006c000),
([c8,c6,b0,c0,j7,c5,g7,c7],0x10000050000000500000000000001cc00480),
([c8,c6,b0,c0,i0,c5,g7,c7],0x1000004000000040000000000000000),
([c8,c6,b0,c0,i0,c5,g8,c7],0x10000040000000400000400000000000),
([c8,c6,b0,d6,k5,d0,a0,c7],0x1000002d0002d00002d000000019b0000001890019b0),
([c8,c6,b0,d6,i0,d0,a0,c7],0x1000002d00000002d0000000000000000),
([c8,c6,b0,c0,j7,d8,a0,c7],0x10000039000000039000000000000018a001d80),
([c8,c6,b0,c0,i0,d8,a0,c7],0x100000390000000390000000000000000),
([c8,i8,b0,c0,e4,c5,a0,c7],0x100000000000028800000490019d0000019d03000),
([B8,c6,b0,c0,c5,d4,a0,c7],0x100000000000000000000000000003d),
([c8,j4,b0,c0,e4,c5,a0,c7],0x100000000001ee002880000049001dd0000003019d00),
([g5,c6,b0,c0,e4,c5,a0,c7],0x10000000000001ca0000049001fb00000019000),
([c9,c6,b0,c0,c5,U5,a0,c7],0x1000000000000000000000000001003d),
([c9,c6,b0,c0,c5,D1,a0,c7],0x10000000000000000000000000039900),
([c9,k0,b0,c0,c5,d4,a0,c7],0x1000000000100003b00000000000001020),
([c9,c6,b0,c0,c5,z0,a0,c7],0x10000000000000000000000000000),
([q8,c6,b0,c0,c5,d4,a0,c7],0x10000000000000000000000000019a003d),
([c9,c6,b0,c0,c5,m6,a0,c7],0x1000000000000000000000000001d00),
([c9,c6,b0,c0,e4,d4,a0,c7],0x10000000000000000010000005a0000204e),
([l8,c6,b0,c0,c5,u9,a0,c7],0x1000000000000000000000000002df00),
([m0,c6,b0,c0,c5,v4,a0,c7],0x100000000000000000000000000100),
([c8,c6,b0,c0,c5,V9,a0,c7],0x10000000000003f0000039b00000000000),
([c8,c6,b0,c0,c5,W4,a0,c7],0x10000000000003f0000000019d002000019d00),
([c9,c6,b0,c0,c5,p8,a0,c7],0x1000000000000000000000000002800),
([c9,c6,b0,c0,c5,y1,a0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,X3,a0,c7],0x10000000000000000039f00000000000),
([c8,c6,b0,c0,c5,X7,a0,c7],0x100000000000000000000001000019d00),
([c9,c6,b0,c0,c5,j3,a0,c7],0x100000000000000000000000000100),
([c8,i8,b0,c0,c5,d0,a0,c7],0x1000700000002ad002b01cb00002b00000003059000),
([c8,i8,b0,c0,c5,a0,c7,f3],0x1007002ad00000007f002c9000004c000000018f000),
([c8,i8,b0,c0,c5,a0,c7,f4],0x10070000018d0000188002ae000198004d000018d018d00198019800),
([c9,c6,b0,c0,c5,u5,a0,c7],0x100000000000000000003b000000000),
([c8,c6,b0,c0,c5,E6,a0,c7],0x1000000000000000001ca00000000000),
([c8,c6,b0,c0,e4,e6,a0,c7],0x1000004000001d00007049001ca002882ec00000003f00),
([c8,c6,b0,c0,c5,Y8,a0,c7],0x1003f01b01b003f0001b01d03f01ca049049049001ca01b0003f01b003f03f03f03f0),
([c9,c6,b0,c0,c5,e6,a0,c7],0x100000000001db000004a00003b00000001d00),
([c9,c6,b0,c0,c5,C3,a0,c7],0x10000000000004a000004a00000000000),
([c8,c6,b0,c0,e4,n8,a0,c7],0x100000400000003f000002800000000000),
([c8,c6,b0,c0,c5,Y3,a0,c7],0x1000004c00000004c000004c05000000007f00),
([c9,c6,b0,c0,c5,n8,a0,c7],0x1000000000000000000000000002800),
([c8,c6,b0,c0,e7,v0,a0,c7],0x10002e002e00000002e00000018c0000006b00018c0),
([c8,c6,b0,c0,e7,e5,a0,c7],0x10002e00400000002e00000018c0000006b0000),
([c8,c6,b0,e8,c5,e5,a0,c7],0x10002f0000000002f000002f01ba0000000000),
([c8,c6,b0,c0,c5,e5,g7,c7],0x10004000000000400000400000000000),
([c8,c6,b0,c0,c5,j8,g8,c7],0x10001b0000000001b0000000000001cd000490),
([c8,c6,b0,c0,c5,e5,g8,c7],0x1000400000000040000000000000000),
([c8,j4,b0,c0,c5,d0,a0,c7],0x10007000000019c002b01cb00002b00000003005900),
([c8,F1,b0,c0,c5,d0,a0,c7],0x100070000000002b01cb00002b000000030000),
([c9,c6,b0,c0,c5,y8,a0,c7],0x10000000000000000000000000000),
([g5,c6,b0,c0,c5,d0,a0,c7],0x10000000000002b000002b0000000190000),
([c9,c6,b0,c0,c5,y6,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,c0,c5,j2,a0,c7],0x100000000000000000100000000000),
([c9,c6,b0,c0,c5,d9,a0,c7],0x1006000000000000000100000000000),
([c9,c6,b0,c0,c5,d8,a0,c7],0x1006000000000000000100000000000),
([C4,c6,b0,c0,c5,d0,a0,c7],0x1000000000000000002b0000000190000),
([c8,l4,b0,c0,c5,d0,a0,c7],0x100028e0000000000180000100000001fe0000),
([l8,c6,b0,c0,c5,d0,a0,c7],0x100000000000000000100000000029900),
([c8,l6,b0,c0,c5,d0,a0,c7],0x100029800000000001800002800000001ff0000),
([l9,c6,b0,c0,c5,d0,a0,c7],0x10000000000000000010000000029a000),
([c8,Z8,b0,c0,c5,d0,a0,c7],0x100048900000000001800001000000030000),
([F2,c6,b0,c0,c5,d0,a0,c7],0x100000000000000000100000000000),
([c8,c6,o9,c0,c5,d0,a0,c7],0x100000000000004b04b04b002800000004b0000),
([m0,c6,b0,c0,c5,d0,a0,c7],0x100000000000000000100000000000),
([c8,c6,b0,c0,c5,d0,a0,q9],0x1000400000000002b00002b0180000004b0000),
([c9,c6,b0,c0,c5,k6,a0,c7],0x100000000000000000100000050000202d9),
([c8,c6,b0,c0,c5,V7,a0,c7],0x10000000000004b000003fb00000000000),
([c8,c6,b0,c0,c5,X1,a0,c7],0x1000000000000000002b00000000000),
([c8,j4,b0,c0,c5,a0,c7,f3],0x1007001ce00000007f002c900018f004c00001ce01ce0018f018f00),
([c8,j4,b0,c0,c5,a0,c7,f4],0x10070000019c0000188002ae000004d0000000019800),
([c8,c6,b0,c0,c5,p0,a0,c7],0x1000000000000000002b00000000000),
([c8,c6,b0,c0,c5,Y4,a0,c7],0x10000000000004c0006f004c000000007f000),
([c8,c6,b0,c0,c5,Y0,a0,c7],0x10000000000004d006e0004d00000000018800),
([c8,c6,b0,c0,c5,Z1,a0,c7],0x10000000000004b00000500000000000),
([c8,c6,b0,c0,e7,g0,a0,c7],0x1000000000000018c000000000000000),
([c8,l4,b0,c0,c5,g0,a0,c7],0x100000000000004000000000000000),
([c8,c6,b0,e8,c5,g0,a0,c7],0x1000000000000018e000000000000000),
([c8,l6,b0,c0,c5,g0,a0,c7],0x100000000000004000000000000000),
([c8,c6,b0,c0,e7,y7,a0,c7],0x10000000000002e02e000000000006b0000),
([c8,l4,b0,c0,c5,y7,a0,c7],0x100000000000028e028e000000000001fe0000),
([c8,c6,b0,e8,c5,y9,a0,c7],0x10000000000002f02f000000000006c0000),
([c8,l6,b0,c0,c5,y9,a0,c7],0x10000000000002980298000000000001ff0000),
([c8,c6,b0,c0,c5,a0,W5,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,W7,c7],0x10000000000000000039c0039c0000002bd000),
([c8,c6,b0,c0,c5,a0,W8,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,X0,c7],0x10000000000000000039d00039d0000002bd00),
([c8,c6,b0,c0,e7,a0,d7,c7],0x10000018c002000580002e018c0001b802e00005018c0018c018c00),
([c8,c6,b0,e8,c5,a0,d7,c7],0x100002000018e0020002f0018e001ba02f00002018e0018e018e00),
([c8,c6,b0,c0,c5,a0,Z3,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,F0,c7],0x10000000000000000001e0000000000),
([c9,c6,b0,c0,c5,a0,l0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,l0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,g0,g7,c7],0x100000000000002ca000000000000000),
([c8,c6,b0,e3,c5,a0,o6,c7],0x100000000000000070001c9000000001a00),
([c9,c6,b0,c0,c5,a0,o6,c7],0x1000000000000000000000000029000),
([c8,c6,b0,c0,e7,a0,h9,c7],0x10000000000005d000001b8050000000048a00),
([c8,c6,b0,c0,c5,a0,a01,c7],0x10000000000000002f00029000000048b000),
([c8,c6,b0,e8,c5,a0,F4,c7],0x10000000000005e18e0002f000000006c00000),
([c8,c6,b0,e8,c5,a0,h9,c7],0x10000000000005e18e0007000000006c00000),
([c8,c6,b0,c0,c5,a0,Y9,c7],0x100000000000000000000000007f000),
([g5,c6,b0,c0,c5,a0,c7,f3],0x10000580000000004c000004c00000007f000),
([g5,c6,b0,c0,c5,a0,c7,f4],0x10000000580000004d000004d0000000018800),
([c9,c6,b0,c0,c5,a0,l5,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,l5,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,g0,g8,c7],0x100000000000002cb000000000000000),
([c8,c6,b0,c0,e4,a0,o8,c7],0x100000000000000700001ca00000001a000),
([c8,c6,b0,c0,c5,a0,a0a,c7],0x1000000000000002e0000290000000048d00),
([c9,c6,b0,c0,c5,a0,o8,c7],0x1000000000000000000000000002900),
([c8,c6,b0,c0,e7,a0,F3,c7],0x10000000000005d18c002e0000000006b00000),
([c8,c6,b0,c0,e7,a0,d2,c7],0x10000000000005d18c0070000000006b00000),
([c8,c6,b0,e8,c5,a0,d2,c7],0x10000000000005e000001ba01b000000048e000),
([c8,c6,b0,c0,c5,a0,Z0,c7],0x10000000000000000000000000018800),
([c8,c6,b0,c0,c5,a0,Z6,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,a0,a0d,c7],0x10000000003a0000000002900000003be03be00),
([c8,c6,b0,c0,c5,a0,a03,c7],0x1000000390000000000002900000003b803b800),
([c8,c6,b0,c0,c5,a0,Z9,c7],0x10000000000000000002b0000000000),
([c8,c6,b0,c0,c5,l0,g7,c7],0x100000000000004000000000000000),
([c8,c6,b0,c0,c5,l5,g8,c7],0x100000000000004000000000000000),
([c8,c6,b0,d6,e5,d0,a0,c7],0x1000002d00000002d0000000000000000),
([c9,c6,b0,c0,d4,d0,a0,c7],0x10000000000000000010000005a0000202da),
([c8,c6,b0,d6,d0,C5,a0,c7],0x10002d0000000002d000002d01cf0000000000),
([c8,c6,b0,d6,d0,g0,a0,c7],0x1000000000000019b00002d00000000000),
([c8,c6,b0,d6,d0,a0,d7,c7],0x1000020002019b000002d0019b001cf02d00002019b0019b019b00),
([c8,c6,b0,d6,d0,a0,n9,c7],0x10000000000005b19b0002d0000000018900000),
([c8,c6,b0,d6,d0,a0,h9,c7],0x10000000000005b0000000000000000),
([c8,c6,b0,d6,d0,a0,d2,c7],0x10000000000005b0000000000000000),
([c8,c6,b0,d6,d0,a0,y5,c7],0x10000000000005b000001cf0290000000488000),
([c8,c6,b0,c0,E6,e6,a0,c7],0x10000040000101d00007049001ca002ec00000003f00),
([c8,c6,b0,c0,C1,d0,a0,c7],0x1000000000000000001c00000000000),
([c8,c6,b0,c0,e6,d0,a0,c7],0x10000000000000002b002b018000000004b00),
([c8,c6,b0,c0,e5,d8,a0,c7],0x100000390000000390000039001af000000000),
([c8,c6,b0,c0,n8,d0,a0,c7],0x10000000000004b000002800000000000),
([c8,c6,b0,c0,e6,p0,a0,c7],0x100000000001000002b002b018000000004b00),
([c8,c6,b0,c0,e6,a0,c7,f3],0x1004001d00000007800004c02c9004c0000505007807800),
([c8,c6,b0,c0,e6,a0,c7,f4],0x100000001d000000004d018004d000000006d00),
([c8,c6,b0,c0,e6,a0,c7,Y6],0x100000001d000000004d018004d000000006d00),
([c8,c6,b0,c0,d8,a06,a0,c7],0x10003900000000039000003901af0000000000),
([c8,c6,b0,c0,d8,g0,a0,c7],0x100000000000001d800003900000000000),
([c8,c6,b0,c0,d8,a0,d7,c7],0x10000000200020003900001af0390000201d8001d801d800),
([c8,c6,b0,c0,d8,a0,g7,c7],0x10000000000006e1d805000000000018a02f80000),
([c8,c6,b0,c0,d8,a0,h9,c7],0x10000000000006e0000000000000000),
([c8,c6,b0,c0,d0,a0,o8,c7],0x10000000000000000002b00000001a000),
([c8,c6,b0,c0,d8,a0,d2,c7],0x10000000000006e000001af0290000000000),
([c8,c6,b0,c0,d8,a0,a07,c7],0x10000000000006e000001af0290000000000),
([j9,c6,b0,c0,d3,c5,a0,c7],0x100001fe00101001000001bf003c003c03c003c00010000),
([t9,c6,b0,c0,d3,c5,a0,c7],0x100003006060060000000003c003c00000000),
([h7,c6,b0,c0,d3,c5,a0,c7],0x1000030010100100000000000000010000),
([i7,c6,b0,c0,d3,c5,a0,c7],0x100000000000000000000000029e0000),
([c9,c6,b0,d3,c5,d0,a0,c7],0x10000000000000000010000005a0000202d8),
([c8,c6,b0,E5,g6,c5,a0,c7],0x1000010010104000001e001e001e0001fd001002c02c02c00),
([c8,c6,b0,E4,g6,c5,a0,c7],0x1000000100401000048007001c90002eb00003e0000),
([c8,c6,b0,C0,c5,d0,a0,c7],0x1000000000000000001c00000000000),
([e0,c6,b0,c0,c5,d4,a0,c7],0x100002000002020000003d00000000002800),
([c8,c6,b0,g6,e4,c5,a0,c7],0x10000040000000049070001ca002eb000003f0000),
([c8,c6,b0,g6,c5,d0,a0,c7],0x1000000000000002b0002b01800000004b000),
([c8,c6,b0,i0,c5,d9,a0,c7],0x1000000003a00003a000003a0001b900000000),
([c8,c6,b0,n7,c5,d0,a0,c7],0x10000000000004b000002800000000000),
([c8,c6,b0,g6,c5,p0,a0,c7],0x10000000000100002b0002b01800000004b000),
([c8,c6,b0,g6,c5,a0,c7,f3],0x10000100000000004c0018004c000000078000),
([c8,c6,b0,g6,c5,a0,c7,Y5],0x10000100000000004c0018004c000000078000),
([c8,c6,b0,g6,c5,a0,c7,f4],0x100400000100006d0004d002ae004d0000101006d06d00),
([c8,c6,b0,c5,j8,d9,a0,c7],0x1000003a00000003a000000000000018b001d90),
([c8,c6,b0,c5,e5,d9,a0,c7],0x1000003a00000003a0000000000000000),
([c8,c6,b0,c5,d9,a0g,a0,c7],0x10003a0000000003a000003a01b90000000000),
([c8,c6,b0,c5,d9,g0,a0,c7],0x100000000000001d900003a00000000000),
([c8,c6,b0,c5,d9,a0,d7,c7],0x100000002000580003a00001b903a0000201d9001d901d900),
([c8,c6,b0,c5,d0,a0,o6,c7],0x10000000000000000002b00000001a000),
([c8,c6,b0,c5,d9,a0,h9,c7],0x10000000000006f000001b90290000000000),
([c8,c6,b0,c5,d9,a0,g8,c7],0x10000000000006f1d901b000000000018b02fb0000),
([c8,c6,b0,c5,d9,a0,d2,c7],0x10000000000006f0000000000000000),
([c8,c6,b0,c5,d9,a0,a0h,c7],0x10000000000006f000001b90290000000000),
([p6,c6,b0,c0,c5,d4,a0,c7],0x1003006000006060000000003d03d00000000),
([k0,c6,b0,c0,c5,d4,a0,c7],0x1001ff001000001010001be0003d003d003d03d00000100),
([h7,c6,b0,c0,c5,d4,a0,c7],0x1003001000001010000000000000000100),
([i7,c6,b0,c0,c5,d4,a0,c7],0x10000000000000000000000000029f00),
([c6,U6,b0,c0,d3,c5,a0,c7],0x1000000202002000000000500000001bf0003c),
([c6,u2,b0,c0,d3,c5,a0,c7],0x100000060600600000000000000001bf0003c),
([c6,f5,b0,c0,d3,c5,a0,c7],0x1000000505001d00006900690001d00000001bf0003c),
([c6,j1,b0,c0,d3,c5,a0,c7],0x10000000000000000002800000000003c),
([c8,u8,d6,c0,k5,c5,a0,c7],0x1000001e00000018d01e000001e000019c018d00000190),
([c6,p7,b0,c0,c5,d4,a0,c7],0x10000600000606000000000000001be00003d),
([c6,U8,b0,c0,c5,d4,a0,c7],0x1000020000020200000000001b00001be00003d),
([c6,f5,b0,c0,c5,d4,a0,c7],0x100001b000005019a00006a06a00000100001be00003d),
([c6,j1,b0,c0,c5,d4,a0,c7],0x10000000000000000000028000000003d),
([c8,c6,c0,k5,c5,a0,n9,c7],0x1000000001e01e000000000001e0002c00000),
([c8,c6,c0,j7,c5,a0,g7,c7],0x10000000048048000000000000003e02ca0000),
([c8,c6,c0,c5,j8,a0,g8,c7],0x10000049049000000000000000003f02cb0000),
([c6,b0,k7,c0,d3,c5,a0,c7],0x100000020200200000000000000003b5000),
([c6,b0,k7,c0,c5,d4,a0,c7],0x10000200000202000000000000003b20000),
([c9,b0,d6,c0,c5,a0,d1,c7],0x100004e0002a0002a4e02a02a02a00002a00004a2a002a004e02a010),
([c9,b0,e3,c0,c5,a0,d1,c7],0x1000019f0000002a0002a0100000004a2a000010102a80),
([c8,b0,c0,o0,j7,c5,a0,c7],0x10000029b00000000000029b000000002b900029b),
([c9,b0,c0,d3,c5,a0,d1,c7],0x100000006801001010001000000000001000),
([c8,b0,c0,o0,c5,a0,g7,c7],0x1000000000000000003b928905000002b902ef0000),
([c6,b0,c0,D5,d3,c5,a0,c7],0x100006b00600000602906006000006000100103c00),
([c6,b0,c0,D6,d3,c5,a0,c7],0x100001a0050001d005001d000000000000503c00),
([c8,b0,c0,u6,c5,a0,d1,c7],0x100000003800001ad0000000000000001a801a80),
([c8,b0,c0,n7,c5,a0,d1,c7],0x1000000070450050500028000000000001a8001a80),
([c9,b0,c0,e4,c5,a0,d1,c7],0x10000000004e0019f0004e01000004a4e00000102a9010),
([c8,b0,c0,c5,o5,j8,a0,c7],0x100029c0000000000000029c00000002ba000029c),
([c9,b0,c0,c5,d4,a0,d1,c7],0x100006801001000000010100000000000010),
([c8,b0,c0,c5,o5,a0,g8,c7],0x1000000000000000003bf28801b000002ba02fa0000),
([c8,b0,c0,c5,u5,a0,d1,c7],0x10000380001990000000000000000001a801a800),
([c8,b0,c0,c5,n8,a0,d1,c7],0x100007028002800000005028000000000001a801a80),
([c8,b0,c0,c5,j2,a0,d1,c7],0x101fc00001fc03801c01fc003801c01fc0038038001fc00738000101fc0068380380380),
([c9,b0,c0,c5,d0,a0,d1,c7],0x10000101fa0019901fa0001ad01fa0002a4e001fa004a00001fa00101010),
([c8,b0,c0,c5,d9,a0,d1,c7],0x10000380001c00001c380029000000700383a0100028f003828f0),
([c8,b0,c0,c5,d8,a0,d1,c7],0x10000380001c380029001c0000000070383900100028d03828d00),
([c8,b0,c0,c5,a0,d1,l0,c7],0x100000000290000000004001c900000001c901c90),
([c8,b0,c0,c5,a0,d1,l5,c7],0x100000000000029000004001ca00000001ca01ca0),
([c8,b0,c0,c5,a0,l0,a02,c7],0x100000000000000000029b0000000000),
([c8,b0,c0,c5,a0,l5,a0c,c7],0x100000000000000000029c0000000000),
([c8,b0,c0,d0,a0,d1,c7,f4],0x1001c000001c01c0001c01c01c000001c00001c01c01c003fd01990),
([c6,b0,E0,c0,c5,d4,a0,c7],0x1006c00602900006060000600000006001010003d0),
([c6,b0,u3,c0,c5,d4,a0,c7],0x1001a006000006060000000000000010003d0),
([c6,b0,e3,c0,c5,d4,a0,c7],0x1001aa000000000007e0000000000100003d0),
([c8,b0,c5,d0,a0,d1,c7,f3],0x1001c000001c01c0001c01c01c000001c00001c01c01c003fc01ad0),
([c6,b0,c0,d3,i0,c5,a0,c7],0x1000000600000000000690000006900000),
([c6,b0,c0,d3,D4,c5,a0,c7],0x1000000600000000000000000690001bf00),
([c6,b0,c0,d3,u4,c5,a0,c7],0x100000001a0060060060000000000003c0100),
([c6,b0,c0,d3,e4,c5,a0,c7],0x100000001a90007d00000000000001003c000),
([c6,b0,c0,d3,c5,d4,a0,c7],0x10000000000000000000000010100100),
([c6,b0,c0,d3,c5,e5,a0,c7],0x100000690000500069000006900000069000500),
([c6,b0,c0,d3,c5,d0,a0,c7],0x100000000000000000000000100000),
([c6,b0,c0,d3,c5,k6,a0,c7],0x1007d0000005006000000000020001000100),
([c6,b0,c0,d3,c5,g0,a0,c7],0x1000000290000000000000000003c0000),
([c6,b0,c0,d3,c5,a0,x9,c7],0x1000000028a0005050005a00000000000000),
([c6,b0,c0,d3,c5,a0,d7,c7],0x10000000000202000200000000000000),
([c6,b0,c0,d3,c5,a0,h9,c7],0x100000600000000000000000000000),
([c6,b0,c0,d3,c5,a0,U7,c7],0x100000600000000000000000000000),
([c6,b0,c0,d3,c5,a0,d2,c7],0x1000000001d0000000000069000000000),
([c6,b0,c0,i0,c5,d4,a0,c7],0x1000006a00001b0006a000006a0000006a01b0000),
([c6,b0,c0,c5,E1,d4,a0,c7],0x1001a000001b0000005019a019a0000000001b03d000),
([c6,b0,c0,c5,d4,e5,a0,c7],0x10000000000000600006a0000006a00000),
([c6,b0,c0,c5,d4,D9,a0,c7],0x10000000000000600000000006a001be000),
([c6,b0,c0,c5,d4,d0,a0,c7],0x100000000000000000000000100000),
([c6,b0,c0,c5,d4,k6,a0,c7],0x1007e0005000000000600000200001001000),
([c6,b0,c0,c5,d4,g0,a0,c7],0x1000000000000029000000000003d0000),
([c6,b0,c0,c5,d4,a0,x9,c7],0x1000028a0005a0000000505a0000000000000),
([c6,b0,c0,c5,d4,a0,d7,c7],0x10000000200000002020000000000000),
([c6,b0,c0,c5,d4,a0,h9,c7],0x10000019a00000000000000006a0000000),
([c6,b0,c0,c5,d4,a0,d2,c7],0x100000000000060000000000000000),
([c6,b0,c0,c5,d4,a0,U9,c7],0x100000000000060000000000000000),
([c6,b0,c0,c5,d0,k6,a0,c7],0x1001c8000600000000000000600001006000),
([l7,c9,c6,b0,d6,c0,c5,a0,c7],0x1000000000000000000000000000000000000),
([q8,c9,c6,b0,d6,c0,c5,a0,c7],0x1000000000000000000000000000000000002a0),
([c9,c6,f5,b0,d6,c0,c5,a0,c7],0x10000000000000000001db010000000002a00000000),
([c8,c6,f5,b0,c0,c5,j2,a0,c7],0x100000050001b01ab000000000000002b800001fc000000028b0),
([c9,c6,f5,b0,c0,c5,d0,a0,c7],0x100000000000000000000000000001fa0005019a01d000),
([c8,c6,f5,b0,c0,c5,a0,c7,y4],0x1000050001b0005f0000000001db010000000000000002ed0),
([c9,c6,b0,k7,d6,c0,c5,a0,c7],0x10000002000000000000000000000000000000),
([c8,c6,b0,d6,c0,c5,a0,i6,c7],0x10000000000000000002c0007000000000000000),
([c8,c6,b0,c0,c5,d0,a0,i6,c7],0x10000000000000000004b000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D7 : List StD := ([
([c9,c6,b0,d6,j2,a0],0x10600601ab2060010600205a02bb00201ec),
([c8,c6,b0,a0Y,a0,c7],0x10000050001c001c0038f0038f01ae),
([c6,b0,c0,d4,g8,c7],0x100000060003ec0600000),
([c6,b0,d3,c5,g7,c7],0x1000000600038c038c00000),
([c6,b0,g9,d0,a0,c7],0x100606005f06005f0605f001060102),
([c6,b0,d3,d8,a0,c7],0x10006005060050602001060102),
([c6,b0,d4,d9,a0,c7],0x10006001b06001b0602001060102),
([b0,c0,p3,c5,a0,c7],0x107b0107b0107b01038b2a07b0103c07b29e07b07b1ea07b1ea07b1ea),
([b0,c0,c5,p4,a0,c7],0x107c0107c038d4e07c03d0107c010107c29f07c07c1eb07c1eb07c1eb),
([c8,i8,b0,c0,e7,a0,c7],0x1000000002e018c0002e0000001b8000),
([c8,G8,b0,e8,c5,a0,c7],0x1001ee0000002bc00002f000018d001ba000),
([c8,i8,b0,e8,c5,a0,c7],0x1000000002bc00002f000018d001ba000),
([c8,G7,b0,c0,e7,a0,c7],0x100001ee00002e00002e00001ce0001b800),
([c8,j4,b0,c0,e7,a0,c7],0x1000000002e00002e00001ce0001b800),
([c8,j4,b0,e8,c5,a0,c7],0x1000000002bc0018e002f00000001ba00),
([g5,c6,b0,c0,e7,a0,c7],0x1000000002e018c0002e00000018c000),
([g5,c6,b0,e8,c5,a0,c7],0x1000000002f0018e002f000000018e00),
([c8,u8,b0,d6,d0,a0,c7],0x1001ee0018d00002dd00002d000018d001cf000),
([c8,i8,b0,d6,d0,a0,c7],0x1000000002d00002d000000000),
([c8,i8,b0,c0,d8,a0,c7],0x100000000390000390000001af000),
([c9,c6,b0,c0,d4,j2,a0],0x10000000000010000000000),
([c8,j4,b0,d6,d0,a0,c7],0x1000000002d00002d000000000),
([c8,F1,b0,d6,d0,a0,c7],0x1000000002dd0019b002d00000001cf00),
([g5,c6,b0,d6,d0,a0,c7],0x1000000002d0019b002d000000019b00),
([c8,c6,b0,d6,p0,a0,c7],0x100000000002d002d00000005b00),
([c8,c6,b0,c0,a0S,a0,c7],0x100000010002e0002e00001005d05d00),
([c8,c6,b0,c0,a0U,a0,c7],0x100005001d05d02e02e02e002e0005d05005d05d05d0),
([c8,c6,b0,e8,e6,a0,c7],0x100000000002f002f00000005e00),
([c8,c6,b0,a0T,e6,a0,c7],0x100000000002f002f00000005e00),
([c8,c6,b0,E7,p0,a0,c7],0x100000000002d002d00000005b00),
([c8,j4,b0,c0,d8,a0,c7],0x1000000003900003900000001af00),
([c8,a17,b0,c0,d8,a0,c7],0x1000000003900003900000001af00),
([g5,c6,b0,c0,d8,a0,c7],0x10000000039000039000000000),
([c8,c6,b0,c0,G4,a0,c7],0x100000000000039000000000),
([c8,c6,b0,c0,a0R,a0,c7],0x1000000000039003900000006e00),
([c9,c6,b0,d3,c5,j2,a0],0x10000000000010000000000),
([c9,c6,b0,g9,d0,a0,c7],0x100000000000010010005a000202a),
([c9,c6,b0,d3,d8,a0,c7],0x10000000000001000005000202a),
([c8,c6,b0,g6,e7,a0,c7],0x10000000002e0002e0000005d000),
([c8,c6,b0,g6,a0O,a0,c7],0x10000000002e0002e0000005d000),
([c8,c6,b0,a0Q,c5,a0,c7],0x1000000100002f002f00001005e05e00),
([c8,c6,b0,a0V,c5,a0,c7],0x1001b00001d05e02f02f02f002f0005e01b005e05e05e0),
([c8,c6,b0,E5,p0,a0,c7],0x100000000002d002d00000005b00),
([c8,c6,b0,u7,d0,a0,c7],0x1001ab00005b05b02d02d02d002d0005b0005b05b05b0),
([c8,c6,b0,E9,d0,a0,c7],0x1000000005b000028002dd0000000),
([c8,c6,b0,g6,d8,a0,c7],0x100000000039000390000006e000),
([c8,c6,b0,n7,d8,a0,c7],0x1000000006e00005000000000),
([c8,c6,b0,g6,G4,a0,c7],0x1000000100039000390000006e000),
([c8,i8,b0,c5,d9,a0,c7],0x1000000003a00003a00000001b900),
([c8,j4,b0,c5,d9,a0,c7],0x1000000003a00003a0000001b9000),
([c8,a19,b0,c5,d9,a0,c7],0x1000000003a00003a00000001b900),
([g5,c6,b0,c5,d9,a0,c7],0x1000000003a00003a000000000),
([c8,c6,b0,c5,G5,a0,c7],0x10000000000003a000000000),
([c8,c6,b0,c5,a0P,a0,c7],0x100000000003a003a00000006f00),
([c9,c6,b0,d4,d9,a0,c7],0x10000000000001000005a000204e),
([c8,c6,b0,e6,d9,a0,c7],0x10000000003a0003a0000006f000),
([c8,c6,b0,n8,d9,a0,c7],0x1000000006f000028000000000),
([c8,c6,b0,e6,G5,a0,c7],0x100000010003a0003a0000006f000),
([c8,c6,b0,d0,a0,F0,c7],0x100000000000002d00000000),
([c8,c6,b0,d8,a0,o6,c7],0x100000000000003900000000),
([c8,c6,b0,d9,a0,o8,c7],0x100000000000003a00000000),
([c8,G8,e8,v2,c5,a0,c7],0x1001ee0002f0002f00002f000018d0018e000),
([c8,u8,d6,k5,d0,a0,c7],0x1001ee0002d0018d02d00002d000018d0019b000),
([c8,G7,c0,e7,v0,a0,c7],0x10002e002e001ee000002e00001ce000018c0),
([c8,c6,c0,v0,a0,F3,c7],0x1000002e02e000000002e0000000),
([c8,c6,v2,c5,a0,F4,c7],0x1000000002f02f0000002f000000),
([c8,c6,k5,d0,a0,n9,c7],0x1000000002d02d0000002d000000),
([c9,b0,c0,p3,c5,a0,c7],0x100000001001000000000103c03c07b),
([c8,b0,c0,a0N,c5,a0,c7],0x10000000000002890000000019e0),
([c8,b0,c0,a0I,c5,a0,c7],0x10000000507b0280002db00007b002db002db0),
([c9,b0,c0,c5,p4,a0,c7],0x1000010000001000000003d03d0107c),
([c8,b0,c0,c5,a0M,a0,c7],0x1000000000000288000000019d00),
([c8,b0,c0,c5,a0J,a0,c7],0x100002807c0000028002dc00007c0002dc02dc0),
([c9,b0,c0,c5,j2,a0,d1],0x1001f9019f01f90019f01f90019f019f01f90019f0001f9006819f01010),
([c8,b0,d6,j2,a0,d1,c7],0x101ae00001ae03801ae01ae01ae01c1ae001ae003801ae019938a01ae003801ae0),
([c9,b0,d6,d0,a0,d1,c7],0x1000019f1990001c02a02a0002a0002a002a001010),
([c9,b0,c0,d8,a0,d1,c7],0x1000019f0001c02a002a002a000002a001010),
([c8,b0,c0,d0,a0,E3,c7],0x100001c0001c01c000000001c01c003ee01990),
([c8,b0,c5,d0,a0,E2,c7],0x100001c0001c01c000000001c01c003ed01ad0),
([c9,b0,c5,d9,a0,d1,c7],0x1000019f0001c04e004e004e000004e001010),
([c6,b0,c0,d3,F6,c5,c7],0x100000000000000000003ea00),
([p5,b0,c0,g9,c5,a0,c7],0x1001ac0030001ac001ac1ed00000001ac00000),
([j9,b0,c0,D6,c5,a0,c7],0x10000001d05001d0007b007b000003c7b00),
([j9,b0,e3,d3,c5,a0,c7],0x1000005000010000000010000),
([a1a,b0,c0,v1,c5,a0,c7],0x1000000000000000000000),
([a1b,b0,c0,v3,c5,a0,c7],0x1000000000000000000000),
([i8,b0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([a0m,b0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([k0,b0,c0,d3,c5,a0,c7],0x1000000000000001bf0000000),
([j4,b0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([z3,b0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([c6,z2,c0,d3,c5,a0,c7],0x1000000505005a000000000000),
([c6,b0,c0,a0G,c5,a0,c7],0x10000000002000000000000),
([c6,b0,c0,a0K,c5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,a0D,c5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,a0W,c5,a0,c7],0x1000000000000000000000),
([c6,a0q,c0,d3,c5,a0,c7],0x1000000000000000000000),
([a0p,b0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d3,c5,D8,c7],0x1000000000000000000000),
([c6,b0,c0,d3,c5,g8,c7],0x1000000000000000000000),
([c6,b0,c0,d3,m6,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d3,e6,a0,c7],0x10000000000000006900001bf00),
([c6,b0,z1,d3,c5,a0,c7],0x1000000000000000000000),
([c6,b0,m5,d3,c5,a0,c7],0x1000000000000000000000),
([c6,b0,D5,d3,d0,a0,c7],0x100000000000000060010000),
([c6,b0,c0,a0l,c5,a0,c7],0x1000000000000000000000),
([j9,b0,c0,D4,c5,a0,c7],0x1000007b000000001ea00001ea0000),
([c6,b0,d3,y0,c5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,a0n,c5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,F7,c5,a0,c7],0x100000000000006900000000),
([j9,b0,c0,c5,d4,a0,c7],0x100000000000001be00000000),
([j9,b0,c0,c5,k6,a0,c7],0x1001fe07b0000000000000010000),
([i8,b0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,d4,F8,c7],0x10000000000000000003eb000),
([k0,b0,c0,c5,E1,a0,c7],0x100001b0000019a019a007c07c000003d7c000),
([k0,b0,c0,e4,d4,a0,c7],0x10001b0000000100000001b0000),
([a18,b0,c0,c5,u9,a0,c7],0x1000000000000000000000),
([a1c,b0,c0,c5,v4,a0,c7],0x1000000000000000000000),
([j4,b0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([a0v,b0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([z3,b0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([c6,z2,c0,c5,d4,a0,c7],0x100005a00000505a00000000000),
([c6,b0,c0,c5,a0H,a0,c7],0x1000000000038e00000000000),
([c6,b0,c0,c5,a0L,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,a0E,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,a0X,a0,c7],0x1000000000000000000000),
([c6,a0z,c0,c5,d4,a0,c7],0x1000000000000000000000),
([a0y,b0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,d4,D3,c7],0x1000000000000000000000),
([c6,b0,c0,c5,d4,g7,c7],0x1000000000000000000000),
([c6,b0,c0,z0,d4,a0,c7],0x1000000000000000000000),
([c6,b0,c0,m6,d4,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,a0s,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d4,p8,a0,c7],0x1000000000000000000000),
([k0,b0,c0,c5,D9,a0,c7],0x10007c0000000000001eb001eb0000),
([c6,b0,c0,c5,a0u,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,F9,a0,c7],0x10000000000000006a000000),
([k0,b0,c0,c5,k6,a0,c7],0x1001ff07c000000000000001b0000),
([z3,b0,c0,c5,k6,a0,c7],0x1003050000000000000010000),
([c6,b0,c0,c5,a0r,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,a0x,a0,c7],0x1000000000000000000000),
([c6,b0,c0,c5,G3,a0,c7],0x10000000000000000010000),
([c6,b0,c0,c5,G2,a0,c7],0x10000000000000000010000),
([c6,b0,c0,c5,k6,a0,c7],0x10000000000000000010000),
([c6,b0,c0,c5,a0Z,a0,c7],0x10000000000000000010000),
([c6,b0,c0,d4,y1,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d4,j3,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d4,u5,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d4,e6,a0,c7],0x10000000000000006a000000),
([c6,b0,E0,d4,d0,a0,c7],0x100000000000000060010000),
([k0,b0,c0,d4,d0,a0,c7],0x10000019a00000000000019a0000),
([c6,b0,c0,d4,y6,a0,c7],0x1000000000000000000000),
([c6,b0,c0,d4,j2,a0,c7],0x10000000000000000010000),
([c6,b0,c0,d4,d9,a0,c7],0x10000006006006000006001001060),
([c6,b0,c0,d4,d8,a0,c7],0x10000000000000000010000),
([c6,b0,d6,d0,k6,a0,c7],0x100189000000000000060010000),
([c6,b0,c0,d4,a0,l5,c7],0x1000000000000000000000),
([c6,b0,c0,d4,a0,o8,c7],0x1000000000000000000000),
([c6,b0,c0,e6,F9,a0,c7],0x10000000000000006a000000),
([c6,b0,c0,d8,G2,a0,c7],0x10018a00000000000000010000),
([c6,b0,d3,y2,c5,a0,c7],0x1000000000000000000000),
([c6,b0,d3,y3,c5,a0,c7],0x1000000000000000000000),
([c6,b0,d3,u6,c5,a0,c7],0x1000000000000000000000),
([c6,b0,d3,g6,c5,a0,c7],0x100000000000006900000000),
([j9,b0,d3,c5,d0,a0,c7],0x1000000001d00000000010000),
([c6,b0,m5,c5,d4,a0,c7],0x1000000000000000000000),
([c6,b0,d3,c5,y8,a0,c7],0x1000000000000000000000),
([c6,b0,d3,c5,j2,a0,c7],0x10000000000000000010000),
([c6,b0,d3,c5,d9,a0,c7],0x10000000000000000010000),
([c6,b0,d3,c5,d8,a0,c7],0x10000060000606000060001006010),
([c6,b0,d3,c5,a0,l0,c7],0x1000000000000000000000),
([c6,b0,d3,c5,a0,o6,c7],0x1000000000000000000000),
([c6,b0,d3,d4,d0,a0,c7],0x10000000000000000010000),
([c6,b0,g6,F7,c5,a0,c7],0x100000000000006900000000),
([c6,b0,g6,c5,d4,a0,c7],0x1000000000000006a00001be000),
([c6,b0,c5,d9,G3,a0,c7],0x10018b00000000000000010000),
([c6,k7,c0,D0,c5,a0,c7],0x1000000000000000000000),
([c6,D7,c0,d3,c5,a0,c7],0x1000000000000000000000),
([c6,r0,c0,d3,c5,a0,c7],0x1000000000000000000000),
([c6,D2,c0,c5,d4,a0,c7],0x1000000000000000000000),
([c6,k7,c0,c5,D1,a0,c7],0x1000000000000000000000),
([c6,r0,c0,c5,d4,a0,c7],0x1000000000000000000000),
([c6,c0,d3,a0o,c5,a0,c7],0x10000000190060060690600006900010),
([c6,c0,d3,c5,j8,a0,c7],0x100000000000000000690000),
([c6,c0,a0w,c5,d4,a0,c7],0x1001900606a000000006060006a01000),
([c6,c0,j7,c5,d4,a0,c7],0x1000000000000000006a0000),
([b0,c0,p3,d3,c5,a0,c7],0x1000029e38b07b010000010010000007b1ea00),
([b0,c0,g9,c5,a0,d1,c7],0x100004e00068010002a0002a4e0002a0000),
([b0,c0,d3,c5,a0,a0k,c7],0x10000000303c0010100010000001ea0),
([b0,e3,d3,c5,a0,d1,c7],0x100000000100002a02a010002a00002a),
([b0,c0,v1,c5,a0,d1,c7],0x100000006801003f800000000000),
([b0,c0,v3,c5,a0,d1,c7],0x100000006803100100000000000),
([b0,c0,c5,p4,d4,a0,c7],0x10029f38d07c0000100000010010007c1eb000),
([b0,c0,c5,d4,a0,a0t,c7],0x10000303d001b00000001b019a00001eb00),
([b0,c0,e4,d4,a0,d1,c7],0x10000010004e04e0000001004e0004e0),
([b0,c0,c5,u9,a0,d1,c7],0x1000068010000000003ef0000000),
([b0,c0,c5,v4,a0,d1,c7],0x100006803100000000010000000),
([b0,c0,c5,k6,a0,d1,c7],0x10000683e9010000000000002d90000),
([b0,c0,d4,d0,a0,d1,c7],0x100001000010001ad02da0001002da0000),
([b0,d3,c5,d0,a0,d1,c7],0x10000100019902d8000010001002d80000),
([c9,c6,f5,b0,c0,c5,j2,a0],0x10000001ab0000000000000001f90000000),
([c9,c6,f5,b0,d6,d0,a0,c7],0x1001ab00000000000000000002a00005f000),
([s6,c6,b0,d6,c0,c5,a0,c7],0x100000000000000000000000038e020200),
([c9,c6,b0,d6,c0,m6,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,a0B,c0,m6,a0,c7],0x10000000000000000000000000000),
([l7,c6,b0,c0,g9,c5,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,c0,F5,c5,a0,c7],0x10000000000000000000000000000),
([q8,c6,b0,c0,g9,c5,a0,c7],0x100000000000000000000000000002a),
([c9,c6,b0,c0,a0C,c5,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,d6,m5,c5,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,a0A,m5,c5,a0,c7],0x10000000000000000000000000000),
([c9,c6,b0,c0,u7,c5,a0,c7],0x10000000000000000000000000000),
([l7,c6,k7,d6,c0,c5,a0,c7],0x10000000000000000000000000000),
([c8,c6,b0,c0,c5,G6,a0,c7],0x100000000001ab000000000000000000),
([c8,c6,b0,d6,d0,a0,i6,c7],0x100000000000005b000000000000000),
([c9,c6,r0,d6,c0,c5,a0,c7],0x10000000000000000000000000000),
([c6,a0F,b0,c0,g9,c5,a0,c7],0x1000000000200000500000000000000),
([c6,f5,b0,c0,g9,c5,a0,c7],0x10000000005f0000000001db001000000002a),
([c6,b0,r5,d6,c0,c5,a0,c7],0x10000000000000000000000000000),
([c6,b0,k7,c0,g9,c5,a0,c7],0x100000000020000000000000000000),
([c6,b0,r5,c0,c5,d0,a0,c7],0x10000000000000000000000000000),
([c6,b0,c0,G1,g9,c5,a0,c7],0x100000000000005f00000000000002a00),
([c6,b0,c0,g9,G0,c5,a0,c7],0x100000000000005f00000005000001000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D6 : List StD := ([
([c9,b0,d6,j2,a0,d1],0x1001ec019f01ec01ec01c01ec0019f01ec01ec0038a01ec0),
([j9,b0,c0,F6,c5,c7],0x1000000001ea000007b00),
([k0,b0,c0,c5,F8,c7],0x100000000001eb007c000),
([p5,b0,g9,d0,a0,c7],0x1003e80005f000005f01ac05f000),
([j9,b0,d3,d8,a0,c7],0x100000500000001000),
([k0,b0,d4,d9,a0,c7],0x1000001b00000001b000),
([b0,c0,G9,c5,a0,c7],0x1004e002a0002a002a4e000000),
([b0,e3,p3,c5,a0,c7],0x1000000002a0102a000002a),
([b0,c0,a1h,c5,a0,c7],0x1000000000000000),
([b0,c0,e4,p4,a0,c7],0x1000004e04e0000100004e0),
([b0,c0,c5,a1g,a0,c7],0x1000000000000000),
([b0,c0,c5,a1d,a0,c7],0x1000000000000000),
([b0,c0,p4,d0,a0,c7],0x1001000003df000100000),
([b0,p3,c5,d0,a0,c7],0x1001003de000000100000),
([b0,g9,d0,a0,d1,c7],0x1000019f0000100002a000),
([b0,d3,d8,a0,d1,c7],0x100000000100002a000),
([b0,d4,d9,a0,d1,c7],0x100000000100004e000),
([c9,c6,b0,c0,c5,G6,a0],0x10000001ab000000000000000),
([c9,c6,b0,u7,d0,a0,c7],0x1001ab000000000000000005f00),
([c6,b0,r5,c0,c5,j2,a0],0x10000001ab000000000000000),
([c6,b0,r5,d6,d0,a0,c7],0x1001ab000000005f00000000000),
([c6,b0,c0,g9,H0,c5,c7],0x1000000005f0000000000000),
([p5,b0,c0,G1,c5,a0,c7],0x10000000005f000000002cf002a00),
([c6,b0,c0,g9,m6,a0,c7],0x1000000000000000000000),
([c6,b0,g9,m5,c5,a0,c7],0x1000000000000000000000),
([p5,b0,c0,G0,c5,a0,c7],0x10000000005f000000000000),
([c6,b0,c0,a1e,c5,a0,c7],0x10000000005f000000000000),
([c6,k7,c0,F5,c5,a0,c7],0x1000000000000000000000),
([c6,r0,c0,g9,c5,a0,c7],0x1000000000000000000000),
([c6,c0,g9,H1,c5,a0,c7],0x100000000000005f00000000),
([b0,c0,g9,c5,a0,a1f,c7],0x1000000002a02cf000005f0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D5 : List StD := ([
([b0,G9,d0,a0,c7],0x1003dd002a000000),
([b0,p3,d8,a0,c7],0x10000000000),
([b0,p4,d9,a0,c7],0x10000000000),
([p5,b0,c0,H0,c5,c7],0x1000005f0000000000),
([p5,c0,H1,c5,a0,c7],0x10000000005f0002cf000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
def b20_D4 : List StD := []
theorem b20_I4 : LevelN false b20_T 4 b20_D4 := by intro s h; cases h
theorem b20_C5x0:lv false b20_T b20_t 4 b20_D4 b20_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I5 : LevelN false b20_T 5 b20_D5 := levelStep b20_B b20_W b20_I4 (chunks 24 b20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C5x0
  ))
theorem b20_C6x0:lv false b20_T b20_t 5 b20_D5 b20_D6 0:=lF (by decide +kernel)
theorem b20_C6x1:lv false b20_T b20_t 5 b20_D5 b20_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I6 : LevelN false b20_T 6 b20_D6 := levelStep b20_B b20_W b20_I5 (chunks 24 b20_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C6x0
  · exact b20_C6x1
  ))
theorem b20_C7x0:lv false b20_T b20_t 6 b20_D6 b20_D7 0:=lF (by decide +kernel)
theorem b20_C7x1:lv false b20_T b20_t 6 b20_D6 b20_D7 1:=lF (by decide +kernel)
theorem b20_C7x2:lv false b20_T b20_t 6 b20_D6 b20_D7 2:=lF (by decide +kernel)
theorem b20_C7x3:lv false b20_T b20_t 6 b20_D6 b20_D7 3:=lF (by decide +kernel)
theorem b20_C7x4:lv false b20_T b20_t 6 b20_D6 b20_D7 4:=lF (by decide +kernel)
theorem b20_C7x5:lv false b20_T b20_t 6 b20_D6 b20_D7 5:=lF (by decide +kernel)
theorem b20_C7x6:lv false b20_T b20_t 6 b20_D6 b20_D7 6:=lF (by decide +kernel)
theorem b20_C7x7:lv false b20_T b20_t 6 b20_D6 b20_D7 7:=lF (by decide +kernel)
theorem b20_C7x8:lv false b20_T b20_t 6 b20_D6 b20_D7 8:=lF (by decide +kernel)
theorem b20_C7x9:lv false b20_T b20_t 6 b20_D6 b20_D7 9:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I7 : LevelN false b20_T 7 b20_D7 := levelStep b20_B b20_W b20_I6 (chunks 24 b20_D7 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C7x0
  · exact b20_C7x1
  · exact b20_C7x2
  · exact b20_C7x3
  · exact b20_C7x4
  · exact b20_C7x5
  · exact b20_C7x6
  · exact b20_C7x7
  · exact b20_C7x8
  · exact b20_C7x9
  ))
theorem b20_C8x0:lv false b20_T b20_t 7 b20_D7 b20_D8 0:=lF (by decide +kernel)
theorem b20_C8x1:lv false b20_T b20_t 7 b20_D7 b20_D8 1:=lF (by decide +kernel)
theorem b20_C8x2:lv false b20_T b20_t 7 b20_D7 b20_D8 2:=lF (by decide +kernel)
theorem b20_C8x3:lv false b20_T b20_t 7 b20_D7 b20_D8 3:=lF (by decide +kernel)
theorem b20_C8x4:lv false b20_T b20_t 7 b20_D7 b20_D8 4:=lF (by decide +kernel)
theorem b20_C8x5:lv false b20_T b20_t 7 b20_D7 b20_D8 5:=lF (by decide +kernel)
theorem b20_C8x6:lv false b20_T b20_t 7 b20_D7 b20_D8 6:=lF (by decide +kernel)
theorem b20_C8x7:lv false b20_T b20_t 7 b20_D7 b20_D8 7:=lF (by decide +kernel)
theorem b20_C8x8:lv false b20_T b20_t 7 b20_D7 b20_D8 8:=lF (by decide +kernel)
theorem b20_C8x9:lv false b20_T b20_t 7 b20_D7 b20_D8 9:=lF (by decide +kernel)
theorem b20_C8x10:lv false b20_T b20_t 7 b20_D7 b20_D8 10:=lF (by decide +kernel)
theorem b20_C8x11:lv false b20_T b20_t 7 b20_D7 b20_D8 11:=lF (by decide +kernel)
theorem b20_C8x12:lv false b20_T b20_t 7 b20_D7 b20_D8 12:=lF (by decide +kernel)
theorem b20_C8x13:lv false b20_T b20_t 7 b20_D7 b20_D8 13:=lF (by decide +kernel)
theorem b20_C8x14:lv false b20_T b20_t 7 b20_D7 b20_D8 14:=lF (by decide +kernel)
theorem b20_C8x15:lv false b20_T b20_t 7 b20_D7 b20_D8 15:=lF (by decide +kernel)
theorem b20_C8x16:lv false b20_T b20_t 7 b20_D7 b20_D8 16:=lF (by decide +kernel)
theorem b20_C8x17:lv false b20_T b20_t 7 b20_D7 b20_D8 17:=lF (by decide +kernel)
theorem b20_C8x18:lv false b20_T b20_t 7 b20_D7 b20_D8 18:=lF (by decide +kernel)
theorem b20_C8x19:lv false b20_T b20_t 7 b20_D7 b20_D8 19:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I8 : LevelN false b20_T 8 b20_D8 := levelStep b20_B b20_W b20_I7 (chunks 24 b20_D8 20 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C8x0
  · exact b20_C8x1
  · exact b20_C8x2
  · exact b20_C8x3
  · exact b20_C8x4
  · exact b20_C8x5
  · exact b20_C8x6
  · exact b20_C8x7
  · exact b20_C8x8
  · exact b20_C8x9
  · exact b20_C8x10
  · exact b20_C8x11
  · exact b20_C8x12
  · exact b20_C8x13
  · exact b20_C8x14
  · exact b20_C8x15
  · exact b20_C8x16
  · exact b20_C8x17
  · exact b20_C8x18
  · exact b20_C8x19
  ))
theorem b20_C9x0:lv false b20_T b20_t 8 b20_D8 b20_D9 0:=lF (by decide +kernel)
theorem b20_C9x1:lv false b20_T b20_t 8 b20_D8 b20_D9 1:=lF (by decide +kernel)
theorem b20_C9x2:lv false b20_T b20_t 8 b20_D8 b20_D9 2:=lF (by decide +kernel)
theorem b20_C9x3:lv false b20_T b20_t 8 b20_D8 b20_D9 3:=lF (by decide +kernel)
theorem b20_C9x4:lv false b20_T b20_t 8 b20_D8 b20_D9 4:=lF (by decide +kernel)
theorem b20_C9x5:lv false b20_T b20_t 8 b20_D8 b20_D9 5:=lF (by decide +kernel)
theorem b20_C9x6:lv false b20_T b20_t 8 b20_D8 b20_D9 6:=lF (by decide +kernel)
theorem b20_C9x7:lv false b20_T b20_t 8 b20_D8 b20_D9 7:=lF (by decide +kernel)
theorem b20_C9x8:lv false b20_T b20_t 8 b20_D8 b20_D9 8:=lF (by decide +kernel)
theorem b20_C9x9:lv false b20_T b20_t 8 b20_D8 b20_D9 9:=lF (by decide +kernel)
theorem b20_C9x10:lv false b20_T b20_t 8 b20_D8 b20_D9 10:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I9 : LevelN false b20_T 9 b20_D9 := levelStep b20_B b20_W b20_I8 (chunks 24 b20_D9 11 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C9x0
  · exact b20_C9x1
  · exact b20_C9x2
  · exact b20_C9x3
  · exact b20_C9x4
  · exact b20_C9x5
  · exact b20_C9x6
  · exact b20_C9x7
  · exact b20_C9x8
  · exact b20_C9x9
  · exact b20_C9x10
  ))
theorem b20_C10x0:lv false b20_T b20_t 9 b20_D9 b20_D10 0:=lF (by decide +kernel)
theorem b20_C10x1:lv false b20_T b20_t 9 b20_D9 b20_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I10 : LevelN false b20_T 10 b20_D10 := levelStep b20_B b20_W b20_I9 (chunks 24 b20_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C10x0
  · exact b20_C10x1
  ))
theorem b20_C11x0:lv false b20_T b20_t 10 b20_D10 b20_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I11 : LevelN false b20_T 11 b20_D11 := levelStep b20_B b20_W b20_I10 (chunks 24 b20_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C11x0
  ))
theorem b20_L : LowN false b20_R b20_T 12 := lowSearch b20_B b20_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b20_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b20_T
theorem graph_proper : proper graph := (baseOK_ok b20_B).prop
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
  have b := baseOK_ok b20_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b20_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b20_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366524797648549312183420313403392 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [16, 17]⟩]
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
  exact excludes b20_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b11_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_105311__k12

theorem PEqualNP.Outside.V_meta_105311__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797648549312183420313403392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797648549312183420313403392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_105311__k12.wg, 18⟩, PEqualNP.Outside.V_meta_105311__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_105311__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_105311__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
