import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109568__k12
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
  bif Nat.blt i 312 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 313 then (match t.seps[i-312]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 352 then (match t.kws[i-313]? with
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
  | i::l,c => bif Nat.blt i 312 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 313 then (match t.seps[i-312]? with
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
    cases h1 : Nat.blt i 312
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 313
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-312]? with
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
      cases h1 : Nat.blt i 312
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 313
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 352
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-313]? with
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
          cases hg : t.seps[i-312]? with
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
    (fun i _ ih c => bi (Nat.blt i 312)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 313)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 312))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 312)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 313)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 312))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 312 = i - 312 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-312]? <;> rfl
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
  bi (Nat.blt i 352) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 352
  · have g : ¬ i < 352 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 312 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 313 = false := by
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
def b0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c6:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def f9:=oA b0 a0
def m0:=oO b0 a0
def m6:=oD b0 a0
def m5:=oD a0 b0
def g0:=oA c5 a0
def k9:=oO c5 a0
def m8:=oD c5 a0
def m7:=oD a0 c5
def g4:=oA c5 b0
def n5:=oO c5 b0
def s0:=oD c5 b0
def r9:=oD b0 c5
def h7:=oA c0 a0
def m9:=oO c0 a0
def n4:=oD c0 a0
def n0:=oD a0 c0
def h8:=oA c0 b0
def s1:=oO c0 b0
def n7:=oD c0 b0
def n6:=oD b0 c0
def d1:=oA c0 c5
def h9:=oO c0 c5
def f3:=oD c0 c5
def f2:=oD c5 c0
def n9:=oD c6 a0
def d5:=oA c6 c5
def o5:=oD c6 c5
def d4:=oA c6 c0
def B6:=oO c6 c0
def j8:=oD c6 c0
def q0:=oD c0 c6
def o0:=oD c7 a0
def d3:=oA c7 c5
def o6:=oD c7 c5
def d2:=oA c7 c0
def o8:=oD c7 c0
def c9:=oA c7 c6
def C0:=oO c7 c6
def d7:=oA c8 c5
def d8:=oA c8 c0
def d6:=oA c8 c6
def d0:=oA c8 c7
def q1:=oA f9 c5
def q2:=oD c5 f9
def q3:=oA f9 c0
def q4:=oD c0 f9
def v8:=oD m0 f9
def s4:=oO m6 c5
def s5:=oD c5 m6
def s2:=oO m5 c5
def s3:=oD c5 m5
def q5:=oD b0 g0
def q6:=oA g0 c0
def q7:=oD c0 g0
def u3:=oO g0 m5
def o9:=oA k9 b0
def w0:=oD k9 c0
def u4:=oD k9 m6
def v9:=oD k9 g0
def s8:=oO m8 b0
def s9:=oD b0 m8
def u2:=oD m0 m8
def s6:=oO m7 b0
def s7:=oD b0 m7
def u5:=oO m7 f9
def q8:=oO m7 m5
def q9:=oA g4 c0
def r0:=oD c0 g4
def t0:=oO h7 b0
def l4:=oD b0 h7
def t7:=oO h7 c5
def l5:=oD c5 h7
def u8:=oO h7 f9
def v4:=oO h7 g0
def l0:=oA m9 b0
def t8:=oD m9 b0
def t9:=oA m9 c5
def n8:=oD m9 c5
def u6:=oA m9 m0
def v2:=oA m9 k9
def w9:=oA m9 g4
def u9:=oO n4 m6
def v5:=oO n4 m8
def l6:=oO n0 m5
def l8:=oO n0 m7
def u7:=oO h8 c5
def l7:=oD c5 h8
def w8:=oA h8 k9
def v6:=oO h8 g4
def g5:=oO h8 r9
def v0:=oA s1 c5
def v1:=oD s1 c5
def v3:=oA s1 n5
def v7:=oO n7 s0
def g6:=oO n6 g4
def l9:=oO n6 r9
def d9:=oA d1 c6
def C3:=oO d1 c6
def e4:=oA d1 c7
def f8:=oA d1 c8
def j9:=oA h9 c6
def k0:=oA h9 c7
def k1:=oD c6 f3
def j3:=oD c7 f3
def j1:=oD c6 f2
def j2:=oD c7 f2
def w1:=oO n9 c5
def w2:=oO n9 c0
def i0:=oD c0 d5
def e3:=oA d5 c7
def f4:=oD c7 d5
def g8:=oA d5 c8
def B9:=oO d5 d1
def y4:=oO d5 f3
def p3:=oA o5 c7
def w5:=oD c7 o5
def B7:=oD b0 d4
def g7:=oD c5 d4
def e0:=oA d4 c7
def f6:=oD c7 d4
def g9:=oA d4 c8
def x8:=oO d4 f2
def B8:=oA B6 b0
def p4:=oA j8 c7
def w7:=oD c7 j8
def w3:=oO o0 c5
def w4:=oO o0 c0
def i3:=oD c0 d3
def C4:=oO d3 c6
def f5:=oD c6 d3
def e8:=oA d3 c8
def y5:=oO d3 f3
def C1:=oO d3 d5
def z2:=oO d3 o5
def p5:=oA d3 d4
def k5:=oO d3 d4
def z6:=oD d3 d4
def z3:=oD d4 d3
def w6:=oD c6 o6
def z0:=oO o6 d5
def i4:=oD c5 d2
def C6:=oO d2 c6
def f7:=oD c6 d2
def e9:=oA d2 c8
def x9:=oO d2 f2
def k4:=oO d2 d5
def y7:=oD d2 d5
def z1:=oD d5 d2
def C2:=oO d2 d4
def A1:=oO d2 j8
def p0:=oD c6 o8
def A0:=oO o8 d4
def k2:=oO c9 c5
def e6:=oD c5 c9
def j4:=oO c9 c0
def e7:=oD c0 c9
def e5:=oA c9 c8
def p6:=oD d1 c9
def p7:=oA c9 h9
def x4:=oD h9 c9
def y6:=oO c9 f3
def y1:=oD c9 f3
def y0:=oO c9 f2
def x5:=oD c9 f2
def C5:=oO d7 c6
def C8:=oA d7 d4
def D1:=oA d7 d2
def D2:=oA d7 c9
def C7:=oO d8 c6
def D5:=oA d8 c9
def j7:=oO d0 c6
def r5:=oD c0 q1
def r6:=oO q2 f2
def r7:=oO q5 n6
def r8:=oO q8 n0
def x2:=oD c7 d9
def C9:=oA C3 c7
def D0:=oA C3 c8
def x3:=oD c6 e4
def z5:=oO e4 q0
def p8:=oD c7 j9
def p9:=oD c6 k0
def y2:=oD c7 k1
def y3:=oD c6 j3
def y8:=oD j3 q0
def x6:=oD c7 j1
def x7:=oD c6 j2
def i7:=oD b0 e3
def k3:=oO e3 c0
def i5:=oD c0 e3
def j6:=oO e3 d1
def B0:=oO e3 f3
def A7:=oO e3 f2
def z4:=oO e3 j8
def B5:=oD g5 e3
def y9:=oD c0 f4
def A6:=oO p3 f3
def z8:=oD c7 g7
def i8:=oD b0 e0
def k6:=oO e0 c5
def i6:=oD c5 e0
def k8:=oO e0 d1
def A5:=oO e0 f3
def B1:=oO e0 f2
def A2:=oO e0 o5
def B3:=oD g6 e0
def z9:=oD c5 f6
def A4:=oO p4 f2
def D3:=oA C4 c8
def E0:=oO e8 c6
def i9:=oO e8 d5
def D4:=oO e8 c9
def A8:=oD b0 p5
def D6:=oA C6 c8
def A3:=oD c5 f7
def E1:=oO e9 c6
def j0:=oO e9 d4
def D7:=oO e9 c9
def k7:=oA k2 b0
def B2:=oD k2 e3
def j5:=oA j4 b0
def B4:=oD j4 e0
def D8:=oO e5 c5
def D9:=oO e5 c0
def A9:=oD b0 p7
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
([a0,b0,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xe880e880e880e880e880e880e880e880
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0xcccc,4,[0, 2, 3]) := mkSlice (w:=2) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S3 : SliceN true b1_R b1_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xaaaa,4,[1, 2, 3]),(0xcccc,4,[0, 2, 3]),(0xf0f0,4,[0, 1, 3]),(0xff00,4,[0, 1, 2])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,b1_S3,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x68006800680068006800680068006800000000000000000000000000000000006080608060806080608060806080608000000000000000000000000000000000488048804880488048804880488048800000000000000000000000000000000028802880288028802880288028802880))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,3,352]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([a0,b0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([f9,a0,b0,c5,c0],0x10000000000),
([g0,a0,b0,c5,c0],0x10000000000),
([h7,a0,b0,c5,c0],0x10000000000),
([a0,g4,b0,c5,c0],0x10000000000),
([a0,h8,b0,c5,c0],0x10000000000),
([a0,b0,d1,c5,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([h7,a0,h8,b0,c5],0x10000000000),
([h7,a0,b0,d1,c5],0x10000000000),
([a0,h8,b0,d1,c5],0x10000000000),
([g0,a0,g4,b0,c0],0x10000000000),
([g0,a0,b0,d1,c0],0x10000000000),
([a0,g4,b0,d1,c0],0x10000000000),
([f9,a0,g4,c5,c0],0x10000000000),
([f9,a0,h8,c5,c0],0x10000000000),
([a0,g4,h8,c5,c0],0x10000000000),
([f9,g0,b0,c5,c0],0x10000000000),
([f9,h7,b0,c5,c0],0x10000000000),
([g0,h7,b0,c5,c0],0x10000000000),
([l8,a0,b0,c5,c0],0x10000000000),
([l9,a0,b0,c5,c0],0x10000000000),
([l6,a0,b0,c5,c0],0x10000000000),
([q8,a0,b0,c5,c0],0x10000000000),
([l7,a0,b0,c5,c0],0x10000000000),
([r0,a0,b0,c5,c0],0x10000000000),
([l4,a0,b0,c5,c0],0x10000000000),
([q5,a0,b0,c5,c0],0x10000000000),
([l5,a0,b0,c5,c0],0x10000000000),
([q7,a0,b0,c5,c0],0x10000000000),
([q2,a0,b0,c5,c0],0x10000000000),
([q4,a0,b0,c5,c0],0x10000000000),
([q1,a0,b0,c5,c0],0x10000000000),
([q3,a0,b0,c5,c0],0x10000000000),
([q6,a0,b0,c5,c0],0x10000000000),
([a0,q9,b0,c5,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([a0,g4,h8,d1],0x1000000),
([g0,h7,b0,d1],0x1000000),
([f9,h7,h8,c5],0x1000000),
([r5,a0,b0,c5],0x1000000),
([f9,g0,g4,c0],0x1000000),
([r6,a0,b0,c0],0x1000000),
([r7,a0,c5,c0],0x1000000),
([r8,b0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
theorem b1_C4x1:lv true b1_T b1_t 3 b1_D3 b1_D4 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
theorem b1_C5x0:lv true b1_T b1_t 4 b1_D4 b1_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 24 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_C6x0:lv true b1_T b1_t 5 b1_D5 b1_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 24 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfc808000fc808000fc808000fc808000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,7,[1, 2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7c8000007c8000007c8000007c800000000000000000000000000000000000007c0080007c0080007c0080007c0080000000000000000000000000000000000034808000348080003480800034808000000000000000000000000000000000000c8080000c8080000c8080000c8080000000000000000000000000000000000004808000048080000480800004808000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D7 : List StD := ([
([a0,b0,c5,c0,c6],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D6 : List StD := []
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := by intro s h; cases h
theorem b2_C7x0:lv true b2_T b2_t 6 b2_D6 b2_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 24 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xfec0c000fec0c000fec0c000fec0c000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
def b3_Z : List SliceD := [(0x55555555,7,[1, 2, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ec000003ec000003ec000003ec00000000000000000000000000000000000003e00c0003e00c0003e00c0003e00c0000000000000000000000000000000000012c0c00012c0c00012c0c00012c0c0000000000000000000000000000000000004c0c00004c0c00004c0c00004c0c0000000000000000000000000000000000002404000024040000240400002404000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D7 : List StD := ([
([a0,b0,c5,c0,c6],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D6 : List StD := []
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := by intro s h; cases h
theorem b3_C7x0:lv true b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  ))
theorem b3_L : LowN true b3_R b3_T 8 := lowSearch b3_B b3_I7 (by decide +kernel)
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
([a0,b0,c5,c0],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,7),(0,6)],0x5e805e805e805e805e805e805e805e8000000000000000000000000000000000be80be80be80be80be80be80be80be80000000000000000000000000000000007e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [352]
def b5_P : List Nat := []
noncomputable def b5_D5 : List StD := ([
([a0,b0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([n0,a0,b0,c5,c0],0x10000000000),
([n6,a0,b0,c5,c0],0x10000000000),
([f2,a0,b0,c5,c0],0x10000000000),
([m7,a0,b0,c5,c0],0x10000000000),
([r9,a0,b0,c5,c0],0x10000000000),
([f3,a0,b0,c5,c0],0x10000000000),
([m5,a0,b0,c5,c0],0x10000000000),
([s0,a0,b0,c5,c0],0x10000000000),
([n7,a0,b0,c5,c0],0x10000000000),
([m6,a0,b0,c5,c0],0x10000000000),
([m8,a0,b0,c5,c0],0x10000000000),
([n4,a0,b0,c5,c0],0x10000000000),
([f9,a0,b0,c5,c0],0x10000000000),
([g0,a0,b0,c5,c0],0x10000000000),
([h7,a0,b0,c5,c0],0x10000000000),
([a0,g4,b0,c5,c0],0x10000000000),
([a0,h8,b0,c5,c0],0x10000000000),
([a0,b0,m0,c5,c0],0x10000000000),
([a0,b0,d1,c5,c0],0x10000000000),
([a0,b0,c5,k9,c0],0x10000000000),
([a0,b0,c5,n5,c0],0x10000000000),
([a0,b0,c5,c0,m9],0x10000000000),
([a0,b0,c5,c0,s1],0x10000000000),
([a0,b0,c5,c0,h9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([f2,f3,a0,b0],0x1000000),
([n6,n7,a0,c5],0x1000000),
([n0,n4,b0,c5],0x1000000),
([m7,m8,b0,c0],0x1000000),
([n8,a0,b0,c0],0x1000000),
([v1,a0,b0,c0],0x1000000),
([l7,a0,b0,c0],0x1000000),
([l5,a0,b0,c0],0x1000000),
([a0,s5,b0,c0],0x1000000),
([a0,b0,s3,c0],0x1000000),
([a0,b0,t9,c0],0x1000000),
([a0,b0,v0,c0],0x1000000),
([m5,m6,c5,c0],0x1000000),
([l9,a0,c5,c0],0x1000000),
([t8,a0,c5,c0],0x1000000),
([v7,a0,c5,c0],0x1000000),
([l4,a0,c5,c0],0x1000000),
([s9,a0,c5,c0],0x1000000),
([a0,s7,c5,c0],0x1000000),
([a0,l0,c5,c0],0x1000000),
([a0,v6,c5,c0],0x1000000),
([l8,b0,c5,c0],0x1000000),
([l6,b0,c5,c0],0x1000000),
([u9,b0,c5,c0],0x1000000),
([v5,b0,c5,c0],0x1000000),
([u5,b0,c5,c0],0x1000000),
([u3,b0,c5,c0],0x1000000),
([u8,b0,c5,c0],0x1000000),
([v4,b0,c5,c0],0x1000000),
([u2,b0,c5,c0],0x1000000),
([u4,b0,c5,c0],0x1000000),
([a0,s6,c5,c0],0x1000000),
([a0,s8,c5,c0],0x1000000),
([b0,u6,c5,c0],0x1000000),
([a0,t0,c5,c0],0x1000000),
([f9,m0,c5,c0],0x1000000),
([a0,b0,s2,c0],0x1000000),
([a0,b0,s4,c0],0x1000000),
([b0,c5,v2,c0],0x1000000),
([a0,b0,t7,c0],0x1000000),
([g0,b0,k9,c0],0x1000000),
([a0,c5,v3,c0],0x1000000),
([a0,b0,u7,c0],0x1000000),
([a0,g4,n5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D2 : List StD := ([
([v9,b0,c0],0x1000),
([v8,c5,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D1 : List StD := []
theorem b5_I1 : LevelN true b5_T 1 b5_D1 := by intro s h; cases h
theorem b5_C2x0:lv true b5_T b5_t 1 b5_D1 b5_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := levelStep b5_B b5_W b5_I1 (chunks 24 b5_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C2x0
  ))
theorem b5_C3x0:lv true b5_T b5_t 2 b5_D2 b5_D3 0:=lF (by decide +kernel)
theorem b5_C3x1:lv true b5_T b5_t 2 b5_D2 b5_D3 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 24 b5_D3 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  · exact b5_C3x1
  ))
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
theorem b5_L : LowN true b5_R b5_T 6 := lowSearch b5_B b5_I5 (by decide +kernel)
def b6_T : Nat := 0xfff8c000c0000000fff8c000c0000000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,50,51),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,14,46)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b6_B b2_B b2_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S3 : SliceN true b6_R b6_T (0xaa00aa00aa00aa00,5,[1, 2, 4, 5]) := mkSlice (w:=9) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S4 : SliceN true b6_R b6_T (0xaaaa0000aaaa0000,6,[1, 2, 3, 5]) := mkSlice (w:=17) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S5 : SliceN true b6_R b6_T (0xaaaaaaaa00000000,6,[1, 2, 3, 4]) := mkSlice (w:=33) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S6 : SliceN true b6_R b6_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b6_B b0_B b0_L (by decide +kernel)
theorem b6_S7 : SliceN true b6_R b6_T (0x4400440044004400,4,[2, 4, 5]) := mkSlice (w:=10) b6_B b0_B b0_L (by decide +kernel)
theorem b6_S8 : SliceN true b6_R b6_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) b6_B b0_B b0_L (by decide +kernel)
def b6_Z : List SliceD := [(0x5555555555555555,8,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0xaa00aa00aa00aa00,5,[1, 2, 4, 5]),(0xaaaa0000aaaa0000,6,[1, 2, 3, 5]),(0xaaaaaaaa00000000,6,[1, 2, 3, 4]),(0x4040404040404040,4,[3, 4, 5]),(0x4400440044004400,4,[2, 4, 5]),(0x5000500050005000,4,[1, 4, 5])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,b6_S5,b6_S6,b6_S7,b6_S8,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(8,[]),(4,[]),(3,[]),(5,[]),(6,[]),(7,[]),(0,[]),(4,[(0,1,3)]),(4,[(0,2,3)]),(4,[(0,1,2)]),(5,[(0,1,3)]),(1,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(3,0,3)]),(1,[(3,0,4)]),(1,[(0,1,2)]),(5,[(0,1,2)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(4,[(2,1,2)]),(5,[(2,1,2)]),(4,[(3,1,2)]),(5,[(3,1,2)]),(0,[(0,1,3)]),(1,[(0,1,3)]),(0,[(0,1,4)]),(1,[(0,1,4)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(5,[(0,2,3)]),(0,[(0,2,4)]),(1,[(0,2,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(1,[(3,0,3),(0,1,2)]),(1,[(3,0,4),(0,1,2)]),(1,[(0,1,2),(0,3,5)]),(1,[(0,1,2),(0,4,5)]),(4,[(0,1,2),(1,1,2)]),(5,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(0,1,3)]),(1,[(0,1,2),(0,1,4)]),(1,[(0,1,2),(0,2,3)]),(1,[(0,1,2),(0,2,4)]),(4,[(2,1,2),(2,0,4)]),(5,[(2,1,2),(2,0,4)]),(4,[(3,1,2),(2,0,4)]),(5,[(3,1,2),(2,0,4)]),(1,[(0,1,3),(2,2,5)]),(5,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(0,4,5)]),(1,[(0,1,3),(0,4,5)]),(0,[(0,1,3),(2,4,5)]),(1,[(0,1,3),(2,4,5)]),(4,[(3,1,3)]),(0,[(0,1,3),(0,1,4)]),(1,[(0,1,3),(0,1,4)]),(0,[(0,1,3),(0,3,4)]),(1,[(0,1,3),(0,3,4)]),(1,[(0,1,4),(2,2,5)]),(4,[(0,1,3),(2,2,4)]),(0,[(0,1,4),(0,3,5)]),(0,[(0,1,4),(2,3,5)]),(1,[(0,1,4),(2,3,5)]),(5,[(3,1,3)]),(0,[(0,1,4),(0,3,4)]),(1,[(0,1,4),(0,3,4)]),(1,[(0,2,3),(2,1,5)]),(5,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(2,4,5)]),(1,[(0,2,3),(2,4,5)]),(4,[(3,2,3)]),(0,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(0,2,4)]),(0,[(0,2,3),(0,3,4)]),(1,[(0,2,3),(0,3,4)]),(1,[(0,2,4),(2,1,5)]),(4,[(0,2,3),(2,1,4)]),(0,[(0,2,4),(0,3,5)]),(0,[(0,2,4),(2,3,5)]),(1,[(0,2,4),(2,3,5)]),(5,[(3,2,3)]),(0,[(0,2,4),(0,3,4)]),(1,[(0,2,4),(0,3,4)]),(0,[(0,3,4),(0,1,5)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(0,[(0,3,4),(2,1,5)]),(1,[(0,3,4),(2,1,5)]),(5,[(2,1,3)]),(0,[(0,3,4),(0,2,5)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(0,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(2,2,5)]),(5,[(2,2,3)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(4,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(0,4,5),(2,0,6)]),(0,[(0,1,3),(0,4,5),(2,2,6)]),(1,[(0,1,3),(0,4,5),(2,2,6)]),(0,[(0,1,3),(0,1,4),(0,3,4)]),(1,[(0,1,3),(0,1,4),(0,3,4)]),(0,[(0,1,4),(0,3,5),(2,0,6)]),(0,[(0,1,4),(0,3,5),(2,2,6)]),(4,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(0,4,5),(2,0,6)]),(0,[(0,2,3),(0,4,5),(2,1,6)]),(1,[(0,2,3),(0,4,5),(2,1,6)]),(0,[(0,2,3),(0,2,4),(0,3,4)]),(1,[(0,2,3),(0,2,4),(0,3,4)]),(0,[(0,2,4),(0,3,5),(2,0,6)]),(0,[(0,2,4),(0,3,5),(2,1,6)]),(0,[(0,3,4),(0,1,5),(2,0,6)]),(4,[(0,1,3),(1,2,4)]),(0,[(0,3,4),(0,1,5),(2,2,6)]),(4,[(1,1,3),(0,0,4)]),(4,[(1,1,3),(0,2,4)]),(4,[(1,1,3),(3,2,4)]),(4,[(2,1,3),(3,1,3)]),(0,[(0,3,4),(0,2,5),(2,0,6)]),(4,[(0,2,3),(1,1,4)]),(0,[(0,3,4),(0,2,5),(2,1,6)]),(4,[(1,2,3),(0,0,4)]),(4,[(1,2,3),(0,1,4)]),(4,[(1,2,3),(3,1,4)])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,28),(0,24),(0,12)],0x73f8c000c000000073f8c000c000000000000000000000000000000000000000ff38c000c0000000ff38c000c000000000000000000000000000000000000000f3f8c000c0000000f3f8c000c0000000000000000000000000000000000000003ff8c000000000003ff8c00000000000000000000000000000000000000000003ff80000c00000003ff80000c0000000000000000000000000000000000000000738c000c00000000738c000c0000000000000000000000000000000000000000070c000c00000000070c000c0000000000000000000000000000000000000000018c000c00000000018c000c00000000000000000000000000000000000000000084000400000000008400040000000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,352]
def b6_P : List Nat := [18,31,34,81,62,35,104,112,23,21,24,22,90,96,12,105,108,113,116,54,64,71,76,78,83,106,114,52,57,59,67,73,86,91,97,25,27,29,32,51,70,17,26,28,30,33,100,101,102,103,40,46,48,19,50,60,61,68,69,74,75,79,80,87,15,16,41,47,49,107,109,115,117,36,37,20,53,55,56,58,65,72,77,84,92,98,13,14,110,111,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,38,39,42,43,44,45,63,66,82,85,88,89,93,94,95,99]
noncomputable def b6_D9 : List StD := ([
([a0,b0,c5,c0,c6,c7],0x100000001f01f01f01f000001f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D8 : List StD := ([
([n9,b0,c5,c0,c6,c7],0x1000000000189018900000189),
([o0,b0,c5,c0,c6,c7],0x100000000018a018a0000018a),
([b0,c5,k9,c0,c6,c7],0x100000000000001af01af0),
([b0,c5,c0,m9,c6,c7],0x100000000000001b8001b8),
([f2,a0,b0,c5,c0,c6,c7],0x101a1c00000000000000000001f0),
([j8,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([o8,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([f3,a0,b0,c5,c0,c6,c7],0x10191b00000000000000000001f0),
([o5,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([o6,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d1,c5,c0,c6,c7],0x10100000000005a05a0005a0000005a),
([a0,b0,d5,c5,c0,c6,c7],0x1000000000005b005b05b05b04c004c04c04c04c),
([a0,b0,d3,c5,c0,c6,c7],0x10000000000005c05c05c05c004d04d04d04d04d),
([a0,b0,c5,d4,c0,c6,c7],0x1002002000200005d005d05d05d04e004e04e04e04e),
([a0,b0,c5,d2,c0,c6,c7],0x10000000000005e05e05e05e004f04f04f04f04f),
([a0,b0,c5,c0,h9,c6,c7],0x106e19c00000000000000000000),
([a0,b0,c5,c0,c9,c6,c7],0x1000000000006060606060003030303)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D7 : List StD := ([
([o9,c5,c0,c6,c7],0x10000000000),
([l0,c5,c0,c6,c7],0x10000000000),
([a0,g6,c5,c0,c6,c7],0x106d18d00000000000000),
([a0,g5,c5,c0,c6,c7],0x106c18c00000000000000),
([w0,b0,c5,c0,c6,c7],0x1000000000000000),
([n8,b0,c5,c0,c6,c7],0x1000000000000000),
([b0,c5,w1,c0,c6,c7],0x1000000000000000),
([b0,c5,w3,c0,c6,c7],0x1000000000000000),
([b0,c5,c0,w2,c6,c7],0x1000000000000000),
([b0,c5,c0,w4,c6,c7],0x1000000000000000),
([a0,b0,d1,h9,c6,c7],0x106b18b00000000000000),
([a0,b0,d3,c5,c0,c9,c6],0x1000000000007a0007a07a003f03f03f03f03f),
([a0,b0,c5,d2,c0,c9,c6],0x10000000000018800188018800049049049049049),
([a0,b0,d5,c5,c0,c9,c7],0x1000000000007800078078003e03e03e03e03e),
([a0,b0,c5,d4,c0,c9,c7],0x1002002000200007e007e07e0038038038038038038),
([f2,a0,b0,c5,d4,c6,c7],0x101a00000000000000000000),
([o8,a0,b0,c5,d4,c6,c7],0x10200000000000000000000),
([a0,b0,d1,c5,d4,c6,c7],0x10000000000000001de000000),
([f2,a0,b0,c5,d2,c6,c7],0x101c00000000000000000000),
([j8,a0,b0,c5,d2,c6,c7],0x1000000000000000000000),
([a0,b0,d1,c5,d2,c6,c7],0x1010001000000000001df0101010001),
([f3,a0,b0,d5,c0,c6,c7],0x101900000000000000000000),
([o6,a0,b0,d5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d1,d5,c0,c6,c7],0x10000000000000001dc000000),
([f3,a0,b0,d3,c0,c6,c7],0x101b00000000000000000000),
([o5,a0,b0,d3,c0,c6,c7],0x1000000000000000000000),
([e6,a0,b0,c5,c0,c6,c7],0x100001ee01d0000004a1d01d04a1d04a1d01ad000001ad04a1d),
([e7,a0,b0,c5,c0,c6,c7],0x1001f901e000000004b1e01e04b1e04b1e01ae000001ae04b1e),
([i4,a0,b0,c5,c0,c6,c7],0x101c00004000007f01c01c0007f000007f01c),
([g7,a0,b0,c5,c0,c6,c7],0x101a000590000007b01a01a0007b000007b01a),
([f7,a0,b0,c5,c0,c6,c7],0x101eb000000001ac00390039039039000001ac039),
([f6,a0,b0,c5,c0,c6,c7],0x1027d0200000007c00204820482048207c000007c0482),
([i3,a0,b0,c5,c0,c6,c7],0x101b01b0500000079001b01b00079000007901b),
([i0,a0,b0,c5,c0,c6,c7],0x10190580190000006f00190190006f000006f019),
([f5,a0,b0,c5,c0,c6,c7],0x101e90000000001a902d002d02d02d000001a902d),
([f4,a0,b0,c5,c0,c6,c7],0x1019f00000000019e002c02c02c02c0000019e02c),
([a0,b0,d1,d3,c0,c6,c7],0x1010100000000000001dd0101001001),
([a0,b0,d9,c5,c0,c6,c7],0x10000000000000001da000000),
([a0,b0,e4,c5,c0,c6,c7],0x101000000000000001db0101000101),
([n9,b0,d1,c5,c0,c6,c7],0x100100100010000000019a010000019a),
([o0,b0,d1,c5,c0,c6,c7],0x100100100010000000019b00000019b),
([a0,b0,d5,d3,c0,c6,c7],0x1000000000000001a801a80003d03d03d03d),
([a0,b0,e3,c5,c0,c6,c7],0x10000000000000019d019d0003c03c03c03c),
([a0,b0,w6,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,c5,w5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,c5,k1,c0,c6,c7],0x101900000000000000000000),
([a0,b0,c5,j3,c0,c6,c7],0x101b00000000000000000000),
([a0,b0,c5,d4,d2,c6,c7],0x10200020000000001ab01ab002f002f02f02f02f),
([a0,b0,c5,e0,c0,c6,c7],0x1000020000000001aa01aa002e002e02e02e02e),
([a0,b0,c5,p0,c0,c6,c7],0x1020007d00000000000000000),
([a0,b0,c5,c0,w7,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,j1,c6,c7],0x101a00000000000000000000),
([a0,b0,c5,c0,j2,c6,c7],0x101c00000000000000000000),
([a0,b0,c5,c0,j9,c6,c7],0x106e00000000000000000000),
([a0,b0,c5,c0,k0,c6,c7],0x1019c00000000000000000000),
([i0,a0,b0,d5,c5,c0,c6,c7],0x1000000000000000000001900000000),
([f4,a0,b0,d5,c5,c0,c6,c7],0x1000000000000000000002c00000000),
([a0,b0,d9,d5,c5,c0,c6,c7],0x10000000000000000000000000000),
([a0,b0,e3,d5,c5,c0,c6,c7],0x1000000000000000000000000003c00),
([i3,a0,b0,d3,c5,c0,c6,c7],0x1000000000000000000001b00000000),
([f5,a0,b0,d3,c5,c0,c6,c7],0x1000000000000000000002d00000000),
([a0,b0,e4,d3,c5,c0,c6,c7],0x100000000000000000000000000100),
([a0,b0,e3,d3,c5,c0,c6,c7],0x1000000000000000000000000001e800),
([a0,b0,d5,d3,c5,c0,c6,c7],0x100000000000000000000000003d000),
([g7,a0,b0,c5,d4,c0,c6,c7],0x100000000000000000001a000000000),
([f6,a0,b0,c5,d4,c0,c6,c7],0x100002000000000000000248000000000),
([a0,b0,d9,c5,d4,c0,c6,c7],0x10000000000000000000000000000),
([a0,b0,d3,c5,d4,c0,c6,c7],0x10000000000000000000000000000),
([a0,b0,c5,e0,d4,c0,c6,c7],0x1000020000000000000000000002e000),
([i4,a0,b0,c5,d2,c0,c6,c7],0x100000000000000000001c000000000),
([f7,a0,b0,c5,d2,c0,c6,c7],0x1000000000000000000039000000000),
([a0,b0,e4,c5,d2,c0,c6,c7],0x100000000000000000000000001000),
([a0,b0,d5,c5,d2,c0,c6,c7],0x10000000000000000000000000000),
([a0,b0,c5,e0,d2,c0,c6,c7],0x100000000000000000000000001ea000),
([a0,b0,c5,d4,d2,c0,c6,c7],0x10000000000000000000000002f0000),
([e6,a0,b0,c5,c0,c9,c6,c7],0x101d000000000000000001d4a00000000003),
([e7,a0,b0,c5,c0,c9,c6,c7],0x101e000000000000000001e4b00000000003),
([f2,a0,b0,c5,c0,c9,c6,c7],0x101a00000000000000000000000000603),
([p4,a0,b0,c5,c0,c9,c6,c7],0x107d0000000000000000000000000003),
([f3,a0,b0,c5,c0,c9,c6,c7],0x101900000000000000000000000000603),
([p3,a0,b0,c5,c0,c9,c6,c7],0x1019f0000000000000000000000000003),
([a0,b0,d1,c5,c0,c9,c6,c7],0x100000000000000000000000000030),
([a0,b0,e3,c5,c0,c9,c6,c7],0x100000000000000000000060001ec00030),
([a0,b0,c5,e0,c0,c9,c6,c7],0x100000000000000000000600001ef00300),
([a0,b0,c5,c0,h9,c9,c6,c7],0x106e0000000000000000000000003000),
([a0,b0,c5,c0,c9,c6,k2,c7],0x1001ed0000000000000006000000300000),
([a0,b0,c5,c0,c9,c6,j4,c7],0x1001f80000000000000006000000300000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D6 : List StD := ([
([a0,b0,d5,d3,c0,c9],0x100000000018f018f029029029029029),
([a0,b0,c5,d4,d2,c9],0x1000000001990199002b02b02b02b02b),
([i5,a0,b0,c5,c6,c7],0x10000000580503a5018e000003a5),
([a0,g5,c5,d4,c6,c7],0x106c00000000000000),
([i6,a0,b0,c0,c6,c7],0x10000000590403b40198000003b4),
([a0,g5,c5,d2,c6,c7],0x1018c00000000000000),
([a0,g6,d5,c0,c6,c7],0x106d00000000000000),
([i8,a0,c5,c0,c6,c7],0x100000002a1801802a1802a18000002a18),
([i7,a0,c5,c0,c6,c7],0x10000000287070287028700000287),
([a0,g6,d3,c0,c6,c7],0x1018d00000000000000),
([w8,o9,c5,c0,c6,c7],0x1006805f00006805f0006805f000),
([w9,l0,c5,c0,c6,c7],0x100006a069006a0690006a069000),
([a0,b0,d1,j9,c6,c7],0x106b00000000000000),
([a0,b0,d1,k0,c6,c7],0x1018b00000000000000),
([f4,a0,b0,d5,c5,c0,c9],0x1000000000000000000000),
([f5,a0,b0,d3,c5,c0,c9],0x1000000000000000000000),
([a0,b0,d5,d3,c5,c0,c9],0x100000000000000000029000),
([f6,a0,b0,c5,d4,c0,c9],0x1000000000000000000000),
([a0,b0,d3,c5,d4,c0,c9],0x1000000000000000000000),
([f7,a0,b0,c5,d2,c0,c9],0x1000000000000000000000),
([a0,b0,d5,c5,d2,c0,c9],0x1000000000000000000000),
([a0,b0,c5,d4,d2,c0,c9],0x1000000000000000002b0000),
([f4,a0,b0,d5,d3,c0,c6],0x1000000000000000000000),
([f4,a0,b0,e3,c5,c0,c6],0x1000000000000000000000),
([f4,a0,b0,d3,c5,c0,c6],0x1000000000000000000000),
([f6,a0,b0,c5,d4,d2,c6],0x1000000000000000000000),
([f6,a0,b0,c5,e0,c0,c6],0x1000000000000000000000),
([f6,a0,b0,c5,d2,c0,c6],0x1000000000000000000000),
([e7,a0,b0,c5,d2,c9,c6],0x1000000000000000000000),
([f2,a0,b0,c5,d2,c9,c6],0x1000000000000000000000),
([a0,b0,d1,c5,d2,c9,c6],0x1000000000000000000000),
([e6,a0,b0,d3,c0,c9,c6],0x1000000000000000000000),
([f3,a0,b0,d3,c0,c9,c6],0x1000000000000000000000),
([i4,a0,b0,c5,c0,c9,c6],0x10000400000000000000000),
([f6,a0,b0,c5,c0,c9,c6],0x1000000000000000000000),
([i3,a0,b0,c5,c0,c9,c6],0x10050000000000000000000),
([f4,a0,b0,c5,c0,c9,c6],0x1000000000000000000000),
([a0,b0,d1,d3,c0,c9,c6],0x1000000000000000000000),
([a0,b0,e4,c5,c0,c9,c6],0x1000000000000000000000),
([a0,b0,c5,j3,c0,c9,c6],0x1000000000000000000000),
([a0,b0,c5,c0,j2,c9,c6],0x1000000000000000000000),
([a0,b0,c5,c0,k0,c9,c6],0x1000000000000000000000),
([a0,b0,d3,c0,c9,c6,k2],0x1000000000000000000000),
([a0,b0,c5,d2,c9,c6,j4],0x1000000000000000000000),
([f5,a0,b0,d5,d3,c0,c7],0x1000000000000000000000),
([f5,a0,b0,e3,c5,c0,c7],0x1000000000000000000000),
([f5,a0,b0,d5,c5,c0,c7],0x1000000000000000000000),
([f7,a0,b0,c5,d4,d2,c7],0x1000000000000000000000),
([f7,a0,b0,c5,e0,c0,c7],0x1000000000000000000000),
([f7,a0,b0,c5,d4,c0,c7],0x1000000000000000000000),
([i0,a0,b0,d1,d5,c6,c7],0x1000000000000000000000),
([e7,p4,a0,b0,c5,c6,c7],0x1000000000000000000000),
([f2,f7,a0,b0,c5,c6,c7],0x1000000000000000000000),
([f2,f6,a0,b0,c5,c6,c7],0x1000000000000000000000),
([e7,f3,a0,b0,c5,c6,c7],0x1000000000000000000000),
([i3,a0,b0,d1,d3,c6,c7],0x1000000000000000000000),
([i0,a0,b0,d9,c5,c6,c7],0x1000000000000000000000),
([i3,a0,b0,e4,c5,c6,c7],0x1000000000000000000000),
([f7,a0,b0,d1,c5,c6,c7],0x1000000000000000000000),
([f6,a0,b0,d1,c5,c6,c7],0x1000000000000000000000),
([i5,a0,b0,e3,c5,c6,c7],0x1000000000018e00003a50000000),
([i5,a0,b0,d5,c5,c6,c7],0x10000000000000053a0000000),
([i5,a0,b0,d3,c5,c6,c7],0x10000000000000051ba0000000),
([e7,a0,b0,c5,d4,c9,c7],0x1000000000000000000000),
([f2,a0,b0,c5,d4,c9,c7],0x1000000000000000000000),
([a0,b0,d1,c5,d4,c9,c7],0x1000000000000000000000),
([e6,a0,b0,d5,c0,c9,c7],0x1000000000000000000000),
([f3,a0,b0,d5,c0,c9,c7],0x1000000000000000000000),
([a0,b0,d1,d5,c0,c9,c7],0x1000000000000000000000),
([g7,a0,b0,c5,c0,c9,c7],0x100005900000000000000000),
([f7,a0,b0,c5,c0,c9,c7],0x1000000000000000000000),
([i0,a0,b0,c5,c0,c9,c7],0x100580000000000000000000),
([f5,a0,b0,c5,c0,c9,c7],0x1000000000000000000000),
([a0,b0,d9,c5,c0,c9,c7],0x1000000000000000000000),
([a0,b0,c5,k1,c0,c9,c7],0x1000000000000000000000),
([a0,b0,c5,p0,c0,c9,c7],0x1000000000000000000000),
([a0,b0,c5,c0,j1,c9,c7],0x1000000000000000000000),
([g7,a0,b0,d1,d4,c6,c7],0x1000000000000000000000),
([e7,a0,b0,c5,e0,c6,c7],0x1000000000000000000000),
([f2,a0,b0,c5,e0,c6,c7],0x1000000000000000000000),
([a0,b0,d1,c5,e0,c6,c7],0x1000000000000000000000),
([e7,a0,b0,c5,d4,c6,c7],0x1000000000000000000000),
([i4,a0,b0,c5,d4,c6,c7],0x1000000000000000000000),
([i0,a0,b0,c5,d4,c6,c7],0x1000000000000000000000),
([a0,b0,d1,d3,d4,c6,c7],0x1000000000000000000000),
([a0,b0,e4,c5,d4,c6,c7],0x1000000000000000000000),
([e6,f2,a0,b0,c0,c6,c7],0x1000000000000000000000),
([e6,p3,a0,b0,c0,c6,c7],0x101cb00000000000000000000),
([f3,f5,a0,b0,c0,c6,c7],0x1000000000000000000000),
([f3,f4,a0,b0,c0,c6,c7],0x1000000000000000000000),
([i4,a0,b0,d1,d2,c6,c7],0x1000000000000000000000),
([g7,a0,b0,d9,c0,c6,c7],0x1000000000000000000000),
([i4,a0,b0,e4,c0,c6,c7],0x1000000000000000000000),
([f5,a0,b0,d1,c0,c6,c7],0x1000000000000000000000),
([f4,a0,b0,d1,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d1,d5,d2,c6,c7],0x1000000000000000000000),
([e7,a0,b0,c5,d2,c6,c7],0x1000000000000000000000),
([g7,a0,b0,c5,d2,c6,c7],0x1000000000000000000000),
([i3,a0,b0,c5,d2,c6,c7],0x1000000000000000000000),
([a0,b0,d9,c5,d2,c6,c7],0x1000000000000000000000),
([e6,a0,b0,e3,c0,c6,c7],0x1000000000000000000000),
([f3,a0,b0,e3,c0,c6,c7],0x1000000000000000000000),
([e6,a0,b0,d5,c0,c6,c7],0x1000000000000000000000),
([g7,a0,b0,d5,c0,c6,c7],0x1000000000000000000000),
([i3,a0,b0,d5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d1,e3,c0,c6,c7],0x1000000000000000000000),
([a0,b0,e4,d5,c0,c6,c7],0x1000000000000000000000),
([e6,a0,b0,d3,c0,c6,c7],0x1000000000000000000000),
([i4,a0,b0,d3,c0,c6,c7],0x1000000000000000000000),
([i0,a0,b0,d3,c0,c6,c7],0x1000000000000000000000),
([p6,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([e6,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([e7,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([x4,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([p9,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([p8,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([z1,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([x7,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([z6,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([i6,a0,b0,c5,c0,c6,c7],0x1000000000000003b40000000),
([x6,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([z3,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([y3,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([y7,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([i5,a0,b0,c5,c0,c6,c7],0x100000000000003a500000000),
([y2,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([x3,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([x2,a0,b0,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d9,d3,c0,c6,c7],0x1000000000000000000000),
([a0,b0,p5,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,z9,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,y9,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,A3,c5,c0,c6,c7],0x1000000000000000000000),
([a0,b0,z5,c5,c0,c6,c7],0x1000000000000000000000),
([i7,a0,e3,c5,c0,c6,c7],0x1000000000000000287000000),
([i7,a0,d5,c5,c0,c6,c7],0x1000000000000000728000000),
([a0,b0,A7,c5,c0,c6,c7],0x1000000000000000000000),
([i7,a0,d3,c5,c0,c6,c7],0x100000000000000071b9000000),
([a0,b0,c5,y1,c0,c6,c7],0x1000000000000000000000),
([a0,b0,c5,z4,c0,c6,c7],0x1000000000000000000000),
([a0,b0,d3,k1,c0,c6,c7],0x1000000000000000000000),
([a0,b0,c5,y8,c0,c6,c7],0x100580000000000000000000),
([a0,b0,d5,j3,c0,c6,c7],0x1000000000000000000000),
([i6,a0,b0,e0,c0,c6,c7],0x1000000000019800003b40000000),
([i6,a0,b0,d4,c0,c6,c7],0x10000000000000043b0000000),
([i8,a0,c5,e0,c0,c6,c7],0x1000000000000002a180000000),
([i8,a0,c5,d4,c0,c6,c7],0x100000000000000182a0000000),
([a0,b0,c5,A5,c0,c6,c7],0x1000000000000000000000),
([i6,a0,b0,d2,c0,c6,c7],0x10000000000000041bc0000000),
([i8,a0,c5,d2,c0,c6,c7],0x100000000000000181bb0000000),
([a0,b0,c5,c0,x5,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,A2,c6,c7],0x10000000040000000000000),
([a0,b0,c5,d2,j1,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,z8,c6,c7],0x100000005900000000000000),
([a0,b0,c5,d4,j2,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,j9,c9,c7],0x1000000000000000000000),
([a0,b0,c5,c0,p7,c6,c7],0x1000000000000000000000),
([a0,b0,c5,d4,x8,c6,c7],0x1000000000000000000000),
([a0,b0,d5,c0,y4,c6,c7],0x1000000000000000000000),
([a0,b0,e0,c0,k6,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,k5,c6,c7],0x1000000000000000000000),
([a0,b0,e3,c5,k3,c6,c7],0x1000000000000000000000),
([a0,b0,c5,c0,k4,c6,c7],0x1000000000000000000000),
([e7,a0,b0,c5,h9,c6,c7],0x1000000000000000000000),
([a0,b0,c5,d2,x9,c6,c7],0x1000000000000000000000),
([a0,b0,d3,c0,y5,c6,c7],0x1000000000000000000000),
([e6,a0,b0,c0,h9,c6,c7],0x1000000000000000000000),
([A4,a0,b0,c5,c9,c6,c7],0x101ca00000000000000000000),
([i5,a0,b0,c5,c9,c6,c7],0x10500000000000051bf00000000),
([a0,b0,c5,k8,c9,c6,c7],0x101c900000000000000000000),
([i6,a0,b0,c0,c9,c6,c7],0x10400000000000041ce00000000),
([A6,a0,b0,c0,c9,c6,c7],0x101d900000000000000000000),
([i8,a0,c5,c0,c9,c6,c7],0x1018000000000000181cc00000000),
([i7,a0,c5,c0,c9,c6,c7],0x10700000000000071bd00000000),
([a0,b0,j6,c0,c9,c6,c7],0x101d800000000000000000000),
([a0,g6,c5,c0,c9,c6,c7],0x106d00000000000000000000),
([a0,g5,c5,c0,c9,c6,c7],0x106c00000000000000000000),
([a0,k7,c5,c0,c9,c6,c7],0x101c800000000000000000000),
([a0,j5,c5,c0,c9,c6,c7],0x101cf00000000000000000000),
([a0,b0,c0,k6,c9,c6,c7],0x101cd00000000000000000000),
([a0,b0,c5,k3,c9,c6,c7],0x101be00000000000000000000),
([a0,b0,d1,h9,c9,c6,c7],0x106b00000000000000000000),
([a0,b0,c5,c0,c6,y0,c7],0x1000000000000000000000),
([a0,b0,c5,d4,c6,A0,c7],0x1000000000000000000000),
([a0,b0,c5,c0,c6,y6,c7],0x1000000000000000000000),
([a0,b0,d5,c0,c6,z0,c7],0x1000000000000000000000),
([a0,b0,d3,c0,c6,z2,c7],0x1000000000000000000000),
([a0,b0,d5,c0,c9,k2,c7],0x1000000000000000000000),
([a0,b0,e3,c0,c6,k2,c7],0x1000000000000000000000),
([a0,b0,c5,d2,c6,A1,c7],0x1000000000000000000000),
([a0,b0,c5,d4,c9,j4,c7],0x1000000000000000000000),
([a0,b0,c5,e0,c6,j4,c7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D5 : List StD := ([
([f7,f6,a0,b0,c5,c0],0x1000000000000000),
([f5,f4,a0,b0,c5,c0],0x1000000000000000),
([e7,f6,a0,b0,c5,c6],0x1000000000000000),
([e7,a0,b0,c5,j3,c6],0x1000000000000000),
([i4,a0,b0,c5,d4,c9],0x1000000000000000),
([a0,b0,d1,d3,d4,c9],0x1000000000000000),
([a0,b0,e4,c5,d4,c9],0x1000000000000000),
([a0,b0,d1,d5,d2,c9],0x1000000000000000),
([g7,a0,b0,c5,d2,c9],0x1000000000000000),
([a0,b0,d9,c5,d2,c9],0x1000000000000000),
([i3,a0,b0,d5,c0,c9],0x1000000000000000),
([a0,b0,e4,d5,c0,c9],0x1000000000000000),
([i0,a0,b0,d3,c0,c9],0x1000000000000000),
([a0,b0,d9,d3,c0,c9],0x1000000000000000),
([a0,b0,d3,k1,c0,c9],0x1000000000000000),
([a0,b0,d5,j3,c0,c9],0x1000000000000000),
([a0,b0,c5,d2,j1,c9],0x1000000000000000),
([a0,b0,c5,d4,j2,c9],0x1000000000000000),
([e6,f4,a0,b0,c0,c6],0x1000000000000000),
([e6,a0,b0,c0,j2,c6],0x1000000000000000),
([a0,b0,c5,c0,k5,c9],0x1000000000000000),
([a0,b0,c5,c0,k4,c9],0x1000000000000000),
([a0,b0,d3,k8,c9,c6],0x1000000000000000),
([a0,b0,j6,d2,c9,c6],0x1000000000000000),
([a0,g5,c5,d2,c9,c6],0x1000000000000000),
([a0,j5,c5,d2,c9,c6],0x1000000000000000),
([a0,g6,d3,c0,c9,c6],0x1000000000000000),
([a0,k7,d3,c0,c9,c6],0x1000000000000000),
([a0,b0,d1,k0,c9,c6],0x1000000000000000),
([e6,f5,a0,b0,c0,c7],0x1000000000000000),
([e6,a0,b0,c0,j1,c7],0x1000000000000000),
([p9,a0,b0,d1,c6,c7],0x1000000000000000),
([p8,a0,b0,d1,c6,c7],0x1000000000000000),
([i7,i5,a0,c5,c6,c7],0x1000000000000000),
([f7,a0,g5,c5,c6,c7],0x1000000000000000),
([f6,a0,g5,c5,c6,c7],0x1000000000000000),
([B4,a0,b0,c5,c6,c7],0x1000000000000000),
([i5,a0,b0,c5,c6,c7],0x1000000000000000),
([a0,b0,j6,d4,c9,c7],0x1000000000000000),
([a0,g5,c5,d4,c9,c7],0x1000000000000000),
([a0,j5,c5,d4,c9,c7],0x1000000000000000),
([a0,b0,d5,k8,c9,c7],0x1000000000000000),
([a0,g6,d5,c0,c9,c7],0x1000000000000000),
([a0,k7,d5,c0,c9,c7],0x1000000000000000),
([a0,b0,j6,e0,c6,c7],0x1000000000000000),
([a0,g5,c5,e0,c6,c7],0x1000000000000000),
([a0,j5,c5,e0,c6,c7],0x1000000000000000),
([a0,b0,e3,k8,c6,c7],0x1000000000000000),
([i8,i6,a0,c0,c6,c7],0x1000000000000000),
([f5,a0,g6,c0,c6,c7],0x1000000000000000),
([f4,a0,g6,c0,c6,c7],0x1000000000000000),
([i6,a0,b0,c0,c6,c7],0x1000000000000000),
([B2,a0,b0,c0,c6,c7],0x1000000000000000),
([a0,g6,e3,c0,c6,c7],0x1000000000000000),
([a0,k7,e3,c0,c6,c7],0x1000000000000000),
([A9,a0,c5,c0,c6,c7],0x1000000000000000),
([B3,a0,c5,c0,c6,c7],0x1000000000000000),
([B5,a0,c5,c0,c6,c7],0x1000000000000000),
([A8,a0,c5,c0,c6,c7],0x1000000000000000),
([a0,b0,d1,j9,c9,c7],0x1000000000000000),
([a0,b0,d1,p7,c6,c7],0x1000000000000000),
([a0,b0,c5,B1,c6,c7],0x1000000000000000),
([a0,b0,c0,B0,c6,c7],0x1000000000000000),
([e7,a0,b0,k6,c6,c7],0x1000000000000000),
([a0,b0,d1,k5,c6,c7],0x1000000000000000),
([i8,a0,c0,k6,c6,c7],0x1000000000000000),
([e6,a0,b0,k3,c6,c7],0x1000000000000000),
([p6,a0,b0,h9,c6,c7],0x1000000000000000),
([a0,b0,d1,k4,c6,c7],0x1000000000000000),
([i7,a0,c5,k3,c6,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D4 : List StD := ([
([a0,b0,d1,k5,c9],0x10000000000),
([a0,b0,d1,k4,c9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
theorem b6_C4x0:lv true b6_T b6_t 3 b6_D3 b6_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 24 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_C5x0:lv true b6_T b6_t 4 b6_D4 b6_D5 0:=lF (by decide +kernel)
theorem b6_C5x1:lv true b6_T b6_t 4 b6_D4 b6_D5 1:=lF (by decide +kernel)
theorem b6_C5x2:lv true b6_T b6_t 4 b6_D4 b6_D5 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 24 b6_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  · exact b6_C5x1
  · exact b6_C5x2
  ))
theorem b6_C6x0:lv true b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
theorem b6_C6x1:lv true b6_T b6_t 5 b6_D5 b6_D6 1:=lF (by decide +kernel)
theorem b6_C6x2:lv true b6_T b6_t 5 b6_D5 b6_D6 2:=lF (by decide +kernel)
theorem b6_C6x3:lv true b6_T b6_t 5 b6_D5 b6_D6 3:=lF (by decide +kernel)
theorem b6_C6x4:lv true b6_T b6_t 5 b6_D5 b6_D6 4:=lF (by decide +kernel)
theorem b6_C6x5:lv true b6_T b6_t 5 b6_D5 b6_D6 5:=lF (by decide +kernel)
theorem b6_C6x6:lv true b6_T b6_t 5 b6_D5 b6_D6 6:=lF (by decide +kernel)
theorem b6_C6x7:lv true b6_T b6_t 5 b6_D5 b6_D6 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  · exact b6_C6x1
  · exact b6_C6x2
  · exact b6_C6x3
  · exact b6_C6x4
  · exact b6_C6x5
  · exact b6_C6x6
  · exact b6_C6x7
  ))
theorem b6_C7x0:lv true b6_T b6_t 6 b6_D6 b6_D7 0:=lF (by decide +kernel)
theorem b6_C7x1:lv true b6_T b6_t 6 b6_D6 b6_D7 1:=lF (by decide +kernel)
theorem b6_C7x2:lv true b6_T b6_t 6 b6_D6 b6_D7 2:=lF (by decide +kernel)
theorem b6_C7x3:lv true b6_T b6_t 6 b6_D6 b6_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I7 : LevelN true b6_T 7 b6_D7 := levelStep b6_B b6_W b6_I6 (chunks 24 b6_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C7x0
  · exact b6_C7x1
  · exact b6_C7x2
  · exact b6_C7x3
  ))
theorem b6_C8x0:lv true b6_T b6_t 7 b6_D7 b6_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I8 : LevelN true b6_T 8 b6_D8 := levelStep b6_B b6_W b6_I7 (chunks 24 b6_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C8x0
  ))
theorem b6_C9x0:lv true b6_T b6_t 8 b6_D8 b6_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I9 : LevelN true b6_T 9 b6_D9 := levelStep b6_B b6_W b6_I8 (chunks 24 b6_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C9x0
  ))
theorem b6_L : LowN true b6_R b6_T 10 := lowSearch b6_B b6_I9 (by decide +kernel)
def b7_T : Nat := 0xfffffac0f0000000f000000000000000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b7_E : List (Nat × Nat × Nat) := [(0,104,105),(1,100,102),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,28,92)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xffffac0f00000000000000000000000000000000000000000000000000000000ffffac000000000f00000000000000000000000000000000000000000000000053f0ac0f0000000f0000000000000000000000000000000000000000000000000053a00f0000000f00000000000000000000000000000000000000000000000000052c0f0000000f00000000000000000000000000000000000000000000000000010c03000000030000000000000000000000000000000000000000000000000000a40100000001000000000000000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D10 : List StD := ([
([a0,b0,c5,c0,c6,c7,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D9 : List StD := []
theorem b7_I9 : LevelN true b7_T 9 b7_D9 := by intro s h; cases h
theorem b7_C10x0:lv true b7_T b7_t 9 b7_D9 b7_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I10 : LevelN true b7_T 10 b7_D10 := levelStep b7_B b7_W b7_I9 (chunks 24 b7_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C10x0
  ))
theorem b7_L : LowN true b7_R b7_T 11 := lowSearch b7_B b7_I10 (by decide +kernel)
def b8_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b8_B b0_B b0_L (by decide +kernel)
def b8_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [0,1,2,352]
def b8_P : List Nat := []
noncomputable def b8_D6 : List StD := ([
([a0,b0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D5 : List StD := ([
([q0,a0,b0,c5,c0,c6],0x1000000000000000),
([j8,a0,b0,c5,c0,c6],0x1000000000000000),
([a0,b0,c5,d4,c0,c6],0x1000000000000000),
([a0,b0,c5,c0,c6,B6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D4 : List StD := ([
([q0,j8,a0,b0,c5],0x10000000000),
([g7,a0,b0,c0,c6],0x10000000000),
([B7,a0,c5,c0,c6],0x10000000000),
([a0,b0,B9,c0,c6],0x10000000000),
([a0,B8,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
theorem b8_C4x0:lv true b8_T b8_t 3 b8_D3 b8_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 24 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_C6x0:lv true b8_T b8_t 5 b8_D5 b8_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 24 b8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  ))
theorem b8_L : LowN true b8_R b8_T 7 := lowSearch b8_B b8_I6 (by decide +kernel)
def b9_T : Nat := 0xffe0c000c0000000ffe0c000c0000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,52,53),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,14,46)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN false b9_R b9_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b9_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b9_S1 : SliceN false b9_R b9_T (0x4444444444444444,7,[2, 3, 4, 5]) := mkSlice (w:=2) b9_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b9_S2 : SliceN false b9_R b9_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) b9_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b9_S3 : SliceN false b9_R b9_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S4 : SliceN false b9_R b9_T (0xffff0000ffff0000,7,[0, 1, 2, 3, 5]) := mkSlice (w:=16) b9_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b9_S5 : SliceN false b9_R b9_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b9_B b8_B (lower_down b8_L) (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]),(0x4444444444444444,7,[2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]),(0x5500550055005500,5,[1, 2, 4, 5]),(0xffff0000ffff0000,7,[0, 1, 2, 3, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN false b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,b9_S4,b9_S5,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,3,4)]),(1,[(0,2,3)]),(4,[]),(5,[]),(1,[(0,1,2)]),(1,[(0,1,3)]),(1,[]),(2,[(0,3,4)]),(1,[(0,1,2),(0,2,3)]),(1,[(0,1,3),(0,2,3)]),(2,[(0,2,3)]),(0,[]),(2,[]),(0,[(0,2,3)]),(0,[(0,2,4)]),(2,[(0,2,4)]),(0,[(0,3,4)]),(3,[]),(0,[(0,2,3),(0,4,5)]),(1,[(0,1,2),(0,3,4)]),(0,[(0,2,3),(0,2,4)]),(1,[(0,1,2),(0,1,3)]),(0,[(0,2,4),(0,3,4)]),(2,[(0,2,4),(0,3,4)]),(1,[(0,2,3),(0,1,4)]),(4,[(1,3,4)]),(0,[(0,2,3),(0,2,4),(0,3,4)]),(1,[(0,1,2),(0,1,3),(0,2,3)]),(4,[(1,3,4),(0,1,5)]),(4,[(1,3,4),(0,2,5)])]
def b9_t : Tabs := (b9_C.map (mkCut false b9_Z),[],[(54,45,52,46,39,53),(30,52,29,46,15,56),(46,52,45,30,15,56),(30,45,29,46,15,53)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,24)],0xff20c000c0000000ff20c000c0000000000000000000000000000000000000003fe0c000000000003fe0c00000000000000000000000000000000000000000003fe00000c00000003fe00000c0000000000000000000000000000000000000001f20c000c00000001f20c000c00000000000000000000000000000000000000001e0c000c000000001e0c000c0000000000000000000000000000000000000000060c000c00000000060c000c00000000000000000000000000000000000000000204000400000000020400040000000))
theorem b9_W : TabsP false b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,2,3,4,5,6,313,7,8,9,10,352]
def b9_P : List Nat := [17,23,15,316,314,315,11,12,27,22,16,13,14,26,28,29,18,19,20,21,24,25]
noncomputable def b9_D9 : List StD := ([
([a0,b0,c5,c0,c6,c7],0x1000018018018000018000700)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D8 : List StD := ([
([a0,b0,c5,d4,c0,c6,c7],0x10000000000000000001c071c00),
([a0,b0,c5,d2,c0,c6,c7],0x1000000030303030000030001d071d00),
([a0,b0,c5,c0,c9,c6,c7],0x1000000100000000000001b00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D7 : List StD := ([
([a0,b0,c5,d2,c0,c9,c6],0x10006000020202020000020001a01a00),
([a0,b0,c5,d4,c0,c9,c7],0x100015000000000000000000),
([a0,b0,c5,d4,d2,c6,c7],0x100000000000002c000000002b),
([a0,b0,c5,e0,c0,c6,c7],0x100000000000002a00000070029),
([a0,b0,c5,e0,c0,c9,c6,c7],0x100000040000000000000000002d001b00),
([a0,b0,c5,c0,c9,c6,j4,c7],0x1002e000006005040000000000000001000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D6 : List StD := ([
([a0,b0,c5,d4,d2,c9],0x100000000190001900001e),
([a0,b0,j6,c0,c9,c6,c7],0x1028000605040000000000001000),
([a0,j5,c5,c0,c9,c6,c7],0x101f000605040000000000001000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D5 : List StD := []
theorem b9_I5 : LevelN false b9_T 5 b9_D5 := by intro s h; cases h
theorem b9_C6x0:lv false b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN false b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_C7x0:lv false b9_T b9_t 6 b9_D6 b9_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN false b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 24 b9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  ))
theorem b9_C8x0:lv false b9_T b9_t 7 b9_D7 b9_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I8 : LevelN false b9_T 8 b9_D8 := levelStep b9_B b9_W b9_I7 (chunks 24 b9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C8x0
  ))
theorem b9_C9x0:lv false b9_T b9_t 8 b9_D8 b9_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I9 : LevelN false b9_T 9 b9_D9 := levelStep b9_B b9_W b9_I8 (chunks 24 b9_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C9x0
  ))
theorem b9_L : LowN false b9_R b9_T 10 := lowSearch b9_B b9_I9 (by decide +kernel)
def b10_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b10_R : List Nat := [0, 1, 2, 3]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
def b10_Z : List SliceD := []
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  intro s h; cases h
def b10_C : List (Nat × List (Nat × Nat × Nat)) := []
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := []
noncomputable def b10_D3 : List StD := ([
([a0,b0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D2 : List StD := []
theorem b10_I2 : LevelN true b10_T 2 b10_D2 := by intro s h; cases h
theorem b10_C3x0:lv true b10_T b10_t 2 b10_D2 b10_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := levelStep b10_B b10_W b10_I2 (chunks 24 b10_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C3x0
  ))
theorem b10_L : LowN true b10_R b10_T 4 := lowSearch b10_B b10_I3 (by decide +kernel)
def b11_T : Nat := 0xfffffac0f0000000fffffac0f0000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,40,41),(1,36,38),(2,24,28),(3,20,28),(4,12,28),(5,6,38)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0x5555555555555555,7,[1, 3, 2, 4, 5]) := mkSlice (w:=0) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x3333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0x8888888888888888,6,[2, 3, 4, 5]) := mkSlice (w:=3) b11_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b11_S3 : SliceN false b11_R b11_T (0x1100110011001100,4,[2, 4, 5]) := mkSlice (w:=8) b11_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b11_S4 : SliceN false b11_R b11_T (0x1010101010101010,4,[3, 4, 5]) := mkSlice (w:=4) b11_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b11_S5 : SliceN false b11_R b11_T (0xffff00000000,4,[0, 1, 2, 3]) := mkSlice (w:=32) b11_B b10_B (lower_down b10_L) (by decide +kernel)
def b11_Z : List SliceD := [(0x5555555555555555,7,[1, 3, 2, 4, 5]),(0x3333333333333333,7,[0, 2, 3, 4, 5]),(0x8888888888888888,6,[2, 3, 4, 5]),(0x1100110011001100,4,[2, 4, 5]),(0x1010101010101010,4,[3, 4, 5]),(0xffff00000000,4,[0, 1, 2, 3])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(4,[]),(2,[]),(0,[]),(2,[(0,0,1)]),(2,[(0,1,2)]),(2,[(0,2,3)]),(2,[(0,0,3)]),(2,[(0,1,3)]),(2,[(1,2,3)]),(1,[]),(2,[(0,0,2)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(0,[(1,3,4),(0,2,5)]),(1,[(1,3,4),(0,1,5)]),(0,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[],[(28,35,27,38,23,41),(48,15,35,28,23,41),(48,15,35,28,23,38),(41,23,35,28,15,38),(38,27,35,28,15,41)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,15)],0x29f82c0f0000000029f82c0f0000000000000000000000000000000000000000ffffac0000000000ffffac00000000000000000000000000000000000000000053f0ac0f0000000053f0ac0f00000000000000000000000000000000000000000053a00f000000000053a00f000000000000000000000000000000000000000000052c0f0000000000052c0f000000000000000000000000000000000000000000010c030000000000010c0300000000000000000000000000000000000000000000a401000000000000a4010000000))
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,5,6,7,8,9,313,10,352]
def b11_P : List Nat := [314,315,316,317,11,17,18,19,20,12,13,14,15,16]
noncomputable def b11_D8 : List StD := ([
([a0,b0,c5,c0,c6,c7],0x100000005000500000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([a0,b0,d1,c5,c0,c6,c7],0x100200100000000000000000),
([a0,b0,d5,c5,c0,c6,c7],0x100000000000001a00000000),
([a0,b0,d3,c5,c0,c6,c7],0x100000010030000000000000),
([a0,b0,c5,d4,c0,c6,c7],0x1000000000000000000000),
([a0,b0,c5,d2,c0,c6,c7],0x100000400002000000000000),
([a0,b0,c5,c0,c9,c6,c7],0x10000000000000001c00001b00),
([a0,b0,c5,c0,c6,c7,C0],0x1000040003000000001e00001d00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([a0,b0,c5,C2,c6,c7],0x10000000000190001800),
([a0,b0,C1,c0,c6,c7],0x100000000007000600)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
theorem b11_C6x0:lv false b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_C7x0:lv false b11_T b11_t 6 b11_D6 b11_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  ))
theorem b11_C8x0:lv false b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_L : LowN false b11_R b11_T 9 := lowSearch b11_B b11_I8 (by decide +kernel)
def b12_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b12_R : List Nat := [0, 1, 2, 3]
def b12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b12_B b0_B b0_L (by decide +kernel)
def b12_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D4 : List StD := ([
([a0,b0,c5,c0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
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
def b13_T : Nat := 0xfac00000fac00000fac00000fac00000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
def b13_Z : List SliceD := []
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  intro s h; cases h
def b13_C : List (Nat × List (Nat × Nat × Nat)) := []
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfac00000fac00000fac00000fac00000000000000000000000000000000000003ac000003ac000003ac000003ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a400000))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := []
noncomputable def b13_D4 : List StD := ([
([a0,b0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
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
def b14_T : Nat := 0xfffffac0f0000000f000000000000000
def b14_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b14_E : List (Nat × Nat × Nat) := [(0,104,105),(1,100,102),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,28,92)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0x55555555555555555555555555555555,10,[1, 3, 2, 4, 5, 6]) := mkSlice (w:=0) b14_B b9_B b9_L (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b14_B b9_B b9_L (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0xcccccccccccccccccccccccccccccccc,10,[0, 3, 2, 4, 5, 6]) := mkSlice (w:=2) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0x50505050505050505050505050505050,8,[1, 3, 4, 5, 6]) := mkSlice (w:=4) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0x33003300330033003300330033003300,8,[0, 2, 4, 5, 6]) := mkSlice (w:=8) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0xffffffff00000000ffffffff00000000,9,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=32) b14_B b11_B b11_L (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0xffffffffffffffff0000000000000000,9,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) b14_B b11_B b11_L (by decide +kernel)
theorem b14_S8 : SliceN false b14_R b14_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,8,[1, 3, 4, 5, 6]) := mkSlice (w:=5) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S9 : SliceN false b14_R b14_T (0x11001100110011001100110011001100,7,[2, 4, 5, 6]) := mkSlice (w:=8) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S10 : SliceN false b14_R b14_T (0x22220000222200002222000022220000,5,[2, 3, 5, 6]) := mkSlice (w:=17) b14_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b14_S11 : SliceN false b14_R b14_T (0x10101010101010101010101010101010,7,[3, 4, 5, 6]) := mkSlice (w:=4) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S12 : SliceN false b14_R b14_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,8,[0, 2, 4, 5, 6]) := mkSlice (w:=10) b14_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b14_S13 : SliceN false b14_R b14_T (0x44440000444400004444000044440000,5,[2, 3, 5, 6]) := mkSlice (w:=18) b14_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b14_S14 : SliceN false b14_R b14_T (0x10001000100010001000100010001000,4,[4, 5, 6]) := mkSlice (w:=12) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S15 : SliceN false b14_R b14_T (0x10100000101000001010000010100000,4,[3, 5, 6]) := mkSlice (w:=20) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S16 : SliceN false b14_R b14_T (0x50505050000000005050505000000000,5,[1, 3, 4, 6]) := mkSlice (w:=36) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S17 : SliceN false b14_R b14_T (0x50505050505050500000000000000000,5,[1, 3, 4, 5]) := mkSlice (w:=68) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S18 : SliceN false b14_R b14_T (0x11000000110000001100000011000000,4,[2, 5, 6]) := mkSlice (w:=24) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S19 : SliceN false b14_R b14_T (0x33003300000000003300330000000000,5,[0, 2, 4, 6]) := mkSlice (w:=40) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S20 : SliceN false b14_R b14_T (0x33003300330033000000000000000000,5,[0, 2, 4, 5]) := mkSlice (w:=72) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S21 : SliceN false b14_R b14_T (0xffff000000000000ffff00000000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=32) b14_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b14_S22 : SliceN false b14_R b14_T (0xffff0000ffff0000000000000000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=64) b14_B b13_B (lower_down b13_L) (by decide +kernel)
def b14_Z : List SliceD := [(0x55555555555555555555555555555555,10,[1, 3, 2, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]),(0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6]),(0xcccccccccccccccccccccccccccccccc,10,[0, 3, 2, 4, 5, 6]),(0x50505050505050505050505050505050,8,[1, 3, 4, 5, 6]),(0x33003300330033003300330033003300,8,[0, 2, 4, 5, 6]),(0xffffffff00000000ffffffff00000000,9,[0, 1, 2, 3, 4, 6]),(0xffffffffffffffff0000000000000000,9,[0, 1, 2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,8,[1, 3, 4, 5, 6]),(0x11001100110011001100110011001100,7,[2, 4, 5, 6]),(0x22220000222200002222000022220000,5,[2, 3, 5, 6]),(0x10101010101010101010101010101010,7,[3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,8,[0, 2, 4, 5, 6]),(0x44440000444400004444000044440000,5,[2, 3, 5, 6]),(0x10001000100010001000100010001000,4,[4, 5, 6]),(0x10100000101000001010000010100000,4,[3, 5, 6]),(0x50505050000000005050505000000000,5,[1, 3, 4, 6]),(0x50505050505050500000000000000000,5,[1, 3, 4, 5]),(0x11000000110000001100000011000000,4,[2, 5, 6]),(0x33003300000000003300330000000000,5,[0, 2, 4, 6]),(0x33003300330033000000000000000000,5,[0, 2, 4, 5]),(0xffff000000000000ffff00000000,5,[0, 1, 2, 3, 6]),(0xffff0000ffff0000000000000000,5,[0, 1, 2, 3, 5])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,b14_S10,b14_S11,b14_S12,b14_S13,b14_S14,b14_S15,b14_S16,b14_S17,b14_S18,b14_S19,b14_S20,b14_S21,b14_S22,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(21,[]),(22,[]),(15,[]),(4,[(0,3,4)]),(5,[(0,3,4)]),(4,[]),(18,[]),(4,[(0,2,3)]),(4,[(0,2,4)]),(5,[]),(0,[]),(1,[]),(2,[]),(3,[]),(6,[]),(7,[]),(8,[]),(12,[]),(14,[]),(6,[(0,2,3)]),(7,[(0,2,3)]),(3,[(0,2,3)]),(11,[]),(5,[(0,1,2)]),(6,[(0,2,4)]),(3,[(0,2,4)]),(16,[]),(5,[(0,1,3)]),(7,[(0,2,5)]),(3,[(0,2,5)]),(17,[]),(5,[(0,1,4)]),(6,[(0,2,5)]),(1,[(0,2,3)]),(9,[]),(4,[(0,1,2)]),(6,[(0,3,4)]),(1,[(0,2,4)]),(19,[]),(4,[(0,1,3)]),(7,[(0,3,5)]),(1,[(0,2,5)]),(20,[]),(4,[(0,1,4)]),(6,[(0,3,5)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(2,[(0,3,4)]),(3,[(0,3,4)]),(5,[(0,2,3)]),(7,[(0,4,5)]),(0,[(0,3,5)]),(1,[(0,3,5)]),(2,[(0,3,5)]),(3,[(0,3,5)]),(5,[(0,2,4)]),(6,[(0,4,5)]),(0,[(0,4,5)]),(1,[(0,4,5)]),(2,[(0,4,5)]),(3,[(0,4,5)]),(8,[(0,1,2)]),(12,[(0,1,2)]),(8,[(0,1,3)]),(12,[(0,1,3)]),(8,[(0,1,4)]),(12,[(0,1,4)]),(6,[(0,2,3),(0,5,6)]),(7,[(0,2,3),(0,2,5)]),(6,[(0,2,3),(0,2,5)]),(6,[(0,2,3),(0,3,5)]),(8,[(0,2,3)]),(12,[(0,2,3)]),(8,[(0,2,4)]),(12,[(0,2,4)]),(8,[(0,3,4)]),(12,[(0,3,4)]),(3,[(0,2,3),(0,4,6)]),(11,[(0,1,2)]),(3,[(0,2,3),(0,5,6)]),(11,[(0,1,3)]),(5,[(0,1,2),(0,4,5)]),(7,[(0,2,4)]),(3,[(0,2,3),(0,2,4)]),(3,[(0,2,3),(0,2,5)]),(3,[(0,2,3),(0,3,4)]),(5,[(0,1,2),(0,2,3)]),(3,[(0,2,3),(0,3,5)]),(5,[(0,1,2),(0,2,4)]),(3,[(0,2,3),(0,4,5)]),(3,[(0,2,4),(0,3,6)]),(11,[(0,2,3)]),(3,[(0,2,4),(0,5,6)]),(3,[(0,2,4),(0,2,5)]),(5,[(0,1,3),(0,1,4)]),(3,[(0,2,4),(0,3,5)]),(3,[(0,2,4),(0,4,5)]),(5,[(0,1,3),(0,3,4)]),(3,[(0,2,5),(0,3,6)]),(3,[(0,2,5),(0,4,6)]),(7,[(0,3,4)]),(3,[(0,2,5),(0,3,4)]),(3,[(0,2,5),(0,4,5)]),(5,[(0,1,4),(0,3,4)]),(1,[(0,2,3),(0,4,6)]),(9,[(0,1,2)]),(1,[(0,2,3),(0,5,6)]),(9,[(0,1,3)]),(4,[(0,1,2),(0,4,5)]),(1,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(0,2,5)]),(1,[(0,2,3),(0,3,4)]),(4,[(0,1,2),(0,2,3)]),(1,[(0,2,3),(0,3,5)]),(4,[(0,1,2),(0,2,4)]),(1,[(0,2,3),(0,4,5)]),(9,[(0,2,3)]),(1,[(0,2,4),(0,5,6)]),(1,[(0,2,4),(0,2,5)]),(4,[(0,1,3),(0,1,4)]),(1,[(0,2,4),(0,3,5)]),(1,[(0,2,4),(0,4,5)]),(4,[(0,1,3),(0,3,4)]),(1,[(0,2,5),(0,3,6)]),(1,[(0,2,5),(0,3,4)]),(1,[(0,2,5),(0,4,5)]),(4,[(0,1,4),(0,3,4)]),(3,[(0,3,4),(0,2,6)]),(5,[(0,2,3),(0,1,5)]),(1,[(0,3,4),(0,2,6)]),(4,[(0,2,3),(0,1,5)]),(1,[(0,3,4),(0,5,6)]),(0,[(0,3,4),(0,5,6)]),(2,[(0,3,4),(0,5,6)]),(3,[(0,3,4),(0,5,6)]),(4,[(0,2,3),(0,4,5)]),(5,[(0,2,3),(0,4,5)]),(1,[(0,3,4),(0,3,5)]),(0,[(0,3,4),(0,3,5)]),(2,[(0,3,4),(0,3,5)]),(3,[(0,3,4),(0,3,5)]),(4,[(0,2,3),(0,2,4)]),(5,[(0,2,3),(0,2,4)]),(1,[(0,3,4),(0,4,5)]),(0,[(0,3,4),(0,4,5)]),(2,[(0,3,4),(0,4,5)]),(3,[(0,3,4),(0,4,5)]),(4,[(0,2,3),(0,3,4)]),(5,[(0,2,3),(0,3,4)]),(3,[(0,3,5),(0,2,6)]),(5,[(0,2,4),(0,1,5)]),(1,[(0,3,5),(0,2,6)]),(4,[(0,2,4),(0,1,5)]),(1,[(0,3,5),(0,4,6)]),(0,[(0,3,5),(0,4,6)]),(2,[(0,3,5),(0,4,6)]),(3,[(0,3,5),(0,4,6)]),(4,[(0,2,4),(0,3,5)]),(5,[(0,2,4),(0,3,5)]),(1,[(0,3,5),(0,4,5)]),(0,[(0,3,5),(0,4,5)]),(2,[(0,3,5),(0,4,5)]),(3,[(0,3,5),(0,4,5)]),(4,[(0,2,4),(0,3,4)]),(5,[(0,2,4),(0,3,4)]),(3,[(0,4,5),(0,2,6)]),(1,[(0,4,5),(0,2,6)]),(1,[(0,4,5),(0,3,6)]),(0,[(0,4,5),(0,3,6)]),(2,[(0,4,5),(0,3,6)]),(3,[(0,4,5),(0,3,6)]),(1,[(0,4,5),(1,3,6)]),(0,[(0,4,5),(1,3,6)]),(2,[(0,4,5),(1,3,6)]),(3,[(0,4,5),(1,3,6)]),(6,[(1,4,5)]),(7,[(1,4,5)]),(4,[(0,1,2),(0,1,3)]),(5,[(0,1,2),(0,1,3)]),(4,[(0,1,2),(0,1,4)]),(5,[(0,1,2),(0,1,4)]),(12,[(0,1,2),(0,1,3)]),(12,[(0,1,2),(0,1,4)]),(8,[(0,1,2),(0,1,3)]),(8,[(0,1,2),(0,1,4)]),(8,[(0,1,2),(0,2,3)]),(12,[(0,1,2),(0,2,3)]),(8,[(0,1,2),(0,2,4)]),(12,[(0,1,2),(0,2,4)]),(10,[]),(13,[]),(12,[(0,1,4),(0,1,3)]),(11,[(0,0,3)]),(8,[(0,1,4),(0,3,4)]),(12,[(0,1,4),(0,3,4)]),(12,[(0,1,3),(0,4,5)]),(12,[(0,1,3),(0,3,4)]),(4,[(0,1,3),(0,4,5)]),(3,[(0,2,3),(0,5,6),(0,2,4)]),(4,[(0,2,4),(0,2,3)]),(3,[(0,2,3),(0,5,6),(0,3,4)]),(3,[(0,2,3),(0,5,6),(0,4,5)]),(3,[(0,2,3),(0,2,4),(0,5,7)]),(3,[(0,2,3),(0,2,4),(0,3,5)]),(3,[(0,2,3),(0,2,4),(0,4,5)]),(3,[(0,2,3),(0,2,5),(0,3,4)]),(3,[(0,2,3),(0,2,5),(0,4,5)]),(3,[(0,2,3),(0,3,4),(0,5,7)]),(3,[(0,2,3),(0,3,4),(0,4,5)]),(3,[(0,2,3),(0,3,5),(0,4,5)]),(3,[(0,2,4),(0,2,5),(0,4,5)]),(5,[(0,1,3),(0,1,4),(0,3,4)]),(8,[(0,2,4),(0,3,4)]),(11,[(0,1,3),(0,2,3)]),(3,[(0,2,4),(0,3,5),(0,4,5)]),(4,[(0,3,4),(0,2,5)]),(8,[(0,2,3),(0,3,4)]),(11,[(0,1,2),(0,2,3)]),(3,[(0,2,5),(0,3,4),(0,4,5)]),(1,[(0,2,3),(0,5,6),(0,2,4)]),(1,[(0,2,3),(0,5,6),(0,3,4)]),(5,[(0,2,4),(0,2,3)]),(1,[(0,2,3),(0,5,6),(0,4,5)]),(1,[(0,2,3),(0,2,4),(0,5,7)]),(1,[(0,2,3),(0,2,4),(0,3,5)]),(1,[(0,2,3),(0,2,4),(0,4,5)]),(1,[(0,2,3),(0,2,5),(0,3,4)]),(1,[(0,2,3),(0,2,5),(0,4,5)]),(1,[(0,2,3),(0,3,4),(0,5,7)]),(1,[(0,2,3),(0,3,4),(0,4,5)]),(1,[(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,2,4),(0,2,5),(0,4,5)]),(4,[(0,1,3),(0,1,4),(0,3,4)]),(1,[(0,2,4),(0,3,5),(0,4,5)]),(9,[(0,1,3),(0,2,3)]),(12,[(0,2,4),(0,3,4)]),(5,[(0,3,4),(0,2,5)]),(1,[(0,2,5),(0,3,4),(0,4,5)]),(9,[(0,1,2),(0,2,3)]),(12,[(0,2,3),(0,3,4)]),(3,[(0,3,4),(0,5,6),(1,2,7)]),(1,[(0,3,4),(0,5,6),(1,2,7)]),(1,[(0,3,4),(0,3,5),(0,4,5)]),(0,[(0,3,4),(0,3,5),(0,4,5)]),(2,[(0,3,4),(0,3,5),(0,4,5)]),(3,[(0,3,4),(0,3,5),(0,4,5)]),(4,[(0,2,3),(0,2,4),(0,3,4)]),(5,[(0,2,3),(0,2,4),(0,3,4)]),(1,[(0,3,4),(0,4,5),(1,3,7)]),(0,[(0,3,4),(0,4,5),(1,3,7)]),(2,[(0,3,4),(0,4,5),(1,3,7)]),(3,[(0,3,4),(0,4,5),(1,3,7)]),(1,[(0,3,5),(0,4,5),(1,3,7)]),(0,[(0,3,5),(0,4,5),(1,3,7)]),(2,[(0,3,5),(0,4,5),(1,3,7)]),(3,[(0,3,5),(0,4,5),(1,3,7)]),(3,[(0,4,5),(0,2,6),(1,3,7)]),(6,[(0,2,5),(1,4,6)]),(1,[(0,4,5),(0,2,6),(1,3,7)]),(6,[(0,3,5),(1,4,6)]),(1,[(0,4,5),(0,3,6),(1,3,6)]),(0,[(0,4,5),(0,3,6),(1,3,6)]),(2,[(0,4,5),(0,3,6),(1,3,6)]),(3,[(0,4,5),(0,3,6),(1,3,6)]),(1,[(0,4,5),(1,3,6),(0,1,7)]),(2,[(0,4,5),(1,3,6),(0,1,7)]),(6,[(1,4,5),(0,2,6)]),(0,[(0,4,5),(1,3,6),(0,2,7)]),(3,[(0,4,5),(1,3,6),(0,2,7)]),(0,[(0,4,5),(1,3,6),(0,1,7)]),(3,[(0,4,5),(1,3,6),(0,1,7)]),(6,[(1,4,5),(0,3,6)]),(1,[(0,4,5),(1,3,6),(0,2,7)]),(2,[(0,4,5),(1,3,6),(0,2,7)]),(7,[(1,4,5),(0,2,6)]),(7,[(1,4,5),(0,3,6)]),(12,[(0,1,4),(0,1,3),(0,3,4)]),(11,[(0,0,3),(0,2,3)]),(3,[(0,2,3),(0,5,6),(0,2,4),(0,4,5)]),(4,[(0,2,4),(0,2,3),(0,3,4)]),(3,[(0,2,3),(0,5,6),(0,3,4),(0,4,5)]),(3,[(0,2,3),(0,2,4),(0,3,5),(0,4,5)]),(3,[(0,2,3),(0,2,5),(0,3,4),(0,4,5)]),(1,[(0,2,3),(0,5,6),(0,2,4),(0,4,5)]),(1,[(0,2,3),(0,5,6),(0,3,4),(0,4,5)]),(5,[(0,2,4),(0,2,3),(0,3,4)]),(1,[(0,2,3),(0,2,4),(0,3,5),(0,4,5)]),(1,[(0,2,3),(0,2,5),(0,3,4),(0,4,5)]),(1,[(0,3,4),(0,4,5),(1,3,7),(0,1,8)]),(0,[(0,3,4),(0,4,5),(1,3,7),(0,2,8)]),(2,[(0,3,4),(0,4,5),(1,3,7),(0,1,8)]),(3,[(0,3,4),(0,4,5),(1,3,7),(0,2,8)]),(1,[(0,3,4),(0,4,5),(1,3,7),(0,2,8)]),(0,[(0,3,4),(0,4,5),(1,3,7),(0,1,8)]),(2,[(0,3,4),(0,4,5),(1,3,7),(0,2,8)]),(3,[(0,3,4),(0,4,5),(1,3,7),(0,1,8)]),(1,[(0,3,5),(0,4,5),(1,3,7),(0,1,8)]),(0,[(0,3,5),(0,4,5),(1,3,7),(0,2,8)]),(2,[(0,3,5),(0,4,5),(1,3,7),(0,1,8)]),(3,[(0,3,5),(0,4,5),(1,3,7),(0,2,8)]),(1,[(0,3,5),(0,4,5),(1,3,7),(0,2,8)]),(0,[(0,3,5),(0,4,5),(1,3,7),(0,1,8)]),(2,[(0,3,5),(0,4,5),(1,3,7),(0,2,8)]),(3,[(0,3,5),(0,4,5),(1,3,7),(0,1,8)]),(1,[(0,4,5),(0,3,6),(1,3,6),(0,1,8)]),(0,[(0,4,5),(0,3,6),(1,3,6),(0,2,8)]),(2,[(0,4,5),(0,3,6),(1,3,6),(0,1,8)]),(3,[(0,4,5),(0,3,6),(1,3,6),(0,2,8)]),(1,[(0,4,5),(0,3,6),(1,3,6),(0,2,8)]),(0,[(0,4,5),(0,3,6),(1,3,6),(0,1,8)]),(2,[(0,4,5),(0,3,6),(1,3,6),(0,2,8)]),(3,[(0,4,5),(0,3,6),(1,3,6),(0,1,8)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[(112,87)],[(108,99,106,102,101,105),(112,79,99,92,87,102),(112,47,99,60,55,102),(60,99,59,102,55,105),(92,99,91,102,87,105),(112,79,99,92,87,105),(112,47,99,60,55,105),(60,79,47,92,31,102),(105,87,99,92,79,112),(105,55,99,60,47,112),(60,87,55,92,31,102),(60,91,59,92,31,105),(105,87,99,92,91,112),(105,55,99,60,59,112),(102,91,99,92,79,112),(102,59,99,60,47,112),(102,91,99,92,87,112),(102,59,99,60,55,112),(60,91,59,92,31,112),(102,31,99,60,47,105),(60,99,31,102,47,112),(102,31,99,92,79,105),(92,99,31,102,79,112),(105,31,99,60,47,102),(60,99,31,105,47,112),(105,31,99,92,79,102),(92,99,31,105,79,112),(102,31,99,60,47,112),(102,31,99,92,79,112),(112,31,99,92,87,102),(112,31,99,60,55,102),(105,31,99,92,79,112),(112,31,99,92,87,105),(105,31,99,60,47,112),(112,31,99,60,55,105),(60,101,55,92,31,112),(60,106,59,92,31,112),(92,101,87,60,31,112),(92,106,91,60,31,112)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,47),(0,15),(0,11),(0,6),(0,14),(0,58),(0,46),(0,53),(0,21)],0xa7e1fac0f0000000f00000000000000000000000000000000000000000000000ffe1fac0f0000000f00000000000000000000000000000000000000000000000ffffc2c0f0000000f00000000000000000000000000000000000000000000000fc3ffac0f0000000f00000000000000000000000000000000000000000000000014fc2c0f0000000f0000000000000000000000000000000000000000000000000014ac0f0000000f000000000000000000000000000000000000000000000000029f840f0000000f00000000000000000000000000000000000000000000000029f82c0f0000000f00000000000000000000000000000000000000000000000ffff82c0f0000000f000000000000000000000000000000000000000000000000ffffac0f00000000000000000000000000000000000000000000000000000000ffffac000000000f00000000000000000000000000000000000000000000000053f0ac0f0000000f0000000000000000000000000000000000000000000000000053a00f0000000f00000000000000000000000000000000000000000000000000052c0f0000000f00000000000000000000000000000000000000000000000000010c03000000030000000000000000000000000000000000000000000000000000a40100000001000000000000000))
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,3,4,313,314,5,6,7,8,9,352]
def b14_P : List Nat := [14,15,315,55,43,27,32,49,39,17,75,16,31,35,44,28,318,19,126,18,26,30,56,76,163,42,38,23,91,97,164,50,61,62,316,103,73,74,64,71,319,147,65,116,20,34,321,72,22,40,148,323,67,13,36,193,11,24,100,327,68,82,317,63,46,48,52,54,21,33,69,70,135,136,80,58,60,320,324,66,196,242,246,245,322,328,329,325,107,330,326,112,114,195,137,141,140,143,159,78,87,85,113,111,247,212,210,235,177,179,146,162,125,96,102,105,145,161,77,79,29,37,104,106,131,134,57,211,213,216,234,239,244,243,108,189,190,194,332,334,336,338,142,331,83,340,84,341,342,343,110,344,345,109,346,347,348,144,349,350,160,351,92,132,133,138,139,45,47,51,53,59,10,276,279,217,312,215,285,238,236,178,180,86,88,191,333,335,122,337,339,199,93,214,218,221,233,237,266,271,25,90,95,98,101,120,41,123,124,12,277,232,81,94,231,240,241,264,265,269,270,99,117,118,121,127,129,149,151,153,156,165,166,168,169,175,278,280,281,282,283,284,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,181,182,183,184,185,186,187,188,192,197,198,200,201,202,203,204,205,206,207,208,209,219,220,222,223,224,225,226,227,228,229,230,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,267,268,272,273,274,275,89,115,119,128,130,150,152,154,155,157,158,167,170,171,172,173,174,176]
noncomputable def b14_D11 : List StD := ([
([a0,b0,c5,c0,c6,c7,c8],0x1010201000000003aa03aa06e06e03aa02dd02dd07902dd07902dd)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D10 : List StD := ([
([a0,b0,d1,c5,c0,c6,c7,c8],0x102a05d02a0000000022c012c02c000001a0006e1a0001c000791c0),
([a0,b0,d5,c5,c0,c6,c7,c8],0x107a0003c03c000000201000069018d69018d018d006e18d0001c0001c0),
([a0,b0,d3,c5,c0,c6,c7,c8],0x101028010601060000022d002d02d006901039906939900690001c0001c0),
([a0,b0,d7,c5,c0,c6,c7,c8],0x10202070201d01d00000012e02e02e00206901f90691f900690001c0001c0),
([a0,b0,c5,d4,c0,c6,c7,c8],0x106f0000002010001e01e0000001a001a005e018e5e018e0018e018e0),
([a0,b0,c5,d2,c0,c6,c7,c8],0x10106a01000023b003b001901019003b0001a001a005e0101fa005e05e1fa0),
([a0,b0,c5,d8,c0,c6,c7,c8],0x1020201f0000013a03a0020505003a0001a001a00205e039f005e05e39f0),
([a0,b0,c5,c0,c9,c6,c7,c8],0x101048010248000180101801800100002d902d9018a018a02d918a02d902d802d80189018902d8018902d8),
([a0,b0,c5,c0,d6,c6,c7,c8],0x1020202f0012f00204040402000002db02db018c018c02db18c02db02da02da018b018b02da018b02da),
([a0,b0,c5,c0,c6,d0,c7,c8],0x1010002010020100020100002dc02dc02dc019d019d02dc01ff01ff01ff019c01ff019c01ff)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D9 : List StD := ([
([a0,b0,d7,c5,c0,c6,d0,c7],0x100701bb0704c04c0700007002e5905900703d01eb03d1eb003d0001b0001b0),
([a0,b0,c5,d8,c0,c6,d0,c7],0x1001f01ba01f0001f003a3001f02b02b003000380038001f05c01e9005c05c1e90),
([a0,b0,c5,c0,d6,c6,d0,c7],0x1002f002f02f002f003f03f02f003903903901ee01ee01e801e801ee1e801ee02c902c901cb01cb01cb2c901cb0),
([a0,b0,d5,c5,c0,c9,c7,c8],0x1000007a02f8007a0000100001cc07a01ce01ce001ce00058000580),
([a0,b0,c5,d4,c0,c9,c7,c8],0x100001806f0180010180006f01bc018001801806801806801801ec06f01d801801d801d80),
([a0,b0,d3,c5,c0,c6,d0,c8],0x1002801b802803e03e028000028002d29029002803d01ea03d1ea003d0001b0001b0),
([a0,b0,d1,c5,d2,c6,c7,c8],0x102a002a0003b002a019019002a02c01900001a01a001a019019018801901901880),
([a0,b0,d5,c5,c0,d6,c7,c8],0x100007e002f907e00002000007e019b01cd01cd001cd0004d0004d0),
([a0,b0,d1,d3,c0,c6,c7,c8],0x102a07d02a0602a06029002d290602c302a02c006060604f060604f0001c001c01c0),
([a0,b0,d9,c5,c0,c6,c7,c8],0x100003c03c001e01e001e020100003c03c04a03c01e04a01e01e04901e01e0490),
([a0,b0,d1,c5,d8,c6,c7,c8],0x105d05d0198003a03a305d05050505d02c02c0500001a01a001a050505b050505b0),
([a0,b0,e4,c5,c0,c6,c7,c8],0x102a07f02a006060019019002007f00060604f0601904f019019018801901901880),
([a0,b0,d1,d7,c0,c6,c7,c8],0x105d05d018f05d01d01d002902e5901d0202c02c001d01d01d01a801d01d01a80001c001c01c0),
([a0,b0,f8,c5,c0,c6,c7,c8],0x105d05d04b001d01d0050500016d04b0001d01d01a801d0501a8050505b050505b0),
([a0,b0,d5,d3,c0,c6,c7,c8],0x10007a007a005f0002d5f001000106907a02a902a906902a90001c001c01c0),
([a0,b0,e3,c5,c0,c6,c7,c8],0x1000000000002000001cc07a01ef01ef001ef00058000580),
([a0,b0,d5,d7,c0,c6,c7,c8],0x1007e007e00005f002e1ad020000207e06902ab02ab06902ab0001c001c01c0),
([a0,b0,g8,c5,c0,c6,c7,c8],0x100007e0300000001003ad0019b019b01f801f8001f80004d0004d0),
([a0,b0,d3,d7,c0,c6,c7,c8],0x10728028070280703ae00702e59029028002d29029070280703890693890690690001c001c01c0),
([a0,b0,e8,c5,c0,c6,c7,c8],0x1070280702807019f00000005f02900280702cb02cb003d0001b0001b0),
([a0,b0,c5,d2,c0,c6,d0,c8],0x1006a01af06a0006a003b00002fd00000380038006a05c03c9005c03c90),
([a0,b0,c5,d4,d2,c6,c7,c8],0x10006f07c00001001006f003b7c00001a01a01a005e06f02ba05e02ba05e2ba0),
([a0,b0,c5,d4,c0,d6,c7,c8],0x100007b040402004007b001bd040040404e0404e0407b01b901cf0401cf01cf0),
([a0,b0,c5,e0,c0,c6,c7,c8],0x100000002000006f00001801806801806801801ec06f01fb01801fb01fb0),
([a0,b0,c5,d4,d8,c6,c7,c8],0x1007b0007c002000207b0003a1ae00001a01a01a007b05e02af05e02af05e2af0),
([a0,b0,c5,g9,c0,c6,c7,c8],0x1000040400010007b03004028f040404e0404e0407b01b901fc0401fc01fc0),
([a0,b0,c5,d2,d8,c6,c7,c8],0x101f6a06a01f001f03a302003b01f001f058d000001a01a01a006a01f03c805e05e03c80),
([a0,b0,c5,e9,c0,c6,c7,c8],0x1006a01f0000006c0001f06c00000380038006a01f03bf005c03bf0),
([a0,b0,c5,c0,c9,c6,d0,c8],0x1004800480480048006b06b048005a05a05a01ed01ed01df01df01ed1df01ed02be02be01ca01ca01ca2be01ca0),
([a0,b0,c5,c0,c9,d6,c7,c8],0x102f4800102002f04802f029f029f04802f01c801c801c802cf02cf01c901c901c902cf02ce02ce01bf01bf02ce01bf0),
([a0,b0,c5,c0,e5,c6,c7,c8],0x100000004802f019a019a04802f01990199019e02cd02cd01fe01fe01fe02cd02cc02cc01fd01fd02cc01fd0),
([a0,b0,c5,c0,c6,C3,c7,c8],0x104b000000000000000006e000000790000),
([a0,b0,c5,c0,c6,C4,c7,c8],0x102d00002d00000000100000000000790000),
([a0,b0,c5,c0,c6,C5,c7,c8],0x102e0002e000000000200000000000790000),
([a0,b0,c5,c0,c6,C6,c7,c8],0x103b00003b000010000000006e0000000000),
([a0,b0,c5,c0,c6,C7,c7,c8],0x103a0003a0000020000000006e0000000000),
([a0,b0,c5,c0,c6,c7,j7,c8],0x10100205ac003dc0000000000000000000000),
([a0,b0,d9,d1,c5,c0,c6,c7,c8],0x100000000001e0002c000302a000003c03c04a03c03c04a01a4a01e01e04901e01e04901c490),
([a0,b0,e4,d1,c5,c0,c6,c7,c8],0x10000006006019019002a02c00000000006000604f01a0000190018801c0),
([a0,b0,f8,d1,c5,c0,c6,c7,c8],0x103000001d0030505002c02c00002a03000001d0001d01a801a00005005b01c0),
([a0,b0,d9,d5,c5,c0,c6,c7,c8],0x100000000000000000000000003c004a018d0000004901c0),
([a0,b0,e3,d5,c5,c0,c6,c7,c8],0x100000000000000000000000001ef001ef018d0000005801c0),
([a0,b0,g8,d5,c5,c0,c6,c7,c8],0x100000000000000000000000001f8001f8018d0000004d01c0),
([a0,b0,e4,d3,c5,c0,c6,c7,c8],0x102900030002901905f06029002d06002830029000060604f060190604f0190190188019019018801880),
([a0,b0,f8,d7,c5,c0,c6,c7,c8],0x105900000002901ad0002902e301d0007059000001d00001d01f90000005b01c0),
([a0,b0,e3,d3,c5,c0,c6,c7,c8],0x102902900000290002902900000283000290001cc07a039a039a001cc039939a00058000580580),
([a0,b0,e8,d3,c5,c0,c6,c7,c8],0x100000007005f029028002d290290000303000280702cb02cb003d03d0001b0001b01b0),
([a0,b0,g8,d7,c5,c0,c6,c7,c8],0x10590059000005900590059003000700590007e019b039c039c0019b01f939c0004d0004d04d0),
([a0,b0,e8,d7,c5,c0,c6,c7,c8],0x100000000705f02900702e5902900000000280703be03be003d03d0001b0001b01b0),
([a0,b0,d9,c5,d4,c0,c6,c7,c8],0x1000000000000000000000000004a001a000004901e018e0),
([a0,b0,d5,c5,d4,c0,c6,c7,c8],0x1000000000000000000001e00000018d001a000001c0018e0),
([a0,b0,d3,c5,d4,c0,c6,c7,c8],0x10006f006f0028306f00001e00601e019f000602d290060604f0604f01e0601e01e04901e04901e0490),
([a0,b0,d7,c5,d4,c0,c6,c7,c8],0x1007b007b0007b070000001d01e0019f001d059001d01d01a801d01a801e01d01e01e04901e04901e0490),
([a0,b0,c5,e0,d4,c0,c6,c7,c8],0x1000000000000000000000000006801a0000001fb018e01fb0),
([a0,b0,c5,g9,d4,c0,c6,c7,c8],0x1000000000000000000000000004e01a0000001fc018e01fc0),
([a0,b0,e4,c5,d2,c0,c6,c7,c8],0x100000607c0003b000000190000000060004f001a0000019001fa0),
([a0,b0,d5,c5,d2,c0,c6,c7,c8],0x10007a00006c000007a00190190301003c03b003c03c04a03c04a01904a019019018801901901901880),
([a0,b0,d7,c5,d2,c0,c6,c7,c8],0x10700001d0000000700000703002e0001d0001f90000000001fa0),
([a0,b0,f8,c5,d8,c0,c6,c7,c8],0x103000001ae003a03a300030005001f03000001d0001a8001a0000050039f0),
([a0,b0,d5,c5,d8,c0,c6,c7,c8],0x1007e0000006c0007e00050507e01f003c03003c03c04a03c04a0504a050505b05050505b0),
([a0,b0,d3,c5,d8,c0,c6,c7,c8],0x101f28000601f0001f03002805005603028000302d30060604f0604f0506050505b05050505b0),
([a0,b0,c5,e0,d2,c0,c6,c7,c8],0x100000000000000000000000180006801a0000001ec01fa00),
([a0,b0,c5,e9,d2,c0,c6,c7,c8],0x10000007c0003b000000000000000003801a0000005c01900),
([a0,b0,c5,g9,d8,c0,c6,c7,c8],0x103003003000300001f000000030303040404e0404e04e0407b01b903a80401b903a803a80),
([a0,b0,c5,e9,d8,c0,c6,c7,c8],0x10000007c001f03a3000000000000000003801a0000005c0500),
([a0,b0,d1,c5,c0,c9,c6,c7,c8],0x10002a019e00002a018018002a00004b02a002c4b00018018068068018018018a6800058058000189580),
([a0,b0,e3,c5,c0,c9,c6,c7,c8],0x1000000000058e0000000000000003ca03ca0018a0000580001890),
([a0,b0,d5,c5,c0,c9,c6,c7,c8],0x10000000000000000000000001ce018d01ce0018a0005801c0001890),
([a0,b0,d7,c5,c0,c9,c6,c7,c8],0x10748048070480000001d00700000705902e1ad04b004807039d039d039d001cc00058058000580),
([a0,b0,c5,e0,c0,c9,c6,c7,c8],0x100000000001800000000058f00000068018018a01800003cb018018903cb0),
([a0,b0,c5,d4,c0,c9,c6,c7,c8],0x100000000018000001800000000006801a0018a00001d8018e0018901d80),
([a0,b0,c5,d8,c0,c9,c6,c7,c8],0x101f4804801f04800001f0180001f0303a1ae000005004b01801806806801806801804801f03a903a901801ec03a90),
([a0,b0,d1,c5,c0,d6,c6,c7,c8],0x1000002a19e005d0040405d000005d07f002c37f00040404e04e0404018c4e0004d04d00018b4d0),
([a0,b0,g8,c5,c0,d6,c6,c7,c8],0x100000000005980000000000000003cc03cc0018c00004d00018b0),
([a0,b0,d5,c5,c0,d6,c6,c7,c8],0x10000000000000000000000001cd018d01cd0018c0004d01c00018b0),
([a0,b0,d3,c5,c0,d6,c6,c7,c8],0x102f2802802f002f00000630280000028002905f2d07f002802f039b039b039b0019b0004d04d0004d0),
([a0,b0,c5,g9,c0,d6,c6,c7,c8],0x1000000000040000000005990000004e04018c0400003cd04018b03cd0),
([a0,b0,c5,d4,c0,d6,c6,c7,c8],0x1000000000400000400000000004e01a0018c00001cf018e0018b01cf0),
([a0,b0,c5,d2,c0,d6,c6,c7,c8],0x102f6a002f002f006a0040406a0003b7c00000193007f040404e04e0404e0406a02f039e039e0401b9039e0),
([a0,b0,c5,c0,e5,c9,c6,c7,c8],0x10000000000000019a01800001990000001fe018a01fe02cd00001fd018902cc01fd0),
([a0,b0,c5,c0,e5,d6,c6,c7,c8],0x10000000000000059d04000059c0000003cf018c03cf059b00003ce018b059a03ce0),
([a0,b0,c5,c0,c9,d6,c6,c7,c8],0x100000000002f00029f000001c80000001c9018a018c01c902cf0001bf0189018b02ce01bf0),
([a0,b0,d1,c5,c0,c6,d0,c7,c8],0x102a0000019e05d02a0005d02a00005d302a02c4b04b0000003800019d3800001b00019c1b0),
([a0,b0,d5,c5,c0,c6,d0,c7,c8],0x107a000000006c0000000000000000058b0019d000000019c0),
([a0,b0,e8,c5,c0,c6,d0,c7,c8],0x1070000019f0002a8000000000004b00280703d03d803d8003d00001b0001b0),
([a0,b0,c5,d4,c0,c6,d0,c7,c8],0x106f0000000000000000019f00000000019d000000019c058c0),
([a0,b0,c5,e9,c0,c6,d0,c7,c8],0x101f000006c0000000000002a80004b0000380038006a01f05c03d9005c03d90),
([a0,b0,c5,c0,e5,c6,d0,c7,c8],0x102f00000000000019e0000019f0000003db0019d059f03db0003da0019c03da059e0),
([a0,b0,c5,c0,c6,d0,c7,j7,c8],0x10103dc02000000001ba001af06c001bb001b8019f000000005ab05aa0000005a905a80)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D8 : List StD := ([
([a0,b0,d3,d7,c0,c6,d0],0x101b802880288002e59029002d290290703d01db03d1db03d03d001b001b01b0),
([a0,b0,c5,d2,d8,c6,d0],0x101af003a3003b01f003ac000038038038005c03af05c05c03af0),
([a0,b0,c5,c0,c9,d6,d0],0x1010202f001d901d9001ab01ab01ab028d01ac01ac01ac028d028e01aa01aa028e01aa0),
([a0,b0,c5,j0,c6,c7,c8],0x10058a0398000000000000000000),
([a0,b0,i9,c0,c6,c7,c8],0x100589038f000000000000000000),
([a0,b0,d7,c5,d2,c0,c6,d0],0x1004c02bb04c00002ac00003002e004c000000000000),
([a0,b0,d3,c5,d8,c0,c6,d0],0x1003e02b803e03002b02aa02b3e0302b00302d003e01a903e01a902b03e02b07802b02b02b0780),
([a0,b0,d7,c5,c0,c9,c6,d0],0x101bb020002bc0005a0029c005902e1ad04b002e8038b038b038b05a02e805a028a028a05a05a028a0),
([a0,b0,c5,d8,c0,c9,c6,d0],0x101ba020006b000303a1ae0002ae0029e04b06b028c028c06b028c06b02ec038e038e06b02ec038e0),
([a0,b0,d3,c5,c0,d6,c6,d0],0x101b8010002b9030039039029b002902d5f07f00289038a038a038a039028903901da01da03903901da0),
([a0,b0,c5,d2,c0,d6,c6,d0],0x101af010003f03f0003b7c0002ad03029d07f03f01dc01dc03f01dc03f028b038d038d03f028b038d0),
([a0,b0,c5,c0,c9,d6,c6,d0],0x10000001001d900001ab000001ac0001ac028d001aa00028e01aa0),
([a0,b0,d5,c5,c0,d6,d0,c7],0x100002ad000390000000000004c9039000003903900),
([a0,b0,d1,c5,d8,c6,d0,c7],0x10029e001980002b19802ff02b02b019802c002b000038038003802b02b07802b02b0780),
([a0,b0,d1,d7,c0,c6,d0,c7],0x10029c0018f02fc04c00004c018f00004c04c04c029a04c04c029a0001b001b01b0),
([a0,b0,f8,c5,c0,c6,d0,c7],0x1004b006d0002b6d00006d06d00004c04c029a04c02b029a02b02b07802b02b0780),
([a0,b0,d5,d7,c0,c6,d0,c7],0x100002ac00000000000200004be03d0000001b00),
([a0,b0,g8,c5,c0,c6,d0,c7],0x1000030003900001000000004b9039000003903900),
([a0,b0,c5,d4,c0,d6,d0,c7],0x100003f00000002b9000000003f003f00003f004dc0),
([a0,b0,c5,d4,d8,c6,d0,c7],0x10000000000202b800000000380000005c004d90),
([a0,b0,c5,g9,c0,c6,d0,c7],0x100003f000100003000000003f003f00003f004cc0),
([a0,b0,c5,c0,d6,d0,c7,j7],0x1020000002ca01af0002c801b8000000004ec04eb000004ea04e90),
([a0,b0,d5,c5,c0,c9,d0,c8],0x100002ae0005a0000000000004c805a000005a05a00),
([a0,b0,d5,c5,c0,e5,c7,c8],0x100000000000000000004bf019900000199019900),
([a0,b0,d9,c5,c0,c9,c7,c8],0x10000000000001010000002f801bc000001bc01bc00),
([a0,b0,d5,d7,c0,c9,c7,c8],0x100000000000000000004bd01cc0000005800),
([a0,b0,g8,c5,c0,c9,c7,c8],0x1000000000000010000004b8038800000388038800),
([a0,b0,c5,d4,c0,c9,d0,c8],0x100006b00000002bc000000006b006b00006b004db0),
([a0,b0,c5,d4,c0,e5,c7,c8],0x1000000000000000000019a0019a000019a004da0),
([a0,b0,c5,d4,d8,c9,c7,c8],0x1000000000000000000068001800001ec004d80),
([a0,b0,c5,g9,c0,c9,c7,c8],0x10000000001000000000038c0038c000038c004cb0),
([a0,b0,d1,c5,d2,c6,d0,c8],0x10029d0000002fe02fd0002c0000000000000000),
([a0,b0,d1,d3,c0,c6,d0,c8],0x10029b003e7d02fb03e07d0003e07d302c0003e03e03e01a903e03e01a90001b001b01b0),
([a0,b0,e4,c5,c0,c6,d0,c8],0x1007f000000000202000003e00000000000),
([a0,b0,d5,d3,c0,c6,d0,c8],0x100002aa00000000000100004bc03d0000001b00),
([a0,b0,e3,c5,c0,c6,d0,c8],0x100000000000200000000000000000),
([a0,b0,d9,c5,d2,c6,c7,c8],0x10000000000001001000004a01dd000001dd01dd00),
([a0,b0,d1,c5,e9,c6,c7,c8],0x10000000019804ae0000000000000000000),
([a0,b0,d1,d7,d2,c6,c7,c8],0x1018f000000018f002e00000001d00000000000),
([a0,b0,f8,c5,d2,c6,c7,c8],0x106d00000006d000010010001d00000000000),
([a0,b0,d9,c5,c0,d6,c7,c8],0x10000000000020020000002f901bd000001bd01bd00),
([a0,b0,d5,d3,c0,d6,c7,c8],0x100000000000000000004bb019b0000004d00),
([a0,b0,e3,c5,c0,d6,c7,c8],0x100000000000002000000000000000),
([a0,b0,d9,d3,c0,c6,c7,c8],0x10000000000001000100002ee02ee000001e04900),
([a0,b0,d1,d3,d8,c6,c7,c8],0x101987d0000198007d0002d07d0198000060604f04f0604f050505b0505b05b0),
([a0,b0,d1,e8,c0,c6,c7,c8],0x100007d018f01be00001be000001be07d018f01be01be03d01be0001b001b01b0),
([a0,b0,f8,d3,c0,c6,c7,c8],0x106d7d00006d00000006d000107d06d02fa02fa04ad02fa050505b0505b05b0),
([a0,b0,d9,c5,d8,c6,c7,c8],0x1000000000002000000004a01de000001de01de00),
([a0,b0,p5,c5,c0,c6,c7,c8],0x100000000000200000000006e000000790),
([a0,b0,d9,d7,c0,c6,c7,c8],0x1000000000002000000002ef02ef000001e04900),
([a0,b0,C8,c5,c0,c6,c7,c8],0x1000000000000100000003ad028f06e000028f028f0790),
([a0,b0,e4,c5,d8,c6,c7,c8],0x10198000000000020002000600000000000),
([a0,b0,e4,d7,c0,c6,c7,c8],0x1018f000000000000002003ae00000000000),
([a0,b0,D1,c5,c0,c6,c7,c8],0x1000000000000000006d00006e000000790),
([a0,b0,d5,e8,c0,c6,c7,c8],0x10000000000000005f00004ba03d0000001b00),
([a0,b0,g8,d3,c0,c6,c7,c8],0x10000000000001000100004af019b0000004d00),
([a0,b0,e3,d7,c0,c6,c7,c8],0x100000000000000020000000000000),
([a0,b0,D2,c5,c0,c6,c7,c8],0x10000000000000000000006e000000790),
([a0,b0,c5,d4,d2,c6,d0,c8],0x10000000000102bb00000000380000005c004cf0),
([a0,b0,c5,e0,c0,c6,d0,c8],0x100000002000000000000000000000),
([a0,b0,c5,d4,d2,d6,c7,c8],0x100000000000000000004e00400001b9004ce0),
([a0,b0,c5,d4,e9,c6,c7,c8],0x100000000006c000000000380000005c004cd0),
([a0,b0,c5,g9,d2,c6,c7,c8],0x1000000000010000000004e00400001b9004ca0),
([a0,b0,c5,e0,c0,d6,c7,c8],0x100000000020000000000000000000),
([a0,b0,c5,e0,d8,c6,c7,c8],0x100000000002000000000000000000),
([a0,b0,c5,D5,c0,c6,c7,c8],0x1000000000000000000006e0000007900),
([a0,b0,c5,c0,c6,C9,c7,c8],0x104b04b00000000000000006e299000000792980000),
([a0,b0,c5,c0,c6,D0,c7,c8],0x104b004b0000000000000002990000002980000),
([a0,b0,c5,c0,c6,D4,c7,c8],0x102e0002e000000000000000000002980000),
([a0,b0,c0,e5,c6,D8,c7,c8],0x10000000000000002c000199003b803b8000199001c01990),
([a0,b0,c5,c0,c6,D3,c7,c8],0x102d00002d00000000000000000002980000),
([a0,b0,c5,c0,c6,D7,c7,c8],0x103a0003a000000000000002990000000000),
([a0,b0,c5,e5,c6,D9,c7,c8],0x10000000000000002c00019a001a019a00019a003b903b90),
([a0,b0,c5,c0,c6,D6,c7,c8],0x103b00003b00000000000002990000000000),
([a0,b0,c5,j0,c6,d0,c7,c8],0x103980000001ae07c06c001bb01b8019f00000003bd0588000003bc04ff0),
([a0,b0,i9,c0,c6,d0,c7,c8],0x1038f0000001ba01af06c001ad05f05f00000004fe03bb000004fd03ba0),
([a0,b0,c5,c0,c9,d0,j7,c8],0x1010000001ba02bf0001bb02bd000000004e804df000004de04dd0),
([a0,b0,c5,c0,e5,c7,j7,c8],0x10000000019e00006c000000004fc04fb000004fa04f90),
([a0,b0,d7,c5,d4,c0,c6,d0,c7],0x1002bc002bb00000000000000000000001eb00000001b000),
([a0,b0,d7,c5,e9,c0,c6,d0,c7],0x1000000000000002fc0000000000001eb0000000000),
([a0,b0,d5,c5,d8,c0,c6,d0,c7],0x1002ae0000000002aa000000000000000003800000001e90),
([a0,b0,e8,c5,d8,c0,c6,d0,c7],0x100000007070000002ff0000000000000000000001e90),
([a0,b0,d7,c5,c0,e5,c6,d0,c7],0x100000000004c0000000000000001eb000002ea001b0000),
([a0,b0,c5,d8,c0,e5,c6,d0,c7],0x100000000000000000002b00002ed003800000001e90000),
([a0,b0,d1,c5,c0,d6,c6,d0,c7],0x100002a00029d000029b00003907f000000000003f01e80000039001cb0),
([a0,b0,e8,c5,c0,d6,c6,d0,c7],0x1000070700000000000002c802d0000000001ee0039000001cb0),
([a0,b0,c5,e9,c0,d6,c6,d0,c7],0x100001f01f000000002ca03b0000000003f00001e800000002c900),
([a0,b0,d9,d1,c5,c0,c9,c7,c8],0x100000000001bc0002c00002a02a000000002f804aa000001bc004a900),
([a0,b0,d7,c5,d4,c0,c9,c7,c8],0x102bc000000001d000000000000000000000000001d80),
([a0,b0,d5,c5,d8,c0,c9,c7,c8],0x102ae00000000000000000000000001ce0000000000),
([a0,b0,d9,d1,c5,d2,c6,c7,c8],0x100000000000002c00002a0000000003c04a000000049f00),
([a0,b0,d9,d1,c5,c0,d6,c7,c8],0x100000000001bd0002c00000000000002f904ac000001bd004ab00),
([a0,b0,d9,d1,d3,c0,c6,c7,c8],0x100000000000002c00002a000000000049d04f00001e004901c0),
([a0,b0,d9,d1,c5,d8,c6,c7,c8],0x100000000000002c00000000000003c04a00000004a800),
([a0,b0,d9,e4,c5,c0,c6,c7,c8],0x100000000001dd00000002a0000000002ee04a000001dd004900),
([a0,b0,d9,d1,d7,c0,c6,c7,c8],0x100000000000002c0000000000000049e000001e004900),
([a0,b0,d9,f8,c5,c0,c6,c7,c8],0x100000000001de00000000000000002ef04a000001de004900),
([a0,b0,d3,c5,d4,c0,c6,d0,c8],0x1002b9002b8000300000000000000000001ea00000001b000),
([a0,b0,d5,c5,d2,c0,c6,d0,c8],0x1002ad0000000002ac00000300000000000000000000),
([a0,b0,d3,c5,e9,c0,c6,d0,c8],0x10000000000002e9002fb0000000000001ea0000000000),
([a0,b0,e8,c5,d2,c0,c6,d0,c8],0x100000002802800002e9002fe0000000000000000000000),
([a0,b0,d7,c5,d4,d2,c6,c7,c8],0x102bb00000000000000000000000000000000002ba0),
([a0,b0,d3,c5,d4,c0,d6,c7,c8],0x102b9000000006000000000000000000000000001cf0),
([a0,b0,d3,c5,d4,d8,c6,c7,c8],0x102b800000000000000000000000000000000002af0),
([a0,b0,d3,d7,d4,c0,c6,c7,c8],0x10000000000000000000000000038900000001c000),
([a0,b0,d5,c5,d2,c0,d6,c7,c8],0x102ad00000000000000000000000001cd0000000000),
([a0,b0,d5,c5,d2,d8,c6,c7,c8],0x1000000000000000000000000000000000000),
([a0,b0,d5,d7,d2,c0,c6,c7,c8],0x102ac00000000000000000000000002ab0000000000),
([a0,b0,d5,d3,d8,c0,c6,c7,c8],0x102aa00000000000000001f0000000002a90000000000),
([a0,b0,d3,c5,c0,e5,c6,d0,c8],0x100000000003e0000000000000001ea000002ea001b0000),
([a0,b0,d1,c5,c0,c9,c6,d0,c8],0x1000000029e000029c00005a04b000000000006b01df000005a001ca0),
([a0,b0,e8,c5,c0,c9,c6,d0,c8],0x100002802800000000000002bd02e0000000001ed005a000001ca0),
([a0,b0,c5,d2,c0,e5,c6,d0,c8],0x100000000000000000002fd00002ed0000000000000),
([a0,b0,c5,e9,c0,c9,c6,d0,c8],0x100000000000002bf03a0000000006b00001df00000002be00),
([a0,b0,d1,c5,c0,c9,d6,c7,c8],0x10000000000000001c800000000000029f01c9000001c8001bf0),
([a0,b0,d1,c5,d8,c9,c6,c7,c8],0x1029e0000000003a00005000000000000018000000000),
([a0,b0,d1,d7,c0,c9,c6,c7,c8],0x1029c0000000001d00002e0000000000000000000000),
([a0,b0,d1,c5,d2,d6,c6,c7,c8],0x1029d0000000003b00001900000000000004000000000),
([a0,b0,d1,d3,c0,d6,c6,c7,c8],0x1029b000000000600002d000000000004f00000001c0000),
([a0,b0,d1,c5,e9,c6,d0,c7,c8],0x1000000000002fc02fb02a800000000000000000000000),
([a0,b0,d1,e8,c0,c6,d0,c7,c8],0x1018f0000002ff02fe02a80000000000000003d000000000000),
([a0,b0,i9,c5,c0,c6,d0,c7,c8],0x1038f0002c802bd06c000001ad05f05f0002d02e00000000003bb00000003ba019c0),
([a0,b0,c5,j0,c0,c6,d0,c7,c8],0x103980002ca02bf019e01ae07c06c003b0000000000000003bd019d0000003bc000),
([a0,b0,c5,c0,c6,E0,d0,c7,c8],0x104ee0002d02e002c802bd06c000000000000000004ed00000019c0000),
([a0,b0,c5,c0,c6,E1,d0,c7,c8],0x104f80003b03a002ca02bf019e000000000000000019d000000004ef000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D7 : List StD := ([
([a0,b0,d5,d7,c0,c9,d0],0x100000000000003e802e800005a028a00),
([a0,b0,g8,c5,c0,c9,d0],0x1000000001000003de02df00002df02df00),
([a0,b0,c5,d4,d8,c9,d0],0x1000000000000028c006b0002ec003ec0),
([a0,b0,c5,g9,c0,c9,d0],0x1000001000000002eb002eb0002eb003ea0),
([a0,b0,d1,d7,d2,c6,d0],0x10000002e000004c0000000000),
([a0,b0,f8,c5,d2,c6,d0],0x100000001001004c0000000000),
([a0,b0,d5,d3,c0,d6,d0],0x100000000000003df028900003901da00),
([a0,b0,e3,c5,c0,d6,d0],0x10000000020000000000000),
([a0,b0,d1,d3,d8,c6,d0],0x10000002d02c00003e01a901a903e01a902b07802b0780780),
([a0,b0,f8,d3,c0,c6,d0],0x100000006d000103ab02de02de03ab02de02b07802b0780780),
([a0,b0,e4,c5,d8,c6,d0],0x100000002002003e0000000000),
([a0,b0,e4,d7,c0,c6,d0],0x10000000000202880000000000),
([a0,b0,g8,d3,c0,c6,d0],0x1000000000010003dd028900003901da00),
([a0,b0,e3,d7,c0,c6,d0],0x10000000000200000000000),
([a0,b0,c5,d4,d2,d6,d0],0x100000000000001dc003f00028b003eb0),
([a0,b0,c5,g9,d2,c6,d0],0x1000000100000001dc003f00028b003e90),
([a0,b0,c5,e0,c0,d6,d0],0x10000020000000000000000),
([a0,b0,c5,e0,d8,c6,d0],0x10000002000000000000000),
([a0,b0,c5,j0,d6,d0,c7],0x100007c0001b8000000048c048b000048a04890),
([a0,b0,i9,c0,d6,d0,c7],0x100001af0005f000000048803ff00003fe03fd0),
([a0,b0,c5,j0,c9,d0,c8],0x100001ae0001bb00000003fc03fb00003fa03f90),
([a0,b0,i9,c0,c9,d0,c8],0x100001ba0001ad00000003f803ef00003ee03ed0),
([a0,b0,c5,j0,e5,c7,c8],0x10000000000000049c049b000049a04990),
([a0,b0,i9,c0,e5,c7,c8],0x100000000000000498048f000048e048d0),
([a0,b0,d3,d7,d4,c0,c6,d0],0x100000000000000000001db0000001b000),
([a0,b0,d5,c5,d2,d8,c6,d0],0x10000000000000000000000000000),
([a0,b0,e8,c5,d2,d8,c6,d0],0x100000070000000000000000000000),
([a0,b0,d3,d7,e9,c0,c6,d0],0x100000002e90000000000001db000000000),
([a0,b0,d1,c5,c0,c9,d6,d0],0x100000000001ab00000000001d901ac00001ab001aa0),
([a0,b0,e8,c5,c0,c9,d6,d0],0x100070000000002d02e0000000028d01ab000001aa0),
([a0,b0,d3,d7,c0,e5,c6,d0],0x10000002880000000000001db00002ea001b0000),
([a0,b0,c5,e9,c0,c9,d6,d0],0x1000000003b03a00000001d900001ac00000028e00),
([a0,b0,c5,d2,d8,e5,c6,d0],0x100000000000003ac0002ed000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D6 : List StD := []
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := by intro s h; cases h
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
theorem b14_C8x1:lv false b14_T b14_t 7 b14_D7 b14_D8 1:=lF (by decide +kernel)
theorem b14_C8x2:lv false b14_T b14_t 7 b14_D7 b14_D8 2:=lF (by decide +kernel)
theorem b14_C8x3:lv false b14_T b14_t 7 b14_D7 b14_D8 3:=lF (by decide +kernel)
theorem b14_C8x4:lv false b14_T b14_t 7 b14_D7 b14_D8 4:=lF (by decide +kernel)
theorem b14_C8x5:lv false b14_T b14_t 7 b14_D7 b14_D8 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 24 b14_D8 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  · exact b14_C8x1
  · exact b14_C8x2
  · exact b14_C8x3
  · exact b14_C8x4
  · exact b14_C8x5
  ))
theorem b14_C9x0:lv false b14_T b14_t 8 b14_D8 b14_D9 0:=lF (by decide +kernel)
theorem b14_C9x1:lv false b14_T b14_t 8 b14_D8 b14_D9 1:=lF (by decide +kernel)
theorem b14_C9x2:lv false b14_T b14_t 8 b14_D8 b14_D9 2:=lF (by decide +kernel)
theorem b14_C9x3:lv false b14_T b14_t 8 b14_D8 b14_D9 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I9 : LevelN false b14_T 9 b14_D9 := levelStep b14_B b14_W b14_I8 (chunks 24 b14_D9 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C9x0
  · exact b14_C9x1
  · exact b14_C9x2
  · exact b14_C9x3
  ))
theorem b14_C10x0:lv false b14_T b14_t 9 b14_D9 b14_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I10 : LevelN false b14_T 10 b14_D10 := levelStep b14_B b14_W b14_I9 (chunks 24 b14_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C10x0
  ))
theorem b14_C11x0:lv false b14_T b14_t 10 b14_D10 b14_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I11 : LevelN false b14_T 11 b14_D11 := levelStep b14_B b14_W b14_I10 (chunks 24 b14_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C11x0
  ))
theorem b14_L : LowN false b14_R b14_T 12 := lowSearch b14_B b14_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b14_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b14_T
theorem graph_proper : proper graph := (baseOK_ok b14_B).prop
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
  have b := baseOK_ok b14_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b14_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b14_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282260512564446666521520771749117952 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [17, 13]⟩]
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
  exact excludes b14_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b7_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109568__k12

theorem PEqualNP.Outside.V_meta_109568__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512564446666521520771749117952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512564446666521520771749117952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109568__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109568__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109568__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109568__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
