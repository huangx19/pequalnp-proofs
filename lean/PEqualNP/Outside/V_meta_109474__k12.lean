import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109474__k12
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
  bif Nat.blt i 544 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 547 then (match t.seps[i-544]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 594 then (match t.kws[i-547]? with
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
  | i::l,c => bif Nat.blt i 544 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 547 then (match t.seps[i-544]? with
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
    cases h1 : Nat.blt i 544
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 547
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-544]? with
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
      cases h1 : Nat.blt i 544
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 547
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 594
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-547]? with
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
          cases hg : t.seps[i-544]? with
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
    (fun i _ ih c => bi (Nat.blt i 544)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 547)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 544))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 544)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 547)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 544))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 544 = i - 544 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-544]? <;> rfl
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
  bi (Nat.blt i 594) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 594
  · have g : ¬ i < 594 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 544 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 547 = false := by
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
def c5:=0xcccccccccccccccccccccccccccccccc
def c7:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c6:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c0:=0xffffffff00000000ffffffff00000000
def a0:=0xffffffffffffffff0000000000000000
def v1:=oA c5 c8
def D3:=oD c5 c8
def M1:=oD c8 c5
def M2:=oA c7 c8
def M3:=oD c7 c8
def Q7:=oA c7 c5
def e4:=oO c7 c5
def O0:=oD c7 c5
def z9:=oO c6 c8
def M4:=oD c8 c6
def Q8:=oA c6 c5
def e5:=oO c6 c5
def O1:=oD c6 c5
def d9:=oA c6 c7
def l4:=oO c6 c7
def D5:=oD c6 c7
def d7:=oA b0 c8
def E6:=oO b0 c8
def e9:=oA b0 c5
def i3:=oO b0 c5
def D4:=oD b0 c5
def e8:=oA b0 c7
def r5:=oO b0 c7
def c9:=oA b0 c6
def p4:=oO b0 c6
def j3:=oD b0 c6
def D6:=oD c6 b0
def d3:=oA c0 c8
def Q6:=oO c0 c8
def q8:=oD c0 c8
def w6:=oA c0 c5
def i4:=oO c0 c5
def M8:=oD c5 c0
def d0:=oA c0 c7
def r6:=oO c0 c7
def k2:=oD c0 c7
def M9:=oD c7 c0
def e3:=oA c0 c6
def q3:=oO c0 c6
def N0:=oD c6 c0
def d4:=oA c0 b0
def q9:=oO c0 b0
def N1:=oD b0 c0
def e0:=oA a0 c8
def d8:=oA a0 c5
def k1:=oO a0 c5
def f4:=oD a0 c5
def e6:=oA a0 c7
def n0:=oO a0 c7
def A2:=oD c7 a0
def e7:=oA a0 c6
def n4:=oO a0 c6
def A3:=oD c6 a0
def d1:=oA a0 b0
def n5:=oO a0 b0
def A4:=oD b0 a0
def d2:=oA a0 c0
def n6:=oO a0 c0
def A5:=oD c0 a0
def M5:=oD c7 D3
def M6:=oD c5 M3
def R1:=oO Q7 c8
def R7:=oA e4 c6
def A8:=oA e4 b0
def f7:=oA e4 c0
def m0:=oA e4 a0
def M7:=oA z9 c5
def A0:=oA z9 c7
def E7:=oA z9 b0
def E8:=oA z9 c0
def R8:=oA e5 c7
def f8:=oA e5 b0
def A9:=oA e5 c0
def m5:=oA e5 a0
def g9:=oA e5 e4
def s9:=oO d9 c8
def g5:=oA d9 b0
def F3:=oO d9 b0
def O2:=oD b0 d9
def g6:=oA d9 c0
def O3:=oD c0 d9
def B1:=oA d9 a0
def S3:=oO d9 a0
def B2:=oA l4 b0
def B3:=oA l4 c0
def F8:=oA l4 a0
def n7:=oO d7 c5
def f5:=oO d7 c7
def j7:=oO d7 c6
def q4:=oA d7 c0
def h7:=oA d7 a0
def B8:=oO d7 d9
def E9:=oA E6 c5
def F0:=oA E6 c6
def F1:=oA E6 c0
def v2:=oA E6 z9
def s8:=oO e9 c8
def F2:=oO e9 c6
def D7:=oO e9 Q8
def R9:=oA i3 c7
def p5:=oA i3 c6
def p6:=oA i3 c0
def m6:=oA i3 a0
def F9:=oA i3 e4
def d6:=oA i3 e5
def k0:=oA e8 c0
def r7:=oA e8 a0
def S4:=oO e8 a0
def A1:=oO e8 d9
def t8:=oA r5 c6
def G0:=oA r5 c0
def x6:=oA r5 a0
def x9:=oA r5 l4
def N8:=oD c5 c9
def N9:=oD c7 c9
def i9:=oA c9 c0
def o5:=oO c9 c0
def v3:=oD c0 c9
def o6:=oA c9 a0
def k4:=oO c9 a0
def H6:=oO c9 e4
def x2:=oA p4 c0
def y0:=oA p4 a0
def n8:=oO d3 c5
def j8:=oO d3 c7
def f6:=oO d3 c6
def h8:=oA d3 a0
def v5:=oO d3 d9
def F5:=oO d3 e9
def C2:=oO d3 e8
def j0:=oO d3 c9
def Q9:=oA Q6 c6
def R0:=oA Q6 b0
def N2:=oD b0 w6
def R2:=oO w6 Q8
def R3:=oO w6 e9
def p7:=oA i4 c7
def S0:=oA i4 c6
def p8:=oA i4 b0
def m7:=oA i4 a0
def d5:=oA i4 e4
def x3:=oA i4 e5
def T1:=oA i4 i3
def V5:=oO i4 c9
def N3:=oD b0 M8
def x7:=oO d0 c6
def N4:=oD c6 d0
def n9:=oO d0 b0
def w9:=oD b0 d0
def o0:=oA d0 a0
def k3:=oO d0 a0
def H2:=oO d0 e5
def r0:=oO d0 d9
def j6:=oO d0 d7
def V1:=oO d0 i3
def x5:=oO d0 e8
def S5:=oA r6 c6
def G1:=oA r6 b0
def x8:=oA r6 a0
def F4:=oA r6 r5
def N5:=oD c6 M9
def N6:=oD b0 e3
def r8:=oA e3 a0
def S8:=oO e3 a0
def B9:=oO e3 d7
def F6:=oO e3 e9
def v4:=oO e3 c9
def x4:=oA q3 b0
def y1:=oA q3 a0
def N7:=oO N0 D6
def f9:=oA d4 a0
def T2:=oO d4 a0
def T6:=oA d4 e4
def X6:=oA d4 z9
def T9:=oA d4 e5
def F7:=oO d4 d9
def P1:=oD d4 d9
def l5:=oA q9 a0
def j9:=oO e0 c5
def j1:=oO e0 c7
def j2:=oO e0 c6
def B0:=oO e0 v1
def T3:=oO e0 d9
def U2:=oA e0 i3
def T4:=oO e0 e8
def q2:=oO e0 c9
def U3:=oA e0 i4
def q1:=oO e0 d0
def T5:=oO e0 e3
def W5:=oA e0 d4
def I4:=oA e0 q9
def K9:=oO d8 c7
def L0:=oO d8 c6
def U4:=oO d8 d9
def f3:=oO d8 c9
def f2:=oO d8 d0
def S1:=oA k1 c7
def S2:=oA k1 c6
def m8:=oA k1 b0
def m9:=oA k1 c0
def v6:=oA k1 e4
def v7:=oA k1 e5
def G4:=oA k1 d7
def y2:=oA k1 i3
def G5:=oA k1 d3
def y4:=oA k1 i4
def U5:=oA k1 d4
def w7:=oD b0 f4
def w8:=oD c0 f4
def D9:=oD e4 f4
def E2:=oD e5 f4
def O6:=oD i3 f4
def O8:=oD i4 f4
def P0:=oD d4 f4
def S6:=oO e6 b0
def O4:=oD b0 e6
def S7:=oO e6 c0
def D8:=oD c0 e6
def q0:=oO e6 d9
def s1:=oO e6 d7
def p0:=oO e6 e8
def v9:=oO e6 d3
def k6:=oO e6 d0
def P4:=oD d4 e6
def W8:=oA e6 q9
def p9:=oA n0 c6
def i5:=oA n0 b0
def h9:=oA n0 c0
def y3:=oA n0 r5
def z2:=oA n0 c9
def B5:=oA n0 r6
def C4:=oA n0 d4
def E0:=oD b0 A2
def A6:=oD c0 A2
def P7:=oD d4 A2
def S9:=oO e7 b0
def E1:=oD b0 e7
def T0:=oO e7 c0
def O5:=oD c0 e7
def v8:=oO e7 d7
def k5:=oO e7 c9
def s2:=oO e7 d3
def p3:=oO e7 e3
def Q0:=oD d4 e7
def W9:=oA e7 q9
def i0:=oA n4 b0
def i6:=oA n4 c0
def B4:=oA n4 p4
def z1:=oA n4 d0
def y5:=oA n4 q3
def C6:=oA n4 d4
def A7:=oD b0 A3
def E3:=oD c0 A3
def Q3:=oD d4 A3
def r9:=oO d1 c0
def o8:=oD c0 d1
def T7:=oA d1 e4
def X8:=oA d1 z9
def U0:=oA d1 e5
def G3:=oA d1 i4
def k9:=oO d1 d0
def V2:=oA d1 r6
def W0:=oA d1 q3
def j5:=oO d1 d4
def O9:=oO d1 N1
def j4:=oA n5 c0
def I9:=oA n5 d3
def H5:=oA n5 d0
def s0:=oA n5 q9
def O7:=oD c0 A4
def o9:=oO A4 N1
def T8:=oA d2 e4
def Y9:=oA d2 z9
def U1:=oA d2 e5
def G2:=oA d2 i3
def V0:=oA d2 r5
def l0:=oO d2 c9
def V6:=oA d2 p4
def J4:=oA n6 d7
def H9:=oA n6 c9
def G6:=oA A8 e5
def t0:=oA A8 i4
def V3:=oA A8 k1
def G7:=oA f7 e5
def U7:=oA f7 i3
def a0e:=oO f7 d4
def V4:=oA f7 k1
def s5:=oA m0 e5
def U8:=oA m0 i3
def i7:=oA m0 i4
def J9:=oO E7 c5
def k8:=oA E7 q3
def q6:=oA E7 n4
def R6:=oA E8 E6
def y6:=oA E8 p4
def s4:=oA E8 n4
def R4:=oA R8 p4
def V7:=oA f8 i4
def a0g:=oO f8 d4
def W2:=oA f8 k1
def t7:=oA A9 i3
def W3:=oA A9 k1
def i8:=oA m5 i3
def V8:=oA m5 i4
def w2:=oA g9 i3
def H1:=oO g9 c9
def w3:=oA g9 i4
def I1:=oO g9 d0
def a0d:=oA g9 q9
def U6:=oA g9 k1
def K2:=oO g5 d3
def C5:=oO g5 d0
def P3:=oO g5 N1
def l7:=oO g5 e6
def U9:=oO g5 e7
def G8:=oO g5 d1
def R5:=oA F3 c5
def P2:=oD c0 O2
def J6:=oO g6 d7
def C3:=oO g6 c9
def V9:=oO g6 e6
def l6:=oO g6 e7
def G9:=oO g6 d2
def Y1:=oO B1 d7
def Z3:=oO B1 d3
def B6:=oA n7 c0
def B7:=oA n7 a0
def q7:=oA n7 i4
def J5:=oO n7 d0
def I5:=oA n7 k1
def k7:=oA f5 c0
def t9:=oA f5 a0
def I2:=oA f5 r6
def X2:=oA f5 d4
def g7:=oA f5 n0
def X4:=oA f5 d1
def X3:=oA f5 d2
def X5:=oA f5 n6
def y7:=oA j7 a0
def I3:=oA j7 q3
def C7:=oA j7 n4
def X7:=oA j7 d2
def C0:=oO q4 e9
def y8:=oO q4 e8
def a0c:=oO q4 d8
def a0r:=oO q4 f7
def a0v:=oO q4 f8
def Z1:=oO q4 g5
def X9:=oO q4 g6
def w0:=oO h7 e9
def s3:=oO h7 e8
def w4:=oO h7 d0
def a0z:=oO h7 f8
def a00:=oO h7 g5
def Y0:=oO h7 B1
def I6:=oA p6 k1
def W4:=oA m6 i4
def u3:=oA F9 i4
def K1:=oO d6 d3
def u5:=oA d6 i4
def K8:=oO d6 e0
def u6:=oA d6 k1
def u8:=oO d6 q4
def W6:=oO k0 e6
def g0:=oO k0 d1
def H0:=oO k0 d2
def L1:=oO k0 f8
def C9:=oO k0 h7
def Z5:=oO r7 d3
def z4:=oO r7 d0
def P6:=oO r7 N1
def Z6:=oO r7 q4
def a0A:=oA S4 f5
def X0:=oA t8 n0
def I7:=oA G0 n0
def z0:=oA x6 q9
def a0a:=oO x9 d8
def H7:=oA x9 n0
def W7:=oO i9 e7
def I0:=oO i9 d1
def g4:=oO i9 d2
def L3:=oO i9 f7
def a03:=oO i9 h7
def z3:=oA o5 a0
def H8:=oA o5 n6
def K5:=oO o6 d3
def I8:=oO o6 e3
def Q2:=oO o6 N1
def Z7:=oO o6 q4
def D2:=oA k4 d3
def L4:=oA k4 d0
def z8:=oA H6 n0
def C1:=oA n8 a0
def K3:=oO n8 d0
def J0:=oA n8 k1
def a0i:=oA n8 m6
def y9:=oA j8 a0
def C8:=oA j8 n0
def Y6:=oA j8 d1
def Y7:=oA j8 d2
def u2:=oA f6 a0
def g8:=oA f6 n4
def Y8:=oA f6 d1
def Z0:=oA f6 n5
def w5:=oO h8 c9
def w1:=oO h8 w6
def q5:=oO h8 d0
def a0y:=oO h8 f7
def a01:=oO h8 g6
def Z2:=oO h8 B1
def a02:=oO h8 k0
def Z4:=oO h8 r7
def D0:=oO h8 i9
def K4:=oO h8 o6
def a0u:=oO j0 d8
def K6:=oO j0 e7
def E5:=oD N2 A5
def J1:=oA p8 k1
def a0h:=oO m7 o6
def K7:=oO d5 e0
def u4:=oA d5 k1
def u7:=oO d5 q4
def a07:=oO x7 d8
def H3:=oA x7 n4
def H4:=oA n9 n5
def X1:=oO o0 d9
def J8:=oO o0 d7
def J3:=oO o0 e8
def Y2:=oO o0 q4
def J7:=oO o0 h7
def a0f:=oO o0 m6
def D1:=oA k3 d7
def L2:=oA k3 c9
def z6:=oA H2 n4
def a0q:=oO j6 d8
def K0:=oO j6 e6
def Y4:=oO r8 d7
def z5:=oO r8 c9
def Y5:=oO r8 q4
def Y3:=oO r8 h7
def a0B:=oA S8 f6
def J2:=oA x4 n4
def Z9:=oA X6 n4
def a0j:=oA j9 T1
def Z8:=oA j1 d4
def l8:=oA j1 G0
def a0k:=oA j1 F4
def l9:=oA j2 x4
def a04:=oO U2 c7
def a0x:=oO q2 d8
def a05:=oO U3 c6
def a0w:=oO q1 d8
def a0l:=oO W5 c6
def s7:=oO W5 d6
def s6:=oO W5 d5
def a09:=oA f3 c7
def a0b:=oA f3 c0
def a0t:=oO f3 q4
def a0s:=oO f3 h8
def L9:=oO f3 o0
def a06:=oA f2 c6
def a08:=oA f2 b0
def a0p:=oO f2 q4
def a0o:=oO f2 h7
def M0:=oO f2 o6
def E4:=oD c0 w7
def P5:=oD c0 O4
def P8:=oD c0 E0
def P9:=oD b0 A6
def Q1:=oD c0 E1
def Q4:=oD c0 A7
def Q5:=oD b0 E3
def L6:=oO X8 d8
def a0m:=oO I9 c6
def a0n:=oO J4 c7
def L5:=oO i7 h7
def L8:=oO i7 h8
def u9:=oO i7 W5
def a0F:=oA J9 i0
def a0D:=oO k8 U0
def L7:=oO i8 h8
def v0:=oO i8 W5
def a0C:=oO k7 T8
def a0E:=oA K3 h9
def b0_T : Nat := 0xf880f880f880f880f880f880f880f880
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [594]
def b0_P : List Nat := []
noncomputable def b0_D4 : List StD := ([
([c8,c5,c7,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([v1,c7,c6],0x1000),
([M1,c8,c7,c6],0x1000000),
([v1,c8,c7,c6],0x1000000),
([D3,c5,c7,c6],0x1000000),
([v1,c5,c7,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([v1,c7,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_L : LowN true b0_R b0_T 5 := lowSearch b0_B b0_I4 (by decide +kernel)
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
def b1_d : List Nat := [594]
def b1_P : List Nat := []
noncomputable def b1_D4 : List StD := ([
([c8,c5,c7,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([M4,c5,c7,c6],0x1000000),
([D3,c5,c7,c6],0x1000000),
([M3,c5,c7,c6],0x1000000),
([v1,c5,c7,c6],0x1000000),
([M2,c5,c7,c6],0x1000000),
([c5,c7,c6,z9],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D2 : List StD := ([
([M5,c5,c6],0x1000),
([c5,A0,c6],0x1000),
([M6,c7,c6],0x1000),
([M7,c7,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
([c8,c5,c7],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D4 : List StD := ([
([c8,c5,c7,c6],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
def b4_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := []
noncomputable def b4_D3 : List StD := ([
([c8,c5,c7,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
theorem b4_C3x0:lv true b4_T b4_t 2 b4_D2 b4_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 24 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
theorem b4_L : LowN true b4_R b4_T 4 := lowSearch b4_B b4_I3 (by decide +kernel)
def b5_T : Nat := 0xfeeefa00c0000000feeefa00c0000000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,40,41),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,9,41)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0x5500550055005500,5,[1, 4, 2, 5]) := mkSlice (w:=8) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0x5555000055550000,5,[2, 3, 1, 5]) := mkSlice (w:=16) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S6 : SliceN true b5_R b5_T (0xcc00cc00cc00cc00,5,[0, 2, 4, 5]) := mkSlice (w:=10) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S7 : SliceN true b5_R b5_T (0x3333333300000000,4,[2, 4, 0, 3]) := mkSlice (w:=32) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S8 : SliceN true b5_R b5_T (0xf0f00000f0f00000,5,[0, 1, 3, 5]) := mkSlice (w:=20) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S9 : SliceN true b5_R b5_T (0xf0f0f0f00000000,4,[1, 3, 0, 4]) := mkSlice (w:=32) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S10 : SliceN true b5_R b5_T (0xff000000ff000000,5,[0, 1, 2, 5]) := mkSlice (w:=24) b5_B b3_B b3_L (by decide +kernel)
def b5_Z : List SliceD := [(0x4444444444444444,5,[2, 3, 4, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0x5500550055005500,5,[1, 4, 2, 5]),(0x5555000055550000,5,[2, 3, 1, 5]),(0x4040404040404040,4,[3, 4, 5]),(0xcc00cc00cc00cc00,5,[0, 2, 4, 5]),(0x3333333300000000,4,[2, 4, 0, 3]),(0xf0f00000f0f00000,5,[0, 1, 3, 5]),(0xf0f0f0f00000000,4,[1, 3, 0, 4]),(0xff000000ff000000,5,[0, 1, 2, 5])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,b5_S6,b5_S7,b5_S8,b5_S9,b5_S10,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(0,[]),(3,[]),(4,[]),(2,[]),(10,[]),(9,[]),(6,[]),(1,[]),(5,[]),(8,[]),(10,[(3,0,3)]),(2,[(0,0,2)]),(10,[(1,0,1)]),(1,[(0,0,1)]),(10,[(1,0,2)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x3eeefa00000000003eeefa00000000000000000000000000000000000000000004ee3a00c000000004ee3a00c0000000000000000000000000000000000000001004fa00c00000001004fa00c00000000000000000000000000000000000000010005a00c000000010005a00c00000000000000000000000000000000000000004441200c000000004441200c00000000000000000000000000000000000000002220a004000000002220a0040000000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,594]
def b5_P : List Nat := [13,15,14,12]
noncomputable def b5_D8 : List StD := ([
([c8,c5,c7,c6,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([D5,c8,c5,c6,b0,c0],0x1000000000000000),
([c8,c5,d9,c6,b0,c0],0x1000000000000000),
([D4,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,e9,c7,c6,b0,c0],0x1000000000000000),
([q8,c5,c7,c6,b0,c0],0x1000000000000000),
([d3,c5,c7,c6,b0,c0],0x1000000000000000),
([M8,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([M9,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([N0,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([N1,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([c8,e9,c5,c7,c6,b0,c0],0x1000000000000000000000),
([c8,w6,c5,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,d9,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,d0,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,e3,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,d4,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([c8,e9,c7,c6,d4,c0],0x1000000000000000),
([c8,c5,d9,e3,b0,c0],0x1000000000000000),
([q8,c5,d9,c6,b0,c0],0x1000000000000000),
([q8,e9,c7,c6,b0,c0],0x1000000000000000),
([e9,s8,c7,c6,b0,c0],0x10001000100000001040),
([c5,d9,s9,c6,b0,c0],0x100020000020000320003),
([N4,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([N2,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([q8,c5,c7,e3,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,N5,c6,b0,c0],0x1000000000000000000000),
([q8,c5,c7,c6,d4,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,N3,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D5 : List StD := []
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := by intro s h; cases h
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_C7x0:lv true b5_T b5_t 6 b5_D6 b5_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  ))
theorem b5_C8x0:lv true b5_T b5_t 7 b5_D7 b5_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 24 b5_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  ))
theorem b5_L : LowN true b5_R b5_T 9 := lowSearch b5_B b5_I8 (by decide +kernel)
def b6_T : Nat := 0xffeefa00c0000000ffeefa00c0000000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,40,41),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,9,41)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b6_B b0_B b0_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S3 : SliceN true b6_R b6_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S4 : SliceN true b6_R b6_T (0x5555000055550000,5,[2, 1, 3, 5]) := mkSlice (w:=16) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S5 : SliceN true b6_R b6_T (0x5555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S6 : SliceN true b6_R b6_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b6_B b2_B b2_L (by decide +kernel)
theorem b6_S7 : SliceN true b6_R b6_T (0xcc00cc00cc00cc00,5,[0, 2, 4, 5]) := mkSlice (w:=10) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S8 : SliceN true b6_R b6_T (0x3333333300000000,5,[2, 0, 4, 3]) := mkSlice (w:=32) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S9 : SliceN true b6_R b6_T (0xf0f00000f0f00000,5,[0, 1, 3, 5]) := mkSlice (w:=20) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S10 : SliceN true b6_R b6_T (0xf0f0f0f00000000,5,[1, 0, 3, 4]) := mkSlice (w:=32) b6_B b3_B b3_L (by decide +kernel)
def b6_Z : List SliceD := [(0x4444444444444444,5,[2, 3, 4, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0x5500550055005500,5,[1, 2, 4, 5]),(0x5555000055550000,5,[2, 1, 3, 5]),(0x5555555500000000,4,[1, 2, 3, 4]),(0x4040404040404040,4,[3, 4, 5]),(0xcc00cc00cc00cc00,5,[0, 2, 4, 5]),(0x3333333300000000,5,[2, 0, 4, 3]),(0xf0f00000f0f00000,5,[0, 1, 3, 5]),(0xf0f0f0f00000000,5,[1, 0, 3, 4])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,b6_S5,b6_S6,b6_S7,b6_S8,b6_S9,b6_S10,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(0,[]),(3,[]),(4,[]),(10,[]),(1,[]),(2,[]),(7,[]),(6,[]),(9,[]),(8,[(0,0,3)]),(5,[]),(10,[(0,0,3)])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x3feefa00000000003feefa00000000000000000000000000000000000000000005ee3a00c000000005ee3a00c0000000000000000000000000000000000000001104fa00c00000001104fa00c00000000000000000000000000000000000000001005a00c000000001005a00c00000000000000000000000000000000000000000441200c000000000441200c00000000000000000000000000000000000000000220a004000000000220a0040000000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,594]
def b6_P : List Nat := [12]
noncomputable def b6_D8 : List StD := ([
([c8,c5,c7,c6,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D7 : List StD := ([
([D5,c8,c5,c6,b0,c0],0x1000000000000000),
([c8,c5,d9,c6,b0,c0],0x1000000000000000),
([D4,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,e9,c7,c6,b0,c0],0x1000000000000000),
([q8,c5,c7,c6,b0,c0],0x1000000000000000),
([d3,c5,c7,c6,b0,c0],0x1000000000000000),
([c8,c5,c7,c9,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,e3,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,d4,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D6 : List StD := ([
([c8,e9,d9,c6,b0,c0],0x100000100000000010),
([c8,c5,c7,e3,c6,d4,b0],0x1000000000000000000000),
([c8,c5,c7,c9,c6,d4,c0],0x1000000000000000000000),
([N7,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([N6,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([v3,c8,c5,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c9,e3,b0,c0],0x1000000000000000000000),
([c8,c5,c7,i9,c6,b0,c0],0x1000000000000000000000),
([q8,c5,c7,c9,c6,b0,c0],0x1000000000000000000000),
([c5,c7,c9,c6,v2,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D5 : List StD := ([
([c8,c5,c7,c9,e3,d4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D4 : List StD := []
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := by intro s h; cases h
theorem b6_C5x0:lv true b6_T b6_t 4 b6_D4 b6_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 24 b6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  ))
theorem b6_C6x0:lv true b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_C7x0:lv true b6_T b6_t 6 b6_D6 b6_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I7 : LevelN true b6_T 7 b6_D7 := levelStep b6_B b6_W b6_I6 (chunks 24 b6_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C7x0
  ))
theorem b6_C8x0:lv true b6_T b6_t 7 b6_D7 b6_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I8 : LevelN true b6_T 8 b6_D8 := levelStep b6_B b6_W b6_I7 (chunks 24 b6_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C8x0
  ))
theorem b6_L : LowN true b6_R b6_T 9 := lowSearch b6_B b6_I8 (by decide +kernel)
def b7_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) b7_B b3_B b3_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,5,[0, 1, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,594]
def b7_P : List Nat := []
noncomputable def b7_D6 : List StD := ([
([c8,c5,c7,c6,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([D6,c8,c5,c7,c6,b0],0x1000000000000000),
([j3,c8,c5,c7,c6,b0],0x1000000000000000),
([c8,c5,c7,c9,c6,b0],0x1000000000000000),
([c8,c5,c7,c6,b0,p4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([D6,j3,c8,c5,c7],0x10000000000),
([N9,c8,c5,c6,b0],0x10000000000),
([N8,c8,c7,c6,b0],0x10000000000),
([c8,c5,A1,c6,b0],0x10000000000),
([c8,D7,c7,c6,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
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
def b8_T : Nat := 0xfc800000fc800000fc800000fc800000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,18,26),(4,7,23)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) b8_B b1_B b1_L (by decide +kernel)
def b8_Z : List SliceD := [(0xffff0000,5,[0, 1, 2, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfc800000fc800000fc800000fc800000000000000000000000000000000000007c8000007c8000007c8000007c8000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c8000000000000000000000000000000000000004800000048000000480000004800000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D5 : List StD := ([
([c8,c5,c7,c6,b0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D4 : List StD := []
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := by intro s h; cases h
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_L : LowN true b8_R b8_T 6 := lowSearch b8_B b8_I5 (by decide +kernel)
def b9_T : Nat := 0xffecf000ffecf000ffecf000ffecf000
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b9_B b3_B b3_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfec00000fec00000fec00000fec000000000000000000000000000000000000130cf000130cf000130cf000130cf000000000000000000000000000000000000120f0000120f0000120f0000120f00000000000000000000000000000000000004c3000004c3000004c3000004c30000000000000000000000000000000000000241000002410000024100000241000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D5 : List StD := ([
([c8,c5,c7,c6,b0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D4 : List StD := []
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := by intro s h; cases h
theorem b9_C5x0:lv true b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  ))
theorem b9_L : LowN true b9_R b9_T 6 := lowSearch b9_B b9_I5 (by decide +kernel)
def b10_T : Nat := 0xfffef000fffef000fffef000fffef000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b10_B b3_B b3_L (by decide +kernel)
def b10_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xffe00000ffe00000ffe00000ffe000000000000000000000000000000000000010ef000010ef000010ef000010ef000000000000000000000000000000000000010f0000010f0000010f0000010f00000000000000000000000000000000000000430000004300000043000000430000000000000000000000000000000000000021000000210000002100000021000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D5 : List StD := ([
([c8,c5,c7,c6,b0],0x100001010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D4 : List StD := []
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := by intro s h; cases h
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
theorem b10_L : LowN true b10_R b10_T 6 := lowSearch b10_B b10_I5 (by decide +kernel)
def b11_T : Nat := 0xfffefcfcffcc0000f000000000000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b11_E : List (Nat × Nat × Nat) := [(0,112,113),(1,80,82),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,18,82)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b11_B b5_B b5_L (by decide +kernel)
theorem b11_S1 : SliceN true b11_R b11_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b11_B b6_B b6_L (by decide +kernel)
theorem b11_S2 : SliceN true b11_R b11_T (0x50505050505050505050505050505050,7,[1, 3, 4, 5, 6]) := mkSlice (w:=4) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S3 : SliceN true b11_R b11_T (0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]) := mkSlice (w:=8) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S4 : SliceN true b11_R b11_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 5, 6]) := mkSlice (w:=5) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S5 : SliceN true b11_R b11_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]) := mkSlice (w:=9) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S6 : SliceN true b11_R b11_T (0x40404040404040404040404040404040,5,[3, 4, 5, 6]) := mkSlice (w:=6) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S7 : SliceN true b11_R b11_T (0x44004400440044004400440044004400,5,[2, 4, 5, 6]) := mkSlice (w:=10) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S8 : SliceN true b11_R b11_T (0x33330000333300003333000033330000,7,[0, 2, 5, 3, 6]) := mkSlice (w:=16) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S9 : SliceN true b11_R b11_T (0x33333333000000003333333300000000,7,[0, 3, 4, 2, 6]) := mkSlice (w:=32) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S10 : SliceN true b11_R b11_T (0xf000f000f000f000f000f000f000f,6,[0, 4, 5, 1, 6]) := mkSlice (w:=0) b11_B b8_B b8_L (by decide +kernel)
theorem b11_S11 : SliceN true b11_R b11_T (0x50500000505000005050000050500000,5,[1, 3, 5, 6]) := mkSlice (w:=20) b11_B b3_B b3_L (by decide +kernel)
theorem b11_S12 : SliceN true b11_R b11_T (0xf0f0f0f0f0f0f0f0000000000000000,6,[0, 3, 5, 1, 4]) := mkSlice (w:=64) b11_B b9_B b9_L (by decide +kernel)
theorem b11_S13 : SliceN true b11_R b11_T (0x55005500000000005500550000000000,5,[1, 2, 4, 6]) := mkSlice (w:=40) b11_B b3_B b3_L (by decide +kernel)
theorem b11_S14 : SliceN true b11_R b11_T (0xff00ff00ff00ff0000000000000000,6,[0, 2, 4, 1, 5]) := mkSlice (w:=64) b11_B b9_B b9_L (by decide +kernel)
theorem b11_S15 : SliceN true b11_R b11_T (0xffff000000000000ffff000000000000,6,[0, 1, 2, 3, 6]) := mkSlice (w:=48) b11_B b10_B b10_L (by decide +kernel)
def b11_Z : List SliceD := [(0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[1, 2, 3, 4, 5, 6]),(0x50505050505050505050505050505050,7,[1, 3, 4, 5, 6]),(0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]),(0x40404040404040404040404040404040,5,[3, 4, 5, 6]),(0x44004400440044004400440044004400,5,[2, 4, 5, 6]),(0x33330000333300003333000033330000,7,[0, 2, 5, 3, 6]),(0x33333333000000003333333300000000,7,[0, 3, 4, 2, 6]),(0xf000f000f000f000f000f000f000f,6,[0, 4, 5, 1, 6]),(0x50500000505000005050000050500000,5,[1, 3, 5, 6]),(0xf0f0f0f0f0f0f0f0000000000000000,6,[0, 3, 5, 1, 4]),(0x55005500000000005500550000000000,5,[1, 2, 4, 6]),(0xff00ff00ff00ff0000000000000000,6,[0, 2, 4, 1, 5]),(0xffff000000000000ffff000000000000,6,[0, 1, 2, 3, 6])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,b11_S8,b11_S9,b11_S10,b11_S11,b11_S12,b11_S13,b11_S14,b11_S15,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(10,[]),(8,[]),(9,[]),(6,[]),(15,[]),(14,[]),(7,[]),(2,[]),(3,[]),(13,[]),(8,[(0,1,2)]),(0,[]),(1,[]),(0,[(0,0,5)]),(1,[(0,0,5)]),(2,[(0,0,4)]),(0,[(3,0,5)]),(1,[(3,0,5)]),(4,[]),(8,[(0,1,3)]),(11,[]),(0,[(0,1,4)]),(1,[(0,1,4)]),(8,[(0,1,4)]),(9,[(0,3,4)]),(8,[(2,1,4)]),(9,[(2,3,4)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(5,[]),(8,[(0,3,4)]),(8,[(2,3,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(0,[(0,3,5)]),(1,[(0,3,5)]),(3,[(0,3,4)]),(0,[(2,3,5)]),(1,[(2,3,5)]),(0,[(0,4,5)]),(1,[(0,4,5)]),(2,[(0,3,4)]),(0,[(2,4,5)]),(1,[(2,4,5)]),(1,[(3,0,5),(2,3,6)]),(1,[(3,0,5),(2,4,6)]),(0,[(3,0,5),(0,1,4)]),(1,[(3,0,5),(0,1,4)]),(7,[(0,0,2)]),(10,[(3,3,4)]),(4,[(3,0,4)]),(7,[(3,0,2)]),(14,[(3,1,4)]),(8,[(3,1,2)]),(0,[(3,0,5),(0,2,3)]),(1,[(3,0,5),(0,2,3)]),(6,[(0,0,1)]),(9,[(0,1,2)]),(5,[(3,0,4)]),(6,[(3,0,1)]),(12,[(3,1,4)]),(9,[(3,1,2)]),(0,[(3,0,5),(0,3,4)]),(1,[(3,0,5),(0,3,4)]),(15,[(3,1,4)]),(0,[(3,0,5),(0,3,5)]),(1,[(3,0,5),(0,3,5)]),(0,[(3,0,5),(0,4,5)]),(1,[(3,0,5),(0,4,5)]),(4,[(1,0,1)]),(9,[(0,1,3)]),(4,[(3,1,2)]),(4,[(3,1,3)]),(4,[(1,0,3)]),(4,[(2,2,3)]),(5,[(0,1,2)]),(0,[(0,1,4),(1,0,6)]),(1,[(0,1,4),(1,0,6)]),(0,[(0,1,4),(2,3,6)]),(1,[(0,1,4),(2,3,6)]),(0,[(0,1,4),(0,2,3)]),(1,[(0,1,4),(0,2,3)]),(0,[(0,1,4),(0,3,5)]),(1,[(0,1,4),(0,3,5)]),(10,[(0,1,4)]),(0,[(0,1,4),(0,4,5)]),(1,[(0,1,4),(0,4,5)]),(10,[(0,2,4)]),(4,[(0,1,2)]),(2,[(0,1,4)]),(4,[(0,1,4)]),(2,[(2,1,4)]),(4,[(2,1,4)]),(4,[(0,2,4)]),(4,[(2,2,4)]),(9,[(0,3,4),(2,2,5)]),(2,[(2,3,4)]),(4,[(2,3,4)]),(3,[(0,1,4)]),(4,[(0,3,4)]),(3,[(2,1,4)]),(5,[(1,0,3)]),(5,[(2,2,3)]),(0,[(0,2,3),(1,0,6)]),(1,[(0,2,3),(1,0,6)]),(0,[(0,2,3),(2,4,6)]),(1,[(0,2,3),(2,4,6)]),(0,[(0,2,3),(0,3,5)]),(1,[(0,2,3),(0,3,5)]),(0,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(0,4,5)]),(5,[(0,2,4)]),(3,[(2,3,4)]),(5,[(2,3,4)]),(5,[(2,2,4)]),(8,[(0,3,4),(2,2,5)]),(9,[(2,1,4)]),(5,[(0,3,4)]),(8,[(0,2,4)]),(0,[(0,3,4),(0,5,6)]),(1,[(0,3,4),(0,5,6)]),(0,[(0,3,4),(0,3,5)]),(1,[(0,3,4),(0,3,5)]),(0,[(0,3,4),(0,4,5)]),(1,[(0,3,4),(0,4,5)]),(0,[(0,3,5),(0,4,6)]),(1,[(0,3,5),(0,4,6)]),(0,[(0,3,5),(2,4,6)]),(1,[(0,3,5),(2,4,6)]),(8,[(2,2,4)]),(3,[(0,3,4),(2,2,5)]),(0,[(0,3,5),(0,4,5)]),(1,[(0,3,5),(0,4,5)]),(0,[(0,3,5),(2,4,5)]),(1,[(0,3,5),(2,4,5)]),(1,[(2,3,5),(1,0,6)]),(0,[(2,3,5),(2,4,6)]),(1,[(2,3,5),(2,4,6)]),(0,[(2,3,5),(0,4,5)]),(1,[(2,3,5),(0,4,5)]),(0,[(0,4,5),(0,3,6)]),(1,[(0,4,5),(0,3,6)]),(0,[(0,4,5),(2,3,6)]),(1,[(0,4,5),(2,3,6)]),(2,[(0,3,4),(2,2,5)]),(1,[(2,4,5),(1,0,6)]),(0,[(2,4,5),(2,3,6)]),(1,[(2,4,5),(2,3,6)]),(0,[(3,0,5),(0,1,4),(0,2,3)]),(1,[(3,0,5),(0,1,4),(0,2,3)]),(12,[(0,1,4)]),(4,[(3,0,4),(3,1,2)]),(0,[(0,1,4),(1,0,6),(2,3,6)]),(1,[(0,1,4),(1,0,6),(2,3,6)]),(9,[(2,2,3)]),(11,[(1,0,2)]),(0,[(0,1,4),(0,2,3),(0,3,5)]),(1,[(0,1,4),(0,2,3),(0,3,5)]),(0,[(0,1,4),(0,2,3),(0,4,5)]),(1,[(0,1,4),(0,2,3),(0,4,5)]),(5,[(0,1,2),(0,2,4)]),(9,[(0,2,4)]),(0,[(0,1,4),(0,3,5),(0,4,5)]),(1,[(0,1,4),(0,3,5),(0,4,5)]),(14,[(0,1,4)]),(4,[(0,1,2),(0,2,4)]),(0,[(0,2,3),(1,0,6),(2,4,6)]),(1,[(0,2,3),(1,0,6),(2,4,6)]),(8,[(2,2,3)]),(13,[(1,0,2)]),(0,[(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,2,3),(0,3,5),(0,4,5)]),(0,[(0,3,4),(0,3,5),(0,4,5)]),(1,[(0,3,4),(0,3,5),(0,4,5)]),(8,[(0,1,2),(0,2,4)]),(0,[(0,1,4),(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,1,4),(0,2,3),(0,3,5),(0,4,5)])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xffefcfcffcc00000000000000000000000000000000000000000000000000000032fcfc0fcc0000f0000000000000000000000000000000000000000000000003020030ffcc0000f000000000000000000000000000000000000000000000000102000033cc0000f0000000000000000000000000000000000000000000000000103030030c0000f0000000000000000000000000000000000000000000000000040c0c00cc000030000000000000000000000000000000000000000000000000020404004400001000000000000000))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,594]
def b11_P : List Nat := [13,21,72,53,61,19,18,54,58,26,151,85,119,24,57,88,89,30,50,49,62,60,32,34,35,36,41,51,20,23,94,42,29,37,17,59,112,128,129,12,87,108,109,173,174,63,64,97,27,113,31,132,133,143,144,22,28,40,165,48,56,52,73,76,91,120,121,122,123,124,125,130,70,153,154,78,163,164,167,168,105,171,172,45,46,47,55,66,67,68,69,86,93,95,25,99,101,115,14,15,33,156,176,177,170,149,150,152,161,96,116,65,77,83,84,90,92,98,100,103,104,110,111,114,118,175,155,157,158,159,160,162,166,169,71,74,75,79,80,81,82,102,106,107,117,126,127,131,134,135,136,137,138,139,140,141,142,145,146,147,148,16,38,39,43,44]
noncomputable def b11_D10 : List StD := ([
([c8,c5,c7,c6,b0,c0,a0],0x1000000000000000058105810581058105810581)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D9 : List StD := ([
([j3,c8,c5,c7,b0,c0,a0],0x100002020000002a02a002a0000000),
([c8,c5,c7,c9,b0,c0,a0],0x1000000020200000000794907949007949079490),
([k2,c8,c5,c6,b0,c0,a0],0x1000000000006006060000000),
([f4,c8,c7,c6,b0,c0,a0],0x1000000000004b704b704b704b704b70000004b7),
([c8,c5,d0,c6,b0,c0,a0],0x10000000000000000783e00783e0783e0783e0),
([c8,d8,c7,c6,b0,c0,a0],0x100000000002ca0000001cb1cc0001cb1cc01cb1cc0),
([A2,c8,c5,c7,c6,b0,c0,a0],0x10001a690000000001a021a0000606000600000001),
([A3,c8,c5,c7,c6,b0,c0,a0],0x10002f0000000002f02f00002a02a0002a00000001),
([A4,c8,c5,c7,c6,b0,c0,a0],0x1000000000000000002cb2cc000000000001),
([A5,c8,c5,c7,c6,b0,c0,a0],0x10000000000000000002cd2ce00000000001),
([O0,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([O1,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([f4,c8,c5,c7,c6,b0,c0,a0],0x100000000000000007000004b700000001),
([c8,c5,d9,c7,c6,b0,c0,a0],0x10003d000000000000003d03d00000606000106),
([c8,c5,e8,c7,c6,b0,c0,a0],0x10000000000002000000000006000010),
([c8,c5,d0,c7,c6,b0,c0,a0],0x10000000000000000000000003e00783e010),
([c8,c5,e6,c7,c6,b0,c0,a0],0x10001e1bf000000000000001e021e00000606000106),
([c8,c5,c7,c9,c6,b0,c0,a0],0x100000000000000000000000490079490100),
([c8,c5,c7,e3,c6,b0,c0,a0],0x10000000000000000000000002a00100),
([c8,c5,c7,e7,c6,b0,c0,a0],0x10006b000000000000006b06b000002a02a001002a),
([c8,c5,c7,c6,d4,b0,c0,a0],0x10000000000020000200000001cd38000101cd38021cd380),
([c8,c5,c7,c6,d1,b0,c0,a0],0x1000000004a004a002002020000000393a0393a003a390393a02393a0),
([c8,c5,c7,c6,b0,d2,c0,a0],0x1000000000000048048000000007a3b003b7a07a3b07a3b07a3b0),
([c8,c5,c7,c6,b0,c0,a0,k1],0x100000000000000000000001000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D8 : List StD := ([
([j3,k2,c8,c5,b0,c0,a0],0x100001800030003030300303000000),
([j3,f4,c8,c7,b0,c0,a0],0x102d000502e5004c04c004c00000000000),
([j3,c8,c5,d0,b0,c0,a0],0x100005030000001880001880000000),
([k2,c8,c5,c9,b0,c0,a0],0x1000040001800018029200029201802900029029029),
([f4,c8,c7,c9,b0,c0,a0],0x1000000001f2b00001af7d0001af7d00190002b1f01af7d),
([c8,c5,c7,c9,d1,c0,a0],0x1000000001c201c2000000005a5b05a5b0025a5b0),
([c8,c5,d0,c9,b0,c0,a0],0x1000000000000000018829c29d00000),
([k2,f4,c8,c6,b0,c0,a0],0x10018004007e403c003c03c00000000000),
([c8,c5,d0,c6,b0,d2,a0],0x10000028028000000000001bc5901bc5901bc5900),
([f4,c8,d0,c6,b0,c0,a0],0x10000002c2b00000001ae7c01ae7c000002c001ae7c),
([f4,c8,c7,c6,b0,c0,a0],0x1000000000000000000000),
([c8,D9,c7,c6,b0,c0,a0],0x10001a69000000000000003c03c000),
([c8,E2,c7,c6,b0,c0,a0],0x10002f2a9000000000000004c04c000),
([c8,O6,c7,c6,b0,c0,a0],0x1000000000000000002af0000),
([c8,O8,c7,c6,b0,c0,a0],0x10000000000000000002bf000),
([c8,c7,g9,c6,b0,c0,a0],0x10003d28f000000000000001990199000),
([c8,d0,d5,c6,b0,c0,a0],0x10000000000000000001e919c001e919c0),
([c8,c7,d5,c6,b0,c0,a0],0x1000000000000000000298000),
([c8,c7,c9,d6,b0,c0,a0],0x100000190000000000001f91a9001f91a900),
([c8,c7,c6,d6,b0,c0,a0],0x10000000000000000029e0000),
([A5,c8,c5,c7,c6,d1,b0,c0],0x10000000000000000002ad2ae0001980000000),
([A4,c8,c5,c7,c6,b0,d2,c0],0x1000000000000000002ba2bb00001d0000000),
([c8,c5,c7,c6,d1,b0,d2,c0],0x1000000000000000000000006c6d006c6d06c6d06c6d01d),
([A2,j3,c8,c5,c7,b0,c0,a0],0x10000303000003001c9301a001a0000001c90001a000301c9),
([A5,j3,c8,c5,c7,b0,c0,a0],0x100000000000000502d000000000030030),
([j3,c8,c5,d0,c7,b0,c0,a0],0x105000303005000050000030001880300000000),
([j3,c8,c5,e6,c7,b0,c0,a0],0x100003030303001e00500000501c8301e00301e00001c801c80032),
([v3,c8,c5,c7,c9,b0,c0,a0],0x1000000000000001900000001900000004929f2a8),
([A3,k2,c8,c5,c6,b0,c0,a0],0x100000000000001bd001bd0000001ed000000601ed),
([A4,k2,c8,c5,c6,b0,c0,a0],0x10000000000000040180000002000000602),
([w9,c8,c5,d0,c6,b0,c0,a0],0x100000000000000000000000000003e29a29b),
([f4,c8,w7,c7,c6,b0,c0,a0],0x100000000000000001ac01ac000071ac0000000),
([f4,c8,w8,c7,c6,b0,c0,a0],0x100000000000000001ad001ad00071ad0000000),
([o9,c8,c5,c7,c6,b0,c0,a0],0x10000000002be001d001d0006e6f0006e6f06e6f01d00000006f6e),
([o8,c8,c5,c7,c6,b0,c0,a0],0x1000002ac000000198019800004e4f0004e4f04e4f04e4f00000004f4e),
([E1,c8,c5,c7,c6,b0,c0,a0],0x1000006a06a000000000006a1fc06b0006b00006a00016a1fc),
([O5,c8,c5,c7,c6,b0,c0,a0],0x10001df0000000000000001ca0001ca000000011ca),
([v3,c8,c5,c7,c6,b0,c0,a0],0x10000000000000000000001f8000000011f8),
([O4,c8,c5,c7,c6,b0,c0,a0],0x10001e1de0001e001be0000000001be201e0001e0000000121be),
([w9,c8,c5,c7,c6,b0,c0,a0],0x1000000000000000000000000000012299),
([D8,c8,c5,c7,c6,b0,c0,a0],0x10000000068068000000001bf0681ee0001bf0000068001681ee),
([O2,c8,c5,c7,c6,b0,c0,a0],0x100000030030000002e03003203d0003d00003000123),
([O3,c8,c5,c7,c6,b0,c0,a0],0x10000000000000007f0007f0007f000000017f),
([k2,c8,c5,c9,c6,b0,c0,a0],0x100400000400004000002900022906018000002002),
([k2,c8,c5,e7,c6,b0,c0,a0],0x100000000000400000189001890060189000001ec001ec),
([c8,c5,c7,c6,d4,b0,d2,a0],0x1000000000000000000000018e18f018e18f00018e18f018e18f0),
([c8,c5,c7,c6,d4,d1,c0,a0],0x1000000000000000000000018c18d0018c18d0018c18d018c18d0),
([f4,c8,c7,c6,d4,b0,c0,a0],0x100001e80000000000005e5f0005f5e05e5f05e5f00001e80005e5f),
([c8,c5,c7,c6,f9,b0,c0,a0],0x100000000000000001d00000018a18b00018b18a018a18b018a18b01d),
([k2,c8,c5,c6,d1,b0,c0,a0],0x100000000040018000003f20003f2023f0180002020002),
([f4,c8,c7,c6,d1,b0,c0,a0],0x1000000000000000001b81b9001b91b80000000001b81b9),
([c8,c5,d0,c6,d1,b0,c0,a0],0x10000000001c00000000000000001eb1ea01ea1eb00),
([c8,c5,c7,c6,O9,b0,c0,a0],0x1000000000000000000000000012c82c9000198),
([c8,c5,c7,c6,A7,b0,c0,a0],0x10002f0000004a04a00000000004a0004a1fd02f014a1fd0002f),
([c8,c5,c7,c6,E0,b0,c0,a0],0x10001a0000001a0003f0000000003f003f201a03f20001a),
([j3,c8,c5,c7,b0,d2,c0,a0],0x100000000503002d000004d004d004d02d0000000),
([c8,c5,c7,c9,b0,d2,c0,a0],0x100000000000028029000000000001fb1fa0001fa1fb019),
([f4,c8,c7,c6,b0,d2,c0,a0],0x10000000000000000001bb1ba01ba1bb0000000001ba1bb),
([c8,c5,c7,c6,b0,O7,c0,a0],0x100000000000000000000000012b82b900001d),
([c8,c5,c7,c6,b0,E3,c0,a0],0x10000000000000000000000004d04d0004d),
([c8,c5,c7,c6,b0,A6,c0,a0],0x100000690000000480480000000048006901ef480481ef00069),
([A2,c8,c5,c7,c6,d4,b0,c0,a0],0x10001a0000000020000000000000060000000000038),
([A3,c8,c5,c7,c6,d4,b0,c0,a0],0x100000000000000000000000001bd0000000000038),
([c8,c5,d9,c7,c6,d4,b0,c0,a0],0x1000000000000000000000000000000006000380),
([c8,c5,e6,c7,c6,d4,b0,c0,a0],0x10001e0000000020000000000000000000006000380),
([c8,c5,c7,e7,c6,d4,b0,c0,a0],0x100000000000000000000000000000000189003800),
([o8,c8,c5,c7,c6,d1,b0,c0,a0],0x100000000000000000000000004e4f00000000000393a),
([c8,c5,c7,c6,f9,d1,b0,c0,a0],0x1000000000000000000000000000000002aa2ab0393a000),
([o9,c8,c5,c7,c6,b0,d2,c0,a0],0x10000000000000000000000006e6f0000000000003b),
([c8,c5,c7,c6,f9,b0,d2,c0,a0],0x100000000000000000000000000000002bc2bd003b000),
([c8,c5,c7,c6,d1,b0,d2,c0,a0],0x100000000000000000000001d00000006c6d00393a003b000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([c8,c5,c7,c6,d4,d1,d2],0x100000000000000005c5d05c5d005c5d05c5d01d),
([c8,c5,d0,c6,d1,b0,d2],0x1000007b0000000000019d19e0019d19e019d19e0028c),
([c8,c5,c7,c9,d1,d2,c0],0x100000001b00000000001aa1ab01aa1ab001aa1ab01d),
([j3,k2,f4,c8,b0,c0,a0],0x100002e1dc02d0180180002e002e002e0000407e00),
([j3,f4,c8,d0,b0,c0,a0],0x10500002e00502d0050000502c0002c002c0),
([j3,c8,c5,d0,b0,d2,a0],0x10000503005000501dd01dd00502d000000),
([j3,c8,d0,d5,b0,c0,a0],0x1050005000502e000502d002c0000002c02c),
([k2,f4,c8,c9,b0,c0,a0],0x100400007e0401901804018000401f001f0001f0),
([k2,c8,c5,c9,d1,c0,a0],0x100004000400040400228d04018001c00002),
([c8,c5,d0,c9,b0,d2,a0],0x1001b000280028029028001b0002802801b028a28b0028028019),
([f4,c8,d0,c9,b0,c0,a0],0x101b01b0002b02c001f02b001da1db019002b02b00002b02b01da1db),
([c8,c5,d0,c9,d1,c0,a0],0x101b0001c01c0001c01c001b0001c01c01b0028828901c01c0),
([w9,c8,d5,c6,b0,c0,a0],0x10001ff00000000019a19b00019a19b00000019a19b),
([v3,c8,c7,d6,b0,c0,a0],0x10001928e001900019000019019f1a8019f1a8000000019f1a8),
([k2,c8,c9,d6,b0,c0,a0],0x1004004000401907e01f0401901801f0000001f01f),
([o8,c8,c5,c7,c6,d1,b0,d2],0x10000000000000000000000000000),
([o9,c8,c5,c7,c6,d1,d2,c0],0x10000000000000000000000000000),
([f4,c8,c7,c6,d1,b0,d2,c0],0x10000000000000000000000000000),
([o8,c8,c5,c7,c6,d4,d1,a0],0x10000000000000000000000000000),
([o8,c8,c5,c7,c6,f9,b0,a0],0x10000000000000000000000000000),
([j3,D8,c8,c5,c7,b0,c0,a0],0x100000000000000000000030000000),
([o9,c8,c5,c7,c6,d4,d2,a0],0x10000000000000000000000000000),
([o9,c8,c5,c7,c6,f9,c0,a0],0x10000000000000000000000000000),
([o8,c8,c5,c7,c9,d1,c0,a0],0x100000000000000000000000000005a5b),
([f4,c8,w8,c7,c9,b0,c0,a0],0x10000000000000000000007d0000000),
([E1,k2,c8,c5,c6,b0,c0,a0],0x100000000000000000000000000060),
([o9,c8,c5,d0,c6,b0,d2,a0],0x1000000000000000000000000000059),
([f4,c8,w8,c7,c6,b0,d2,a0],0x10000000000000000000000000000),
([o8,c8,c5,c7,c6,b0,d2,a0],0x10000000000000000000000000000),
([o9,f4,c8,c7,c6,b0,c0,a0],0x100000000000000000000000000070),
([o8,f4,c8,c7,c6,b0,c0,a0],0x100000000000000000000000000070),
([E5,f4,c8,c7,c6,b0,c0,a0],0x100000000000000000000000000070),
([f4,E4,c8,c7,c6,b0,c0,a0],0x100000000000000000000070000000),
([f4,c8,w7,c7,c6,d1,c0,a0],0x10000000000000000000000000000),
([o9,c8,c5,c7,c6,d1,c0,a0],0x10000000000000000000000000000),
([f4,c8,w7,d0,c6,b0,c0,a0],0x10000000000000000000007c0000000),
([f4,c8,P0,c7,c6,b0,c0,a0],0x100000000000000000000070000000),
([P9,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([Q5,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([P8,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([Q4,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([Q0,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([P4,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([P1,c8,c5,c7,c6,b0,c0,a0],0x100000000000000000000000000001),
([c8,w7,w8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,P3,c7,c6,b0,c0,a0],0x100000000000000000000000000010),
([c8,c5,P2,c7,c6,b0,c0,a0],0x100000000000000000000000000010),
([c8,c5,P6,c7,c6,b0,c0,a0],0x100000000000000000000000000010),
([c8,c5,c7,P5,c6,b0,c0,a0],0x10001de00000000000000000000000100),
([c8,d0,t0,d5,c6,b0,c0,a0],0x10000000000001ce00000000000000019c0),
([c8,c5,c7,Q2,c6,b0,c0,a0],0x10001df00000000000000000000000100),
([c8,c5,c7,c6,Q1,b0,c0,a0],0x100000000000000000000000001000),
([c8,c7,c9,t7,d6,b0,c0,a0],0x10000000001d9000000000000000001a900),
([c8,c5,c7,c6,d4,d1,d2,a0],0x100000000000000001d0000005c5d000000),
([f4,c8,c7,c6,d4,b0,d2,a0],0x10000000000000000000000000000),
([c8,c5,d0,c6,f9,b0,d2,a0],0x1000000000000000000000000059000),
([c8,c5,c7,c6,d4,b0,E3,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,b0,A6,a0],0x10000000000000000000000000000),
([c8,c5,c7,c9,f9,d1,c0,a0],0x100000000000000000000000005a5b000),
([f4,c8,c7,c6,d4,d1,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,A7,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,E0,c0,a0],0x10000000000000000000000000000),
([f4,c8,c7,c6,f9,b0,c0,a0],0x100000000000000000007000000000),
([c8,c5,c7,c6,Q3,b0,c0,a0],0x100000000000000000000000001000),
([c8,c5,c7,c6,P7,b0,c0,a0],0x100000000000000000000000001000),
([c8,D9,c7,c6,d4,b0,c0,a0],0x10001a00000000000000000000003c000),
([c8,E2,c7,c6,d4,b0,c0,a0],0x10002f00000000000000000000004c000),
([c8,c7,g9,c6,d4,b0,c0,a0],0x10003d0000000000000000000000199000),
([k2,f4,c8,c6,d1,b0,c0,a0],0x10000000004000003c00000000000000),
([k2,c8,c5,c6,A7,b0,c0,a0],0x100000000000000000006000000000),
([j3,f4,c8,c7,b0,d2,c0,a0],0x1000000005000001dc000000000000000),
([j3,c8,c5,c7,b0,A6,c0,a0],0x100000000000000000030000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([c8,c5,d0,c9,d1,d2],0x1007b0001b00007b01b01cf1d801cf1d807b01b01fe),
([o9,o8,c8,c5,c7,c6,a0],0x1000000000000000000000),
([o8,c8,c5,c7,c9,d1,d2],0x1000000000000000000000),
([o9,c8,c5,d0,c6,d1,d2],0x1000000000000000000000),
([f4,c8,c7,c6,d4,d1,d2],0x1000000000000000000000),
([f4,E4,c8,d0,c6,b0,a0],0x1000000000000000000000),
([v3,c8,c7,t7,d6,b0,a0],0x1000001d90000000000000000),
([E5,f4,c8,c7,c9,c0,a0],0x1000000000000000000000),
([w9,c8,t0,d5,c6,c0,a0],0x1000000001ce0000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D5 : List StD := []
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := by intro s h; cases h
theorem b11_C6x0:lv true b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_C7x0:lv true b11_T b11_t 6 b11_D6 b11_D7 0:=lF (by decide +kernel)
theorem b11_C7x1:lv true b11_T b11_t 6 b11_D6 b11_D7 1:=lF (by decide +kernel)
theorem b11_C7x2:lv true b11_T b11_t 6 b11_D6 b11_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN true b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  ))
theorem b11_C8x0:lv true b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
theorem b11_C8x1:lv true b11_T b11_t 7 b11_D7 b11_D8 1:=lF (by decide +kernel)
theorem b11_C8x2:lv true b11_T b11_t 7 b11_D7 b11_D8 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN true b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  · exact b11_C8x1
  · exact b11_C8x2
  ))
theorem b11_C9x0:lv true b11_T b11_t 8 b11_D8 b11_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN true b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 24 b11_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  ))
theorem b11_C10x0:lv true b11_T b11_t 9 b11_D9 b11_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I10 : LevelN true b11_T 10 b11_D10 := levelStep b11_B b11_W b11_I9 (chunks 24 b11_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C10x0
  ))
theorem b11_L : LowN true b11_R b11_T 11 := lowSearch b11_B b11_I10 (by decide +kernel)
def b12_T : Nat := 0xfac08000fac08000fac08000fac08000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b0_B b0_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0xcccccccc,5,[0, 3, 2, 4]) := mkSlice (w:=2) b12_B b0_B b0_L (by decide +kernel)
theorem b12_S2 : SliceN true b12_R b12_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) b12_B b1_B b1_L (by decide +kernel)
theorem b12_S3 : SliceN true b12_R b12_T (0xff00ff00,5,[1, 0, 2, 4]) := mkSlice (w:=8) b12_B b1_B b1_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccc,5,[0, 3, 2, 4]),(0xf0f0f0f0,5,[0, 1, 3, 4]),(0xff00ff00,5,[1, 0, 2, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(2,[]),(1,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ac000007ac000007ac000007ac00000000000000000000000000000000000003a4080003a4080003a4080003a4080000000000000000000000000000000000052c0800052c0800052c0800052c080000000000000000000000000000000000010c0800010c0800010c0800010c08000000000000000000000000000000000000a4080000a4080000a4080000a408000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0,1,2,3]
noncomputable def b12_D6 : List StD := ([
([c8,c5,c7,c6,b0],0x1020303040203010120101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D5 : List StD := []
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := by intro s h; cases h
theorem b12_C6x0:lv true b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_L : LowN true b12_R b12_T 7 := lowSearch b12_B b12_I6 (by decide +kernel)
def b13_T : Nat := 0xffeefa00c0000000ffeefa00c0000000
def b13_R : List Nat := [0, 1, 2, 3, 4, 5]
def b13_E : List (Nat × Nat × Nat) := [(0,40,41),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,9,41)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b13_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 4, 3, 5]) := mkSlice (w:=4) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S4 : SliceN false b13_R b13_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S5 : SliceN false b13_R b13_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S6 : SliceN false b13_R b13_T (0x5555000055550000,5,[2, 1, 3, 5]) := mkSlice (w:=16) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S7 : SliceN false b13_R b13_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S8 : SliceN false b13_R b13_T (0xcc00cc00cc00cc00,5,[0, 2, 4, 5]) := mkSlice (w:=10) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S9 : SliceN false b13_R b13_T (0x3333333300000000,5,[2, 0, 4, 3]) := mkSlice (w:=32) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S10 : SliceN false b13_R b13_T (0xf0f00000f0f00000,5,[0, 1, 3, 5]) := mkSlice (w:=20) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S11 : SliceN false b13_R b13_T (0xf0f0f0f00000000,5,[1, 0, 3, 4]) := mkSlice (w:=32) b13_B b3_B (lower_down b3_L) (by decide +kernel)
def b13_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[0, 1, 4, 3, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0x5500550055005500,5,[1, 2, 4, 5]),(0x5555000055550000,5,[2, 1, 3, 5]),(0x4040404040404040,4,[3, 4, 5]),(0xcc00cc00cc00cc00,5,[0, 2, 4, 5]),(0x3333333300000000,5,[2, 0, 4, 3]),(0xf0f00000f0f00000,5,[0, 1, 3, 5]),(0xf0f0f0f00000000,5,[1, 0, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,b13_S5,b13_S6,b13_S7,b13_S8,b13_S9,b13_S10,b13_S11,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(5,[]),(6,[]),(11,[]),(3,[]),(9,[(0,0,3)]),(8,[]),(10,[]),(4,[]),(11,[(0,0,3)]),(0,[]),(1,[]),(2,[]),(7,[]),(4,[(0,0,2)]),(10,[(1,0,1)]),(5,[(0,0,2)]),(3,[(0,0,1)]),(8,[(1,0,1)]),(11,[(0,0,3),(1,1,4)]),(9,[(0,0,3),(1,1,4)]),(9,[(1,0,2)]),(11,[(1,0,2)])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[],[(44,27,42,30,15,41),(50,29,52,30,23,49),(41,52,42,49,39,44),(41,52,42,49,39,56),(49,42,52,41,39,50),(41,23,39,30,27,49),(49,15,39,30,29,41)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,14),(8,0),(0,22),(0,20)],0x5fe2fa00c00000005fe2fa00c0000000000000000000000000000000000000007fcefa00c00000007fcefa00c000000000000000000000000000000000000000001000c0000000ff001000c00000000000000000000000000000000000000000416eca00c0000000416eca00c0000000000000000000000000000000000000003feefa00000000003feefa00000000000000000000000000000000000000000005ee3a00c000000005ee3a00c0000000000000000000000000000000000000001104fa00c00000001104fa00c00000000000000000000000000000000000000001005a00c000000001005a00c00000000000000000000000000000000000000000441200c000000000441200c00000000000000000000000000000000000000000220a004000000000220a0040000000))
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,2,3,4,547,5,6,548,7,8,9,594]
def b13_P : List Nat := [549,550,10,13,11,12,551,16,19,20,552,553,21,22,14,15,17,18]
noncomputable def b13_D9 : List StD := ([
([c8,c5,c7,c6,b0,c0],0x100006060605050505030303036035)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D8 : List StD := ([
([c8,c5,d9,c6,b0,c0],0x1000000000000000),
([c8,e9,c7,c6,b0,c0],0x1000000000000000),
([d3,c5,c7,c6,b0,c0],0x1000000000040000303),
([c8,Q7,c5,c7,c6,b0,c0],0x1000100600005050000000404000),
([c8,Q8,c5,c7,c6,b0,c0],0x100000100005000000000000),
([c8,e9,c5,c7,c6,b0,c0],0x1000000200050000000000050),
([c8,w6,c5,c7,c6,b0,c0],0x10000040000000000000000),
([c8,c5,d9,c7,c6,b0,c0],0x10000060600000020000000600),
([c8,c5,e8,c7,c6,b0,c0],0x1000006000000004100000000),
([c8,c5,d0,c7,c6,b0,c0],0x10000000000000400000000),
([c8,c5,c7,c9,c6,b0,c0],0x100001000000000001000000),
([c8,c5,c7,e3,c6,b0,c0],0x10000000000000050000000),
([c8,c5,c7,c6,z9,b0,c0],0x10000000000000000000300),
([c8,c5,c7,c6,d4,b0,c0],0x10000000006000000000000),
([c8,c5,c7,c6,b0,E6,c0],0x10000000000000000003000),
([c8,c5,c7,c6,b0,p4,c0],0x10000000000000000030000),
([c8,c5,c7,c6,b0,c0,Q6],0x10000000000000000030000),
([c8,c5,c7,c6,b0,c0,q3],0x10000000000000000300000),
([c8,c5,c7,c6,b0,c0,q9],0x10000000000000000300000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D7 : List StD := ([
([c8,c5,c7,c6,b0,x2],0x1000000000000000),
([c8,e9,c7,c6,d4,c0],0x1000000000000000),
([c8,c5,c7,c6,x4,c0],0x1000000000000000),
([c8,c5,d9,e3,b0,c0],0x1000000000000000),
([c8,e9,d9,c6,b0,c0],0x1000000000020180000),
([d3,c5,d9,c6,b0,c0],0x10000000040000000),
([c8,c5,A0,c6,b0,c0],0x1000000000000000),
([c8,c5,A1,c6,b0,c0],0x1000000000000000),
([c8,c5,c7,v4,b0,c0],0x1000000000000000),
([d3,e9,c7,c6,b0,c0],0x10000004000000000),
([c8,E9,c7,c6,b0,c0],0x1000000000000000),
([c8,c5,r0,c6,b0,c0],0x1000000000000000),
([c8,D7,c7,c6,b0,c0],0x1000000000000000),
([c8,c5,x5,c6,b0,c0],0x1000000000000000),
([c8,R2,c7,c6,b0,c0],0x1000000000000000),
([c8,R3,c7,c6,b0,c0],0x1000000000000000),
([c5,R1,c7,c6,b0,c0],0x1000000000000000),
([e9,s8,c7,c6,b0,c0],0x100000280200001f00000),
([c5,s8,c7,c6,b0,c0],0x1000000000000000),
([c5,d9,s9,c6,b0,c0],0x1000000000000202a0290),
([c5,c7,s9,c6,b0,c0],0x1000000000000000),
([c5,c7,c6,v2,b0,c0],0x1000000000000000),
([c8,c5,c7,e3,c6,d4,b0],0x1000000000000000000000),
([c8,c5,c7,c9,c6,d4,c0],0x100100000000000000100000),
([c8,e9,c5,d9,c6,b0,c0],0x1000002000000000200000200),
([c8,w6,c5,d9,c6,b0,c0],0x1000000000000000000000),
([c8,e9,s8,c7,c6,b0,c0],0x1000000000000000000000),
([c8,e9,d9,c7,c6,b0,c0],0x1000000000000020020000002),
([c8,e9,d0,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,d9,s9,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c9,e3,b0,c0],0x101000000000000000100000),
([c8,c5,d9,c9,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,i9,c6,b0,c0],0x10000000000000000100000),
([c8,e9,c7,c9,c6,b0,c0],0x1000000000000000000000),
([d3,c5,c7,c9,c6,b0,c0],0x1010100100000000000000000),
([c8,c5,c7,F0,c6,b0,c0],0x1000000000000000000000),
([c8,c5,d9,e3,c6,b0,c0],0x1000000000000000000000),
([c8,e9,c7,e3,c6,b0,c0],0x1000000000000000000000),
([d3,c5,c7,e3,c6,b0,c0],0x10001001000000000470000000),
([c8,c5,c7,Q9,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,v4,c6,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,E7,b0,c0],0x1000000000000000000000),
([c5,c7,c9,c6,v2,b0,c0],0x100100000100000000000000),
([c8,c5,c7,c6,E8,b0,c0],0x1000000000000000000000),
([c8,e9,c7,c6,z9,b0,c0],0x1000000000000000000000),
([c8,e9,c7,c6,F2,b0,c0],0x10000000000200000000000),
([c8,c7,e3,c6,x3,b0,c0],0x10000000000000000700000),
([c8,c5,d9,c6,d4,b0,c0],0x1000000000000000000000),
([c8,e9,c7,c6,d4,b0,c0],0x1000000000000000000000),
([d3,c5,c7,c6,d4,b0,c0],0x10000010100041000000000000),
([c8,c5,c7,c6,R0,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,x4,b0,c0],0x1000000000000000000000),
([c8,c5,c7,c6,b0,F1,c0],0x1000000000000000000000),
([c8,c5,d9,c6,b0,E6,c0],0x1000000000000000000000),
([c8,c5,d9,c6,b0,F3,c0],0x10000000000000200000000),
([c8,c5,c6,d4,b0,F4,c0],0x10000000000000000100000),
([c8,c5,c7,c6,b0,x2,c0],0x1000000000000000000000),
([c8,c5,c7,e3,c6,d4,b0,c0],0x100000100000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([F5,c7,c6,b0,c0],0x1000000190000419),
([c5,v5,c6,b0,c0],0x1000000001a0041a),
([c8,c5,c7,c9,e3,d4],0x1000000000000000),
([c8,e9,c7,e3,c6,d4],0x1000000000000000),
([c8,c5,d9,e3,d4,b0],0x1000000000000000),
([c8,e9,c7,c6,E7,c0],0x1000000000000000),
([c8,e9,d9,c6,d4,c0],0x1000000000000000),
([c8,c5,d9,F0,b0,c0],0x1000000000000000),
([c8,e9,d9,e3,b0,c0],0x1000000000000000),
([d3,e9,d9,c6,b0,c0],0x10000000000000018018),
([c8,E9,d9,c6,b0,c0],0x1000000000000000),
([c8,R5,d9,c6,b0,c0],0x1000000000000000),
([e9,s8,d9,c6,b0,c0],0x100000200000200000),
([c5,s8,d9,c6,b0,c0],0x1000000000000000),
([c8,e9,A0,c6,b0,c0],0x1000000000000000),
([c8,e9,R4,c6,b0,c0],0x1000000000000000),
([e9,d9,s9,c6,b0,c0],0x100000000000002020),
([e9,c7,s9,c6,b0,c0],0x1000000000000000),
([c5,c7,c6,R6,b0,c0],0x100000000007001000),
([c5,c7,c6,j0,b0,c0],0x1000000000000000),
([c5,d9,c6,v2,b0,c0],0x10070000000000000),
([e9,c7,c6,v2,b0,c0],0x10010000000000000),
([c8,e9,d9,F2,b0,c0],0x100000200000000020),
([c8,c7,c6,F6,b0,c0],0x10000000007000000),
([c8,d9,e3,x3,b0,c0],0x1000000000001e0000),
([c8,e9,d9,c6,F3,c0],0x100000000020000002),
([c8,c5,c6,b0,F7,c0],0x10000000010000000),
([c8,e9,c6,d4,F4,c0],0x1000000000001d0000),
([d3,c5,c7,e3,c6,d4,b0],0x10010000000000000000000),
([c8,e9,c7,c6,E8,b0,c0],0x100000000000001b00000000),
([c8,c5,d9,c6,b0,F1,c0],0x1000000001c0000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D5 : List StD := ([
([c8,e9,d9,e3,d4],0x10000000000),
([F5,d9,c6,b0,c0],0x1000001900000),
([e9,v5,c6,b0,c0],0x1000000000180),
([c8,d9,F6,b0,c0],0x10000000000),
([c8,e9,c6,F7,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D4 : List StD := []
theorem b13_I4 : LevelN false b13_T 4 b13_D4 := by intro s h; cases h
theorem b13_C5x0:lv false b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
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
set_option maxRecDepth 100000 in
theorem b13_I8 : LevelN false b13_T 8 b13_D8 := levelStep b13_B b13_W b13_I7 (chunks 24 b13_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C8x0
  ))
theorem b13_C9x0:lv false b13_T b13_t 8 b13_D8 b13_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I9 : LevelN false b13_T 9 b13_D9 := levelStep b13_B b13_W b13_I8 (chunks 24 b13_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C9x0
  ))
theorem b13_L : LowN false b13_R b13_T 10 := lowSearch b13_B b13_I9 (by decide +kernel)
def b14_T : Nat := 0xfeccf000c0000000feccf000c0000000
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,56,57),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,12,44)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b14_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]) := mkSlice (w:=8) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0xffff0000ffff0000,7,[0, 2, 3, 1, 5]) := mkSlice (w:=16) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0xa0a0a0a0a0a0a0a0,5,[1, 4, 3, 5]) := mkSlice (w:=5) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0x5500550055005500,5,[1, 4, 2, 5]) := mkSlice (w:=8) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0x5555000055550000,5,[2, 3, 1, 5]) := mkSlice (w:=16) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S8 : SliceN false b14_R b14_T (0x4400440044004400,4,[2, 4, 5]) := mkSlice (w:=10) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S9 : SliceN false b14_R b14_T (0x5050000050500000,4,[1, 3, 5]) := mkSlice (w:=20) b14_B b2_B (lower_down b2_L) (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]),(0xffff0000ffff0000,7,[0, 2, 3, 1, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 4, 3, 5]),(0x5500550055005500,5,[1, 4, 2, 5]),(0x5555000055550000,5,[2, 3, 1, 5]),(0x4040404040404040,4,[3, 4, 5]),(0x4400440044004400,4,[2, 4, 5]),(0x5050000050500000,4,[1, 3, 5])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(0,[]),(1,[]),(2,[]),(3,[]),(8,[]),(9,[]),(6,[]),(5,[]),(4,[]),(2,[(0,3,4)]),(1,[(0,3,4)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x3eccf000000000003eccf00000000000000000000000000000000000000000000ecc3000c00000000ecc3000c000000000000000000000000000000000000000320cf000c0000000320cf000c0000000000000000000000000000000000000001200f000c00000001200f000c00000000000000000000000000000000000000004cc3000c000000004cc3000c00000000000000000000000000000000000000002441000400000000244100040000000))
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,594]
def b14_P : List Nat := []
noncomputable def b14_D8 : List StD := ([
([c8,c5,c7,c6,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
noncomputable def b14_D7 : List StD := ([
([d3,c5,c7,c6,b0,c0],0x1000000000000000),
([c8,w6,c5,c7,c6,b0,c0],0x1000000000000000000000),
([c8,c5,d0,c7,c6,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D6 : List StD := []
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := by intro s h; cases h
theorem b14_C7x0:lv false b14_T b14_t 6 b14_D6 b14_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN false b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 24 b14_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  ))
theorem b14_C8x0:lv false b14_T b14_t 7 b14_D7 b14_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 24 b14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  ))
theorem b14_L : LowN false b14_R b14_T 9 := lowSearch b14_B b14_I8 (by decide +kernel)
def b15_T : Nat := 0xfffefcfcffcc0000f000000000000000
def b15_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b15_E : List (Nat × Nat × Nat) := [(0,112,113),(1,80,82),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,18,82)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN false b15_R b15_T (0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S1 : SliceN false b15_R b15_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b15_B b13_B b13_L (by decide +kernel)
theorem b15_S2 : SliceN false b15_R b15_T (0x33333333333333333333333333333333,9,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b15_B b14_B b14_L (by decide +kernel)
theorem b15_S3 : SliceN false b15_R b15_T (0x50505050505050505050505050505050,7,[1, 3, 4, 5, 6]) := mkSlice (w:=4) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S4 : SliceN false b15_R b15_T (0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]) := mkSlice (w:=8) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S5 : SliceN false b15_R b15_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 5, 6]) := mkSlice (w:=5) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S6 : SliceN false b15_R b15_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]) := mkSlice (w:=9) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S7 : SliceN false b15_R b15_T (0x40404040404040404040404040404040,5,[3, 4, 5, 6]) := mkSlice (w:=6) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S8 : SliceN false b15_R b15_T (0x44004400440044004400440044004400,5,[2, 4, 5, 6]) := mkSlice (w:=10) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S9 : SliceN false b15_R b15_T (0x33330000333300003333000033330000,7,[0, 2, 5, 3, 6]) := mkSlice (w:=16) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S10 : SliceN false b15_R b15_T (0x33333333000000003333333300000000,7,[0, 3, 4, 2, 6]) := mkSlice (w:=32) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S11 : SliceN false b15_R b15_T (0xf000f000f000f000f000f000f000f,6,[0, 4, 5, 1, 6]) := mkSlice (w:=0) b15_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b15_S12 : SliceN false b15_R b15_T (0x10001000100010001000100010001000,4,[4, 5, 6]) := mkSlice (w:=12) b15_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b15_S13 : SliceN false b15_R b15_T (0x50500000505000005050000050500000,5,[1, 3, 5, 6]) := mkSlice (w:=20) b15_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b15_S14 : SliceN false b15_R b15_T (0xf0f0f0f0f0f0f0f0000000000000000,6,[0, 3, 5, 1, 4]) := mkSlice (w:=64) b15_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b15_S15 : SliceN false b15_R b15_T (0x55005500000000005500550000000000,5,[1, 2, 4, 6]) := mkSlice (w:=40) b15_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b15_S16 : SliceN false b15_R b15_T (0xff00ff00ff00ff0000000000000000,6,[0, 2, 4, 1, 5]) := mkSlice (w:=64) b15_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b15_S17 : SliceN false b15_R b15_T (0xffff000000000000ffff000000000000,6,[0, 1, 2, 3, 6]) := mkSlice (w:=48) b15_B b10_B (lower_down b10_L) (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]),(0x33333333333333333333333333333333,9,[0, 2, 3, 4, 5, 6]),(0x50505050505050505050505050505050,7,[1, 3, 4, 5, 6]),(0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 3, 4, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]),(0x40404040404040404040404040404040,5,[3, 4, 5, 6]),(0x44004400440044004400440044004400,5,[2, 4, 5, 6]),(0x33330000333300003333000033330000,7,[0, 2, 5, 3, 6]),(0x33333333000000003333333300000000,7,[0, 3, 4, 2, 6]),(0xf000f000f000f000f000f000f000f,6,[0, 4, 5, 1, 6]),(0x10001000100010001000100010001000,4,[4, 5, 6]),(0x50500000505000005050000050500000,5,[1, 3, 5, 6]),(0xf0f0f0f0f0f0f0f0000000000000000,6,[0, 3, 5, 1, 4]),(0x55005500000000005500550000000000,5,[1, 2, 4, 6]),(0xff00ff00ff00ff0000000000000000,6,[0, 2, 4, 1, 5]),(0xffff000000000000ffff000000000000,6,[0, 1, 2, 3, 6])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN false b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,b15_S1,b15_S2,b15_S3,b15_S4,b15_S5,b15_S6,b15_S7,b15_S8,b15_S9,b15_S10,b15_S11,b15_S12,b15_S13,b15_S14,b15_S15,b15_S16,b15_S17,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(14,[]),(11,[]),(12,[]),(16,[]),(9,[]),(13,[]),(10,[]),(8,[]),(3,[]),(4,[]),(1,[]),(2,[]),(0,[]),(2,[(0,0,5)]),(5,[]),(6,[]),(1,[(1,0,3)]),(1,[(1,0,4)]),(1,[(0,0,5)]),(1,[(1,0,5)]),(1,[(0,1,2)]),(15,[]),(1,[(0,1,3)]),(17,[]),(1,[(0,1,4)]),(1,[(0,1,5)]),(2,[(0,1,5)]),(1,[(0,2,3)]),(1,[(0,2,4)]),(1,[(0,2,5)]),(2,[(0,2,5)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(1,[(0,3,5)]),(1,[(1,3,5)]),(1,[(0,4,5)]),(1,[(1,4,5)]),(10,[(0,0,2)]),(9,[(1,0,3)]),(0,[(0,0,5)]),(11,[(0,0,1)]),(0,[(0,1,4)]),(16,[(0,0,2)]),(0,[(0,2,3)]),(0,[(0,3,4)]),(0,[(0,3,5)]),(0,[(0,4,5)]),(3,[(0,3,4)]),(9,[(0,0,2)]),(10,[(1,0,3)]),(11,[(0,0,2)]),(16,[(0,0,4)]),(4,[(0,3,4)]),(9,[(0,0,4)]),(10,[(0,0,4)]),(11,[(0,0,4)]),(17,[(0,0,4)]),(10,[(0,3,4)]),(5,[(0,1,2)]),(10,[(0,1,2)]),(5,[(0,2,3)]),(17,[(1,1,2)]),(5,[(0,2,4)]),(5,[(0,3,4)]),(6,[(0,1,2)]),(9,[(0,1,2)]),(9,[(0,3,4)]),(6,[(0,2,3)]),(17,[(1,1,3)]),(6,[(0,3,4)]),(6,[(0,2,4)]),(1,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(0,1,5)]),(1,[(1,0,3),(0,2,6)]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,0,3),(0,4,6)]),(1,[(1,0,3),(0,5,6)]),(1,[(1,0,3),(0,4,5)]),(1,[(1,0,4),(0,1,3)]),(1,[(1,0,4),(0,1,6)]),(1,[(1,0,4),(0,1,5)]),(1,[(1,0,4),(0,2,3)]),(1,[(1,0,4),(0,2,5)]),(1,[(1,0,4),(0,3,6)]),(1,[(1,0,4),(0,3,5)]),(1,[(1,0,4),(0,5,6)]),(9,[(0,1,3)]),(9,[(1,1,3)]),(1,[(0,0,5),(0,1,3)]),(1,[(0,0,5),(0,1,4)]),(11,[(0,3,4)]),(1,[(0,0,5),(0,1,5)]),(9,[(1,1,4)]),(1,[(0,0,5),(0,2,3)]),(1,[(0,0,5),(0,2,4)]),(1,[(0,0,5),(0,2,5)]),(9,[(1,3,4)]),(1,[(0,0,5),(0,3,4)]),(1,[(0,0,5),(0,3,5)]),(10,[(0,2,4)]),(1,[(0,0,5),(0,4,5)]),(9,[(0,2,4)]),(1,[(1,0,5),(0,1,4)]),(16,[(0,1,4)]),(1,[(1,0,5),(0,2,3)]),(14,[(0,1,4)]),(1,[(1,0,5),(0,3,6)]),(1,[(1,0,5),(0,4,6)]),(1,[(0,1,2),(1,0,6)]),(1,[(0,1,2),(0,3,6)]),(1,[(0,1,2),(0,4,6)]),(1,[(0,1,2),(0,5,6)]),(1,[(0,1,2),(0,1,4)]),(1,[(0,1,2),(0,1,5)]),(1,[(0,1,2),(0,2,3)]),(1,[(0,1,2),(0,2,5)]),(1,[(0,1,2),(1,3,4)]),(1,[(0,1,2),(0,3,5)]),(1,[(0,1,3),(0,4,6)]),(1,[(0,1,3),(0,5,6)]),(9,[(0,1,4)]),(1,[(0,1,3),(1,5,6)]),(1,[(0,1,3),(0,1,4)]),(1,[(0,1,3),(0,1,5)]),(1,[(0,1,3),(0,3,5)]),(11,[(0,1,4)]),(1,[(0,1,4),(1,0,6)]),(1,[(0,1,4),(1,3,6)]),(1,[(0,1,4),(0,5,6)]),(1,[(0,1,4),(1,5,6)]),(10,[(1,3,4)]),(1,[(0,1,4),(0,1,5)]),(1,[(0,1,4),(0,2,3)]),(1,[(0,1,4),(0,3,4)]),(1,[(0,1,4),(0,3,5)]),(1,[(0,1,4),(0,4,5)]),(11,[(0,2,4)]),(1,[(0,1,4),(0,2,6)]),(10,[(0,1,3)]),(8,[(0,0,2)]),(1,[(0,1,4),(0,3,6)]),(1,[(0,1,4),(0,2,5)]),(10,[(0,1,4)]),(1,[(0,1,4),(1,3,5)]),(1,[(0,1,5),(1,0,6)]),(1,[(0,1,5),(1,3,6)]),(1,[(0,1,5),(1,4,6)]),(1,[(0,1,5),(0,2,3)]),(1,[(0,1,5),(1,3,4)]),(1,[(0,1,5),(0,3,5)]),(7,[(0,0,1)]),(1,[(0,2,3),(1,0,6)]),(1,[(0,2,3),(0,4,6)]),(1,[(0,2,3),(1,4,6)]),(1,[(0,2,3),(0,5,6)]),(1,[(0,2,3),(1,5,6)]),(1,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(0,2,5)]),(1,[(0,2,3),(0,3,4)]),(1,[(0,2,3),(0,3,5)]),(1,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(0,1,6)]),(1,[(0,2,3),(1,4,5)]),(1,[(0,2,4),(0,5,6)]),(1,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(0,2,5)]),(1,[(0,2,4),(0,3,5)]),(1,[(0,2,4),(0,4,5)]),(1,[(0,2,5),(1,0,6)]),(1,[(0,2,5),(1,3,6)]),(1,[(0,2,5),(1,4,6)]),(1,[(0,2,5),(1,3,4)]),(1,[(0,2,5),(0,3,5)]),(1,[(0,3,4),(1,0,6)]),(1,[(0,3,4),(0,5,6)]),(1,[(0,3,4),(1,5,6)]),(1,[(0,3,4),(0,3,5)]),(1,[(0,3,4),(0,4,5)]),(1,[(1,3,4),(0,1,6)]),(1,[(1,3,4),(0,2,6)]),(1,[(1,3,4),(0,5,6)]),(1,[(0,3,5),(1,0,6)]),(1,[(0,3,5),(0,1,6)]),(1,[(0,3,5),(1,1,6)]),(1,[(0,3,5),(0,2,6)]),(1,[(0,3,5),(0,4,6)]),(1,[(0,3,5),(1,4,6)]),(1,[(0,3,5),(0,4,5)]),(1,[(1,3,5),(0,1,6)]),(1,[(1,3,5),(0,2,6)]),(1,[(1,3,5),(0,4,6)]),(1,[(0,4,5),(1,0,6)]),(1,[(0,4,5),(1,2,6)]),(1,[(0,4,5),(1,3,6)]),(1,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,2,6)]),(1,[(1,4,5),(0,3,6)]),(9,[(0,2,3)]),(9,[(1,0,1)]),(17,[(1,0,2)]),(3,[(1,3,4)]),(17,[(1,0,3)]),(0,[(0,0,5),(0,1,4)]),(9,[(0,1,2),(1,0,5)]),(0,[(0,1,4),(1,0,6)]),(0,[(0,1,4),(0,2,3)]),(0,[(0,1,4),(0,4,5)]),(0,[(0,2,3),(1,0,6)]),(0,[(0,2,3),(0,5,6)]),(0,[(0,2,3),(1,5,6)]),(0,[(0,2,3),(0,3,5)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,3,5),(0,4,5)]),(10,[(0,2,3)]),(10,[(1,0,1)]),(4,[(1,3,4)]),(0,[(0,0,5),(0,2,3)]),(0,[(0,0,5),(0,3,5)]),(0,[(0,1,4),(0,3,5)]),(9,[(0,0,2),(1,3,5)]),(9,[(0,0,4),(0,1,2)]),(16,[(1,0,3)]),(10,[(0,0,4),(0,1,2)]),(13,[(0,0,3)]),(16,[(1,0,1)]),(15,[(0,0,3)]),(13,[(1,0,1)]),(10,[(0,0,4),(1,3,5)]),(9,[(0,0,4),(1,3,5)]),(16,[(1,1,3)]),(5,[(1,0,1)]),(14,[(1,1,3)]),(6,[(1,0,1)]),(5,[(1,0,3)]),(8,[(0,0,1)]),(13,[(1,0,2)]),(5,[(1,0,3),(0,1,2)]),(5,[(0,1,2),(0,2,4)]),(6,[(1,0,3),(0,1,2)]),(6,[(1,0,3)]),(7,[(0,0,2)]),(15,[(1,0,2)]),(6,[(0,1,2),(0,2,4)]),(1,[(1,0,3),(0,1,4),(0,4,6)]),(1,[(1,0,3),(0,1,4),(1,0,7)]),(1,[(1,0,3),(0,1,4),(0,5,6)]),(1,[(1,0,3),(0,1,4),(0,4,5)]),(1,[(1,0,3),(0,1,5),(0,5,6)]),(1,[(1,0,3),(0,2,6),(0,4,5)]),(1,[(1,0,3),(0,4,6),(0,5,7)]),(1,[(1,0,3),(0,4,6),(0,4,5)]),(1,[(1,0,3),(0,5,6),(0,4,5)]),(1,[(1,0,4),(0,1,6),(0,3,5)]),(1,[(1,0,4),(0,2,3),(0,3,6)]),(1,[(1,0,4),(0,2,3),(1,0,7)]),(1,[(1,0,4),(0,2,3),(0,3,5)]),(1,[(1,0,4),(0,2,3),(0,5,6)]),(1,[(1,0,4),(0,2,5),(0,5,6)]),(1,[(1,0,4),(0,3,6),(0,5,7)]),(1,[(1,0,4),(0,3,6),(0,3,5)]),(1,[(1,0,4),(0,3,5),(0,5,6)]),(1,[(0,0,5),(0,1,4),(1,6,7)]),(1,[(0,0,5),(0,1,4),(0,2,3)]),(1,[(0,0,5),(0,1,4),(0,3,5)]),(1,[(0,0,5),(0,1,4),(0,4,5)]),(9,[(0,1,2),(0,2,4)]),(1,[(0,0,5),(0,1,5),(0,3,5)]),(1,[(0,0,5),(0,2,3),(1,6,7)]),(1,[(0,0,5),(0,2,3),(0,3,5)]),(10,[(0,1,2),(0,2,4)]),(1,[(0,0,5),(0,2,3),(0,4,5)]),(1,[(0,0,5),(0,3,5),(0,4,5)]),(1,[(1,0,5),(0,1,4),(0,3,6)]),(1,[(1,0,5),(0,1,4),(0,4,6)]),(1,[(1,0,5),(0,2,3),(0,3,6)]),(1,[(1,0,5),(0,2,3),(0,4,6)]),(1,[(0,1,2),(1,0,6),(0,1,4)]),(1,[(0,1,2),(1,0,6),(0,3,7)]),(1,[(0,1,2),(1,0,6),(0,4,7)]),(1,[(0,1,2),(1,0,6),(0,5,7)]),(1,[(0,1,2),(1,0,6),(0,2,3)]),(1,[(0,1,2),(1,0,6),(1,3,4)]),(1,[(0,1,2),(1,0,6),(0,3,5)]),(1,[(0,1,2),(1,3,4),(0,5,7)]),(1,[(0,1,3),(1,0,6),(0,4,7)]),(1,[(0,1,3),(1,0,6),(0,5,7)]),(1,[(0,1,3),(1,5,6),(0,2,7)]),(1,[(0,1,3),(1,5,6),(0,4,7)]),(1,[(0,1,3),(0,1,4),(1,0,7)]),(1,[(0,1,4),(1,0,6),(0,3,7)]),(1,[(0,1,4),(1,0,6),(0,5,7)]),(1,[(0,1,4),(1,0,6),(0,2,3)]),(1,[(0,1,4),(1,0,6),(1,3,6)]),(1,[(0,1,4),(1,0,6),(0,3,5)]),(1,[(0,1,4),(1,5,6),(0,2,7)]),(10,[(1,3,4),(0,1,5)]),(1,[(0,1,4),(1,5,6),(0,3,7)]),(10,[(1,3,4),(0,2,5)]),(1,[(0,1,4),(0,2,3),(0,3,5)]),(1,[(0,1,4),(0,2,3),(0,4,5)]),(1,[(0,1,4),(0,3,5),(1,6,7)]),(1,[(0,1,4),(0,3,5),(0,4,5)]),(1,[(0,1,4),(1,0,6),(0,2,6)]),(1,[(0,1,4),(1,0,6),(0,3,6)]),(1,[(0,1,4),(1,0,6),(1,5,6)]),(1,[(0,1,4),(1,0,6),(0,4,5)]),(15,[(1,0,1)]),(1,[(0,1,4),(1,0,6),(1,3,7)]),(1,[(0,1,4),(1,0,6),(0,4,7)]),(1,[(0,1,4),(0,2,6),(1,0,7)]),(1,[(0,1,4),(0,3,6),(1,0,7)]),(1,[(0,1,4),(1,3,6),(0,5,7)]),(1,[(0,1,4),(1,3,6),(0,4,5)]),(1,[(0,1,4),(0,5,6),(1,0,7)]),(1,[(0,1,4),(1,5,6),(0,2,3)]),(1,[(0,1,4),(0,2,3),(1,0,7)]),(1,[(0,1,4),(0,2,3),(1,5,7)]),(1,[(0,1,4),(0,3,5),(1,0,7)]),(1,[(0,1,4),(1,3,5),(0,4,7)]),(1,[(0,1,4),(0,4,5),(1,0,7)]),(1,[(0,1,4),(0,4,5),(1,2,7)]),(1,[(0,1,4),(0,4,5),(1,3,7)]),(1,[(0,1,5),(1,0,6),(0,3,7)]),(1,[(0,1,5),(1,0,6),(0,4,7)]),(1,[(0,1,5),(0,2,3),(0,3,5)]),(1,[(0,1,5),(1,3,4),(0,5,7)]),(1,[(0,2,3),(1,0,6),(0,2,4)]),(1,[(0,2,3),(1,0,6),(0,4,7)]),(1,[(0,2,3),(1,0,6),(0,5,7)]),(1,[(0,2,3),(1,0,6),(1,4,6)]),(1,[(0,2,3),(1,0,6),(0,3,4)]),(1,[(0,2,3),(1,0,6),(0,3,5)]),(1,[(0,2,3),(1,0,6),(0,4,5)]),(1,[(0,2,3),(1,5,6),(0,1,7)]),(9,[(1,3,4),(0,1,5)]),(9,[(1,3,4),(0,2,5)]),(1,[(0,2,3),(1,5,6),(0,4,7)]),(1,[(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,2,3),(0,4,5),(1,6,7)]),(1,[(0,2,3),(1,0,6),(0,1,6)]),(1,[(0,2,3),(1,0,6),(0,4,6)]),(1,[(0,2,3),(1,0,6),(1,5,6)]),(1,[(0,2,3),(1,0,6),(0,3,7)]),(1,[(0,2,3),(1,0,6),(1,4,7)]),(1,[(0,2,3),(0,1,6),(1,0,7)]),(1,[(0,2,3),(0,4,6),(1,0,7)]),(1,[(0,2,3),(1,4,6),(0,3,5)]),(1,[(0,2,3),(1,4,6),(0,5,7)]),(1,[(0,2,3),(0,5,6),(1,0,7)]),(1,[(0,2,3),(0,3,4),(0,5,7)]),(1,[(0,2,3),(0,3,4),(0,3,5)]),(1,[(0,2,3),(0,3,4),(0,4,5)]),(1,[(0,2,3),(0,3,5),(1,0,7)]),(1,[(0,2,3),(0,3,5),(0,1,7)]),(1,[(0,2,3),(0,3,5),(1,1,7)]),(1,[(0,2,3),(0,3,5),(1,6,7)]),(1,[(0,2,3),(0,3,5),(0,4,7)]),(1,[(0,2,3),(0,3,5),(1,4,7)]),(1,[(0,2,3),(0,4,5),(1,0,7)]),(1,[(0,2,3),(1,4,5),(0,3,7)]),(1,[(0,2,4),(1,0,6),(0,3,7)]),(1,[(0,2,4),(1,0,6),(0,5,7)]),(1,[(0,2,4),(1,5,6),(0,1,7)]),(10,[(1,1,4),(0,3,5)]),(1,[(0,2,4),(1,5,6),(0,3,7)]),(1,[(0,2,4),(0,3,5),(0,4,5)]),(1,[(0,2,5),(1,0,6),(0,3,7)]),(1,[(0,2,5),(1,3,4),(0,5,7)]),(17,[(1,0,1)]),(1,[(0,3,4),(1,0,6),(0,5,7)]),(1,[(0,3,4),(1,5,6),(0,1,7)]),(1,[(0,3,4),(1,5,6),(0,2,7)]),(1,[(0,3,4),(0,3,5),(0,4,5)]),(1,[(1,3,4),(0,5,6),(0,1,7)]),(1,[(1,3,4),(0,5,6),(0,2,7)]),(9,[(0,0,4),(1,1,5)]),(1,[(0,3,5),(1,1,6),(1,4,6)]),(1,[(0,3,5),(1,1,6),(0,4,7)]),(1,[(0,3,5),(0,2,6),(1,0,7)]),(1,[(0,3,5),(0,2,6),(1,4,7)]),(1,[(0,3,5),(1,4,6),(0,1,7)]),(1,[(0,3,5),(1,4,6),(0,2,7)]),(1,[(0,3,5),(1,4,6),(0,4,5)]),(1,[(0,3,5),(0,4,5),(1,3,7)]),(1,[(1,3,5),(0,4,6),(0,1,7)]),(10,[(0,0,4),(1,1,5)]),(1,[(0,4,5),(1,2,6),(1,3,6)]),(1,[(0,4,5),(1,2,6),(0,3,7)]),(1,[(1,4,5),(0,3,6),(0,2,7)]),(9,[(0,0,2),(0,1,2)]),(9,[(1,0,1),(0,1,2)]),(9,[(1,0,1),(0,2,5)]),(9,[(1,0,1),(0,4,5)]),(16,[(0,0,2),(1,1,5)]),(3,[(1,3,4),(0,1,5)]),(3,[(1,3,4),(0,2,5)]),(9,[(1,0,3),(0,1,2)]),(9,[(1,0,3),(0,2,5)]),(0,[(0,0,5),(0,1,4),(1,6,7)]),(9,[(0,1,4),(1,0,5)]),(0,[(0,1,4),(1,0,6),(0,2,3)]),(0,[(0,1,4),(0,2,3),(1,0,7)]),(0,[(0,1,4),(0,2,3),(0,4,5)]),(0,[(0,1,4),(0,3,5),(0,4,5)]),(0,[(0,2,3),(1,0,6),(1,5,6)]),(0,[(0,2,3),(1,0,6),(0,5,7)]),(0,[(0,2,3),(1,0,6),(0,3,5)]),(0,[(0,2,3),(1,5,6),(0,1,7)]),(0,[(0,2,3),(1,5,6),(0,4,7)]),(0,[(0,2,3),(0,3,5),(0,4,5)]),(10,[(0,0,2),(1,3,5)]),(10,[(0,0,2),(0,1,2)]),(10,[(0,1,2),(1,0,5)]),(10,[(1,0,3),(0,1,2)]),(10,[(1,0,1),(0,1,2)]),(10,[(1,0,1),(0,2,5)]),(17,[(1,0,3),(1,1,5)]),(0,[(0,0,5),(0,2,3),(1,6,7)]),(0,[(0,0,5),(0,2,3),(0,3,5)]),(0,[(0,1,4),(0,2,3),(0,3,5)]),(4,[(1,3,4),(0,1,5)]),(4,[(1,3,4),(0,2,5)]),(16,[(1,0,3),(0,2,5)]),(10,[(0,0,4),(0,2,5),(0,1,2)]),(9,[(0,0,4),(0,2,5),(0,1,2)]),(0,[(0,2,3),(0,4,6)]),(16,[(0,1,4),(1,3,5)]),(14,[(0,1,4),(1,3,5)]),(5,[(1,0,3),(0,1,2),(0,2,5)]),(6,[(1,0,3),(0,1,2),(0,2,5)]),(1,[(1,0,3),(0,1,4),(1,0,7),(0,4,6)]),(1,[(1,0,3),(0,1,4),(0,4,6),(0,5,8)]),(1,[(1,0,3),(0,1,4),(0,5,6),(0,4,5)]),(1,[(1,0,4),(0,2,3),(1,0,7),(0,3,6)]),(1,[(1,0,4),(0,2,3),(0,3,6),(0,5,8)]),(1,[(1,0,4),(0,2,3),(0,3,5),(0,5,6)]),(6,[(0,0,4),(1,3,5)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,2,3)]),(1,[(0,0,5),(0,1,4),(0,2,3),(1,6,8)]),(6,[(0,0,4),(0,1,2),(1,5,6)]),(10,[(1,1,3)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,3,8)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,5,8)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,3,5)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,4,5)]),(1,[(0,0,5),(0,1,4),(0,3,5),(0,4,5)]),(1,[(0,0,5),(0,1,5),(0,2,3),(1,6,8)]),(5,[(0,0,4),(0,1,2),(1,5,6)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,1,8)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,4,8)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,5,8)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,3,5)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,4,5)]),(1,[(0,0,5),(0,2,3),(0,3,5),(0,4,5)]),(5,[(1,0,1),(0,4,5)]),(6,[(1,0,1),(0,4,5)]),(1,[(0,1,2),(1,0,6),(1,3,4),(0,7,8)]),(1,[(0,1,2),(1,0,6),(1,3,4),(0,5,8)]),(5,[(1,0,3),(0,4,5)]),(1,[(0,1,4),(1,0,6),(0,5,7),(1,2,8)]),(1,[(0,1,4),(1,0,6),(0,5,7),(0,2,3)]),(1,[(0,1,4),(1,0,6),(0,5,7),(0,3,5)]),(1,[(0,1,4),(1,0,6),(0,2,3),(0,3,5)]),(1,[(0,1,4),(0,2,3),(0,3,5),(1,6,8)]),(1,[(0,1,4),(0,2,3),(0,3,5),(0,4,5)]),(11,[(0,1,4),(0,2,4)]),(1,[(0,1,4),(1,0,6),(1,5,6),(0,2,8)]),(1,[(0,1,4),(1,0,6),(1,5,6),(0,3,8)]),(1,[(0,1,4),(1,0,6),(0,3,5),(1,6,8)]),(1,[(0,1,4),(1,0,6),(1,5,6),(0,2,3)]),(1,[(0,1,4),(1,0,6),(1,3,7),(0,5,8)]),(1,[(0,1,4),(1,0,6),(0,2,3),(0,4,5)]),(1,[(0,1,4),(1,0,6),(0,3,5),(0,4,5)]),(1,[(0,1,4),(1,3,6),(0,5,7),(0,4,5)]),(1,[(0,1,4),(1,5,6),(0,2,3),(0,3,7)]),(1,[(0,1,4),(1,5,6),(0,3,7),(0,2,8)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,5,8)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,4,5)]),(1,[(0,1,4),(0,2,3),(0,4,5),(1,7,8)]),(1,[(0,1,4),(0,2,3),(1,0,7),(1,5,7)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,3,5)]),(1,[(0,1,4),(0,2,3),(1,5,7),(0,4,8)]),(1,[(0,1,4),(0,3,5),(1,0,7),(0,4,8)]),(1,[(0,1,4),(0,3,5),(0,4,5),(1,3,8)]),(1,[(0,1,4),(0,4,5),(1,2,7),(1,3,7)]),(1,[(0,1,4),(0,4,5),(1,2,7),(0,3,8)]),(1,[(0,2,3),(1,0,6),(0,5,7),(1,1,8)]),(6,[(1,0,3),(0,4,5)]),(1,[(0,2,3),(1,0,6),(0,5,7),(0,4,5)]),(1,[(0,2,3),(1,0,6),(1,5,6),(0,1,8)]),(1,[(0,2,3),(1,0,6),(1,5,6),(0,4,8)]),(1,[(0,2,3),(1,0,6),(0,4,5),(1,6,8)]),(1,[(0,2,3),(1,0,6),(1,4,7),(0,5,8)]),(1,[(0,2,3),(1,0,6),(0,3,5),(1,6,8)]),(1,[(0,2,3),(1,0,6),(0,3,5),(0,4,5)]),(1,[(0,2,3),(1,4,6),(0,3,5),(0,5,7)]),(1,[(0,2,3),(1,5,6),(0,4,7),(0,1,8)]),(1,[(0,2,3),(0,3,4),(0,3,5),(0,4,5)]),(1,[(0,2,3),(0,3,5),(1,1,7),(1,4,7)]),(1,[(0,2,3),(0,3,5),(1,1,7),(0,4,8)]),(1,[(0,2,3),(0,3,5),(1,4,7),(0,4,5)]),(1,[(0,2,3),(0,4,5),(1,0,7),(0,3,8)]),(17,[(1,0,1),(0,4,5)]),(9,[(0,0,4),(1,1,5),(0,2,6)]),(1,[(0,3,5),(1,4,6),(0,1,7),(0,4,5)]),(1,[(0,3,5),(1,4,6),(0,2,7),(0,4,5)]),(10,[(0,0,4),(1,1,5),(0,2,6)]),(15,[(0,0,3),(1,1,4)]),(9,[(0,0,4),(0,1,2),(1,5,6)]),(0,[(0,1,4),(0,2,3),(0,3,5),(0,4,5)]),(0,[(0,2,3),(1,0,6),(1,5,6),(0,1,8)]),(0,[(0,2,3),(1,0,6),(1,5,6),(0,4,8)]),(13,[(0,0,3),(1,1,4)]),(10,[(0,0,4),(0,1,2),(1,5,6)]),(0,[(0,0,5),(0,2,3),(1,6,7),(0,3,5)]),(0,[(0,2,3),(1,0,6),(0,4,6)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,2,3),(0,3,5)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,2,3),(0,4,5)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,3,5),(0,4,5)]),(13,[(0,0,3),(1,2,4)]),(1,[(0,0,5),(0,1,4),(0,2,3),(1,6,8),(0,3,5)]),(1,[(0,0,5),(0,1,4),(0,2,3),(1,6,8),(0,4,5)]),(15,[(0,0,3),(1,2,4)]),(1,[(0,0,5),(0,2,3),(1,6,7),(0,3,5),(0,4,5)]),(1,[(0,1,4),(1,0,6),(0,5,7),(0,2,3),(1,8,9)]),(1,[(0,1,4),(1,0,6),(0,5,7),(0,2,3),(0,3,5)]),(1,[(0,1,4),(1,0,6),(1,5,6),(0,2,3),(0,3,8)]),(1,[(0,1,4),(1,0,6),(1,5,6),(0,3,8),(0,2,9)]),(11,[(0,3,4),(0,1,4)]),(1,[(0,1,4),(1,0,6),(0,2,3),(0,3,5),(1,6,9)]),(1,[(0,1,4),(1,0,6),(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,5,8),(1,6,9)]),(11,[(0,3,4),(0,2,4)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,5,8),(0,4,5)]),(1,[(0,1,4),(0,2,3),(1,0,7),(1,5,7),(0,4,9)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,3,5),(0,4,5)]),(1,[(0,1,4),(0,2,3),(1,0,7),(0,4,5),(1,7,9)]),(1,[(0,2,3),(1,0,6),(1,5,6),(0,4,8),(0,1,9)]),(9,[(0,1,2),(1,0,5),(0,2,6)]),(10,[(0,1,2),(1,0,5),(0,2,6)]),(1,[(0,0,5),(0,1,4),(1,6,7),(0,2,3),(0,3,5),(0,4,5)]),(1,[(0,0,5),(0,1,4),(0,2,3),(1,6,8),(0,3,5),(0,4,5)])]
def b15_t : Tabs := (b15_C.map (mkCut false b15_Z),[(98,105),(100,79),(88,79)],[(82,105,85,98,79,88),(98,85,105,82,79,100),(98,85,105,82,79,113),(60,112,59,100,55,88),(82,105,85,98,79,113),(88,55,85,60,31,82),(82,47,79,60,31,98),(88,55,85,60,59,82),(60,85,55,88,31,100),(60,85,55,88,31,113),(113,79,105,82,85,98),(88,55,85,60,31,113),(100,59,105,60,47,98),(98,31,79,60,47,82),(100,59,105,60,55,82),(60,105,59,100,47,113),(100,59,105,60,47,113),(98,85,112,82,79,100),(98,85,112,82,79,113),(82,105,112,98,79,88),(82,105,112,98,79,113),(88,47,105,60,31,98),(113,47,105,60,55,98),(82,47,79,60,55,98),(60,105,59,100,47,88),(98,31,79,60,59,82),(113,31,85,60,55,82),(113,47,105,60,55,100),(60,105,31,98,47,82),(113,31,85,60,55,88),(60,85,47,82,31,98),(60,105,31,100,47,88),(60,85,55,88,47,113),(60,85,47,88,31,100),(60,105,59,100,31,113),(113,79,105,88,85,98),(113,79,105,82,85,100),(82,105,85,98,31,88),(113,31,85,60,59,82),(88,55,85,60,31,100),(100,59,105,60,47,88),(60,85,59,82,55,88),(60,105,59,100,55,98),(82,59,85,98,79,88),(98,55,105,82,79,100),(98,55,79,60,31,82),(82,59,79,60,47,98)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,27),(0,39),(0,43),(17,0),(0,3),(0,51),(30,0),(14,0),(12,0),(0,19),(24,0),(0,15),(0,58),(0,54),(5,0),(0,23),(3,0)],0x1030300200007000000000000000000000000000000000000000000000000818018fcff840000f00000000000000000000000000000000000000000000000000103030000001e000000000000000000000000000000000000000000000000ffc2fcfcffcc0000f00000000000000000000000000000000000000000000000fc3efcfcffcc0000f0000000000000000000000000000000000000000000000081808018ffcc0000f0000000000000000000000000000000000000000000000000010000003000000000000000000000000000000000000000000000000000001818009cffc80000f000000000000000000000000000000000000000000000000001030000000f000000000000000000000000000000000000000000000000000001030300003c000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000fff87cfcffcc0000f0000000000000000000000000000000000000000000000000081818018c0000700000000000000000000000000000000000000000000000000103000001e0000000000000000000000000000000000000000000000000009ffef87cffcc0000f0000000000000000000000000000000000000000000000019fefc84ffcc0000f0000000000000000000000000000000000000000000000018009cfcf84c0000f000000000000000000000000000000000000000000000000ffefcfcffcc00000000000000000000000000000000000000000000000000000032fcfc0fcc0000f0000000000000000000000000000000000000000000000003020030ffcc0000f000000000000000000000000000000000000000000000000102000033cc0000f0000000000000000000000000000000000000000000000000103030030c0000f0000000000000000000000000000000000000000000000000040c0c00cc000030000000000000000000000000000000000000000000000000020404004400001000000000000000))
theorem b15_W : TabsP false b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := [0,1,2,547,3,4,5,6,7,8,9,10,594]
def b15_P : List Nat := [548,550,549,552,24,66,22,559,551,60,107,103,41,557,51,52,127,53,152,43,101,267,54,56,138,55,49,271,553,92,38,65,105,141,11,67,48,16,558,563,15,144,122,429,58,233,199,88,25,28,560,207,395,140,569,153,161,572,231,71,555,337,556,59,98,42,562,34,70,44,128,69,212,299,222,46,467,567,565,209,570,134,466,132,228,242,336,377,224,47,68,36,205,269,223,63,208,297,19,244,566,564,13,387,137,300,12,32,417,301,330,263,206,64,27,31,428,243,303,339,561,568,210,221,95,203,238,293,317,573,136,45,14,419,410,39,333,292,308,391,237,225,370,62,218,215,162,214,291,329,393,414,574,576,439,582,583,189,397,402,403,227,91,216,264,239,89,440,241,213,182,40,202,201,200,405,411,302,235,492,156,590,591,423,404,338,211,461,488,26,154,30,198,424,513,465,50,217,230,229,226,469,220,554,155,396,400,511,409,342,129,157,219,343,29,110,407,527,421,335,341,406,344,408,310,462,464,571,100,57,245,255,298,332,23,17,72,18,83,160,21,508,398,413,422,534,535,240,399,282,346,347,350,340,328,575,577,478,479,480,491,158,281,295,306,307,334,374,78,87,33,178,192,196,197,512,415,416,546,526,533,232,234,453,463,490,356,204,149,159,163,61,355,365,585,185,544,74,81,108,190,191,37,592,593,392,516,449,394,401,420,427,431,443,444,451,452,468,470,476,477,483,493,498,354,357,116,578,579,580,581,270,276,304,305,326,358,584,369,175,376,183,186,77,85,126,131,135,173,176,179,180,181,187,35,540,541,542,521,524,510,412,514,418,425,426,441,518,519,520,525,528,529,531,532,505,586,587,430,432,545,433,434,436,437,445,446,454,458,459,460,472,473,474,484,485,489,495,496,499,502,504,389,171,236,246,247,248,249,251,252,253,257,258,259,260,261,262,94,273,278,279,280,283,285,290,294,296,309,311,312,315,319,321,323,327,331,351,352,353,359,366,367,375,380,384,385,194,73,75,76,79,80,82,84,86,99,102,106,109,118,130,150,151,168,169,174,184,188,193,195,20,543,509,588,515,589,517,522,523,530,536,537,538,539,435,438,442,447,448,450,455,456,457,471,475,481,482,486,487,494,497,500,501,503,506,507,250,254,256,265,266,268,272,274,275,277,284,286,287,288,289,313,314,316,318,320,322,324,325,345,348,349,360,361,362,363,364,368,371,372,373,378,379,381,382,383,386,388,390,90,93,96,97,104,111,112,113,114,115,117,119,120,121,123,124,125,133,139,142,143,145,146,147,148,164,165,166,167,170,172,177]
noncomputable def b15_D11 : List StD := ([
([c8,c5,c7,c6,b0,c0,a0],0x1000000000001db01db01db01db01db04b04b04b04b04b04b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D10 : List StD := ([
([c8,c5,c7,c9,b0,c0,a0],0x100000000000000006a06a06a06a06a06a),
([c8,c5,d0,c6,b0,c0,a0],0x1000000000000000069069069069069069),
([d7,c5,c7,c6,b0,c0,a0],0x100000000000000001cf01cf00001cf),
([d3,c5,c7,c6,b0,c0,a0],0x100000000000000001cf001cf0001cf),
([c8,d8,c7,c6,b0,c0,a0],0x1000000000000001db01db01cb01cb01cb01cb01cb01db),
([e0,c5,c7,c6,b0,c0,a0],0x10000000000028d028d028d028d028d001cf01cf0001cf),
([c8,c5,d9,c7,c6,b0,c0,a0],0x1000000000000000000000003e903e903e903e903e903e9),
([c8,c5,e8,c7,c6,b0,c0,a0],0x1000000000000000000000003db003db03db03db0593db),
([c8,c5,d0,c7,c6,b0,c0,a0],0x10000000000000000000000006906906906905969),
([c8,c5,e6,c7,c6,b0,c0,a0],0x100000000000000001eb01eb01eb000002fe02fe02fe02fe02fe0592fe),
([c8,c5,c7,e4,c6,b0,c0,a0],0x100000000000000001db001db00000005904b001db),
([c8,c5,c7,c9,c6,b0,c0,a0],0x1000000000000000000000006a006a06a06a04e6a),
([c8,c5,c7,e3,c6,b0,c0,a0],0x1000000000700000000000700003af03af03af03af04e3af),
([c8,c5,c7,e7,c6,b0,c0,a0],0x100000000000000001ec01ec01ec00000388038803880388038804e388),
([c8,c5,c7,c6,e5,b0,c0,a0],0x100000000000000001db01db0001db000004b004e01db),
([c8,c5,c7,c6,l4,b0,c0,a0],0x1070000000000000000000000004b00059),
([c8,c5,c7,c6,d4,b0,c0,a0],0x1000050000005000050000050001dc01dc01dc01dc1cf01dc01dc01dc),
([c8,c5,c7,c6,d1,b0,c0,a0],0x1000000000000000000000018c018c018c018c1cf018c018c018c),
([c8,c5,c7,c6,b0,i3,c0,a0],0x100000000000000000000003dc001cf003dc03dc0),
([c8,c5,c7,c6,b0,r5,c0,a0],0x105000000000000000000000001cf005900),
([c8,c5,c7,c6,b0,p4,c0,a0],0x107000000000000000000000001cf0004e0),
([c8,c5,c7,c6,b0,d2,c0,a0],0x100000000000000000000001bc01bc01bc1cf01bc01bc01bc01bc),
([c8,c5,c7,c6,b0,c0,i4,a0],0x100000000000000000000003de01cf0003de03de0),
([c8,c5,c7,c6,b0,c0,r6,a0],0x1000000000000000000000001cf0005900),
([c8,c5,c7,c6,b0,c0,q3,a0],0x10000500000000000000000001cf00004e0),
([c8,c5,c7,c6,b0,c0,q9,a0],0x10000000700000000001db0000049f01cf00049f049f0),
([c8,c5,c7,c6,b0,c0,a0,k1],0x1000000000000000001db000001cf4b00007b807b801db),
([c8,c5,c7,c6,b0,c0,a0,n0],0x100000000000000001db0000001cf0000590059),
([c8,c5,c7,c6,b0,c0,a0,n4],0x1000000700000000001db0000001cf000004e04e),
([c8,c5,c7,c6,b0,c0,a0,n5],0x1000000000500000001db0000001cf005cb005cb05cb0),
([c8,c5,c7,c6,b0,c0,a0,n6],0x100000000007000050701db0000001cf04df004df04df04df0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D9 : List StD := ([
([c8,c5,c7,c6,b0,c0,l5],0x1000070000000000002db0002db02db0),
([c8,c5,c7,c9,d1,c0,a0],0x1000000000000000079079079079079079),
([c8,c5,d0,c9,b0,c0,a0],0x101a0605001a0000600601a060001aa01aa01aa01aa01aa01aa),
([d7,c5,c7,c9,b0,c0,a0],0x105000050000000000018e0518e006a00),
([d3,c5,c7,c9,b0,c0,a0],0x1050050050000003b03b503b03b03b018e0018e018e0018e),
([c8,d8,c7,c9,b0,c0,a0],0x1000001a0001a000000001fd01fd001fd01fd0),
([e0,c5,c7,c9,b0,c0,a0],0x1000000000002f02f02f002f0018e018e018e0018e),
([c8,c5,c7,p5,b0,c0,a0],0x1000000000000000004da004da04da0),
([c8,c5,c7,t8,b0,c0,a0],0x100000000000000000005900),
([c8,c5,d0,c6,b0,d2,a0],0x100000000000000001d901d901d901d901d901d9),
([c8,c5,c7,c6,b0,h9,a0],0x10000000000000000000590059),
([c8,c5,c7,c6,b0,i6,a0],0x10007000000000000000004e04e),
([c8,c5,c7,c6,b0,j4,a0],0x10000050000000000004a9004a904a90),
([c8,c5,c7,v4,b0,c0,a0],0x100000000000000000005c905c90),
([c8,c5,c7,c6,i5,c0,a0],0x10000000000000000000590059),
([d7,c5,d0,c6,b0,c0,a0],0x103f050507070700050703f03f03f503f703f018a018a0018a018a018a),
([d3,c5,d0,c6,b0,c0,a0],0x100500700700050700000018a0018a018a0690),
([c8,d8,d0,c6,b0,c0,a0],0x10000006000600000002cb002cb02cb02cb0),
([e0,c5,d0,c6,b0,c0,a0],0x10003a007070000703a03a03a03a700018a018a018a018a018a),
([c8,c5,c7,c6,i0,c0,a0],0x10007000000000000000004e04e),
([c8,c5,p7,c6,b0,c0,a0],0x10000000000000000004db04db04db0),
([c8,c5,r0,c6,b0,c0,a0],0x1000000000000000000004e0),
([c8,c5,x5,c6,b0,c0,a0],0x100000000000000000005c805c80),
([c8,c5,c7,p9,b0,c0,a0],0x10000000000000000000590059),
([c8,c5,c7,c6,j5,c0,a0],0x1000000700050700000038900389038903890),
([d7,d8,c7,c6,b0,c0,a0],0x103f0000000000000002dc03f2dc0000),
([c8,c5,c7,k5,b0,c0,a0],0x10000050000000000004de004de04de0),
([c8,c5,q0,c6,b0,c0,a0],0x10007000000000000000004e04e),
([d3,d8,c7,c6,b0,c0,a0],0x1003b000000000000002dc002dc000),
([c8,c5,c7,p3,b0,c0,a0],0x10000007000500000004ab004ab04ab04ab0),
([c8,c5,p0,c6,b0,c0,a0],0x10000050000000000004dd004dd04dd0),
([e0,d8,c7,c6,b0,c0,a0],0x10002f00000000028d028d028d028d002dc02dc0001cb),
([c8,c5,k6,c6,b0,c0,a0],0x10000007000500000004aa004aa04aa04aa0),
([c5,n7,c7,c6,b0,c0,a0],0x103f00000000000000000000),
([c5,n8,c7,c6,b0,c0,a0],0x1003b0000000000000000000),
([c5,j9,c7,c6,b0,c0,a0],0x103a02f02f000000004b0000028d00000),
([c5,c7,f5,c6,b0,c0,a0],0x10000000004b000000000000),
([c5,c7,j8,c6,b0,c0,a0],0x1038d00000004b0000000000000),
([c5,c7,j1,c6,b0,c0,a0],0x100000004b00000000000000),
([c8,c7,g9,c6,b0,c0,a0],0x1000000000000000003b803b803b803b803b8),
([c8,d0,d5,c6,b0,c0,a0],0x1000000000000000018f018f018f018f018f018f),
([c8,c7,d5,c6,b0,c0,a0],0x100000000000018f00000018f018f018f018f),
([c5,c7,c6,j7,b0,c0,a0],0x1070298070004b000000000000000),
([c5,c7,c6,f6,b0,c0,a0],0x107007004b0000000000000000),
([c5,c7,c6,j2,b0,c0,a0],0x1000704b00000000000000000),
([c8,c7,c9,d6,b0,c0,a0],0x1000000000000000078078078078078078),
([c8,c7,c6,d6,b0,c0,a0],0x10000000007800000000780078078078),
([c8,c5,c7,c6,d1,b0,d2,c0],0x10050202020018018018018040404040402d0201c020180402be02be02be02be02be02be02be),
([c8,c5,g5,c7,c9,b0,c0,a0],0x100010000000001a00000686b068000004cb00006a01884cb),
([c8,c5,d9,c7,c9,b0,c0,a0],0x100010000000001a000006b00000058f00006a058f),
([c8,c5,e8,c7,c9,b0,c0,a0],0x1019000000000000000000000000006a0),
([c8,c5,d0,c7,c9,b0,c0,a0],0x10190305000001a06000000061b01a0600001aa01aa0001aa06a01881aa),
([c8,c5,e6,c7,c9,b0,c0,a0],0x101901010000000001a00005b0405b000004c900006a01884c9),
([c8,c5,c7,e4,c9,b0,c0,a0],0x101a40001e01a0000000000000000000018806a00),
([c8,c5,c7,i9,c9,b0,c0,a0],0x10005000000000000001a01a5000002ff02ff006a002ff),
([c8,c5,c7,o6,c9,b0,c0,a0],0x10004c1000001a0000000001804c000002ed02ed006a002ed),
([c8,c5,d0,c7,c6,b0,d2,a0],0x10004000390000000000040401e0000001d901d9001d9),
([c8,c5,e8,c7,c6,d1,c0,a0],0x100000029000000000001cd07d01e0000005ba0005ba),
([c8,c5,g6,d0,c6,b0,c0,a0],0x10006e0000000000600006e03d6e00000000069018f9),
([c8,c5,d9,d0,c6,b0,c0,a0],0x10007000000000060000703d00000000069018df),
([c8,c5,g5,c7,c6,b0,c0,a0],0x1000000000000000006b00000000004b018dc),
([c8,c5,d9,c7,e7,b0,c0,a0],0x10006f000000000000003d03d000000000018e9),
([c8,c5,g6,c7,c6,b0,c0,a0],0x1000700000000000000703d0000000004b018dd),
([c8,c5,d9,e6,c6,b0,c0,a0],0x10001fa000000000000003d03d000000000018e8),
([d7,c5,d9,c7,c6,b0,c0,a0],0x100100000000000000000000000000),
([c8,c5,B1,c7,c6,b0,c0,a0],0x10002000000000000002020000000004b018de),
([d3,c5,d9,c7,c6,b0,c0,a0],0x100100000000000000000000000000),
([c8,d8,d9,c7,c6,b0,c0,a0],0x1000680000000000000000000000001cb0),
([e0,c5,d9,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,R8,c7,c6,b0,c0,a0],0x100070000000000000000000000004b0),
([c8,c5,k0,d0,c6,b0,c0,a0],0x1000600000000000000650600000000069018fa),
([c8,c5,e8,d0,c6,b0,c0,a0],0x100000000000000000650600000000069018ee),
([c8,c5,o0,d0,c6,b0,c0,a0],0x10005d0000000000600005d0400000000069079e),
([c8,c5,k0,c7,c6,b0,c0,a0],0x10000000000000000065060000000004b018eb),
([c8,c5,e8,e6,c6,b0,c0,a0],0x100000000000000000405b000000000018ef),
([d7,c5,e8,c7,c6,b0,c0,a0],0x10000000000000000000000000004b0),
([c8,c5,r7,c7,c6,b0,c0,a0],0x100000000000000000205b0000000004b018ec),
([d3,c5,e8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([c8,d8,e8,c7,c6,b0,c0,a0],0x1000000000000000000000000018cf001cb0),
([e0,c5,e8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,R9,c7,c6,b0,c0,a0],0x10000000000000000000000000004b0),
([c8,c5,A1,c7,c6,b0,c0,a0],0x10000000000000000000000000004b0),
([c8,c5,d0,e6,c6,b0,c0,a0],0x10005d0000006000000005d0400000000690018f8),
([d7,c5,d0,c7,c6,b0,c0,a0],0x100300001d000000000000003f00000000),
([c8,c5,o0,c7,c6,b0,c0,a0],0x10005d000000000000005d040000000004b079e),
([d3,c5,d0,c7,c6,b0,c0,a0],0x10000001f000000000000000000000690),
([c8,d8,d0,c7,c6,b0,c0,a0],0x10000003e000600000000000000002cb02cb01cb0),
([e0,c5,d0,c7,c6,b0,c0,a0],0x1000000380000000000000000000000),
([c8,c5,p7,c7,c6,b0,c0,a0],0x1000000000000000000000000004db04b0),
([c8,c5,r0,c7,c6,b0,c0,a0],0x1000000000000000000000000004e04b0),
([c8,c5,x5,c7,c6,b0,c0,a0],0x1000000000000000000000000005c804b0),
([d7,c5,e6,c7,c6,b0,c0,a0],0x100100001d0000003f0000000000000000),
([d3,c5,e6,c7,c6,b0,c0,a0],0x100100001f0000000000000000000000),
([c8,d8,e6,c7,c6,b0,c0,a0],0x10005d000000000000001eb01eb01eb01eb01eb000018d8001cb01eb),
([e0,c5,e6,c7,c6,b0,c0,a0],0x10000000000003a0000000000000004b0),
([c8,c5,S1,c7,c6,b0,c0,a0],0x10005d0000000000000000000000004b0),
([c8,c5,q0,c7,c6,b0,c0,a0],0x10007000000000000000000000004e04b0),
([c8,c5,p0,c7,c6,b0,c0,a0],0x1000000000000000000000000004dd04b0),
([c8,c5,k6,c7,c6,b0,c0,a0],0x10000000005000000000000000004aa04b0),
([c8,c5,c7,e3,c6,b0,d2,a0],0x100000000000001000018b01ce0001e0000007aa07aa),
([c8,c5,c7,R7,c6,b0,c0,a0],0x100000000000000000004d900000004b00),
([c8,c5,c7,g9,c6,b0,c0,a0],0x1020202000000000000000000000004b003b8),
([c8,d9,c7,g9,c6,b0,c0,a0],0x10001fa00000000000000000000000003b8),
([c8,c5,c7,A8,c6,b0,c0,a0],0x102000101000000000000000000005904b00),
([c8,c5,c7,F9,c6,b0,c0,a0],0x10200000000000000000000000004b00),
([c8,c5,d9,e4,c6,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,f7,c6,b0,c0,a0],0x100003d000439c00403d0000000000000005905900),
([c8,c5,d0,d5,c6,b0,c0,a0],0x1000000601e006404800060000000000018f018f018f018f018f),
([c8,c5,c7,d5,c6,b0,c0,a0],0x1007f0000000000000000000000004b0018f),
([c8,d0,c7,d5,c6,b0,c0,a0],0x1000000004040000000000000000018f018f018f),
([c8,c5,e8,e4,c6,b0,c0,a0],0x10400000000000000000000000059000),
([c8,c5,d0,e4,c6,b0,c0,a0],0x10000000000000000000000000590690590),
([c8,c5,c7,m0,c6,b0,c0,a0],0x1007d04f01e01e01e005d7f07d07d0000001eb001eb001eb0000059059001eb),
([c8,c5,c7,v6,c6,b0,c0,a0],0x10407d0400000000000001eb001eb000000004b00),
([c8,c5,c7,c9,e3,b0,c0,a0],0x10005000000000000001a01a50000048e048e06a0004e48e),
([c8,c5,c7,c9,c6,d1,c0,a0],0x100018000000000291010000180180001e00790790790079079),
([c8,c5,c7,i9,c6,b0,c0,a0],0x10001a000000000000001a01a5000000004b002ff),
([c8,c5,c7,c9,e7,b0,c0,a0],0x10004c1001a0000000000001804c000004ca04ca06a0004e4ca),
([c8,c5,d0,c9,c6,b0,c0,a0],0x10190305001a06000000000064901a0600001aa01aa01aa01aa069001aa),
([c8,c5,c7,o6,c6,b0,c0,a0],0x10004c1000000000000003d04c000002ed02ed004b002a18d2ed),
([d7,c5,c7,c9,c6,b0,c0,a0],0x1070000001d2c071d0001d01d0001d000000000006a00),
([d3,c5,c7,c9,c6,b0,c0,a0],0x10719010500001f2801f70001f01f0001f00003b000000000),
([c8,d8,c7,c9,c6,b0,c0,a0],0x1000001a00000003e000000000001fd001fd01cb01fd0),
([e0,c5,c7,c9,c6,b0,c0,a0],0x10001000003a0000380000000000000000),
([c8,c5,c7,p5,c6,b0,c0,a0],0x100000000000000000004d90000004da04b00),
([c8,c5,c7,t8,c6,b0,c0,a0],0x100000000000000000000000005904b00),
([c8,c5,c7,e3,e7,b0,c0,a0],0x10005a000000000000005a05a3d0000000000198b),
([c8,c5,d0,e3,c6,b0,c0,a0],0x10030000000600000000000007007006900),
([c8,c5,c7,r8,c6,b0,c0,a0],0x10005a000000000000005a02000000004b001989),
([d7,c5,c7,e3,c6,b0,c0,a0],0x100103f00007007000700000000000000700),
([d3,c5,c7,e3,c6,b0,c0,a0],0x1001000007007000000000000000003af00),
([c8,d8,c7,e3,c6,b0,c0,a0],0x1000000000000000000000000001cb018d90),
([e0,c5,c7,e3,c6,b0,c0,a0],0x10003a00000000070000000000000000),
([c8,c5,c7,S0,c6,b0,c0,a0],0x1000000000000000000000000004b00),
([c8,c5,c7,S5,c6,b0,c0,a0],0x1000000000000000000000000004b00),
([c8,c5,c7,v4,c6,b0,c0,a0],0x1000000000000000000000000075c904b00),
([c8,c5,d0,e7,c6,b0,c0,a0],0x100305a000000600000005a05a03d5a00000000690018fb),
([d7,c5,c7,e7,c6,b0,c0,a0],0x100107000003f01d0000000000000000000),
([d3,c5,c7,e7,c6,b0,c0,a0],0x1001070000001f0000000000000000000),
([c8,d8,c7,e7,c6,b0,c0,a0],0x10004c000000000000001ec01ec01ec01ec01ec000001cb018da01ec),
([e0,c5,c7,e7,c6,b0,c0,a0],0x10007000003a0000000000000000004b00),
([c8,c5,c7,S2,c6,b0,c0,a0],0x10004c000000000000000000000004b00),
([c8,c5,c7,p9,c6,b0,c0,a0],0x100000000000000000000000005904b00),
([c8,c5,c7,k5,c6,b0,c0,a0],0x1000005000000000000000000004de04b00),
([c8,c5,c7,p3,c6,b0,c0,a0],0x100000070000000000000000007074ab04b00),
([c8,c5,c7,c6,f8,b0,c0,a0],0x101a000181f90180000006b0006b000000000004e004e0),
([c8,c5,c7,c9,d6,b0,c0,a0],0x100001e01a180001a00002b00000000000780078078078078),
([c8,c5,c7,c6,d6,b0,c0,a0],0x1018b0000000000000000000000004b00078),
([c8,c7,c9,c6,d6,b0,c0,a0],0x100010018018000000000000000007800780780780),
([c8,c5,d9,c7,e5,b0,c0,a0],0x100070000000000000000000000000),
([c8,c5,c7,c6,A9,b0,c0,a0],0x10020000700000000000000000004e004e0),
([c8,c5,c7,c6,x3,b0,c0,a0],0x1002000000000000000000000004b000),
([c8,c5,c7,c9,e5,b0,c0,a0],0x1000000001a000000000000000006a04e04e0),
([c8,c5,c7,e3,e5,b0,c0,a0],0x10018000007007000000000000000004e04e0),
([c8,c5,c7,c6,m5,b0,c0,a0],0x1018b004c580018b04c18b000001e01e01e01e001ec01ec001ec0000004e004e01ec),
([c8,c5,c7,c6,v7,b0,c0,a0],0x1018b01801800000000000001ec01ec000000004b000),
([c8,c5,d0,c6,e5,b0,c0,a0],0x1006180048004804800001e006048000000007007069480480480),
([c8,c7,e4,c6,e5,b0,c0,a0],0x10000000000000004d90000000000000),
([c8,c5,c7,c6,B2,b0,c0,a0],0x10190000000000000000000000004b00059),
([c8,c5,c7,c9,x9,b0,c0,a0],0x101900000000000000002b000000006a000188),
([c8,c5,c7,c6,B3,b0,c0,a0],0x1003000000000000000000000004b00059),
([c8,c5,c7,c9,l4,b0,c0,a0],0x10190000000000000000000000006a000188),
([c8,c5,d0,c6,x7,b0,c0,a0],0x10030700048000000000004a04a0480007070706900048),
([c8,c5,c7,c6,F8,b0,c0,a0],0x1001000000000000000000000004b00059),
([c8,c5,d0,c6,l4,b0,c0,a0],0x1003000000000000000000000006900059),
([c8,d8,c7,c6,l4,b0,c0,a0],0x100102cf00000000000000000000001cb000),
([c8,c5,c7,c6,d4,b0,d2,a0],0x100101c000000100001c0000201c05004000005bf05bf05bf),
([c8,c5,c7,c9,d4,b0,c0,a0],0x105000500010500501050050100000003e80500518e03e803e80),
([c8,c5,c7,c6,d4,d1,c0,a0],0x10002d000500010000100002d02050180000004a804a804a8),
([c8,c5,c7,c6,f9,b0,c0,a0],0x100101c000000100001c0001c02d01c0203d0400004b05be05be05be),
([c8,c5,d0,c6,d4,b0,c0,a0],0x100500000005048000505000000000050518a05bc05bc0),
([q4,c5,c7,c6,d4,b0,c0,a0],0x1005005000005000500003b03f03b05070028c00000028c),
([d7,c5,c7,c6,d4,b0,c0,a0],0x100005000000005000000000028c01dc001dc000),
([d3,c5,c7,c6,d4,b0,c0,a0],0x1005005000005000000000000028c0028c028c000),
([c8,d8,c7,c6,d4,b0,c0,a0],0x100000000000000000000000002dc1cb079907990),
([e0,c5,c7,c6,d4,b0,c0,a0],0x10010000000100000002f03a02f03ce0700028c028c028c000),
([c8,c5,c7,c6,p8,b0,c0,a0],0x10000500018000504000506b00000005b9000505b905b90),
([c8,c5,c7,c9,d1,b0,c0,a0],0x102000051000500101030010000000007907907918e0790790),
([c8,c5,c7,c6,G1,b0,c0,a0],0x1000000000000000000000000005900),
([c8,c5,c7,c6,x4,b0,c0,a0],0x100500500000505010050500000000000004e0),
([c8,c5,d0,c6,d1,b0,c0,a0],0x10200500200302d3030348000603030602d06020180028b028b028b028b18a028b028b028b),
([h7,c5,c7,c6,d1,b0,c0,a0],0x102001002700102a1010101030010102f10202f0202a2f02f0019c00019c019c019c),
([d7,c5,c7,c6,d1,b0,c0,a0],0x1052000051001051001010300101000000019c019c0019c019c00),
([d3,c5,c7,c6,d1,b0,c0,a0],0x102005005100102a101010100010103b103b503b0203b2a03b019c0019c019c019c0019c),
([c8,d8,c7,c6,d1,b0,c0,a0],0x10200002d10002d001002d0010100000003cd03cd003cd2dc03cd03cd0),
([e0,c5,c7,c6,d1,b0,c0,a0],0x1020010023a0002a002a0000002f0202f0202a00019c019c019c019c0019c),
([c8,c5,c7,c6,m8,b0,c0,a0],0x10200002d10000000000000000004dc004dc04dc04dc0),
([c8,c5,c7,c6,i5,b0,c0,a0],0x1040000000000000000000000000590059),
([c8,c5,c7,c6,i0,b0,c0,a0],0x10010710107100000000000000000000004e04e),
([c8,c5,c7,c6,j5,b0,c0,a0],0x10050050000050500050507000000038900389505038903890),
([c8,c5,c7,c6,b0,p6,c0,a0],0x1005000003d005004005003d00000005b8005005b805b80),
([c8,c5,c7,c6,b0,T1,c0,a0],0x100000000000000000000000000005ac),
([c8,c5,c7,c6,b0,m6,c0,a0],0x10200200001ce01ce01ce007d019f02001ce000000049d049d049d0049d049d0),
([c8,c5,c7,c6,b0,y2,c0,a0],0x102000000000000000000000000000),
([c8,c5,d0,c6,b0,i3,c0,a0],0x100606060003d00606019f0060603d00000003dd00618a0603dd03dd0),
([d3,c5,c7,c6,b0,i3,c0,a0],0x10000000000000000000000000000),
([e0,c5,c7,c6,b0,i3,c0,a0],0x10200000000000000028d000000000000),
([c8,c7,c6,e5,b0,i3,c0,a0],0x100000000000004d9000000000000000),
([c8,c5,c7,c6,b0,G0,c0,a0],0x100000000000050500000000000005900),
([c8,c5,d0,c6,b0,n9,c0,a0],0x1050605060500050606000000606060606060050618a0603ab03ab03ab),
([c8,c5,c7,c6,b0,x6,c0,a0],0x102002000010101000000000000000005900),
([c8,c5,d0,c6,b0,r5,c0,a0],0x105005060600000600000060000000018a0059059059),
([c8,c5,c7,c6,b0,x2,c0,a0],0x100000000000070000000000000004e0),
([c8,c5,c7,c6,b0,y0,c0,a0],0x10000000000000000000000000004e0),
([c8,c5,d0,c6,b0,p4,c0,a0],0x1000706000000600048000604a0480004a070704818a06048048048),
([c8,c5,c7,c9,b0,d2,c0,a0],0x1000020502001a019001901901901c1901901c01a0201c00402ab02ab02ab18e02ab02ab02ab02ab),
([c8,c5,d0,c6,b0,d2,c0,a0],0x10000200500048019000050000000001d9018a69001d901d90),
([d7,c5,c7,c6,b0,d2,c0,a0],0x10000203f05000000004d003f03f0203f50704d01ba01ba01ba00001ba),
([h8,c5,c7,c6,b0,d2,c0,a0],0x10000203a0200001900004d003a03a02020704d00001ba01ba001ba),
([d3,c5,c7,c6,b0,d2,c0,a0],0x10000200500001900004d000000001ba001ba01ba000),
([c8,d8,c7,c6,b0,d2,c0,a0],0x100002001c000000001c00000000002dc1cb0079a079a0),
([e0,c5,c7,c6,b0,d2,c0,a0],0x10000203a02000000004d003a03a02020704d001ba01ba01ba000),
([c8,c5,c7,c6,b0,m9,c0,a0],0x100002001c0000000000000000004b0079c079c0),
([c8,c5,c7,c6,b0,h9,c0,a0],0x100000000000000000000000000590059),
([c8,c5,c7,c6,b0,i6,c0,a0],0x10000180707000000707000000000000004e04e),
([c8,c5,c7,c6,b0,j4,c0,a0],0x100000000500005050000000000505004a904a90),
([c8,c5,c7,c6,b0,c0,m7,a0],0x100002020018b020019e01cd01cd001cd01cd000000049e049e0049e049e049e0),
([c8,c5,c7,c6,b0,c0,y4,a0],0x100002000000000000000000000000),
([c8,c5,c7,c9,b0,c0,i4,a0],0x101a01a0001a0019e01a01a00401a01a006b00000003df01a18e01a003df03df0),
([d7,c5,c7,c6,b0,c0,i4,a0],0x1003f000000000003f000000000000000),
([e0,c5,c7,c6,b0,c0,i4,a0],0x1003a002003a00000003a00028d000000000000),
([c8,c7,e4,c6,b0,c0,i4,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,b0,c0,x8,a0],0x100001000000100000000000000005900),
([c8,c5,c7,c9,b0,c0,r6,a0],0x1001a000001001a00001a0001a001a001a00018e00018800188),
([c8,c5,c7,c9,b0,c0,o5,a0],0x101a01a00505050000001a01a05001a01a01a01a01a01a039d01a18e01a05039d039d039d),
([c8,c5,c7,c6,b0,c0,y1,a0],0x1000020200000000000000000000004e0),
([c8,c5,c7,c9,b0,c0,q3,a0],0x1001a0050501a0001a00001a0001a000000018e0004e04e04e),
([c8,c5,c7,c6,b0,c0,l5,a0],0x10000000718b018b0007d07d00000000002db02db0002db02db0),
([e0,c5,c7,c6,b0,c0,q9,a0],0x1003a000007003a00003a0002f028d02f002f0000007002f),
([c8,c5,c7,c9,b0,c0,a0,k1],0x100000000000001a1b00000000018e0079b00079b0),
([c8,c5,d0,c6,b0,c0,a0,k1],0x100000000004900000000000018a000018db00),
([d7,c5,c7,c6,b0,c0,a0,k1],0x10000000000000000000000000000),
([d3,c5,c7,c6,b0,c0,a0,k1],0x100000100000000000000000000000),
([e0,c5,c7,c6,b0,c0,a0,k1],0x10000002f0000000000000000000000),
([B0,c5,c7,c6,b0,c0,a0,k1],0x10000002f0000000000000000000000),
([c8,c5,c7,c6,b0,c0,a0,S3],0x10000001fa0000000000000000000000),
([c8,c5,c7,c6,b0,c0,a0,S4],0x10000000000000000004000000000018ed),
([c8,c5,c7,c9,b0,c0,a0,n0],0x10000000000000000002b000018e000000188),
([c8,c5,d0,c6,b0,c0,a0,k3],0x10000001ac0000000000001ac01ac19f01e0018a00005bb005bb),
([c8,c5,c7,c6,b0,c0,a0,k3],0x10000001ac0000000000001ac01ce1ac0000000005bb),
([c8,c5,d0,c6,b0,c0,a0,n0],0x1000000000000000000000018a0000590059),
([c8,c5,e6,c6,b0,c0,a0,n0],0x1000000000000000000000000000059),
([c8,d8,c7,c6,b0,c0,a0,n0],0x10000006cb00000000000000002dc000000),
([c8,c5,c7,c9,b0,c0,a0,k4],0x10000001891000000010189000018919e0189001e018e003ac03ac003ac03ac),
([c8,c5,c7,c6,b0,c0,a0,k4],0x10000001890000000000001891cd01890000000003ac),
([c8,c5,c7,c9,b0,c0,a0,n4],0x10000001891000000000000000018e000004e04e),
([c8,c5,c7,c6,b0,c0,a0,S8],0x100000070000000000007018070000707000198a),
([c8,c5,d0,c6,b0,c0,a0,n4],0x1007000070000000000004a04a0480018a007070480048),
([c8,c5,c7,e7,b0,c0,a0,n4],0x1000000700000000000000000000004e),
([c8,d8,c7,c6,b0,c0,a0,n4],0x100000018900000000000000002dc000000),
([c8,c5,c7,c6,b0,c0,a0,T2],0x1000000500000000000050500000505000198e),
([c8,c5,c7,c6,d1,c0,a0,n5],0x100000050000000000000000000000),
([c8,c5,d0,c6,b0,c0,a0,n5],0x100500000000600000000606060018a00506018fc006),
([d3,c5,c7,c6,b0,c0,a0,n5],0x100500000000000500003b03b003b000000003b),
([e0,c5,c7,c6,b0,c0,a0,n5],0x1000000000000000028d002f00000000002f),
([c8,c5,c7,c9,b0,c0,a0,n6],0x100005001a00000001a0500001a01a001a018e001a05001b198801a),
([c8,c5,c7,c6,b0,d2,a0,n6],0x100000050000000000000000000000),
([d7,c5,c7,c6,b0,c0,a0,n6],0x1000050503f07000503f003f05003f03f03f03f03f03f03f0703f007003f),
([e0,c5,c7,c6,b0,c0,a0,n6],0x10000003a000000000028d003a03a000003a070003a),
([c8,c5,d0,c7,d5,c6,b0,c0,a0],0x10000000004000000000600000000000000069018f018f018f),
([c8,c5,e6,c7,v6,c6,b0,c0,a0],0x100000000401000000005d05b0000001eb0000000002fe0018fd0),
([c8,c5,c7,e4,c9,c6,b0,c0,a0],0x1001e0000000001e00000000000000000000018805906a00),
([c8,c5,c7,e4,e3,c6,b0,c0,a0],0x101e00000000001e001000000000000000000005903af00),
([c8,c5,c7,e4,e7,c6,b0,c0,a0],0x1000000000001e03d010000000000000000000059038800),
([c8,c5,c7,c9,c6,d6,b0,c0,a0],0x1000001800000001a000000000000000000006a0780780078),
([c8,c5,e8,c7,c6,e5,b0,c0,a0],0x1001e001e00000000000000000000000000003db0004e0),
([c8,c5,d0,c7,c6,e5,b0,c0,a0],0x101e0001e000000000000000000000000000069004804e0),
([c8,c5,e6,c7,c6,e5,b0,c0,a0],0x100001e006b000000000000000000000000002fe0004e0),
([c8,c5,c7,e7,c6,v7,b0,c0,a0],0x1000000180000005a04c00000000001ec00000000038800198c00),
([c8,c5,d9,c7,c6,d4,b0,c0,a0],0x100000000010000000000000000000200000001dc0),
([c8,c5,k0,c7,c6,d4,b0,c0,a0],0x10000000005000000000000000050040200000001dc0),
([c8,c5,e8,c7,c6,d4,b0,c0,a0],0x1000000000000000000000000000000000001dc0),
([c8,c5,d0,c7,c6,d4,b0,c0,a0],0x10000000005000060000000000000000000005bc01dc0),
([c8,c5,e6,c7,c6,d4,b0,c0,a0],0x1000000000100000000005000000000400000001dc0),
([c8,c5,c7,e4,c6,d4,b0,c0,a0],0x104000400000004f0000000040000002a8000000004cc01dc00),
([c8,c5,c7,i9,c6,d4,b0,c0,a0],0x10000000005000000000000000050180200000001dc00),
([c8,c5,c7,c9,c6,d4,b0,c0,a0],0x1010100100010500501050000050001000000010010500503e803e803e80),
([c8,c5,c7,e3,c6,d4,b0,c0,a0],0x1000000000500000000000000000000000001dc00),
([c8,c5,c7,e7,c6,d4,b0,c0,a0],0x10000000001000010500000000000001800000001dc00),
([c8,c5,d9,c7,c6,d1,b0,c0,a0],0x10000070000000000002d0010000000002001010100018c018ea),
([c8,c5,r7,c7,c6,d1,b0,c0,a0],0x1020000200001000000002d0002a0000020002001010107ac0018c07ac),
([c8,c5,e8,c7,c6,d1,b0,c0,a0],0x104000050000290000000000000000000000005ba0018c0),
([c8,c5,d0,c7,c6,d1,b0,c0,a0],0x1040000000030002d0603030000102a000000007f000303028b028b018c028b),
([c8,c5,e6,c7,c6,d1,b0,c0,a0],0x10400005d000010000010002d0002a005b0000007d001010107a80018c07a8),
([c8,c5,c7,e4,c6,d1,b0,c0,a0],0x1040000400001e007d000100000000000000000001c8018c00),
([c8,c5,c7,o6,c6,d1,b0,c0,a0],0x10180010018000001002d000003029010000004c3d0018000101010018c05af05af),
([c8,c5,c7,c9,c6,d1,b0,c0,a0],0x1018001001a10005001002d0010003029000000000000107901079018c0790),
([c8,c5,c7,e3,c6,d1,b0,c0,a0],0x101800000000000007100030000000001802000101010018c07a907a9),
([c8,c5,c7,e7,c6,d1,b0,c0,a0],0x101800005a000001002d000003000000000018000101010018c07ab07ab),
([c8,c5,c7,c6,e5,d4,b0,c0,a0],0x10018003d00058001bb01bb01bb000180000000000019800007000701dc1bb01bb01bb0),
([c8,c5,c7,c6,e5,d1,b0,c0,a0],0x10180018003d000202a01802a018002a0001801e00000001800002a02a002a018c2a02a018d0),
([c8,c5,c7,c6,l4,d4,b0,c0,a0],0x10000000000000000000000000000000001dc000),
([c8,c5,c7,c6,f9,d4,b0,c0,a0],0x100000000000005000000000000502000000028c000),
([c8,c5,c7,c6,l4,d1,b0,c0,a0],0x1040000700103001000000030000010000000000018c02a001c8),
([c8,c5,c7,c6,f9,d1,b0,c0,a0],0x10200002d0000000010102a002001000100020200010101010119c05ca05ca05ca),
([c8,c5,c7,c6,d4,d1,b0,c0,a0],0x10510000001000100010102a0050000000000001050028c10519c04a804a80),
([c8,c5,d9,c7,c6,b0,i3,c0,a0],0x1001ce03d00003d00003d03d0000203d0000000000000000003dc0),
([c8,c5,d0,c7,c6,b0,i3,c0,a0],0x104019f000000000400003d041ce00003d00000000000003dd03dd03dc3dd0),
([c8,c5,e6,c7,c6,b0,i3,c0,a0],0x1007d0400000000040003d0040002001eb00000000000789003dc7890),
([c8,c5,c7,e3,c6,b0,i3,c0,a0],0x101ce01ce000003d0005018000500000003d000000000000078a078a0),
([c8,c5,c7,e7,c6,b0,i3,c0,a0],0x1001ce03d000003d004c002004c0003d0003d0201ec00000000000078b078b0),
([c8,c5,c7,c6,d1,b0,y2,c0,a0],0x1020020020002000002a01803d002007d02000000018002020219c00205ae05ae0),
([c8,c5,d0,c7,c6,b0,n9,c0,a0],0x1000000000000000000000000000060000003ab03ab06),
([c8,c5,e6,c7,c6,b0,S6,c0,a0],0x1000000000000000005000000000005b000000018fe05b),
([c8,c5,c7,e3,c6,b0,r5,c0,a0],0x10101000000000000000000000000000000005900),
([c8,c5,c7,e7,c6,b0,r5,c0,a0],0x10010000000000500000000000000000000005900),
([c8,c5,c7,c6,d1,b0,y3,c0,a0],0x104000010001000000101010300000100000000019c0004d804d801c8),
([c8,c5,d0,c7,c6,b0,p4,c0,a0],0x100000000000000000000000000000000004804e0),
([c8,c5,e6,c7,c6,b0,p4,c0,a0],0x1000000000000000000000000000000000004e0),
([c8,c5,c7,e7,c6,b0,S9,c0,a0],0x10000000000000000000000000004c00000006ac00),
([c8,c5,c7,c6,d1,b0,B4,c0,a0],0x101800100010070001000101003000001002a0002a002a02a02a19c02a02a02a018d018d),
([c8,c5,d9,c7,c6,b0,d2,c0,a0],0x100000000000000000001c000000000200000001bc0),
([c8,c5,e8,c7,c6,b0,d2,c0,a0],0x100004000000190000000000000000040200000001bc0),
([c8,c5,o0,c7,c6,b0,d2,c0,a0],0x1000040040000190000000001c0000040000400000001bc0),
([c8,c5,d0,c7,c6,b0,d2,c0,a0],0x1000040000001900005000001c0000000000000001d901bc0),
([c8,c5,e6,c7,c6,b0,d2,c0,a0],0x100004000000190000000001c000000000400000001bc0),
([c8,c5,c7,e4,c6,b0,d2,c0,a0],0x1000040404001e004004d0402004d004d04000004000004d004d04d01ea01bc4d04d0),
([c8,c5,c7,c9,c6,b0,d2,c0,a0],0x10000180101001a01901c0000000190001904d00000018b00019019002ab01bc02ab02ab),
([c8,c5,c7,r8,c6,b0,d2,c0,a0],0x100002002000000001c00000000002000200000001bc00),
([c8,c5,c7,e3,c6,b0,d2,c0,a0],0x1000018005000000001c000000000000000000001bc00),
([c8,c5,c7,e7,c6,b0,d2,c0,a0],0x1000018004c00000000000000005a0000018b00000001bc00),
([c8,c5,c7,c6,e5,b0,d2,c0,a0],0x1000018003d018b07c07c007c007c00001e00000000000070070701bc7c07c07c0),
([c8,c5,c7,c6,l4,b0,d2,c0,a0],0x1000040000001900001900000000000000000001bc000),
([c8,c5,c7,c6,f9,b0,d2,c0,a0],0x100002001c0000000020000000000200200000001ba000),
([c8,c5,c7,c6,d4,b0,d2,c0,a0],0x100005000000000050000000000000000028c001ba000),
([c8,c5,c7,c6,d1,b0,d2,c0,a0],0x102d0001c0102002010018002a02004020004d0020020020002020219c0201ba202be02be02be),
([c8,c5,c7,c6,b0,i3,d2,c0,a0],0x10000205020505050001ce0205050040404d0000000000200201ba505078c078c0),
([c8,c5,c7,c6,b0,r5,d2,c0,a0],0x10000204d04d01c01c01c0001004d01c005000001c0004d00004d04d04d01ba4d04d01ea04d01ea),
([c8,c5,c7,c6,b0,p4,d2,c0,a0],0x100000001c000000001c000000000000000001ba0000),
([c8,c5,d9,c7,c6,b0,c0,i4,a0],0x101cd00006b003d0006b03d007000200706b00000000000000003de0),
([c8,c5,e8,c7,c6,b0,c0,i4,a0],0x101cd0001cd000000040050004005006b000000000000078d003de78d0),
([c8,c5,e6,c7,c6,b0,c0,i4,a0],0x101cd000040000040005d0403d0005d0202001eb0000000000078e003de78e0),
([c8,c5,c7,c9,c6,b0,c0,i4,a0],0x1019e0001800018001a003d1cd001a000001a006b06b0000000000003df03df03df0),
([c8,c5,c7,e7,c6,b0,c0,i4,a0],0x1018b00001800007018000703d00007003d0201ec00000000000078f078f0),
([c8,c5,c7,c6,d1,b0,c0,i4,a0],0x10205000505002050002a001803d0050501cd0200000000020519c05002079807980),
([c8,c5,c7,c6,b0,d2,c0,y4,a0],0x100000002020202007c018b020200040400000000040201ba20020207ae07ae0),
([c8,c5,e6,c7,c6,b0,c0,S7,a0],0x1000000000000000000050000000005d000000018ff0),
([c8,c5,c7,c9,c6,b0,c0,r6,a0],0x10100010000000000000000000000000000018805900),
([c8,c5,c7,e7,c6,b0,c0,r6,a0],0x100000000000000000000000000000000005900),
([c8,c5,c7,c6,d1,b0,c0,r6,a0],0x10102d0000001000000100002d00002d0000000019c00001c8001c8),
([c8,c5,c7,c6,b0,d2,c0,B5,a0],0x100000004000000001900000000000004d001ba000000),
([c8,c5,c7,c9,c6,b0,c0,o5,a0],0x10000005001a01a0700000000000000001a01a0001a01a07039d039d001a),
([c8,c5,e8,c7,c6,b0,c0,q3,a0],0x10000050000000000000000000000000000004e0),
([c8,c5,e6,c7,c6,b0,c0,q3,a0],0x100000100000000000000500000000000000004e0),
([c8,c5,c7,e7,c6,b0,c0,T0,a0],0x100000105a0000000000000000000005a0000000198d00),
([c8,c5,c7,c6,d1,b0,c0,q3,a0],0x10202d00050002a102d0000050002a02d00002d02a0000002a02a19c02a02a02a02a018d018d),
([c8,c5,c7,c6,b0,d2,c0,y5,a0],0x10000000180000000019000000007c00007c0001ba000078800),
([c8,c5,d9,c7,c6,b0,c0,q9,a0],0x100000006f00001fa0070001fa007000068000068001fa0000079d0049f79d068),
([c8,c5,e6,c7,c6,b0,c0,q9,a0],0x107d0000000000005d001fa0005d0072005b01eb000005b0000079f0049f79f05b),
([c8,c5,c7,e7,c6,b0,c0,q9,a0],0x1018b000000704c05a04c004c05a04c0004c05a006f0204c01ec4c00004c00704c05a04c05bd05bd05bd04c),
([c8,c5,c7,c6,d1,b0,c0,r9,a0],0x102d020050502d0002d0002d02d018018002d02d002002d02d02d002d000202d19c02d0502707ad07ad02d),
([c8,c5,c7,c6,b0,d2,c0,s0,a0],0x101c0501c00002001c01c001c00201c001c040401c001c01c001c01c000201ba1c050201c07af07af01c),
([c8,c5,c7,c6,d4,b0,c0,a0,k1],0x10000000000000000000000000000028c0000000),
([c8,c5,c7,c6,d1,b0,c0,a0,k1],0x1002020000000000000000000000000019c001001000),
([c8,c5,c7,c6,m8,b0,c0,a0,k1],0x10020000000000000000000000000000000000),
([c8,c5,c7,c6,b0,d2,c0,a0,k1],0x100000002020000000000000000000001ba0000000),
([c8,c5,c7,c6,b0,m9,c0,a0,k1],0x10000000200000000000000000000000000000),
([c8,c5,c7,c6,d4,b0,c0,a0,n0],0x10000000000000000000000000000028c0000000),
([c8,c5,c7,c6,d1,b0,c0,a0,n0],0x100040000001ac0000000000000000000019c00000001c8),
([c8,c5,c7,c6,b0,d2,c0,a0,n0],0x10000000404000000000000000000004d01ba0000000),
([c8,c5,c7,c6,d4,b0,c0,a0,n4],0x1000010000000000100000000000001bb0028c0000000),
([c8,c5,c7,c6,d1,b0,c0,a0,n4],0x10018018010000070000000000000000002a0019c002a02a02a00018d),
([c8,c5,c7,c6,b0,d2,c0,a0,n4],0x1000000001800189000000000000000007c001ba0000000),
([c8,c5,c7,c6,d1,b0,c0,a0,n6],0x10002d0500000000000000000000002d00019c002d050710002d),
([c8,c5,c7,c6,b0,d2,c0,a0,n5],0x1000000001c000000000000000001c00001ba0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D8 : List StD := ([
([c8,f2,c6,b0,c0,a0],0x100000060006001e8001e801e801e8),
([c8,c7,f3,b0,c0,a0],0x1000001a0001a0001be01be001be01be),
([c8,c5,c7,c6,d4,d1,d2],0x10200500100010002020501804000049c049c049c),
([c8,c5,d0,c6,d1,b0,d2],0x10202001803030402e03030202e020180401ef01ef01ef01ef01ef01ef),
([c8,c5,c7,c9,d1,d2,c0],0x10020203c0190180190190401903c02020180401f801f801f801f801f801f8),
([c8,c5,d0,c6,b0,p6,a0],0x10506003d0506019f060603d0000003cf050603cf03cf0),
([I4,c5,c7,c6,b0,c0,l5],0x103a000703a0003a0002f02f002f000007002f),
([e0,c5,c7,c6,b0,c0,l5],0x103a000703a0003a0002f02f002f000007002f),
([c8,c5,c7,c9,p8,c0,a0],0x101a050019e01a01a0401a0506b0000003d801a0503d803d80),
([c8,c5,d0,c9,b0,d2,a0],0x100302049019001b01902e3903902e1b0202e01e0401de01de01de01de01de01de),
([c8,c5,c7,c9,b0,h9,a0],0x10000000000002b000000000188),
([c8,c5,c7,c9,b0,g4,a0],0x10007e10000039107e390007e19e07e001e002fa02fa002fa02fa),
([c8,c5,c7,c9,b0,i6,a0],0x10007e10000039039000000000004e04e),
([c8,c5,d0,c9,d1,c0,a0],0x10200204903c290301b003029061b03c0201e01e01da01da01da01da01da01da),
([h7,c5,c7,c9,d1,c0,a0],0x102002702c02c20101030102c02f2c020201802f001990019901990199),
([d7,c5,c7,c9,d1,c0,a0],0x102005102c02c50101030102c0000001990519907907900),
([d3,c5,c7,c9,d1,c0,a0],0x1020051028028501010190102803b2803b50201803b019900199019900199),
([c8,d8,c7,c9,d1,c0,a0],0x10003c1000001b3c010000000059c059c001b59c0),
([e0,c5,c7,c9,d1,c0,a0],0x10002000001b01b000202002f001990199000199),
([c8,c5,c7,c9,m8,c0,a0],0x10003c1000002b1b02b1b0000000059d059d002b59d0),
([c8,c5,c7,z2,i5,c0,a0],0x10000000000002b000000000188),
([c8,c5,c7,c9,i5,c0,a0],0x10000000000002b000000000188),
([d7,c5,d0,c9,b0,c0,a0],0x1050606030500300601d060606060606c06c001aa06c06),
([d3,c5,d0,c9,b0,c0,a0],0x101a0501a01901a001900501f01a01a01a01a01a06c006c06c01aa01a),
([c8,d8,d0,c9,b0,c0,a0],0x101a060604901a001b00603e00606060602cd01a0602cd02cd02cd),
([e0,c5,d0,c9,b0,c0,a0],0x1020303ce04901b938001b0038038019b1b01b9019b01e04006c06c06c06c06c),
([c8,c5,c7,c9,i0,c0,a0],0x1000710000029029000000000004e04e),
([c8,c5,p7,c9,b0,c0,a0],0x101a060600000000606060001b01a060006),
([c8,c5,C5,c9,b0,c0,a0],0x101a0501a000000001a01a01a0001b701a050001a),
([c8,c5,r0,c9,b0,c0,a0],0x101a0501a000000001a00000000004e),
([c8,c5,c7,z2,b0,c0,a0],0x10000000000002b000000000188),
([c8,c5,c7,H9,j5,c0,a0],0x10001a000001a050001a01a001a001a05001b18ce01a),
([c8,c5,c7,c9,j5,c0,a0],0x10001a000001a050001a01a001a001a05001b18af01a),
([c8,c5,l7,c9,b0,c0,a0],0x10001af10000000001af6b01af00003bc03bc0003bc),
([c8,c5,q0,c9,b0,c0,a0],0x10001af10000000000000000004e),
([d3,d8,c7,c9,b0,c0,a0],0x101a03b03b02801a00101a03b028003b03b03b03b02a9002a902a9003b),
([c8,c5,c7,H9,b0,c0,a0],0x10001a0000000001a01a00001a050001a),
([e0,d8,c7,c9,b0,c0,a0],0x10002f000001b02f0002f02f02f02f002a902a90001fd),
([c8,c5,k6,c9,b0,c0,a0],0x10001a0000000001a01a00001a050001a),
([c5,n8,c7,c9,b0,c0,a0],0x101a03b03b07a01a00401a006b006a03b0003b03b0000),
([c5,j9,c7,c9,b0,c0,a0],0x10202f02f01bf01bf1b900103001bf06a002f0002f00000),
([c5,c7,f5,c9,b0,c0,a0],0x102de4000101d2de000000000002df02b002b00),
([c5,c7,j8,c9,b0,c0,a0],0x1019000101f2de0006a000000002b02b002b00),
([c5,c7,j1,c9,b0,c0,a0],0x1019000399019006a0000000002b02b002b00),
([c8,c7,w2,c9,b0,c0,a0],0x100068100000202000000003fb03fb003fb0),
([c8,c7,g9,c9,b0,c0,a0],0x100068100000202000000003fa03fa003fa0),
([c8,d0,d5,c9,b0,c0,a0],0x10190302a800001e0404000000028802880288002880),
([c8,c7,d5,c9,b0,c0,a0],0x10190302a800007f0404000000028802880288002880),
([c8,c5,d0,p5,b0,c0,a0],0x101a060600000000606060004901a060006),
([d3,c5,c7,p5,b0,c0,a0],0x101a00000001a0003b0000000000),
([e0,c5,c7,p5,b0,c0,a0],0x1000000000000000000000),
([c8,c5,d0,C3,b0,c0,a0],0x105060600000000606060001b05060006),
([c8,c5,d0,t8,b0,c0,a0],0x1050606000000006000000000059),
([d7,c5,d0,c6,b0,d2,a0],0x10030500030005003f0203f5070401c901c900001c9),
([h8,c5,d0,c6,b0,d2,a0],0x100202000190002003a020207040001c901c9001c9),
([d3,c5,d0,c6,b0,d2,a0],0x10020500019000500000001c901c901c9001d90),
([c8,d8,d0,c6,b0,d2,a0],0x10002e000490000000000000188800),
([e0,c5,d0,c6,b0,d2,a0],0x1000200049000000202070001c901c9000),
([c8,c5,c7,c6,j5,d2,a0],0x10005000000000000000000),
([c8,c5,c7,p3,b0,d2,a0],0x10005000000000000000000),
([c8,c5,k6,c6,b0,d2,a0],0x10005000000000000000000),
([c8,c5,d0,c6,b0,m9,a0],0x10002e000490000000000000188c00),
([c8,d0,d5,c6,b0,d2,a0],0x10004000390040401e00000000049a049a0),
([c8,c5,c7,c6,b0,G9,a0],0x10001fa000000000000000000),
([c8,c5,c7,c6,b0,H0,a0],0x10000000000004000000000189a),
([c8,c5,d0,c6,b0,h9,a0],0x1000000390000000000000590059),
([c8,c5,e6,c6,b0,h9,a0],0x100000000000000000000059),
([c8,d8,c7,c6,b0,h9,a0],0x100029e000000000000000000),
([c8,c5,c7,c6,b0,g4,a0],0x10007e0000000007e1cd07e000000002fa),
([c8,c5,z1,c6,b0,i6,a0],0x10007000480000004a04a0480007070480048),
([c8,c5,d0,c6,b0,i6,a0],0x10007000480000004a04a0480007070480048),
([c8,c5,c7,e7,b0,i6,a0],0x100070000000000000000004e),
([c8,d8,c7,c6,b0,i6,a0],0x10002ca000000000000000000),
([c8,c5,c7,c6,d1,j4,a0],0x10005000000000000000000),
([c8,c5,H5,c6,b0,j4,a0],0x1000000600000060606000506018cc006),
([c8,c5,d0,c6,b0,j4,a0],0x10000006000000606060005060189f006),
([I9,c5,c7,c6,b0,j4,a0],0x10000000050003b03b003b00000003b),
([d3,c5,c7,c6,b0,j4,a0],0x10000000050003b03b003b00000003b),
([e0,c5,c7,c6,b0,j4,a0],0x10000000000002f0000000002f),
([c8,c5,c7,k5,d1,c0,a0],0x10005000000000000000000),
([c8,c5,p0,c6,d1,c0,a0],0x10005000000000000000000),
([e0,c5,c7,v4,b0,c0,a0],0x1000000003a00002f0000000002f),
([c8,c5,d0,c6,g0,c0,a0],0x100019a0002900000019a019a19f01e000003d9003d9),
([c8,c5,d0,c6,i5,c0,a0],0x1000000290000000000000590059),
([c8,c5,c7,c6,G8,c0,a0],0x10001fa000000000000000000),
([c8,c5,c7,c6,g0,c0,a0],0x100019a00000000019a019a1ce000000003d9),
([c8,c5,e6,c6,i5,c0,a0],0x100000000000000000000059),
([c8,d8,c7,c6,i5,c0,a0],0x100029e000000000000000000),
([c8,c5,d0,c6,i0,c0,a0],0x10007000480000004a04a0480007070480048),
([c8,c5,d0,l6,b0,c0,a0],0x10001ca0000000001ca01ca3d000000006dc),
([c8,c5,d0,p9,b0,c0,a0],0x100000000000000000000059),
([d7,d8,d0,c6,b0,c0,a0],0x10060600060006000606060604c803f00006),
([c8,c5,d0,k5,b0,c0,a0],0x100000000000060600005060006),
([c8,c5,z1,c6,b0,c0,a0],0x100070000000004a04a04800070700048),
([c8,c5,H5,c6,b0,c0,a0],0x100000000000060600005060006),
([e0,d8,d0,c6,b0,c0,a0],0x100019b000490000003a019b03a03a004c804c80002cb),
([c8,c5,c7,e7,i0,c0,a0],0x100070000000000000000004e),
([c8,c5,c7,c6,I0,c0,a0],0x100070000000007018070007070006fa),
([c8,d8,c7,c6,i0,c0,a0],0x10002ca000000000000000000),
([d7,c5,p7,c6,b0,c0,a0],0x10060600060000060000000000),
([e0,c5,p7,c6,b0,c0,a0],0x100019b000000000000000000),
([c8,c5,q0,e7,b0,c0,a0],0x100070000000000000000004e),
([e0,c5,x5,c6,b0,c0,a0],0x10000000000002f002f000007002f),
([c8,c5,c7,U9,b0,c0,a0],0x100000000000040000000001899),
([c8,c5,e6,p9,b0,c0,a0],0x100000000000000000000059),
([c8,c5,c7,l6,b0,c0,a0],0x10001ca0000000001ca03d1ca000000006dc),
([c8,d8,c7,p9,b0,c0,a0],0x100029e000000000000000000),
([J4,c5,c7,c6,j5,c0,a0],0x100503f0005003f05003f03f03f03f03f0703f007003f),
([d7,c5,c7,c6,j5,c0,a0],0x100503f0005003f05003f03f03f03f03f0703f038907003f),
([e0,c5,c7,c6,j5,c0,a0],0x10003a0000000003a03a00003a070003a),
([d7,c5,c7,p3,b0,c0,a0],0x100503f0005003f05003f03f03f03f03f0703f007003f),
([d7,c5,k6,c6,b0,c0,a0],0x100503f00050005003f03f03f03f03f0703f007003f),
([d3,c5,c7,k5,b0,c0,a0],0x10000000050003b03b003b00000003b),
([c8,c5,c7,W7,b0,c0,a0],0x10005000000000505000050500018be),
([e0,c5,c7,k5,b0,c0,a0],0x10000000000002f0000000002f),
([c8,c5,l7,c6,b0,c0,a0],0x10001af0000000001af6b01af000000003bc),
([c8,d8,q0,c6,b0,c0,a0],0x10002ca000000000000000000),
([c8,c5,V9,c6,b0,c0,a0],0x10004ce0000000004ce03d4ce0700070700018ba),
([d3,c5,p0,c6,b0,c0,a0],0x10000000050003b03b003b00000003b),
([e0,c5,c7,p3,b0,c0,a0],0x10003a0000000003a03a00003a070003a),
([c8,c5,W6,c6,b0,c0,a0],0x10005000000000505000050500018bd),
([e0,c5,p0,c6,b0,c0,a0],0x10000000000002f0000000002f),
([e0,c5,k6,c6,b0,c0,a0],0x10003a0000000003a03a00003a070003a),
([c5,n7,d0,c6,b0,c0,a0],0x103f060603d03f0601a900603d003f06904800603f060700),
([c5,j9,d0,c6,b0,c0,a0],0x1003019b000300019b006903a0048003a00000),
([c5,C0,c7,c6,b0,c0,a0],0x103f03b03b0003b003f0000000000000),
([c5,w0,c7,c6,b0,c0,a0],0x10202f02f0002f000000000000000),
([c5,B6,c7,c6,b0,c0,a0],0x103f03b03b0003b003f0000000000000),
([c5,B7,c7,c6,b0,c0,a0],0x10202f02f0002f000000000000000),
([c5,w1,c7,c6,b0,c0,a0],0x100203a000003a0000000000000),
([c5,C1,c7,c6,b0,c0,a0],0x103a0203a000003a0000000000000),
([c5,c7,B8,c6,b0,c0,a0],0x100100000004b000000000000),
([c5,c7,v5,c6,b0,c0,a0],0x10010000004b0000000000000),
([c5,c7,T3,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,y8,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,s3,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,C2,c6,b0,c0,a0],0x1000000004b0000000000000),
([c5,c7,T4,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d9,f5,c6,b0,c0,a0],0x10010000000000000000000),
([c5,c7,k7,c6,b0,c0,a0],0x100000000000018a00018a000000),
([c5,d0,j6,c6,b0,c0,a0],0x100301bd0001d0018a03ab0480003ab0001bd01bd702de1bd070404),
([c5,c7,j6,c6,b0,c0,a0],0x100100001d0004b00018a00018a000000),
([c5,e8,f5,c6,b0,c0,a0],0x100000000000000002df00000),
([c5,d0,f5,c6,b0,c0,a0],0x100300001d0018a069000000000000),
([c5,c7,t9,c6,b0,c0,a0],0x100100001000000000000000),
([c5,c7,s1,c6,b0,c0,a0],0x100100001d0004b000000000000),
([d8,c7,f5,c6,b0,c0,a0],0x1002df02df0002df0001cb00002df00000000),
([c5,c7,q5,c6,b0,c0,a0],0x10000001900000018a00018a000000),
([c5,d0,q1,c6,b0,c0,a0],0x1000398000380018a004800000007398040700),
([c5,c7,q1,c6,b0,c0,a0],0x100000038000000000000000),
([c5,d0,j8,c6,b0,c0,a0],0x100300001f0018a0000000038d00000),
([c5,c7,y9,c6,b0,c0,a0],0x100100001000000000000000),
([c5,c7,v9,c6,b0,c0,a0],0x100100001f004b0000000000000),
([d8,c7,j8,c6,b0,c0,a0],0x1001038d000001cb000038d000000000),
([c5,d0,j1,c6,b0,c0,a0],0x1000000380018a0000000000000),
([c5,e6,j1,c6,b0,c0,a0],0x100000038000000000000000),
([d8,c7,j1,c6,b0,c0,a0],0x100029e000000000000000000),
([c8,c7,w2,c6,b0,c0,a0],0x100068000000000000000000),
([c8,d0,w3,c6,b0,c0,a0],0x10006e00000202000000000006de0),
([c8,c7,w3,c6,b0,c0,a0],0x10006e000000000000000000),
([c8,d0,g9,c6,b0,c0,a0],0x10006e00000202000000000006cd0),
([d7,c7,g9,c6,b0,c0,a0],0x1001068000000000000000000),
([c8,c7,s5,c6,b0,c0,a0],0x10002000002020000000000048f0),
([c8,c7,U6,c6,b0,c0,a0],0x10002000000000000000000),
([c8,c7,U4,c6,b0,c0,a0],0x100068000000000000000000),
([d3,c7,g9,c6,b0,c0,a0],0x100106e000000000000000000),
([e0,c7,g9,c6,b0,c0,a0],0x10001ad000000000000000000),
([c8,c7,g9,c6,b0,c0,a0],0x100068000000000000000000),
([c8,d0,u3,c6,b0,c0,a0],0x1000600000202000000000006df0),
([c8,c7,u3,c6,b0,c0,a0],0x10006000000000000000000),
([c8,g6,d5,c6,b0,c0,a0],0x10006e000003d04a2bc0000000000059e0),
([c8,d9,d5,c6,b0,c0,a0],0x10006e000000000000000000),
([c8,k0,d5,c6,b0,c0,a0],0x10006000004040000000000059f0),
([c8,e8,d5,c6,b0,c0,a0],0x1000600000404000000000006da0),
([d7,d0,d5,c6,b0,c0,a0],0x1003060001d04f0404000060001e901e90000),
([c8,d0,i7,c6,b0,c0,a0],0x10005d0003e004f04f01e00000000029a029a0),
([c8,d0,u4,c6,b0,c0,a0],0x10005d00000404000000000006e80),
([c8,d0,f2,c6,b0,c0,a0],0x10000003e000401e00060000001e801e801e8),
([d3,d0,d5,c6,b0,c0,a0],0x10000001f04f00400002a80001e9001e900018f),
([e0,d0,d5,c6,b0,c0,a0],0x10003a0003800404000000001e901e90001e9),
([c8,p7,d5,c6,b0,c0,a0],0x1000000000000000000000),
([d7,c7,d5,c6,b0,c0,a0],0x10030600000000018f000000000),
([c8,c7,i7,c6,b0,c0,a0],0x10005d0003e005d7f07f000000000029a029a0),
([c8,c7,u4,c6,b0,c0,a0],0x10005d000000000000000000),
([c8,c7,f2,c6,b0,c0,a0],0x10000003e0004000060000001e801e801e8),
([d3,c7,d5,c6,b0,c0,a0],0x1000000000000000000000),
([e0,c7,d5,c6,b0,c0,a0],0x10003a000000000000000000),
([c8,c7,d5,c6,b0,c0,a0],0x1000000000000000000000),
([c8,r0,I1,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,I1,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,c6,k8,b0,c0,a0],0x10701071fe01071000018e018e0100010000000),
([c5,c7,c6,q6,b0,c0,a0],0x1070107101071000018e018e01030010000000),
([c5,c7,c9,j0,b0,c0,a0],0x10190101fe01039d018e028039d1f0001f01f001f01f01fc2801fc1fe01fc01801801f),
([c5,c7,c9,q2,b0,c0,a0],0x10001001018e00000038003800018038f010038),
([c5,c7,c6,j0,b0,c0,a0],0x10010004b000018e018e00000000000),
([c5,c7,c6,q2,b0,c0,a0],0x1000000000000000000000),
([c5,d9,c7,f6,b0,c0,a0],0x10010000000000000000000),
([c5,c7,c6,y6,b0,c0,a0],0x10010700070000007000000000),
([c5,c7,c6,B9,b0,c0,a0],0x1001070004b70000007000000000),
([c5,c7,c9,j7,b0,c0,a0],0x10190298029800018e02c01d70001d01d0001d029800000),
([c5,c7,c6,y7,b0,c0,a0],0x1001070001000000000000000),
([c5,c7,c6,v8,b0,c0,a0],0x1001070006ac000000000000000),
([c5,d0,c6,j7,b0,c0,a0],0x100307007069480004800001fe0480004a04a048004a),
([d8,c7,c6,j7,b0,c0,a0],0x10029802980001cb000298000000000000),
([c5,c7,c6,s4,b0,c0,a0],0x10010700070000007000000000),
([c5,c7,c6,T5,b0,c0,a0],0x100070000000007000000000),
([c5,c7,c9,f6,b0,c0,a0],0x10190101fe006a018e02801f70001f01f0001f000000),
([c5,c7,c9,j2,b0,c0,a0],0x1000100018e007000038000000000),
([c5,c7,e3,f6,b0,c0,a0],0x100102cc000070070002cc00002cc00000),
([c5,c7,c6,u2,b0,c0,a0],0x1001070001000000000000000),
([c5,c7,c6,s2,b0,c0,a0],0x100107004b01000000000000000),
([c5,d0,c6,f6,b0,c0,a0],0x1001802cc006904804802cc04800001fe048002cc04a04a048004a),
([d8,c7,c6,f6,b0,c0,a0],0x100102cc001cb0002cc00002cc000000000),
([c5,d0,c6,j2,b0,c0,a0],0x10030706907048004804800003048048004a04a04804804a),
([c5,c7,e7,j2,b0,c0,a0],0x100070000070000000000000),
([d8,c7,c6,j2,b0,c0,a0],0x10002ca000000000000000000),
([c8,g5,c7,d6,b0,c0,a0],0x1000681002b2bd06b000000000003bd03bd03bd00),
([c8,d9,c7,d6,b0,c0,a0],0x1000681000000000000000000),
([c8,c7,c9,u5,b0,c0,a0],0x100019800202000000000003fc03fc03fc00),
([c8,c7,c6,u5,b0,c0,a0],0x10005f000000000000000000),
([c8,c7,c9,d6,d1,c0,a0],0x10001800180180000002910101e0002990299029900299),
([c8,c7,i9,d6,b0,c0,a0],0x10001980018018000000000003aa03aa03aa00),
([c8,c7,c9,i8,b0,c0,a0],0x10004c100580580000003e104c3e01e0001df01df01df001df),
([c8,c7,c9,u6,b0,c0,a0],0x10004c10018018000000000003fd03fd03fd00),
([c8,d0,c9,d6,b0,c0,a0],0x101903019801e018018000000000028902890289028900),
([c8,c7,c9,f3,b0,c0,a0],0x100000180001a00001a3e001e0001be001be01be01be),
([d7,c7,c9,d6,b0,c0,a0],0x102c00058018002c01d1980002b1d02b1d002b01d01a801981a80007802b),
([d3,c7,c9,d6,b0,c0,a0],0x101901019805801801802801a1f0002b1f02b1f02b1f02b01f01a8001a8001a801a8),
([e0,c7,c9,d6,b0,c0,a0],0x10002f100180180000002b3801ad02b0001a801a8001a801a8),
([c8,c7,p5,d6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,e3,d6,b0,c0,a0],0x1000198003d018000000000003ff03ff03ff00),
([c8,c7,c6,i8,b0,c0,a0],0x10004c10018b04c18b0000003e03e03e0001df01df01df001df),
([c8,c7,c6,u6,b0,c0,a0],0x10004c1000000000000000000),
([c8,d0,c6,d6,b0,c0,a0],0x101903019801e03d018000000000028902890289028900),
([c8,c7,c6,f3,b0,c0,a0],0x100000180001a00003e003e0001be001be01be01be),
([d7,c7,c6,d6,b0,c0,a0],0x102c00000000000000000000),
([d3,c7,c6,d6,b0,c0,a0],0x10190101980000001a8000000000000),
([e0,c7,c6,d6,b0,c0,a0],0x10002f1000000000000000000),
([c8,c7,c6,d6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,t8,H1,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,H1,b0,c0,a0],0x1000000000000000000000),
([c8,d9,e4,e5,b0,c0,a0],0x106e068068000000000000000000),
([c8,c5,c9,H7,b0,c0,a0],0x10000000000002b000000000188),
([c8,c5,d0,H3,b0,c0,a0],0x100070000000004a04a000070700048),
([q7,c7,c6,d4,b0,c0,a0],0x10029f0029f0000029f00029f00002029f029f05ac070),
([c5,g7,c6,d1,b0,c0,a0],0x102001002700102a10101010004d80101b810201b80202a1b801b8),
([n8,c7,c6,b0,i3,c0,a0],0x1000000000000000000000),
([c8,c5,d0,c9,n9,c0,a0],0x105060600000000606060001b05060006),
([c8,c5,d0,c6,H4,c0,a0],0x100000000000060600005060006),
([c5,c7,g8,b0,d2,c0,a0],0x10000201d802000788000004d001d8071d8020207c04d),
([n7,c7,c6,b0,c0,i4,a0],0x1003f000000000003f00000000),
([c8,c5,d0,c9,b0,o5,a0],0x101a0501a000000001a01a01a00074901a050001a),
([c8,c5,c7,c9,b0,H8,a0],0x10001a0000000001a01a00001a050001a),
([c8,d5,c6,b0,c0,a0,k3],0x10000001ac00000006f02bc19f01e000004990499),
([c8,d5,c6,b0,c0,a0,n0],0x10000001ac000000000000002eb0),
([c8,c7,d6,b0,c0,a0,k4],0x100000018910002bd19e07a0001018901e0003ae03ae03ae03ae),
([c8,c7,d6,b0,c0,a0,n4],0x100000018910000000000000002d9),
([c8,c5,d0,c7,c6,d1,b0,d2],0x1040000300302e03030400100000004004030301ef01ef001ef),
([c8,c5,c7,e3,c6,d1,b0,d2],0x105aa00000018001000000000018000101010006fb06fb),
([c8,c5,c7,c6,d4,d1,b0,d2],0x101c0001c00500100001c000001c00000101c0105049c049c01c),
([c8,d8,e6,c7,c6,d1,b0,c0],0x1000005b00001000000005b05b05b05b05b0105b01018890005b),
([c8,c5,c7,m0,c6,d1,b0,c0],0x104f00001e00400004f0002ba004f005b02ba05b000001c801c8001c8),
([c8,c5,e6,c7,c6,b0,m6,c0],0x1000000040003d040000005b000000006b9006b90),
([c8,c5,e8,c7,c6,d1,d2,c0],0x10039c0000000000040000000400000000),
([c8,c5,c7,c9,c6,d1,d2,c0],0x10018003c0190190001800190001900000180001901901801f8001f801f8),
([c8,d8,c7,e7,c6,b0,d2,c0],0x100000000000000005a05a005a05a05a0000000),
([c8,c5,c7,c6,m5,b0,d2,c0],0x10058005a001805a07c05807c05a1e00002b905a05a05805a002b905a070707c07c07c07c),
([c8,c5,c7,c6,d4,d1,d2,c0],0x1002d00002d00000000002d000000000000),
([c8,c5,c7,c9,d1,b0,d2,c0],0x1005020501c00000053001c19000001c00180050201f81c0201f801f801f8),
([c8,c5,d0,c6,d1,b0,d2,c0],0x1005050206002d30051900000002d00000401ef2d02050201ef01ef01ef),
([h7,c5,c7,c6,d1,b0,d2,c0],0x100102020700100180032000000000002ac02ac000180402),
([d7,c5,c7,c6,d1,b0,d2,c0],0x1001c01c0501c00100180053000000000002ac02ac002be040401c),
([h8,c5,c7,c6,d1,b0,d2,c0],0x1001020203a0010019200400000000000002ac02ac0180402),
([d3,c5,c7,c6,d1,b0,d2,c0],0x10050502d0001005190040000000000002ac02ac02ac0180402d),
([c8,d8,c7,c6,d1,b0,d2,c0],0x1001c01c02d000001c002d000001c01c01c01c01c01c02d0201c0206cc06cc01c),
([e0,c5,c7,c6,d1,b0,d2,c0],0x1001020203a00002002000000000002ac02ac02ac02ac0180402),
([c8,c5,c7,c6,b0,m6,d2,c0],0x1002d001c01c01c01ce0001c04040000001c00002d020201c06bc06bc01c),
([c8,c5,c7,c6,b0,x6,d2,c0],0x1005001c01c01c010001c05000000000004d04d04d04d01ea04d01ea),
([c8,c5,c7,c6,b0,y0,d2,c0],0x10000001c00001c000000000000000000),
([c8,c5,c7,e7,c6,b0,c0,m7],0x1000005a0180003d0005a003d005a00000000006bf06bf0),
([c8,c5,c7,c6,d1,b0,c0,m7],0x101c01c02d002d00001803d002d01cd0001c000000202d01c0206ca06ca01c),
([c8,c5,c7,f7,c6,d4,b0,a0],0x1059904000004000000600000004000004cc04cc00),
([c8,c5,c7,c6,d1,b0,c0,x8],0x102d0000000010002d000000000000001c8001c8),
([c8,c5,d0,c7,c6,b0,p6,a0],0x104000000406003d04000000000000003cf03cf03cf0),
([c8,c5,c7,c6,d1,b0,c0,y1],0x102d00002d000050002d00000000002a02a02a02a02a018d018d),
([c8,c5,d9,c7,c6,b0,c0,l5],0x100006f0001fa06e0001fa06e00006800068001fa00006d9002db6d9068),
([c8,c5,W8,c7,c6,b0,c0,l5],0x1000000005d001fa005d0072005b000005b00006fc002db6fc05b),
([c8,c5,e6,c7,c6,b0,c0,l5],0x1000000005d001fa005d0072005b000005b00006ec002db6ec05b),
([c8,c5,c7,W9,c6,b0,c0,l5],0x10000705a04c005a04c0005a006f0204c00004c00705a04c05ad05ad05ad04c),
([c8,c5,c7,e7,c6,b0,c0,l5],0x10000705a04c04c05a04c0005a006f0204c00004c00705a04c05ab05ab05ab04c),
([c8,c5,c7,c6,d1,b0,d2,r9],0x10050500002d0018002d0039c0002d0000002d02050206fe06fe02d),
([c8,c5,c7,c6,d1,d2,c0,s0],0x101c00005001c05aa0001c0400001c0000001c05020206ff06ff01c),
([c8,c5,c7,c9,c6,p8,c0,a0],0x10018001801a01a03d000001a006b000000000003d803d803d80),
([c8,c5,d0,c7,c9,b0,d2,a0],0x100300039001b0302e39039000390001b000390403901b0190301de01de01de01de),
([c8,c5,r7,c7,c9,d1,c0,a0],0x1020000029002900003c290029001b0002900201b010104cd04cd04cd04cd),
([c8,c5,e8,c7,c9,d1,c0,a0],0x1019000002902902900029029029000000290000002900790),
([c8,c5,d0,c7,c9,d1,c0,a0],0x101900002902901b03c0302902900291029001b0002901e0297f01b0190301da01da01da01da),
([c8,c5,e6,c7,c9,d1,c0,a0],0x1019000000029010003c290290005b000007d00101005a805a805a8),
([d7,c5,g5,c7,c9,b0,c0,a0],0x1002c001d0001d01d0002c01d70000680002b1d001d00004cb004cb068),
([d3,c5,g5,c7,c9,b0,c0,a0],0x10028001f0001f01f0002801a1f0000280002b1f001f00001f001f06b),
([d7,c5,d9,c7,c9,b0,c0,a0],0x1002c001d0001d01d0001d01d00000001d00000058f000),
([d3,c5,d9,c7,c9,b0,c0,a0],0x10028001f0001f01f0001f01f00000001f0000001f000),
([d7,c5,d0,c7,c9,b0,c0,a0],0x103030001d001d0001d01d2c0001d0060001d0601d00001aa001d06),
([d3,c5,d0,c7,c9,b0,c0,a0],0x10190190001a001f0001f01f280001f001a0001f01a01f00001f001aa01a),
([c8,d8,d0,c7,c9,b0,c0,a0],0x101b01b0001a001b01a0603e03e00603e0000063e06063e01b01a0602cd03e2cd01fd3e06),
([e0,c5,d0,c7,c9,b0,c0,a0],0x101b01b0003800380003803800038001b00038019b038000038003803),
([d7,c5,e6,c7,c9,b0,c0,a0],0x10010000001d001d001d7001d005b0001d0000004c9001d05b),
([d3,c5,e6,c7,c9,b0,c0,a0],0x10010000001f001f001a1f001f0010001f0000001f001f04),
([c8,d8,e6,c7,c9,b0,c0,a0],0x1005b0000003e05b0001a3e05b0000005b05b05b00105b003e01fd3e05b),
([e0,c5,e6,c7,c9,b0,c0,a0],0x1000000003800001b9380000000000000004c901),
([c8,c5,c7,w2,c9,b0,c0,a0],0x10000000020680000000068068000000006a003fb),
([c8,c5,c7,g9,c9,b0,c0,a0],0x1000000002068000000000000000006a003fa),
([c8,c5,c7,e4,c9,d1,c0,a0],0x1040000007d0010001e007b00019e001e0000002ce07900),
([c8,c5,g5,e4,c9,b0,c0,a0],0x1007b000007b00007b000006806b002b000000000188),
([c8,c5,d9,e4,c9,b0,c0,a0],0x1007b000007b000000000000000000000),
([c8,c5,c7,f7,c9,b0,c0,a0],0x10400001a00400028a00600060600004060000188018800188),
([c8,c5,d0,d5,c9,b0,c0,a0],0x10401e000001e0606001e0000061b01a060000401a060028800288),
([c8,c5,c7,d5,c9,b0,c0,a0],0x1007f000007f006002b0000060606000000006a00288),
([c8,c5,d0,e4,c9,b0,c0,a0],0x10401e000001e060007b00000601a0000000001aa00188),
([c8,c5,c7,m0,c9,b0,c0,a0],0x1007d0000004001e001e007b005b04f001e05b00000188018800188),
([c8,c5,c7,v6,c9,b0,c0,a0],0x1007d000000405b002b000005b005b000000006a00),
([d7,c5,c7,i9,c9,b0,c0,a0],0x102c02c05f01d01d002c000001d0001d05f005f05f1d01d002c05002ff02ff01d05f),
([d3,c5,c7,i9,c9,b0,c0,a0],0x1028028001f01a0028000001a0001f01a0001a1f01f002800501f02ff01f01a),
([d7,c5,c7,o6,c9,b0,c0,a0],0x1002c04c02c01d0001d500001d001d01d04c004c01d01d001fb01fb002ed02ed01d04c),
([d3,c5,c7,o6,c9,b0,c0,a0],0x10028002801f0001a1f00001f001f01f0280001f01f001fb001fb01f01fb1f01f018),
([d7,c5,d0,c7,c6,b0,d2,a0],0x1003000030004d000000000004d000000004),
([h8,c5,d0,c7,c6,b0,d2,a0],0x10040000190004d000000000004d000000004),
([d3,c5,d0,c7,c6,b0,d2,a0],0x10040000190004d0000000000000000001bc0),
([c8,c5,c7,f7,c6,b0,d2,a0],0x1004040004000004d04d0405980000048804004d04d04d01ea01ea04d0),
([c8,c5,d0,d5,c6,b0,d2,a0],0x1004000040040201cc0040000040401e0000404049a049a0049a),
([c8,c5,d0,e4,c6,b0,d2,a0],0x10040000400404d30004d000004001e00004d04d01ea01d94d00),
([h7,c5,e8,c7,c6,d1,c0,a0],0x100000000000000000000000000007d),
([d7,c5,e8,c7,c6,d1,c0,a0],0x100000000000000000000000000018c0),
([d3,c5,e8,c7,c6,d1,c0,a0],0x100000000000000000000000000007d),
([d7,c5,g6,d0,c6,b0,c0,a0],0x10000001d0000000000000704a000000003d),
([d3,c5,g6,d0,c6,b0,c0,a0],0x10006e0001f00000000000006e04a00000006906e),
([d7,c5,d9,d0,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([d3,c5,d9,d0,c6,b0,c0,a0],0x10000001f0000000000000000000000),
([d7,c5,g5,c7,c6,b0,c0,a0],0x10000000000000000000000000004b0),
([d3,c5,g5,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([d7,c5,d9,c7,e7,b0,c0,a0],0x10000001d0000000000000000000000),
([d3,c5,d9,c7,e7,b0,c0,a0],0x10000001f0000000000000000000000),
([d7,c5,g6,c7,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([d3,c5,g6,c7,c6,b0,c0,a0],0x10000001f0000000000000000000004b0),
([d7,c5,d9,e6,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([d3,c5,d9,e6,c6,b0,c0,a0],0x10000001f0000000000000000000000),
([d7,c5,B1,c7,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([d3,c5,B1,c7,c6,b0,c0,a0],0x10000001f0000000000000000000000),
([d7,c5,k0,d0,c6,b0,c0,a0],0x1000000600000000000000600000006906),
([d3,c5,k0,d0,c6,b0,c0,a0],0x10000001f000000000002aa0002aa00000006902aa),
([d7,c5,e8,d0,c6,b0,c0,a0],0x10000000000000000000000000006906),
([d3,c5,e8,d0,c6,b0,c0,a0],0x100000000000000000000000000002aa),
([d7,c5,o0,d0,c6,b0,c0,a0],0x10000001d0000000607000000000000004),
([d3,c5,o0,d0,c6,b0,c0,a0],0x10005d0001f00000005070005d00000000006905d),
([q4,c5,k0,c7,c6,b0,c0,a0],0x100000000000000000000000000004),
([d7,c5,k0,c7,c6,b0,c0,a0],0x10000000000000000000000000004b06),
([d3,c5,k0,c7,c6,b0,c0,a0],0x10000000000000000000000000004b02aa),
([d7,c5,e8,e6,c6,b0,c0,a0],0x100000000000000000000000000005b),
([d3,c5,e8,e6,c6,b0,c0,a0],0x100000000000000000000000000004),
([h7,c5,r7,c7,c6,b0,c0,a0],0x100000000000000000000000000002),
([d7,c5,r7,c7,c6,b0,c0,a0],0x10000000000000000000000000004b05b),
([d3,c5,r7,c7,c6,b0,c0,a0],0x100000000000000000000000000002),
([d3,d8,e8,c7,c6,b0,c0,a0],0x10000003b0000000000000000000000),
([c5,n8,e8,c7,c6,b0,c0,a0],0x1007d00000402aa000202aa0000000000000000),
([c5,j9,e8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([d7,c5,d0,e6,c6,b0,c0,a0],0x10000001d0000000003f00000000000004),
([d3,c5,d0,e6,c6,b0,c0,a0],0x10000001f00000000000000000000005d),
([d7,c5,o0,c7,c6,b0,c0,a0],0x10000001d00000000000000000000004),
([d7,d8,d0,c7,c6,b0,c0,a0],0x100000060000000000000000000000),
([h8,c5,o0,c7,c6,b0,c0,a0],0x10000001900000000000000000000004),
([d3,c5,o0,c7,c6,b0,c0,a0],0x10000001f0000000000000000000004b05d),
([d7,d8,e6,c7,c6,b0,c0,a0],0x1005b00005b0000000000000000000000),
([d7,c5,k6,c7,c6,b0,c0,a0],0x10000001d0002dd000000000002dd000000003f),
([d3,d8,e6,c7,c6,b0,c0,a0],0x10010000100000003b000000000000000),
([c5,n7,d0,c7,c6,b0,c0,a0],0x104000006040060041a9006000000000000000),
([c5,j9,d0,c7,c6,b0,c0,a0],0x100000030000000000000000000000),
([c5,n7,e6,c7,c6,b0,c0,a0],0x10000005b00405b000405b000000000000000),
([c5,n8,e6,c7,c6,b0,c0,a0],0x10000004005d040005d02000000000000000),
([c5,j9,e6,c7,c6,b0,c0,a0],0x100000010000000000000000000000),
([c8,c5,d0,c9,c6,b0,d2,a0],0x1003004901902e0390390000390390390390490001e01e0390490190301de01de01de01de),
([c8,c5,d0,r8,c6,b0,d2,a0],0x10030000390002e0000000000020000001d900),
([c8,c5,d0,e3,c6,b0,d2,a0],0x10030000390002e000000000000000001d900),
([d7,c5,c7,e3,c6,b0,d2,a0],0x100100002c000000000000070000000003cc),
([h8,c5,c7,e3,c6,b0,d2,a0],0x10010000280000000000000700000000018b),
([d3,c5,c7,e3,c6,b0,d2,a0],0x1001000028000000000000000000001bc00),
([c8,c5,d0,e7,c6,b0,d2,a0],0x10030000390003900000005a00001e0000001d900),
([c5,d0,c7,j6,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([c5,e6,c7,s1,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([c5,e6,c7,v9,c6,b0,c0,a0],0x10000001f0000000000000000000000),
([c8,c5,c7,G6,c6,b0,c0,a0],0x100200006802000002000000000000004b6ce00),
([c8,c5,c7,G7,c6,b0,c0,a0],0x10200000202000006e000000000000004b6cf00),
([c8,c5,d0,w3,c6,b0,c0,a0],0x1000000006e02000000006e06e0000000069006de),
([c8,c5,d0,g9,c6,b0,c0,a0],0x1000000006e020000000000000000069006cd),
([c8,c5,c7,s5,c6,b0,c0,a0],0x1000000002020000000000000000048f0048f),
([c8,c7,G6,g9,c6,b0,c0,a0],0x1002000020202000206e00000200000000006ce0),
([c8,c7,G7,g9,c6,b0,c0,a0],0x1020000020200200200680000200000000006cf0),
([c8,c7,s5,g9,c6,b0,c0,a0],0x100000000202000202000000000000048f048f0),
([c8,c5,c7,A8,c6,d1,c0,a0],0x10200000000000300000000000001c8000),
([c8,c5,c7,T6,c6,b0,c0,a0],0x1000000000000000000000000004b00),
([c8,c5,d0,t0,c6,b0,c0,a0],0x10202000060206000006000606000202ad0202aa0602ad02ad02ad02ad),
([c8,c5,c7,t0,c6,b0,c0,a0],0x10020000602000002ad00006060000000004b2ad00),
([c8,c5,d0,A8,c6,b0,c0,a0],0x103030000030000000006000003000059069059059),
([c8,c5,c7,T7,c6,b0,c0,a0],0x1000000000000300005b0000000001c801c8001c8),
([c8,c5,c7,V3,c6,b0,c0,a0],0x10000005b000000300005b00000000004b18a900),
([c8,c5,c7,U7,c6,b0,c0,a0],0x10200000020000060000600000000004b188f00),
([c8,c5,d0,u3,c6,b0,c0,a0],0x100000000606000000006060000000069006df),
([c8,c5,d0,F9,c6,b0,c0,a0],0x10000000060000000000000000006900),
([c8,c5,c7,U8,c6,b0,c0,a0],0x10000000020000000000000000004b189800),
([c8,c5,e8,e4,c6,d1,c0,a0],0x10400000000000000001cd001e0000001c8000),
([c8,c5,d9,f7,c6,b0,c0,a0],0x105980003d00028a000006e0006e000000000005900),
([c8,c5,g6,d5,c6,b0,c0,a0],0x1000000006e001ae00000006e04a6e01ae00004a04a0059e004a59e),
([c8,c5,g5,e4,c6,b0,c0,a0],0x1000000000000000006ad00000000000),
([c8,c5,d9,e4,e7,b0,c0,a0],0x1000000003d00000000000000000000),
([c8,c5,g6,e4,c6,b0,c0,a0],0x1000000006e0000000004a00000000000),
([c8,c5,d9,m0,c6,b0,c0,a0],0x1002ba00007b0028a0000000000000000005900),
([c8,c5,e8,f7,c6,b0,c0,a0],0x10400000040000060006060000400000590590059),
([c8,c5,c7,T8,c6,b0,c0,a0],0x100404000400040404d05d04028a04d05d005d028a04004d04d04d01ea01ea04d01ea),
([c8,c5,c7,V4,c6,b0,c0,a0],0x10004000405d000005d040005d005d000000004b18aa00),
([c8,c5,k0,d5,c6,b0,c0,a0],0x10000000060000000002aa06000002aa060059f00659f),
([c8,c5,e8,d5,c6,b0,c0,a0],0x10000000000000000060600000000006da),
([c8,c5,d0,i7,c6,b0,c0,a0],0x1004f00001e005d020481e000005d005d04f01e00005d04f029a029a0029a),
([c8,c5,d0,u4,c6,b0,c0,a0],0x1000000005d02000000005d05d0000000069006e8),
([d7,c5,d0,d5,c6,b0,c0,a0],0x10400000604f006001a900604a0060606000600004a0040),
([e0,c5,d0,d5,c6,b0,c0,a0],0x100000040002000000003a03a00000004a000),
([c8,c5,c7,i7,c6,b0,c0,a0],0x1007f00007f005d02000000005d05d0000000029a0029a),
([d7,d0,c7,d5,c6,b0,c0,a0],0x10000001d00000000000060000000000),
([d3,d0,c7,d5,c6,b0,c0,a0],0x10000001f0000000000002a8000000000018f),
([c8,c5,k0,e4,c6,b0,c0,a0],0x10000000060000000002aa000000000004cc),
([c8,c5,e8,m0,c6,b0,c0,a0],0x10000000040000000004f001e000000590590059),
([c8,c5,e8,v6,c6,b0,c0,a0],0x100000000400000000005b0000000000),
([c8,c5,d0,m0,c6,b0,c0,a0],0x1004f00001e005d030000005d005d05d01e000000590590059),
([c8,c5,d0,v6,c6,b0,c0,a0],0x1000000005d030000000005d000000006900),
([c8,d0,t0,d5,c6,b0,c0,a0],0x10402bc0000404f040004f04004a002bc00402bc00404040402ad02ad02ad02ad),
([c8,c7,t0,d5,c6,b0,c0,a0],0x1007f0000407f040007f0000002ad0400040000002ad0),
([c8,d0,f7,d5,c6,b0,c0,a0],0x104004000404f004029b040060006f00403d000400403c903c903c903c9),
([c8,c7,f7,d5,c6,b0,c0,a0],0x104004000404f0040040060000040000000002eb0),
([c8,d0,i7,d5,c6,b0,c0,a0],0x1004f00001e004f04f01e00404f01e00000001e004f04f029a029a029a0),
([c8,c7,i7,d5,c6,b0,c0,a0],0x1007f00007f004f07f000407f000000000000029a029a0),
([c8,d0,d5,e4,c6,b0,c0,a0],0x1000000000300004000000000000018f00),
([d7,c5,c7,c9,e3,b0,c0,a0],0x102c02c05f02c005f01d01d005f001d001d005f00001d000001d048e01d05f),
([d3,c5,c7,c9,e3,b0,c0,a0],0x10280280028001f01f01a001a001a001f001a00001f0000048e01f01f01a),
([c8,c5,d0,c9,c6,d1,c0,a0],0x10190004903c2903002904800002902900490001e0290290490190301da01da01da01da),
([h7,c5,c7,c9,c6,d1,c0,a0],0x101800702c02a2c02a2c0002a0003002c002c0002a2f02c000199002a01992c01018),
([d7,c5,c7,c9,c6,d1,c0,a0],0x101800702c02a2c02a2c0002a0003002c0000002c007902a07902a079010),
([d3,c5,c7,c9,c6,d1,c0,a0],0x10190002802a2802a280002a00019002800280002a3b028001990019902a02801018),
([q4,c5,c7,i9,c6,b0,c0,a0],0x100000050000000000000700000000018),
([d7,c5,c7,i9,c6,b0,c0,a0],0x10000002ff00000000000005f00000004b005f),
([d3,c5,c7,i9,c6,b0,c0,a0],0x10000002ff00000000000001a00000004b001a),
([d7,c5,c7,c9,e7,b0,c0,a0],0x1002c04c001d704c00004c001d001d004c00001d000001d04ca01d04c),
([d3,c5,c7,c9,e7,b0,c0,a0],0x100280001a1f01f00001f001f001f002800001f000001f01f01f018),
([d7,c5,d0,c9,c6,b0,c0,a0],0x103030601d707001d0700000601d01d06000601d01d070700701aa01d06),
([d3,c5,d0,c9,c6,b0,c0,a0],0x1019019001f701a001f01a000001f01f01f01a0001a01f01f06c006c0701f01aa01a),
([c8,d8,d0,c9,c6,b0,c0,a0],0x1049049004901a0603e01a00000603e03e00006063e063e04901a0602cd02cd02cd02cd),
([e0,c5,d0,c9,c6,b0,c0,a0],0x1049049004907003807000003803803804900019b7038038006c06c0703803803),
([h7,c5,c7,o6,c6,b0,c0,a0],0x100002a02c02c0072c00003002c02c02c00002c0002a002a05af0103d),
([d7,c5,c7,o6,c6,b0,c0,a0],0x100002a01d02ed003f1d00001d001d01d04c00001d002a02a002a02ed01d04c),
([d3,c5,c7,o6,c6,b0,c0,a0],0x100002a01f01fb001f00001f001f01f02800001f001fb001fb02a01f01f03d),
([d3,d8,c7,c9,c6,b0,c0,a0],0x10028002801a0028000001a00000000280000002800),
([c5,n8,c7,c9,c6,b0,c0,a0],0x10018001801a003d7a01a00001a0000000000000000),
([c5,j9,c7,c9,c6,b0,c0,a0],0x1001bf001bf01bf001bf0000030000000000000000),
([c5,c7,f5,c9,c6,b0,c0,a0],0x1001001d01d001d000010000001d0001d0000001d00),
([c5,c7,j8,c9,c6,b0,c0,a0],0x1001001f01f001f0000106a000001f0000000001f00),
([c5,c7,j1,c9,c6,b0,c0,a0],0x1003990038038003800006a0190000380380000000003800),
([d7,c5,c7,e3,e7,b0,c0,a0],0x10000001d00003f0000000000000000003d),
([d3,c5,c7,e3,e7,b0,c0,a0],0x10000001f00000000000000000000005a),
([d7,c5,c7,r8,c6,b0,c0,a0],0x10000001d00000000000000000000002),
([h8,c5,c7,r8,c6,b0,c0,a0],0x10000002800000000000000000000002),
([d3,c5,c7,r8,c6,b0,c0,a0],0x10000001f000000000000000000004b005a),
([d7,d8,c7,e3,c6,b0,c0,a0],0x10000005f0000000000000000000000),
([c5,n7,c7,e3,c6,b0,c0,a0],0x103cc0003d005f072005f0003f0000000000000000),
([c5,j9,c7,e3,c6,b0,c0,a0],0x10000001bf0000000000000000000000),
([d7,c5,d0,e7,c6,b0,c0,a0],0x10000001d0001d00000000000000000003d),
([d3,c5,d0,e7,c6,b0,c0,a0],0x10005a0001f0001f00000000000000000005a),
([c8,d8,d0,e7,c6,b0,c0,a0],0x10000003e0003e00000000005a05a05a000002cb00),
([e0,c5,d0,e7,c6,b0,c0,a0],0x10000003800038000000000000000006900),
([d7,d8,c7,e7,c6,b0,c0,a0],0x10000004c0004c0000000000000000000),
([d3,d8,c7,e7,c6,b0,c0,a0],0x100000028000280000000000000000000),
([d3,c5,c7,k5,c6,b0,c0,a0],0x1000000000000000000038e0000000003b),
([c5,n7,c7,e7,c6,b0,c0,a0],0x1000003d04c00204c0003d0000000000000000),
([c5,n8,c7,e7,c6,b0,c0,a0],0x1000005a018005a03d0005a0000000000000000),
([c5,j9,c7,e7,c6,b0,c0,a0],0x10000001bf0001bf0000000000000000000),
([c5,c7,f5,e3,c6,b0,c0,a0],0x10000001d0000000000000000000000),
([c5,c7,j8,e3,c6,b0,c0,a0],0x10000001f0000000000000000000000),
([c5,c7,j1,e3,c6,b0,c0,a0],0x1000000380000000000000000000000),
([c5,c7,f5,e7,c6,b0,c0,a0],0x10000001d0001d0000000000000000000),
([c5,c7,j8,e7,c6,b0,c0,a0],0x10000001f0001f0000000000000000000),
([c5,c7,j1,e7,c6,b0,c0,a0],0x100000038000380000000000000000000),
([c5,c7,c9,c6,j0,b0,c0,a0],0x10028002806a001f01f0018e01f0000001f0001f002800001f01f0),
([c5,e8,c7,c6,j7,b0,c0,a0],0x10000000000000000000000000000),
([c5,d0,c7,c6,j7,b0,c0,a0],0x1000000690001d0000000000000000000),
([c5,e6,c7,c6,j7,b0,c0,a0],0x10000002fe0001d0000000000000000000),
([c5,c7,e7,c6,v8,b0,c0,a0],0x10000003880001d00001d000000000000000),
([c5,e8,c7,c6,f6,b0,c0,a0],0x10000000000000000000000000000),
([c5,d0,c7,c6,f6,b0,c0,a0],0x10000000001f0000000000000000000),
([c5,e6,c7,c6,f6,b0,c0,a0],0x100000010001f0000000000000000000),
([c5,c7,e7,c6,s2,b0,c0,a0],0x100000010001f00001f000000000000000),
([c5,e8,c7,c6,j2,b0,c0,a0],0x10000000000000000000000000000),
([c5,d0,c7,c6,j2,b0,c0,a0],0x10000003000380000000000000000000),
([c5,e6,c7,c6,j2,b0,c0,a0],0x100000010000000000000000000000),
([c8,c5,c7,c6,f8,d4,c0,a0],0x1059b03d001801a001bb01a01a0001a000000018000701a0701bb01bb01bb0),
([c8,c5,d9,c7,f8,b0,c0,a0],0x10059a006f0006b00000068068000000000004e000),
([c8,c5,c7,c6,T9,b0,c0,a0],0x10000000005f00000000000000004b000),
([c8,c5,c7,c6,V7,b0,c0,a0],0x1002002000005f0001a00005f05f000000004b18b8000),
([c8,c5,c7,c6,f8,d1,c0,a0],0x1018003d00002a01802a0001800059a0000180048902a02a02a018d02a018d0),
([c8,c5,c7,e3,f8,b0,c0,a0],0x1001801a01801a007005f05f001a00005f05f00180000004e04e04e04e),
([c8,c5,c7,c6,U0,b0,c0,a0],0x101800180018002a01804c02a0018001806f04c04c0018006f02a02a02a018d02a018d018d),
([c8,c5,c7,c6,W2,b0,c0,a0],0x10001804c00001804c0001800004c04c000000004b18bb000),
([c8,c5,d0,c6,f8,b0,c0,a0],0x1001801a01801a004801a0606000606f0060600180600701a07048048048048),
([c8,c7,e4,c6,f8,b0,c0,a0],0x100489006f00000002ba000000006b0000004bb000),
([c8,c5,g5,c7,d6,b0,c0,a0],0x10000006800002b00000002b68068002b0002b02b03bd0002b3bd),
([c8,c5,c7,c9,t7,b0,c0,a0],0x10202002005f001a00001a00005f005f0202ae00201a05f02ae02ae02ae02ae),
([c8,c5,c7,c6,t7,b0,c0,a0],0x1020002000002ae0001a00005f005f00000004b2ae000),
([c8,c5,c7,c9,u5,b0,c0,a0],0x1000005f05f000000000005f05f00000006a0003fc),
([c8,c5,c7,c9,d6,d1,c0,a0],0x101800002018000180001e0029000180180001e00180180299002990299),
([c8,c5,c7,i9,d6,b0,c0,a0],0x10000005f000000000001a05f000001a05f03aa0005f3aa),
([c8,c5,c7,c9,i8,b0,c0,a0],0x10580000204c00004c001e001e0005804c0001e005804c01df001df01df),
([c8,c5,c7,c9,u6,b0,c0,a0],0x100000204c000000000004c04c00000006a0003fd),
([c8,c5,d0,c9,d6,b0,c0,a0],0x101e01e001e01a0601e00000000064901a0600001e01a060289000289),
([d3,c5,c7,c9,d6,b0,c0,a0],0x10018005801a007a01a00001a002b02b03b03b03b003b02b000001802b0),
([e0,c5,c7,c9,d6,b0,c0,a0],0x100000200000001e002b0002f02f0002b0000002b0),
([c8,c7,e4,c9,d6,b0,c0,a0],0x1001e001e0001e00001e000002b00000000000780),
([c8,c5,c7,e3,d6,b0,c0,a0],0x1000000000000000005f05f00000000003ff),
([c8,c5,c7,c6,i8,b0,c0,a0],0x1018b0000204c0000001e000004c04c00000001df0001df),
([c8,c5,d0,c6,d6,b0,c0,a0],0x101e0001e01a04804a00000000060606000000069000289),
([d7,c7,c9,c6,d6,b0,c0,a0],0x1002c002c0001d01d0002c01d198000001d0001d01d0000007801d),
([d3,c7,c9,c6,d6,b0,c0,a0],0x1002800280001f01f0002801a1f000001f0001f01f0000001f01f),
([c8,c7,c9,f8,d6,b0,c0,a0],0x10018018058018001801a10007a0180000018001ad02b06b018018003bf03bf03bf03bf),
([c8,c7,c6,f8,d6,b0,c0,a0],0x10018018058018001801a100001800000180000000002d900),
([c8,c7,c9,t7,d6,b0,c0,a0],0x102bd0180058001801f90018002bd0180001800180002b02bd01801801802ae02ae02ae02ae),
([c8,c7,c6,t7,d6,b0,c0,a0],0x1018b00018b001801f90010003d02ae003d003d0000000002ae00),
([c8,c7,c9,i8,d6,b0,c0,a0],0x1058000058058001f90180000001e001e001e01e0005805801df01df001df),
([c8,c7,c6,i8,d6,b0,c0,a0],0x1018b000018b058001f9018000000001e000000001df01df00),
([c8,c5,g6,d0,e5,b0,c0,a0],0x105e0005e00000005e000006e06e03d001ae005e06e0704800048),
([c8,c5,d9,d0,e5,b0,c0,a0],0x105e0005e000000000000000000000000),
([c8,c5,g5,c7,e5,b0,c0,a0],0x1000000680000000000002b0000000000),
([c8,c5,d9,c7,m5,b0,c0,a0],0x102b9000006f005e000000000000000004e000),
([c8,c5,g6,c7,e5,b0,c0,a0],0x10000000000000000001ae0000000000),
([c8,c5,d9,e6,e5,b0,c0,a0],0x10000006b0000000000000000000000),
([c8,c5,c7,c6,A9,b0,d2,a0],0x1002000000020000000000000000000),
([c8,c5,c7,e3,e5,b0,d2,a0],0x10018007c00007c00000000001ce0001e0070707c007c0),
([c8,c5,d0,c6,e5,b0,d2,a0],0x10018001e01cc001cc01cc01e000001cc05e00019f0001e07070701d91cc01cc01cc0),
([c8,c5,c7,c9,A9,b0,c0,a0],0x10202002005f001a00001a00005f000019000004e04e04e04e),
([c8,c5,c7,c6,U1,b0,c0,a0],0x1000000000200000000000000004b000),
([c8,c5,c7,c6,W3,b0,c0,a0],0x1000000000200000000000000004b000),
([c8,c5,c7,c9,x3,b0,c0,a0],0x10000005f000000000005f000000006a000),
([c8,c5,c7,c6,V8,b0,c0,a0],0x100000020000005a000005a000000004b18b9000),
([c8,c5,c7,c9,e5,d1,c0,a0],0x1018000020180002a0001e00290000180001e002a02a0792a0018d0),
([c8,c5,c7,i9,e5,b0,c0,a0],0x10000005f000000000005f05f000001a05f01bb0001bb),
([c8,c5,c7,c9,m5,b0,c0,a0],0x10580000204c00004c001e000004c04c0001e00004e004e04e),
([c8,c5,c7,c9,v7,b0,c0,a0],0x100000204c000000000004c000000006a000),
([c8,c5,d0,c9,e5,b0,c0,a0],0x101e01e001e01a0605e000000000606060000701a0601aa4800048),
([c8,c7,e4,c9,e5,b0,c0,a0],0x1001e001e0005e00001e00000000000000000),
([c8,c5,c7,e3,m5,b0,c0,a0],0x105a000001800005a005a000005a0580001e00004e004e04e),
([c8,c5,c7,e3,v7,b0,c0,a0],0x100000018000000000005a00000000000),
([c8,c5,d0,c6,m5,b0,c0,a0],0x105a1e000001804805a01e04800001e05e05a05a05805a001e0705a07048048048048),
([c8,c5,d0,c6,v7,b0,c0,a0],0x101e00048001804a0000000005a05a0000000069000),
([c8,c7,e4,e3,e5,b0,c0,a0],0x101e0001e0005e00001e00000000000000000),
([c8,c7,e4,c6,m5,b0,c0,a0],0x102b9000006f001e01e001e02b9000001e01e00000004bb000),
([c8,c7,f7,c6,e5,b0,c0,a0],0x104880002b9000000028a00003d0000000000004ba0),
([c8,d0,d5,c6,e5,b0,c0,a0],0x101e0001e0004a00001e000001e00000000018f000),
([c8,e8,e4,c6,e5,b0,c0,a0],0x1001e001e00000001e000001ad000000000000),
([c8,d0,e4,c6,e5,b0,c0,a0],0x101e0001e00000001e000007b000000000000),
([c8,c7,m0,c6,e5,b0,c0,a0],0x1002ba001e002ba001e01e00028a000001e01e0000000004ba0),
([c8,c7,c9,d6,e5,b0,c0,a0],0x10000019000180000000000000000078000),
([c8,c5,c7,c6,B2,d1,c0,a0],0x101900000000000290000100000000002a001c8),
([c8,d8,c7,c6,B2,b0,c0,a0],0x1001003e000002cf02cf003e00000000000001cb3e000),
([c8,c5,c7,c9,x9,d1,c0,a0],0x1019000029029000000290000000000000790002ce),
([c8,d8,c7,c9,x9,b0,c0,a0],0x1000003e02cf0000003e02cf0000000000001fd000),
([c8,c5,c7,c6,B3,b0,d2,a0],0x10030000000390000000000000000000),
([c8,c5,d0,c6,x7,b0,d2,a0],0x10030000390003900000000001cc0000001d9000),
([c8,c5,d0,c6,l4,b0,d2,a0],0x10030000390003900000000000000001d9000),
([c8,d8,c7,c6,B3,b0,c0,a0],0x10000000003e00000000000000001cb000),
([c8,c5,c7,c9,l4,d1,c0,a0],0x1019000029029000000290000000000000790002ce),
([c8,d8,c7,c9,l4,b0,c0,a0],0x1000003e02cf0000003e00000000000001fd000),
([c8,d8,d0,c6,x7,b0,c0,a0],0x10000003e0003e00000000000000002cb000),
([c8,d8,c7,c6,F8,b0,c0,a0],0x100100003e00000000000000000001cb000),
([c8,d8,d0,c6,l4,b0,c0,a0],0x10000003e0003e00000000000000002cb000),
([c8,c7,c9,d6,H6,b0,c0,a0],0x1001e001e001ad01e001ad001e000002b00000000078000),
([c8,d0,d5,c6,H2,b0,c0,a0],0x101e0001e0004a00001e029b00001e00000000018f000),
([c8,c5,c7,c9,d4,b0,d2,a0],0x100101c00000100000039001c001c0010010101c0506f806f801c),
([c8,c5,c7,c6,d4,d1,d2,a0],0x100000000000000001c000000000000),
([c8,c5,d0,c6,f9,b0,d2,a0],0x100202e0000002000000002e0020000001c9000),
([c8,c5,d0,c6,d4,b0,d2,a0],0x10050000000500000000000000001c9000),
([q4,c5,c7,c6,d4,b0,d2,a0],0x10050000000500000000000000000002),
([d7,c5,c7,c6,d4,b0,d2,a0],0x1001c00000001c00000000000000000001c),
([h8,c5,c7,c6,d4,b0,d2,a0],0x10010000000100000000000000000002),
([d3,c5,c7,c6,d4,b0,d2,a0],0x1005000000050000000000000000000),
([c8,d8,c7,c6,d4,b0,d2,a0],0x1001c00000001c0000000000000000000),
([e0,c5,c7,c6,d4,b0,d2,a0],0x1001000000010000000000000000000),
([c8,c5,d0,c6,d1,b0,d2,a0],0x10002000030030390000002e00020001ef020301c9301ef001ef),
([c8,c5,c7,c6,j5,b0,d2,a0],0x100505050500000000000000000010505000),
([c8,c5,c7,c6,d4,b0,m9,a0],0x10000000001c0000000000000000000),
([c8,c5,c7,c6,C4,b0,h9,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,b0,h9,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d1,b0,h9,a0],0x10400006f000000000000000000000001c8),
([c8,c5,c7,c6,C6,b0,i6,a0],0x10000000001000000000001bb00000000),
([c8,c5,c7,c6,d4,b0,i6,a0],0x10000000001000000000001bb00000000),
([c8,c5,c7,c9,f9,d1,c0,a0],0x102003c0000001010020029001001c020100101010119905a905a905a9),
([c8,c5,c7,c9,d4,d1,c0,a0],0x1051001a0100100501050050029000000100105010519906ef06ef0),
([c8,c5,c7,c9,f9,b0,c0,a0],0x100101c000000000500001c001c0010010501c0106ee06ee01c),
([e0,c5,c7,c9,d4,b0,c0,a0],0x1010100100003ce00003ce00002f002f0010000001002f),
([c8,c5,d0,c6,d4,d1,c0,a0],0x10002d00000000000000600000000000),
([q4,c5,c7,c6,d4,d1,c0,a0],0x1000000500000000000000000000002),
([h7,c5,c7,c6,d4,d1,c0,a0],0x10000007100000000000000000000002),
([d7,c5,c7,c6,d4,d1,c0,a0],0x100000050000000000000000000000),
([d3,c5,c7,c6,d4,d1,c0,a0],0x10000002d00000000000000000000002d),
([c8,d8,c7,c6,d4,d1,c0,a0],0x10000000000000000000000000000),
([e0,c5,c7,c6,d4,d1,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,m8,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,C4,i5,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,d4,i5,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,C6,i0,c0,a0],0x10000000001000000000001bb00000000),
([c8,c5,c7,c6,d4,i0,c0,a0],0x10000000001000000000001bb00000000),
([c8,c5,d0,c6,f9,b0,c0,a0],0x10002e0000005000000002e00000000000),
([W5,c5,c7,c6,f9,b0,c0,a0],0x1000000000100000000000000000002),
([q4,c5,c7,c6,f9,b0,c0,a0],0x1000000000500000000000000000002),
([h7,c5,c7,c6,f9,b0,c0,a0],0x1000000000100000000000000000002),
([d7,c5,c7,c6,f9,b0,c0,a0],0x10000000001c00000000000000000001c),
([h8,c5,c7,c6,f9,b0,c0,a0],0x1000000000100000000000000000002),
([d3,c5,c7,c6,f9,b0,c0,a0],0x1000000000500000000000000000002d),
([c8,d8,c7,c6,f9,b0,c0,a0],0x10000000001c00000000001c01c01c0000000),
([e0,c5,c7,c6,f9,b0,c0,a0],0x100000000010000000000000000000),
([c8,c5,c7,c6,f9,b0,c0,a0],0x10000000001c0000000000000000000),
([c8,c5,c7,c6,U5,b0,c0,a0],0x10000000001c0000000000000000000),
([c8,c5,c7,c6,C4,b0,c0,a0],0x10000000000000000000000000000),
([e0,c5,d0,c6,d4,b0,c0,a0],0x10000000003ce0000000019b00000000000),
([c8,c5,c7,c6,C6,b0,c0,a0],0x10000000001000000000001bb00000000),
([c8,c5,c7,p9,d4,b0,c0,a0],0x10000000000000000000000000000),
([q4,d8,c7,c6,d4,b0,c0,a0],0x10000000003b00000000003b03b03b00000003b),
([c8,c5,q0,c6,d4,b0,c0,a0],0x10000000001000000000001bb00000000),
([e0,d8,c7,c6,d4,b0,c0,a0],0x10000000002f00000000002f02f02f0000000),
([c5,q7,c7,c6,d4,b0,c0,a0],0x10202002000003b018003f00400203b03b001bb003b03f03b05ac0700),
([c5,j9,c7,c6,d4,b0,c0,a0],0x10000000002f0000000002f0000000000),
([c5,c7,I2,c6,d4,b0,c0,a0],0x10000000000000000000000000000),
([c5,c7,f5,c6,d4,b0,c0,a0],0x10000000000000000000000000000),
([c5,c7,j8,c6,d4,b0,c0,a0],0x10000000000000000000000000000),
([c5,c7,j1,c6,d4,b0,c0,a0],0x10000000000000000000000000000),
([c8,c7,g9,c6,d4,b0,c0,a0],0x100000000010000000000000000000),
([c8,c7,u3,c6,d4,b0,c0,a0],0x10000000002a80000000000000000000),
([c8,d0,d5,c6,d4,b0,c0,a0],0x10000000002a8000400000000000001e9000),
([c8,c7,d5,c6,d4,b0,c0,a0],0x10000000002a800040000000000000000),
([c8,c5,c7,c6,d1,b0,i6,a0],0x1018000070000000000000002a0002a02a02a00018d),
([c8,c5,c7,c6,p8,d1,c0,a0],0x102d000000003d0002d0000000007d0202d020506c906c90),
([c8,c5,c7,c6,G3,b0,c0,a0],0x1000001c0000180002d00001c000007d0202d01c0206c806c801c),
([c8,c5,c7,c6,J1,b0,c0,a0],0x100001c000001c0002d00001c000000000000),
([e0,c5,c7,c6,p8,b0,c0,a0],0x1002002000002f0003a00002f000000000000),
([c8,c7,e4,c6,p8,b0,c0,a0],0x1007d007d00000007d000000002a8000000000),
([c8,c5,c7,c9,d1,i0,c0,a0],0x1018003c1007100000003029029000020018000101199010058e058e),
([c8,c5,d0,c9,d1,b0,c0,a0],0x10530605005000500300062903006006060303030501da6036c01da01da01da),
([h7,c5,c7,c9,d1,b0,c0,a0],0x1020010071000002c00300002f002f0010000001002f),
([d3,c5,c7,c9,d1,b0,c0,a0],0x105005005000001f00500003b003b0010000199001003b),
([e0,c5,c7,c9,d1,b0,c0,a0],0x102001001b91000000030000002f00000019900002f),
([c8,c5,c7,c9,i0,b0,c0,a0],0x10001891001a100000003029000000000000004e04e),
([c8,c5,c7,c6,G1,d1,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,V2,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,c6,x4,d1,c0,a0],0x102d0000000005002d00002d0000002a02a02a02a02a018d018d),
([c8,c5,c7,c6,W0,b0,c0,a0],0x1000002d000050002d00002d0000002a02a02a02a02a018d018d),
([c8,c5,c7,X0,d1,b0,c0,a0],0x1040010016f0000000300000000000000001c8),
([c8,c5,c7,c6,d1,i5,c0,a0],0x10400006f000000000000000000000001c8),
([c8,c5,c7,c6,d1,i0,c0,a0],0x1018000070000000000000002a0002a02a02a00018d),
([c8,c5,c7,I8,d1,b0,c0,a0],0x102d000000000002d001000002d00002d050710018cb02d),
([h7,c5,d0,c6,d1,b0,c0,a0],0x102000070000303000030030000030039b00030302),
([d7,c5,d0,c6,d1,b0,c0,a0],0x105300003f0000301d00003006000003028b050028b030306),
([d3,c5,d0,c6,d1,b0,c0,a0],0x10200002d000051901f0000002d02d0000039b0039b039b018028b02d),
([c8,d8,d0,c6,d1,b0,c0,a0],0x102d0000000064903e000000006060606002d0604c8307ff006),
([e0,c5,d0,c6,d1,b0,c0,a0],0x10200003a00003038000000000000039b039b039b03003),
([c8,c5,p7,c6,d1,b0,c0,a0],0x102d00000000629000000000000002d060307fd006),
([c8,c5,c7,c6,d1,j5,c0,a0],0x102d0000000000000000002d00002d050710002d),
([c8,c5,r0,c6,d1,b0,c0,a0],0x102d000000002a5000000000000002a02a02a02a0018d),
([c8,c5,z4,c6,d1,b0,c0,a0],0x102d0000000029500000000002d00002d05071018ca002d),
([c8,c5,c7,p9,d1,b0,c0,a0],0x10400001ca000000000000000000000001c8),
([h7,d8,c7,c6,d1,b0,c0,a0],0x10202f0002ca00002f2c02c01030000002f02f02f02f003ad00010102f),
([c8,c5,q0,c6,d1,b0,c0,a0],0x101800004ce0000000000000002a0002a02a02a00018d),
([d3,d8,c7,c6,d1,b0,c0,a0],0x102d03b00000003b280280102d0000003b03b03b03b03ad003ad03ad010103b),
([c8,c5,c7,p3,d1,b0,c0,a0],0x102d0000000000000000002d00002d050710002d),
([e0,d8,c7,c6,d1,b0,c0,a0],0x10200003a00000000000002f02f02f02f003ad03ad03ad0003cd),
([c8,c5,k6,c6,d1,b0,c0,a0],0x102d0000000000000000002d00002d050710002d),
([c8,c5,d0,c6,m8,b0,c0,a0],0x1000000000649000000000000002d06030188b006),
([G4,c5,c7,c6,m8,b0,c0,a0],0x100000700002f000300002f000000000000),
([d3,c5,c7,c6,m8,b0,c0,a0],0x10000000003b0002d00003b000000000000),
([e0,c5,c7,c6,m8,b0,c0,a0],0x1000003a00000000000000000000000),
([B0,c5,c7,c6,m8,b0,c0,a0],0x1000003a00000000000000000000000),
([c8,c5,d0,c6,g0,b0,c0,a0],0x100019a0000003030000000019a19f00000030303d9003d9),
([c8,c5,d0,c6,i5,b0,c0,a0],0x10000000002900000000000000000590059),
([c8,c5,c7,c6,G8,b0,c0,a0],0x10001fa0000000000000000000000000),
([c8,c5,c7,c6,g0,b0,c0,a0],0x100019a0000000000000001ce19a00000101010003d9),
([c8,c5,e6,c6,i5,b0,c0,a0],0x1000000000000000000000000000059),
([c8,d8,c7,c6,i5,b0,c0,a0],0x10006cb0000000000000000000000000),
([c8,c5,d0,c6,i0,b0,c0,a0],0x10007000000303000000004a0048000707070480048),
([c8,c5,c7,e7,i0,b0,c0,a0],0x1000700000000000000000000000004e),
([c8,c5,c7,c6,I0,b0,c0,a0],0x1000700000000000000018007000707070006fa),
([c8,d8,c7,c6,i0,b0,c0,a0],0x10001890000000000000000000000000),
([e0,c5,c7,c6,j5,b0,c0,a0],0x10003a003a00000000000003a000003a07070003a),
([c5,I5,c7,c6,d1,b0,c0,a0],0x10202f0200200001803d00207d02002f0202f05ae02a002f0202f02f02a00),
([c5,n8,c7,c6,d1,b0,c0,a0],0x102d03b02d002d00001803d002d07d02002018c03b0202a003b03b002000),
([c5,j9,c7,c6,d1,b0,c0,a0],0x10200003a00002f1bf01bf003000018c0202f018c02a002f000000),
([c5,c7,g7,c6,d1,b0,c0,a0],0x104000070000101010004d800103001010010000001b8),
([c5,c7,f5,c6,d1,b0,c0,a0],0x104000070000101d010018c018c00030001002df000000),
([c5,c7,j8,c6,d1,b0,c0,a0],0x104000038d0000101f01018c0010003000001000000),
([c5,c7,j1,c6,d1,b0,c0,a0],0x104000070000399038000018c00000000000000),
([c8,c7,g9,c6,d1,b0,c0,a0],0x10200006e000000002020000000001010100188e0),
([c8,d0,d5,c6,d1,b0,c0,a0],0x104000000003004f002bc04f00000300000301e93049804980),
([c8,c7,d5,c6,d1,b0,c0,a0],0x104000000003007f007f07f00000300000303049804980),
([c5,c7,c6,I3,d4,b0,c0,a0],0x10000000001fe00001fe00000000000001bb00),
([c5,c7,c6,j7,d4,b0,c0,a0],0x10000000001dc0000298000000000000000),
([c5,c7,c6,f6,d4,b0,c0,a0],0x10000000001fe00001fe00000000000001bb00),
([c5,c7,c6,j2,d4,b0,c0,a0],0x1000000000100001000000000000001bb0),
([c5,c7,c6,C7,d1,b0,c0,a0],0x1018000070010101018c2a0102a0101000300000100002a02a0),
([c5,c7,c6,j7,d1,b0,c0,a0],0x1040000700101018c2a018c2a0002a29802a00030000029800002a00),
([c5,c7,c6,f6,d1,b0,c0,a0],0x101800002cc001018c010102a010102a00018000010100002a00),
([c5,c7,c6,j2,d1,b0,c0,a0],0x101800007000101018c2a002a0000030000000002a02a0),
([c8,c7,c6,u5,d4,b0,c0,a0],0x10000000000000198000000000000000),
([c8,c7,c9,d6,d4,b0,c0,a0],0x10101001000100180101019800198000198002b001010198001981a803da03da03da),
([c8,c7,c6,d6,d4,b0,c0,a0],0x10101001000100180101019800198000198000010101980019803da03da03da),
([c8,c7,c9,d6,d1,b0,c0,a0],0x1018001001a100001801800001000302902b000010299011a8029900299),
([c8,c7,c6,u6,d1,b0,c0,a0],0x101800100180000018000010003029000001010106fd006fd),
([c8,c7,c6,d6,d1,b0,c0,a0],0x1018001001a1000018018000010003029000001001029900299),
([c8,c5,c6,H7,d1,b0,c0,a0],0x10400100180003000000000000000000001c8),
([c8,c5,c7,c6,d1,b0,d2,n6],0x10050500000000000000000000105010002d),
([c8,c5,c7,c6,b0,p6,d2,a0],0x100001c0000001c004000000003cc002020501c06bb06bb0),
([c8,c5,c7,c6,b0,G2,c0,a0],0x10000001c00001c00400001c00001f900202d0201c06ba06ba01c),
([c8,c5,c7,c6,b0,I6,c0,a0],0x1001c000000001c002d00001c000000000000),
([e0,c5,c7,c6,b0,p6,c0,a0],0x1020200000000003a00002f000000000000),
([c8,c7,c6,e5,b0,p6,c0,a0],0x103cc01f90000058000000198000000000000000),
([c8,c5,c7,c6,b0,W4,c0,a0],0x10001c0001c00001c002d00001c001c000000000018bc),
([c8,c5,d0,c6,b0,i3,d2,a0],0x10020205050000395050005000000019f04020201c950506b806b80),
([c8,c5,c7,c9,d1,y2,c0,a0],0x102002003c000020002029000000018002020219902058d058d0),
([c8,c5,d0,c6,b0,m6,c0,a0],0x10200200000006040019f00060060019f019f0202d020606af06af06),
([U2,c5,c7,c6,b0,m6,c0,a0],0x102002000000000200002f002f0000000000),
([d3,c5,c7,c6,b0,m6,c0,a0],0x102d002d0000000002d00003b003b0000000000),
([e0,c5,c7,c6,b0,m6,c0,a0],0x102002000000000200002f002f0000000000),
([c8,c5,d0,c6,b0,y2,c0,a0],0x1020602d00000006000000600000000006e906e90),
([e0,c5,d0,c6,b0,i3,c0,a0],0x1020203a0000004a000000019b00000000004a040),
([c8,d0,d5,c6,b0,i3,c0,a0],0x104019f00000000604f0000019f000604a00001e9006ae006ae),
([c8,c7,c6,e5,b0,m6,c0,a0],0x10001f900001ce001ce0001ce0000019f00000000000),
([c8,c7,e3,e5,b0,i3,c0,a0],0x101ce01ce000005800001ee0005f00000001ae0000002d902d9),
([c8,c7,c6,m5,b0,i3,c0,a0],0x105801ce05800000000058004c000580000000002d900),
([c8,d0,c6,e5,b0,i3,c0,a0],0x1019f019f000005800003f8000600000003d0000003f803f8),
([c8,c5,c7,c6,b0,G0,d2,a0],0x100001c0000001c000000000000000000),
([c8,c5,c7,c6,b0,V0,c0,a0],0x100000000001c000000000000000000),
([c8,c5,d0,c6,b0,n9,d2,a0],0x1002e02e02e02e00002e3902e39000000002e00000201c92e02e0189c002e),
([c8,c5,d0,c6,b0,r5,d2,a0],0x1004d002e02e00004d3902e000000004d000004d01c94d04d01ea001ea),
([c8,c5,d0,c6,b0,z0,c0,a0],0x10500000000062900000060000000503060189b006),
([c8,c5,d0,c6,b0,k9,c0,a0],0x100000000030300000300000000030302ea02ea02ea),
([c8,c5,c7,c6,b0,k9,c0,a0],0x1000000000101000001000000001010102ea02ea02ea),
([e0,c5,d0,c6,b0,n9,c0,a0],0x100000000038038000000000000000030019b),
([c8,d0,d5,c6,b0,n9,c0,a0],0x10000000000000040000000002a801e9606006db0),
([c8,c7,d5,c6,b0,n9,c0,a0],0x100000000000000400000000029d0606006db0),
([c8,c5,c7,c9,d1,y3,c0,a0],0x104000000000010300001000010000199004bf04bf02ce),
([c8,c5,d0,c6,b0,x6,c0,a0],0x105000000000600000060000000000590059),
([c8,d0,d5,c6,b0,r5,c0,a0],0x10000000000000000000000001e90000),
([c8,d0,d5,c6,b0,V1,c0,a0],0x104019f02a80000000604f0000019f000604a00001e9006dd006dd),
([c8,c5,c7,c6,b0,x2,d2,a0],0x100001c0000001c000000000000000000),
([c8,c5,c7,c6,b0,V6,c0,a0],0x100000000001c000000000000000000),
([c8,c5,d0,c6,b0,p4,d2,a0],0x100002e0000002e000000000000001c90000),
([c8,c5,c7,c9,d1,B4,c0,a0],0x101900100700000003029000002a000002a02a19902a0018d018d),
([c8,c5,c7,o6,b0,B4,c0,a0],0x100010000000003000000000002a02a02a0018d018d),
([c8,c5,d0,c6,b0,y0,c0,a0],0x100000000006000000000000000000),
([c8,d0,d5,c6,b0,p4,c0,a0],0x100000000000004a000000000001e90000),
([c8,c5,d0,c6,b0,d2,h9,a0],0x10000402e00000190000000200004001c900000),
([c8,c5,c7,c6,b0,d2,h9,a0],0x100004000000000000000004d0000000),
([c8,c5,c7,c6,b0,d2,i6,a0],0x1000018004cf000000000000007c00000000),
([c8,c5,c7,c9,d1,d2,c0,a0],0x100000201000001901b20290001c00200001f8020219902001f801f8),
([c8,c5,d0,c9,b0,d2,c0,a0],0x101a00020505001a3901900001905001a01a01a00190190201de1a026c0501de01de01de),
([d7,c5,c7,c9,b0,d2,c0,a0],0x102c000201c01c002c01d0005301d0001c0001c0002da02da02da002ab0401c),
([h8,c5,c7,c9,b0,d2,c0,a0],0x1028000201010028019000190190002000019000002da01901902),
([d3,c5,c7,c9,b0,d2,c0,a0],0x101a0002050500280190001901f0001a000019002da002da02da01901901a),
([c8,d8,c7,c9,b0,d2,c0,a0],0x100001c01c01c0000001a1b03e00001c01c001c01c001a022a901c00188a01c),
([e0,c5,c7,c9,b0,d2,c0,a0],0x10000201010000001b203800000000002da02da02da001902),
([c8,c5,c7,c9,b0,m9,c0,a0],0x1000001c01c0000001a1b000000000001a0201c00188d01c),
([c8,c5,c7,c9,b0,h9,c0,a0],0x10000000000001901900002b00000000000188),
([c8,c5,c7,c9,b0,g4,c0,a0],0x1000007e1010000001901900007e19e000000190190002fa02fa),
([c8,c5,c7,c9,b0,i6,c0,a0],0x1000007e10100000039707000000000000004e04e),
([c8,c5,c7,p5,b0,d2,c0,a0],0x100001c01c01c0000001a39000000000001a0201c007fc01c),
([c8,c5,c7,t8,b0,d2,c0,a0],0x100001c01c01c0000004d5000000000004d04d04d004d01ea),
([c8,c5,c7,c6,b0,d2,j4,a0],0x100001c000000000000001c0000000000),
([c8,c5,c7,z5,b0,d2,c0,a0],0x100001c000000000000001c0000000000),
([c8,c5,c7,c6,i5,d2,c0,a0],0x100004000000000000000004d0000000),
([d7,c5,d0,c6,b0,d2,c0,a0],0x10000503f00000500000003f0000001c9000003f),
([h8,c5,d0,c6,b0,d2,c0,a0],0x10000203a00000200000003a000000000003a),
([e0,c5,d0,c6,b0,d2,c0,a0],0x10000203a00000200000003a0000001c900000),
([c8,c5,c7,c6,i0,d2,c0,a0],0x1000018004cf000000000000007c00000000),
([c8,c5,X1,c6,b0,d2,c0,a0],0x10000180028a00001900000000007c00000000),
([c8,c5,J3,c6,b0,d2,c0,a0],0x100001c0000001c000000001c0000000000),
([c8,c5,c7,p9,b0,d2,c0,a0],0x100004000000000000000004d0000000),
([d7,d8,c7,c6,b0,d2,c0,a0],0x103f0001c0000001c00000001c01c001c01c00000001c),
([c8,c5,c7,k5,b0,d2,c0,a0],0x100001c000000000000001c0000000000),
([c8,c5,q0,c6,b0,d2,c0,a0],0x1000018001af000000000000007c00000000),
([h8,d8,c7,c6,b0,d2,c0,a0],0x103a00020029e0000200000003a03a003a03a00000003a),
([c8,c5,p0,c6,b0,d2,c0,a0],0x100001c000000000000001c0000000000),
([e0,d8,c7,c6,b0,d2,c0,a0],0x100002002f000000000003a03a003a03a0000000),
([c5,n7,c7,c6,b0,d2,c0,a0],0x103f0001c01c01c003cc0201c00404000203f0201bc004d01c03f0201c0700),
([c5,J0,c7,c6,b0,d2,c0,a0],0x103a000202020018b0202004040003a000207c003a03a03a02004d0),
([c5,j9,c7,c6,b0,d2,c0,a0],0x10000200000020000000002000000000),
([c5,c7,f5,c6,b0,d2,c0,a0],0x1000040000004000000000000000004d0),
([c5,c7,C8,c6,b0,d2,c0,a0],0x100004000000190000000004d0000000004d),
([c5,c7,j8,c6,b0,d2,c0,a0],0x10000400000019001bc0000000000000000),
([c5,c7,j1,c6,b0,d2,c0,a0],0x100004000000190000000004d0000000004d),
([d7,c5,c7,c6,b0,m9,c0,a0],0x100000000001c000000000000000000),
([G5,c5,c7,c6,b0,m9,c0,a0],0x100000000002000000000000000000),
([e0,c5,c7,c6,b0,m9,c0,a0],0x10000000000000000000000000000),
([B0,c5,c7,c6,b0,m9,c0,a0],0x10000000000000000000000000000),
([c8,c7,g9,c6,b0,d2,c0,a0],0x1000020068000000202000000000000000),
([c8,d0,d5,c6,b0,d2,c0,a0],0x10000400600001900404000000000001e90000),
([c8,c7,u4,c6,b0,d2,c0,a0],0x1000040040000190004000000000000000),
([c8,c7,d5,c6,b0,d2,c0,a0],0x10000400600001900404000000000000000),
([c8,c5,c7,c6,b0,G9,c0,a0],0x1000001fa00000000000000000000000),
([c8,c5,c7,c6,b0,H0,c0,a0],0x100000000000000000400000000000),
([c8,c5,d0,c6,b0,h9,c0,a0],0x1000000000019000000000000000000),
([c8,c5,e6,c6,b0,h9,c0,a0],0x10000000000000000000000000000),
([c8,d8,c7,c6,b0,h9,c0,a0],0x1000001ac00000000000000000000000),
([c8,c5,c7,c6,b0,g4,c0,a0],0x1000007e0000000000001cd7e00000000000),
([c8,c5,c7,e7,b0,i6,c0,a0],0x100000700000000000000000000000),
([c8,d8,c7,c6,b0,i6,c0,a0],0x1000002ca00000000000000000000000),
([c8,c5,c7,c6,d1,j4,c0,a0],0x1000005050000000000000000000000),
([e0,c5,c7,c6,b0,j4,c0,a0],0x1000000000000000002f00000000000),
([c5,c7,c6,j7,b0,d2,c0,a0],0x1000040000001bc00001900000000000000),
([c5,c7,c6,g8,b0,d2,c0,a0],0x10000180000000000190000000000007c07c0),
([c5,c7,c6,f6,b0,d2,c0,a0],0x100001800001bc000000190000000000007c00),
([c5,c7,c6,j2,b0,d2,c0,a0],0x1000018000000000000000000000007c0),
([c8,c7,c9,d6,b0,d2,c0,a0],0x1000018010105802bd01f900001900001902b00000190191a80049b0049b),
([c8,c7,c6,d6,b0,d2,c0,a0],0x10000180101018b018b01f9000019000019000000190190049b0049b),
([c8,c5,c7,H3,b0,d2,c0,a0],0x10000400400002000000000000000000),
([c8,c5,c7,c6,H4,d2,c0,a0],0x100001c0000001c000000001c0000000000),
([c8,c5,c7,c6,d1,d2,c0,n5],0x100000500000000000000000000000),
([c8,c5,c7,c9,b0,c0,m7,a0],0x1001a002020018019e000001a0001c01c00019e019e020201a01c06be06be01c),
([d7,c5,c7,c6,b0,c0,m7,a0],0x1003f001c01c000001c0003f0001c01c00000000000),
([U3,c5,c7,c6,b0,c0,m7,a0],0x1003a002020000020003a0003a03a00000000000),
([e0,c5,c7,c6,b0,c0,m7,a0],0x1003a002020000020003a0003a03a00000000000),
([c8,c7,e4,c6,b0,c0,m7,a0],0x1000007d0000019e01cd01cd00000001cd000000000),
([c8,c5,c7,c9,b0,c0,y4,a0],0x101c000201c000000001a0001c000000000018ae02b0),
([c8,c5,d0,c6,b0,d2,y4,a0],0x1000020202e001cc00200200000000040201c92020206ea06ea0),
([c8,c5,c7,c9,d1,c0,i4,a0],0x10205000205005000029505000000018019e0205199050206bd06bd0),
([e0,c5,c7,c9,b0,c0,i4,a0],0x102000202f00000002b01b90002f00000000001802b0),
([c8,c7,e4,c9,b0,c0,i4,a0],0x1019e00019e00000004f000001ff001a006b0000001ff002b),
([c8,e8,e4,c6,b0,c0,i4,a0],0x101cd0001cd00000004f0000029d002aa006ad0000002eb002eb),
([c8,c7,m0,c6,b0,c0,i4,a0],0x101cd0004f07d000004f000000005d04f000000002eb0),
([c8,c7,c9,d6,b0,c0,i4,a0],0x1019e0001800058000019e001a000001a0002b001a800007fe02b),
([c8,c5,c7,c6,d1,b0,H8,a0],0x102d002d002d00000002d001000002d00002d050710018c902d),
([c8,c5,c7,c9,b0,c0,x8,a0],0x10000100001000001a0001a0000100000018800188),
([c8,c5,d0,c6,b0,d2,B5,a0],0x100003000000300000000000001c900000),
([c8,c5,o0,c6,b0,c0,B5,a0],0x100000000003000000000000000000),
([c8,c5,c7,c9,d1,c0,r6,a0],0x10103c0001000000003c0003c000010001990002ce002ce),
([c8,c7,c9,d6,b0,c0,r6,a0],0x101000101ad00102b0001000000000002b02b1a802b02b02b00),
([c8,c5,c7,c9,b0,c0,z3,a0],0x100005050500000001a390001a0000000201a050018ad01a),
([c8,c5,c7,c9,b0,c0,l0,a0],0x100000010000001901900190000000019019003fe03fe03fe),
([c8,c5,c7,c6,b0,c0,l0,a0],0x1000000000000000000000000003fe00),
([c8,c5,c7,c9,d1,c0,o5,a0],0x103c03c0003c103c0000003c2903c2900003c0000003c19903c020018ac03c),
([e0,c5,c7,c9,b0,c0,o5,a0],0x10000003ce0000001b93801b93800000000001b901b907001901b9),
([c8,c7,c9,d6,b0,c0,o5,a0],0x100000198019800018000000000000001a1a801a019806ed00),
([c8,c7,c6,d6,b0,c0,o5,a0],0x10000001980003d000000000000001a01a01ee06ed00),
([c8,c5,c7,c9,b0,c0,y1,a0],0x10000505000000001a0001a000000000004e04e),
([c8,c5,d0,c6,b0,d2,y5,a0],0x10000180000001900000001cc0001cc0001c900018a800),
([c8,c5,c7,c9,d1,c0,q3,a0],0x102a03c000103c0000002a2903c00002a0000002a19902a02a0018d018d),
([c8,c7,c9,d6,b0,c0,q3,a0],0x1000001980000000000000000001a800000),
([c8,c7,c9,d6,b0,c0,V5,a0],0x1019e0001801980058000019e001a000001a0002b001a8000018ab02b),
([I4,c5,c7,c6,b0,c0,l5,a0],0x1003a03a000070000003a0002f02f0000000007002f),
([e0,c5,c7,c6,b0,c0,l5,a0],0x1003a03a000070000003a0002f02f0000000007002f),
([c8,c5,c7,c9,d1,c0,r9,a0],0x103c0200003c003c03c07003c2903c0003c03c03c03c01800203c19903c07206f906f903c),
([c8,c5,d0,c6,b0,d2,s0,a0],0x102e0002002e002e002e002e002e002e02e02e02e0040201c92e0202e06eb06eb02e),
([c8,c7,g9,c6,b0,c0,q9,a0],0x10200000006800680202000006806e00001ad06806e06806d806d801ad),
([c8,c5,d0,c9,b0,c0,a0,k1],0x1001a1b01b061b01b001b001a001b000600060004901b01b6c01b01a0604901b06),
([d3,c5,c7,c9,b0,c0,a0,k1],0x1001a003b028001f00002b001a00003b0000000002802b0),
([d7,c5,d0,c6,b0,c0,a0,k1],0x1000060000006000000000000000000),
([c8,c5,d0,c9,b0,c0,a0,k3],0x1001901b0301b0000000000061b01b00001e01b6c01b01903000189d),
([c8,c5,d0,c9,b0,c0,a0,n0],0x1001901b001b00000000000601b00002b06c000000188),
([d7,c5,d0,c6,b0,c0,a0,k3],0x10000300000030000006000001a900000001a9),
([d3,c5,d0,c6,b0,c0,a0,k3],0x10000001ac000019000000001ac0001ac00000001ac),
([d7,c5,c7,c6,b0,c0,a0,k3],0x1000010000002c03f00000000002dd00000001a9),
([d3,c5,c7,c6,b0,c0,a0,k3],0x10000100000028000000000002dd00000001ac),
([c8,c5,d5,c6,b0,c0,a0,k3],0x100000000001e0001ac000001ac01ac19f01e00001ac01a90499049901ac499),
([c8,c5,e4,c6,b0,c0,a0,k3],0x100000000007b0001ac000001ac01ac07b00002dd02dd07b02dd01ac),
([c8,c5,d0,c9,b0,c0,a0,k4],0x1001901b0301b0000000000061b01b0001e001b6c01b01903000189e),
([d7,c5,c7,c9,b0,c0,a0,k4],0x1002c002c02c0189002c0001d2c00300018901890018901892c002fb02fb02fb003ac010189),
([d3,c5,c7,c9,b0,c0,a0,k4],0x100190028028000280001f2800190003b280280007a002fb02fb002fb0280107a),
([d7,c5,c7,c6,b0,c0,a0,k4],0x100000000003ac000000000018900000000189),
([d3,c5,c7,c6,b0,c0,a0,k4],0x100000000002fb000000000038e000000007a),
([c8,c5,c7,d6,b0,c0,a0,k4],0x100000000001890001e0000018919e0189001e0007a018903ae03ae01893ae),
([c8,c5,c7,e5,b0,c0,a0,k4],0x100000000001890005e000001890189005e00038e038e038e05e0189),
([c8,c5,d0,c9,b0,c0,a0,n4],0x100701b0301b0000000000048601b0004a00486c01b070700048),
([h7,c5,c7,c6,d1,c0,a0,n5],0x1000000000000000002f000000000002f),
([d3,c5,c7,c6,d1,c0,a0,n5],0x1000000000000000003b000000000003b),
([c5,c7,c6,f6,b0,c0,a0,n5],0x10000000000000000000000000038e00),
([d7,c5,c7,c6,b0,d2,a0,n6],0x10000505000002c00000003f000000000003f),
([h8,c5,c7,c6,b0,d2,a0,n6],0x10000101000002800000003a000000000003a),
([c5,c7,f5,c6,b0,c0,a0,n6],0x100002de0000002de000000000000000002dd0),
([c8,c5,d9,c7,c6,d1,b0,d2,c0],0x10000000000000000000000000000200000002be0),
([c8,c5,c7,f7,c9,c6,b0,c0,a0],0x10000000000000003d0000000000000000018805906a00),
([c8,c5,d0,c7,c6,f8,b0,c0,a0],0x100000000000000000006b0000000000000004804e0),
([c8,c5,c7,c6,e5,d4,b0,d2,a0],0x1001800000580059b000000000000000000000000000),
([c8,c5,c7,e4,c6,d4,d1,c0,a0],0x10400000000004f0599000000000000000000000000),
([c8,c5,d9,e4,c6,d4,b0,c0,a0],0x1000000000000000000000000000000000000),
([d3,c5,d0,c7,c6,d1,b0,c0,a0],0x1040000000019000000000010000000000000003018c0),
([c8,c5,d9,e4,c6,d1,b0,c0,a0],0x10000000007b002ba0000000000000000000000000),
([c8,c5,c7,f7,c6,d1,b0,c0,a0],0x10400599004000000400020000000000000000000018c00),
([c8,c5,d0,d5,c6,d1,b0,c0,a0],0x104000000001e004f002020000000000000000000028b00498),
([c8,c5,d0,e4,c6,d1,b0,c0,a0],0x104000000001e004f003030000000000000000000028b00),
([c8,c5,d9,c7,e5,d4,b0,c0,a0],0x1000000000000000000000000000000000000),
([c8,c7,e4,c6,e5,d4,b0,c0,a0],0x1000000000000000000000000000000000000),
([c8,c5,d9,c7,e5,d1,b0,c0,a0],0x100000000059a06f00000000000000000000000000),
([c8,c5,c7,c6,m5,d1,b0,c0,a0],0x100000000002a0000000000000000000000018c000),
([c8,c7,e4,c6,e5,d1,b0,c0,a0],0x100000000048906f0001e0002ba000000001e000000000000),
([c8,c5,c7,c6,d1,b0,I7,c0,a0],0x104000000039c00000000000000000000000000018c80),
([c8,c5,d9,e4,c6,b0,d2,c0,a0],0x1000000000000598028a00000000000000000000000),
([c8,c5,c7,m0,c6,b0,d2,c0,a0],0x100000000000004d00000000000000000000000),
([d7,c5,c7,c9,c6,b0,d2,c0,a0],0x100001800002c01d00000000300000000000000001901bc00),
([c8,c5,c7,c6,f8,b0,d2,c0,a0],0x1000018059b03d0180020000000000000000000000070000),
([c8,c5,c7,c9,d6,b0,d2,c0,a0],0x1000018000580202000000001e00000000000000002ab00049b),
([c8,c5,d9,c7,e5,b0,d2,c0,a0],0x100000002b9000005e000000000000000000000000),
([c8,c5,c7,c9,e5,b0,d2,c0,a0],0x1000018000580202000000001e00000000000000002ab000),
([c8,c7,e4,c6,e5,b0,d2,c0,a0],0x100000002b9000001e00000488028a000001e0000000000000),
([c8,c5,c7,c6,J2,b0,d2,c0,a0],0x1000018001f900000000000000000000000000006ab00),
([c8,c5,c7,c6,i0,b0,d2,c0,a0],0x10000180018901c00189000000000000000000000000000),
([c8,c5,c7,c6,d1,b0,h9,c0,a0],0x10402d0000001ac01ac000000000000000000000000000),
([c8,c7,c6,e5,b0,i3,d2,c0,a0],0x1000003cc01f900000580000001ce00000019f0000000000000),
([c8,c7,e4,c6,d1,b0,c0,i4,a0],0x1000007d0007d00000019e004f0000000001cd00000000000),
([c8,c5,d9,c7,c6,b0,c0,l5,a0],0x100000006f00001fa000001fa00000068000000200000002db0),
([c8,c5,c7,e3,c6,b0,d2,s0,a0],0x100005aa0000000004cf00000000000000000000000),
([c8,c5,e8,c7,c6,d1,c0,r9,a0],0x10039c000000000000000006f00000000000000000),
([c8,c5,c7,c6,b0,y3,c0,r9,a0],0x100000039c00006f001006f000000000000000000700018bf0),
([c8,c5,c7,c6,b0,c0,y5,s0,a0],0x107000004cf0001f900000000028a000000000000000018cd00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D7 : List StD := ([
([c8,c5,d0,c9,d1,d2],0x1020190301903019d020201e0401ab01ab01ab01ab01ab),
([c5,B6,d0,c6,b0,a0],0x1029c0029c01a9029f29c0000000000),
([c5,w1,d0,c6,b0,a0],0x10300005de0000000000),
([c5,C0,c7,c9,c0,a0],0x103ec07a03ec003ec0000000000),
([c5,w0,c7,c9,c0,a0],0x102038a038a5dd000000000000),
([c5,g7,c9,d1,c0,a0],0x102002706d06d20101004bf06d01b86d020201801b8),
([c8,f2,c9,b0,c0,a0],0x101a060601ed01a001e060601e02bb01a0602bb02bb),
([c8,f2,c6,b0,d2,a0],0x10002e0001ed0040401e000068b068b),
([c8,d5,c6,b0,h9,a0],0x100029d00039000000002eb0),
([c8,d5,c6,g0,c0,a0],0x100019a00029006f02bc19f01e000039a039a),
([c8,d5,c6,i5,c0,a0],0x100019a00029000000002eb0),
([d7,f2,c6,b0,c0,a0],0x100606000604f06060039f039f00039f),
([c8,d5,l6,b0,c0,a0],0x10001ca000003d02bc3d0000004fe),
([c8,d5,p9,b0,c0,a0],0x10001ca000000000000),
([e0,f2,c6,b0,c0,a0],0x100019b0001ed003a0400039f039f00),
([q1,d5,c6,b0,c0,a0],0x100039800038004040001e9000),
([j1,d5,c6,b0,c0,a0],0x10003980000000001e9000),
([c7,u7,c6,b0,c0,a0],0x10002af0000000001e9000),
([c5,d0,g8,b0,d2,a0],0x1002020000002001d8020201cc04),
([c8,c7,d6,b0,g4,a0],0x10007e1002bd19e07a0039107e3901e002ec02ec02ec02ec),
([c8,c7,d6,b0,i6,a0],0x10007e100000390390000002d9),
([c8,c7,f3,d1,c0,a0],0x10003c10018018003c5c0105c7d004bc04bc04bc05c4bc),
([c8,d0,f3,b0,c0,a0],0x101a060601e01a0605c00601e02d801a0602d802d8),
([c8,c7,d6,i0,c0,a0],0x10001ee100000290290000002d9),
([d3,c7,f3,b0,c0,a0],0x101a03b03b0285801a03b0101a03b01028e0028e028e0),
([e0,c7,f3,b0,c0,a0],0x10002f001802f005c02f05c0028e028e028e0),
([c8,l7,d6,b0,c0,a0],0x10001af1002bd6b06b00000048d048d048d0),
([c8,q0,d6,b0,c0,a0],0x10001af1000000000000),
([c7,q2,d6,b0,c0,a0],0x100038f1001801800101a801a8002b3801ad02b02b38),
([c7,j2,d6,b0,c0,a0],0x100038f10000001a8000000),
([c7,c6,u8,b0,c0,a0],0x101dd0101fc5dc0000001a8000000),
([c8,c5,d0,c7,c9,d1,d2],0x10000303019d0010000019d0401b0190301ab01ab01ab01ab),
([c8,d8,e6,c7,c9,d1,c0],0x100001b01001b0000005b05b05b0101001b01b05b),
([c8,c5,c7,m0,c9,d1,c0],0x1000040001e007b004f05b01e05b00002ce02ce002ce),
([c8,c5,d0,c9,c6,d1,d2],0x100190300000019d00001e019d019d0190301ab01ab01ab01ab),
([c8,d8,d0,e7,c6,b0,d2],0x1000490049000000005a05a05a000000),
([c8,c5,e8,m0,c6,d1,c0],0x10000400000004f05b01e000001c801c8001c8),
([c8,c5,c7,e3,m5,b0,d2],0x10001807c005a000005a0580001e070707c007c07c),
([c8,c5,d0,c6,m5,b0,d2],0x10001801cc01e01cc00005e05a05805a001e070701cc01cc01cc01cc),
([c8,c5,c7,c9,d4,d1,d2],0x101c0000000019d000001001010506a806a801c),
([c8,c5,d0,c6,d4,d1,d2],0x10600000000000000000000),
([q4,c5,c7,c6,d4,d1,d2],0x100050000000000000000002),
([h7,c5,c7,c6,d4,d1,d2],0x100010000000000000000002),
([d7,c5,c7,c6,d4,d1,d2],0x100050000000000000000001c),
([h8,c5,c7,c6,d4,d1,d2],0x100010000000000000000002),
([d3,c5,c7,c6,d4,d1,d2],0x10002d0000000000000000002d),
([c8,d8,c7,c6,d4,d1,d2],0x1000000000000001c01c000000),
([e0,c5,c7,c6,d4,d1,d2],0x1000000000000000000000),
([c8,c5,d0,c9,d1,b0,d2],0x10202e0000002e19d00002e003030201ab2e0301ab01ab01ab),
([c8,c5,c7,I8,d1,b0,d2],0x10500000000000000010501007fb02d),
([h7,c5,d0,c6,d1,b0,d2],0x1020700030000000000302e800030302),
([d7,c5,d0,c6,d1,b0,d2],0x102e02e00030000000000302e8001ef030302e),
([h8,c5,d0,c6,d1,b0,d2],0x10203a00019200000000004002e802e80180402),
([d3,c5,d0,c6,d1,b0,d2],0x10500005190000000000402e802e802e801801ef02d),
([c8,d8,d0,c6,d1,b0,d2],0x102e00002e490490000002e02e02e02e0202e0307d9002e),
([e0,c5,d0,c6,d1,b0,d2],0x10203a0003000000000002e802e802e803003),
([c8,c5,c7,c6,d1,j5,d2],0x105000000000000000105010002d),
([c8,c5,z4,c6,d1,b0,d2],0x105000019d5000000000001050107fa002d),
([c8,c5,c7,p3,d1,b0,d2],0x105000000000000000105010002d),
([c8,c5,k6,c6,d1,b0,d2],0x105000000000000000105010002d),
([c8,d0,d5,c6,d1,b0,d2],0x104000030004000400300040303069a069a0),
([c8,d0,i7,c6,d1,b0,c0],0x10000030004f04f04f0003004f04f030304bd04bd0),
([c8,c7,i7,c6,d1,b0,c0],0x10000030007f007f0003007f04f030304bd04bd0),
([c8,c5,d0,c6,b0,m6,d2],0x1002e00002e0000002e0019f04020202e05ff05ff02e),
([c8,c5,d0,c6,b0,z0,d2],0x1002e00002e19d000000000020302e07e8002e),
([c8,c5,d0,c6,b0,x6,d2],0x1002e00002e00000000004d04d04d01ea001ea),
([c8,d0,d5,c6,b0,a0f,c0],0x104000006004f000019f0604a0000069800698),
([c8,c5,d0,c6,b0,y0,d2],0x10000002e000000000000000),
([c8,c5,d0,c9,d1,d2,c0],0x10020603c19d00000003c0001901901ab3c020201ab01ab01ab),
([h7,c5,c7,c9,d1,d2,c0],0x10020702c00032000000018002e902e900180402),
([d7,c5,c7,c9,d1,d2,c0],0x100501c02c00053000000018002e902e901f801f80401c),
([h8,c5,c7,c9,d1,d2,c0],0x100200280001900000001900002e901901902),
([d3,c5,c7,c9,d1,d2,c0],0x1003c0028000190000000190002e902e901901903c),
([c8,d8,c7,c9,d1,d2,c0],0x1003c000003c1b01b0001c01c001c01c03c0202007dc01c),
([e0,c5,c7,c9,d1,d2,c0],0x1002000001b20000000002e902e902e9001902),
([c8,c5,c7,c6,d1,d2,j4],0x10050000000000000000000),
([c8,c5,c7,z5,d1,d2,c0],0x10050000000000000000000),
([c8,c5,J3,c6,d1,d2,c0],0x10050000000000000000000),
([c8,c5,c7,k5,d1,d2,c0],0x10050000000000000000000),
([c8,c5,p0,c6,d1,d2,c0],0x10050000000000000000000),
([c8,c7,c9,d6,d1,d2,c0],0x10018001800001901800190000019019018069f0069f),
([c8,c7,c9,i8,b0,d2,c0],0x1001005805800019005801900058001901905804be004be),
([c8,c7,c6,i8,b0,d2,c0],0x10010018b0000190018b01900018b001901905804be004be),
([c5,g7,c6,d1,b0,d2,c0],0x100102020700100180040000000000),
([c5,c7,g8,d1,b0,d2,c0],0x1001020201d800100180040000000000),
([c8,c5,c7,c9,d1,c0,m7],0x10003c000003c0001c00018019e0203c020689068901c),
([d3,d0,f7,d5,c6,b0,a0],0x1000404f04004029c0006f0404a000004a003c903c9),
([c8,c5,c7,c9,d1,c0,x8],0x1000000003c0000001000002ce002ce),
([c8,c5,d0,c6,b0,G2,a0],0x10002e0002e000002e0001f904020202e05fe05fe02e),
([c8,c5,d0,c6,b0,I6,a0],0x102e000002e000002e0000000069b069b0),
([e0,c5,d0,c6,b0,p6,a0],0x102000000000019b000000004a040),
([c8,d0,d5,c6,b0,p6,a0],0x10400000604f00005fd00604a000005fc005fc),
([c8,d0,c6,e5,b0,p6,a0],0x101f9000580004f90198060000003d000004f904f9),
([c8,c5,c7,c9,d1,c0,z3],0x10003c000003c19d00000000203c02007ee03c),
([c8,c5,c7,c9,d1,c0,y1],0x10003c000003c000000002a02a02a0018d018d),
([c8,c7,c9,d6,b0,c0,a0h],0x10018005800019e01a00001a0002b000007ed02b),
([c8,d0,d5,c6,b0,a0e,a0],0x10400000604f000019f00604a000002eb002eb),
([c8,c7,g9,c6,b0,c0,l5],0x10000006802000006e00001ad06e068068e068e01ad),
([c8,c5,c7,c9,d1,d2,r9],0x100003c0003c19d00003c00018003c020206a906a903c),
([c8,c5,d0,c6,d1,d2,s0],0x100002e0002e00002e0000402e0202069c069c02e),
([d7,c7,c9,f8,d6,c0,a0],0x1005801801801ee007a0180000180002b00003bf03bf02b),
([c8,c5,c7,c9,G3,c0,a0],0x10001c000003c0001c0001807d0203c020688068801c),
([c8,c5,c7,c9,J1,c0,a0],0x1001c0000003c0001c000000007f902b0),
([e0,c5,c7,c9,p8,c0,a0],0x10020000001b90002f000000001802b0),
([c8,c7,e4,c9,p8,c0,a0],0x1007d000007d00005fb01a02a806b000005fb002b),
([c8,c5,d0,c9,d1,d2,a0],0x100004904901b01b01b01b001b2e0004901b01ab1b020301ab01ab01ab),
([d7,c5,d0,c9,b0,d2,a0],0x100302e00300002e002e002e030302f902f9001de0302e),
([h8,c5,d0,c9,b0,d2,a0],0x10020001900002002000190190002f901901902),
([d3,c5,d0,c9,b0,d2,a0],0x10020001900005001a0001901902f902f902f901901de01a),
([c8,d8,d0,c9,b0,d2,a0],0x1002e1b0049049001b01b02e000002e4902e1b01b0202e04901b02e),
([e0,c5,d0,c9,b0,d2,a0],0x10030004900001b001b0004901b002f902f904901b03),
([c8,c5,d0,c9,b0,m9,a0],0x102e01b0004900002e002e0004901b01b0202e04901b02e),
([c8,d0,d5,c9,b0,d2,a0],0x100300039001b0003901b019039039001b0190306990699039),
([c8,c5,d0,c9,b0,h9,a0],0x101a01b0003900390003901b0003902b39000018801880188),
([c8,c5,L4,c9,b0,g4,a0],0x103901b00390390039003903901b0001e03901b01903058c058c058c),
([c8,c5,d0,c9,b0,g4,a0],0x101a01b00390390003903903901b0001e03901b01903058a058a058a),
([d7,c5,c7,c9,b0,g4,a0],0x1002c07e02c000030007e007e07e2c0028f028f002fa0107e),
([D2,c5,c7,c9,b0,g4,a0],0x100280028000019000280007a0028f0028f0280107a),
([d3,c5,c7,c9,b0,g4,a0],0x100280028000019000280007a0028f028f028f0280107a),
([c8,c5,z1,c9,b0,i6,a0],0x103901b003903900003903901b0004a3903901b0707048048048),
([c8,c5,d0,c9,b0,i6,a0],0x101a01b00390390004803903901b0004a3903901b0707048048048),
([h7,c5,d0,c9,d1,c0,a0],0x102007003070003003000303003bb0030302),
([d7,c5,d0,c9,d1,c0,a0],0x105300700507000300600030301da0501da01da0306),
([d3,c5,d0,c9,d1,c0,a0],0x102003c003c0700019003c029c001901903bb003bb01901da03c),
([c8,d8,d0,c9,d1,c0,a0],0x103c1b0001b03c01b01b001b00000649061b01b03c0304901b06),
([e0,c5,d0,c9,d1,c0,a0],0x10200004901b0001b001b0004901b003bb03bb04901b03),
([c8,c5,p7,c9,d1,c0,a0],0x103c0000000600060002902901b03c0302902906),
([c8,c5,C5,c9,d1,c0,a0],0x103c0000029003c029003c0002902901b03c0302902903c),
([c8,c5,r0,c9,d1,c0,a0],0x103c00000003c0003c0002902902a02a02a018d018d018d),
([c8,c5,z4,c9,d1,c0,a0],0x103c1b00003c029003c029003c00029001b03c0102902903c),
([h7,d8,c7,c9,d1,c0,a0],0x102002ca02c0001030000002f2c02f004ef002c0102f),
([d3,d8,c7,c9,d1,c0,a0],0x103c00028000103c0000003b2803b04ef004ef0280103b),
([c8,c5,d0,c9,m8,c0,a0],0x101b060003c0480001b0060004901b01b03c0304901b06),
([G4,c5,c7,c9,m8,c0,a0],0x100070000030002f000000002c02b0),
([d3,c5,c7,c9,m8,c0,a0],0x1000000003c0003b000000002802b0),
([c8,c5,d0,L2,g0,c0,a0],0x101b02900290290029002902901b0002901e01b01903058905890589),
([c8,c5,d0,z2,i5,c0,a0],0x101b0290002900290002901b0002902b29000018801880188),
([c8,c5,d0,c9,g0,c0,a0],0x101b0600029029029002902901b0002901e01b01903058805880588),
([c8,c5,d0,c9,i5,c0,a0],0x101b060002900290002901b0002902b29000018801880188),
([c8,c5,d0,c9,i0,c0,a0],0x101b06002902900002902901b0004a2902901b0707048048048),
([e0,d8,d0,c9,b0,c0,a0],0x101b01b0001b9000019b0000019b49019b1b001b9019b04901b02cd),
([e0,c5,p7,c9,b0,c0,a0],0x1001b00000000019b000000003802b0),
([e0,c5,C5,c9,b0,c0,a0],0x1001b000000038001b900038038001b90703803801b9),
([d7,c5,l7,c9,b0,c0,a0],0x1002c01af01d00001d0001af001af01af1d003a903a9003bc01d01af),
([d3,c5,l7,c9,b0,c0,a0],0x10028001f00001f000280006b003a9003a901f01f06b),
([c5,I5,c7,c9,d1,c0,a0],0x1020070000020002f02058d07d002f0202f01800),
([c5,n8,c7,c9,d1,c0,a0],0x103c00000003c000207902018003b03b0201800),
([c5,j9,c7,c9,d1,c0,a0],0x10200000003000790207901bf002f0001bf00),
([c5,j9,d0,c9,b0,c0,a0],0x103030001b9000019b001aa01b9019b0303019b0003030),
([c5,w1,c7,c9,b0,c0,a0],0x10020000001b900000019000001900),
([c5,C1,c7,c9,b0,c0,a0],0x10020000001b900000018000029e05fa00),
([c5,c7,K2,c9,b0,c0,a0],0x10028000002806a00001f0000280001f00),
([c5,c7,B8,c9,b0,c0,a0],0x1002c000002c0100001d00000001d00),
([c5,c7,v5,c9,b0,c0,a0],0x10028000002806a00001f00000001f00),
([c5,c7,g7,c9,d1,c0,a0],0x10400700001004bf001030106d0010001001b8),
([c5,c7,f5,c9,d1,c0,a0],0x1040070000100790003006d002df000100),
([c5,g5,f5,c9,b0,c0,a0],0x1006d001d0006d00006d01d00006d0002b1d001d),
([c5,d9,f5,c9,b0,c0,a0],0x1006d001d0006d000001d00000001d00),
([c5,c7,k7,c9,b0,c0,a0],0x10400002de0040006b006c0006c02af000040),
([c5,d0,j6,c9,b0,c0,a0],0x1030301bd001d00306c01bd01d01001bd01d001bd001bd01d01bd01d),
([c5,c7,j6,c9,b0,c0,a0],0x10010000010001d006c001d06c01bd0001d00),
([c5,d0,f5,c9,b0,c0,a0],0x103030001d00306c0006d0001d004ea0001d001d),
([c5,c7,t9,c9,b0,c0,a0],0x10010000004001003006d004ed000100),
([c5,c7,s1,c9,b0,c0,a0],0x10010000004001d001d001d004ee0001d00),
([c5,c7,j8,c9,d1,c0,a0],0x1019000000107901000300001000100),
([c5,c7,j1,c9,d1,c0,a0],0x101900000079019079001b01b00001b00039900),
([c5,c7,q5,c9,b0,c0,a0],0x10190190001900190001901906c0006c0190001900),
([c5,d0,q1,c9,b0,c0,a0],0x101b01b00038001aa06c030380380038038001b000380304),
([c5,c7,q1,c9,b0,c0,a0],0x101b01b00038006a0003803806c0006c01b0003800),
([c5,d0,j8,c9,b0,c0,a0],0x103030004ad00306c000000004ad0001f001f),
([c5,c7,y9,c9,b0,c0,a0],0x10010000001900100300001000100),
([c5,c7,v9,c9,b0,c0,a0],0x10010000006a001f001f000010001f00),
([d8,c7,j8,c9,b0,c0,a0],0x100100000101fd029e0004ad0000000100),
([c5,d0,j1,c9,b0,c0,a0],0x101b01b00038001aa06c0003800038001b000380038),
([c5,e6,j1,c9,b0,c0,a0],0x1001b000000190000380038001b0003800),
([d8,c7,j1,c9,b0,c0,a0],0x1001b000001fd01901b8001b01b000000039900),
([d7,c7,w2,c9,b0,c0,a0],0x1002c06800002c000001d00000003fb002b),
([d3,c7,w2,c9,b0,c0,a0],0x100280000028000001f00000001f002b),
([d7,c7,g9,c9,b0,c0,a0],0x1002c06800002c000001d00000003fa00),
([d3,c7,g9,c9,b0,c0,a0],0x100280000028000001f00000001f00),
([c8,d0,d5,c9,d1,c0,a0],0x101900002902901e0002901b003029001b0190303cb03cb03cb),
([c8,c7,d5,c9,d1,c0,a0],0x10190000007f0002901b03cb0302902901b0190303cb03cb029),
([d7,d0,d5,c9,b0,c0,a0],0x1030306001d00300401d0300601d002c802a8002880401d),
([c8,d0,i7,c9,b0,c0,a0],0x101b030003e000001e01b003e03e061e01b0190303ca03ca03ca),
([c8,d0,f2,c9,b0,c0,a0],0x101b01b0001a003e0003e01b00603e001b01a0602bb02bb02bb),
([d3,d0,d5,c9,b0,c0,a0],0x1019019029c001a001904001f019001f01f002c8002c801f040288),
([e0,d0,d5,c9,b0,c0,a0],0x101b01b00038001b0003801b00380380002c802c80380302c838),
([d7,c7,d5,c9,b0,c0,a0],0x1003060000300002b02880601d00000288001ff),
([c8,c7,i7,c9,b0,c0,a0],0x1003000000003e7f01b03ca03e03e07f01b0190303ca03ca03e),
([c8,c7,f2,c9,b0,c0,a0],0x101b01b0001a003e0003e01b01a0603e0601b01a0602bb02bb03e2bb),
([d3,c7,d5,c9,b0,c0,a0],0x10019000001900002b02c801f01f000001f001ff),
([e0,c7,d5,c9,b0,c0,a0],0x1001b000001b00002b02c80380380000038001ff),
([c8,c5,d0,p5,b0,d2,a0],0x1002e00002e000002e000390390490202e03903902e),
([e0,c5,d0,p5,b0,c0,a0],0x1049000000000019b000000004a0380),
([c8,c5,d0,C3,b0,d2,a0],0x1002e0003902e000002e0003903901b0202e03903902e),
([c8,c5,d0,t8,b0,d2,a0],0x1002e00002e000002e0003903904d04d04d01ea01ea01ea),
([e0,c5,d0,C3,b0,c0,a0],0x101b00003800000019b00038038000038038019b),
([c8,c5,d0,z5,b0,d2,a0],0x1002e00002e000000000000000),
([d7,d8,d0,c6,b0,d2,a0],0x1002e00002e000000002e02e0000002e),
([h8,d8,d0,c6,b0,d2,a0],0x1002029e0002000000003a03a0000003a),
([J4,c5,c7,c6,j5,d2,a0],0x100500002c000003f00000000003f),
([d7,c5,c7,c6,j5,d2,a0],0x100500002c000003f00000000003f),
([h8,c5,c7,c6,j5,d2,a0],0x1001000028000003a00000000003a),
([d7,c5,c7,p3,b0,d2,a0],0x100500002c000003f00000000003f),
([d7,c5,k6,c6,b0,d2,a0],0x100500002c0000000000000003f),
([h8,c5,c7,p3,b0,d2,a0],0x1001000028000003a00000000003a),
([h8,c5,k6,c6,b0,d2,a0],0x10010000280000000000000003a),
([c5,n7,d0,c6,b0,d2,a0],0x1002e00002e0000020201d900402e0202e07040),
([c5,J0,d0,c6,b0,d2,a0],0x100200002000003a00201cc0403a03a020040),
([c5,j9,d0,c6,b0,d2,a0],0x1003000030000000300000000),
([c5,c7,k7,c6,b0,d2,a0],0x100400004000000000000000),
([c5,d0,j6,c6,b0,d2,a0],0x1003000030000000000000040),
([c5,d0,f5,c6,b0,d2,a0],0x100300003000000000000004d0),
([c5,d0,q5,c6,b0,d2,a0],0x1004000019000000020000000404),
([c5,c7,q5,c6,b0,d2,a0],0x100400001900000004d000000004d),
([c5,d0,C8,c6,b0,d2,a0],0x100300003000000000000000),
([c5,d0,j8,c6,b0,d2,a0],0x100300003000000000000000),
([d7,c5,d0,c6,b0,m9,a0],0x10000002e000000000000000),
([G5,c5,d0,c6,b0,m9,a0],0x10000002000000000000000),
([d7,d0,d5,c6,b0,d2,a0],0x1003000030000000000000040),
([h8,d0,d5,c6,b0,d2,a0],0x1004029d0001900400000000000040),
([d3,d0,d5,c6,b0,d2,a0],0x1004029c0001900400000000000040),
([d7,c5,c7,c6,b0,g4,a0],0x10000002fa000000007e00000007e),
([D2,c5,c7,c6,b0,g4,a0],0x100000028f000000002f800000007a),
([d3,c5,c7,c6,b0,g4,a0],0x100000028f000000002f800000007a),
([h7,c5,c7,c6,d1,j4,a0],0x1000000000002f00000000002f),
([I9,c5,c7,c6,d1,j4,a0],0x1000000000003b00000000003b),
([d3,c5,c7,c6,d1,j4,a0],0x1000000000003b00000000003b),
([h7,c5,c7,k5,d1,c0,a0],0x10000000000000000000002f),
([h7,c5,p0,c6,d1,c0,a0],0x1000000000002f00000000002f),
([d3,c5,c7,k5,d1,c0,a0],0x10000000000000000000003b),
([d3,c5,p0,c6,d1,c0,a0],0x1000000000003b00000000003b),
([D1,c5,d0,c6,g0,c0,a0],0x100000030000000001a90000001a9),
([d7,c5,d0,c6,g0,c0,a0],0x100000030000000001a90000001a9),
([d3,c5,d0,c6,g0,c0,a0],0x100019a0001900000019a00019a00000019a),
([D1,c5,c7,c6,g0,c0,a0],0x10000002c0000000002bf0000001a9),
([d7,c5,c7,c6,g0,c0,a0],0x10000002c0000000002bf0000001a9),
([d3,c5,c7,c6,g0,c0,a0],0x1000000280000000002bf00000019a),
([d7,c5,d0,l6,b0,c0,a0],0x10000001d0000000003d0000003d),
([d3,c5,d0,l6,b0,c0,a0],0x10001ca0001f0000001ca0001ca0000001ca),
([d7,c5,c7,l6,b0,c0,a0],0x10000001d00000000039e0000003d),
([d3,c5,c7,l6,b0,c0,a0],0x10000001f00000000039e0000001ca),
([d7,c5,l7,c6,b0,c0,a0],0x10000003bc000000001af00000001af),
([d3,c5,l7,c6,b0,c0,a0],0x10000003a9000000003ed00000006b),
([c5,w0,d0,c6,b0,c0,a0],0x1030000019b00000000030000030),
([c5,B7,d0,c6,b0,c0,a0],0x1020000019b0000000004002ca0005f90),
([q7,k0,c7,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,Z1,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,a00,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,K2,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,X9,c6,b0,c0,a0],0x10000001000000000000000),
([c5,d0,J6,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,c7,J6,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,d0,B8,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,c7,Y0,c6,b0,c0,a0],0x10000002c000000000000000),
([c5,c7,Y1,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,c7,a01,c6,b0,c0,a0],0x100000028000000000000000),
([c5,d0,v5,c6,b0,c0,a0],0x10000001f000000000000000),
([c5,c7,Z2,c6,b0,c0,a0],0x100000028000000000000000),
([c5,c7,Z3,c6,b0,c0,a0],0x10000001f000000000000000),
([c5,c7,y8,c6,d1,c0,a0],0x1000000000000000000000),
([c5,c7,s3,c6,d1,c0,a0],0x1000000000000000000000),
([c5,c7,Z8,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,X2,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d0,C9,c6,b0,c0,a0],0x100000030000000000000004),
([c5,c7,C9,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d0,y8,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,Y6,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,Z6,c6,b0,c0,a0],0x1000000000000000000000),
([d8,c7,y8,c6,b0,c0,a0],0x100000029e000000000000000),
([c5,d0,s3,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,X4,c6,b0,c0,a0],0x1000000000000000000000),
([c5,e6,s3,c6,b0,c0,a0],0x1000000000000000000000),
([d8,c7,s3,c6,b0,c0,a0],0x10000001b8000000000000000),
([c5,c7,a02,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d0,C2,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,Z4,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,Z5,c6,b0,c0,a0],0x1000000000000000000000),
([d8,c7,C2,c6,b0,c0,a0],0x100000029e000000000000000),
([c5,e8,g7,c6,d1,c0,a0],0x1000000000000000000000),
([c5,e8,f5,c6,d1,c0,a0],0x1000000000000000000000),
([c5,s3,g7,c6,d1,c0,a0],0x1000000000000000000000),
([c5,d9,k7,c6,b0,c0,a0],0x1000000000000000000000),
([c5,g6,j6,c6,b0,c0,a0],0x10000001d0000000000000704a0),
([c5,d9,j6,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,g5,f5,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d9,f5,e7,b0,c0,a0],0x10000001d000000000000000),
([c5,g6,f5,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,d9,t9,c6,b0,c0,a0],0x10000006d000000000000000),
([c5,d9,s1,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,e8,k7,c6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,X3,c6,b0,c0,a0],0x10000004000000000000000),
([c5,c7,Y2,c6,b0,c0,a0],0x10000004000000000000000),
([d8,c7,k7,c6,b0,c0,a0],0x10002af0002af000000000000000),
([c5,k0,j6,c6,b0,c0,a0],0x10000001bd000000000000001bd0),
([c5,e8,j6,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d0,J7,c6,b0,c0,a0],0x10000003000000000000000),
([c5,d0,J8,c6,b0,c0,a0],0x10000001d000000000000000),
([d8,d0,j6,c6,b0,c0,a0],0x10000001bd00000000000001bd01bd01bd),
([c5,c7,J7,c6,b0,c0,a0],0x10000001000000000000000),
([c5,c7,J8,c6,b0,c0,a0],0x10000001d000000000000000),
([d8,c7,j6,c6,b0,c0,a0],0x10000001bd000000000000000),
([c5,k0,I2,c6,b0,c0,a0],0x1000000000000000000000),
([c5,k0,f5,c6,b0,c0,a0],0x1000000000000000000000),
([c5,e8,t9,c6,b0,c0,a0],0x1000000000000000000000),
([c5,e8,s1,c6,b0,c0,a0],0x1000000000000000000000),
([c5,r7,g7,c6,b0,c0,a0],0x1000000000000000000000),
([c5,d0,t9,c6,b0,c0,a0],0x100000030000000007000000),
([c5,d0,s1,c6,b0,c0,a0],0x10000001d000000000000000),
([d8,d0,f5,c6,b0,c0,a0],0x10000004ea000000000000000),
([c5,c7,a0n,c6,j5,c0,a0],0x10000002de000000000000002bf0),
([c5,c7,f5,c6,j5,c0,a0],0x10000002de000000000000002bf0),
([d8,c7,t9,c6,b0,c0,a0],0x1004ed00004ed000000000000000),
([d8,c7,s1,c6,b0,c0,a0],0x1004ee00004ee000000000000000),
([c5,c7,f5,p3,b0,c0,a0],0x10000001d0000000000000039e0),
([c5,c7,X5,c6,b0,c0,a0],0x10000002de000000000000000),
([c5,k6,K0,c6,b0,c0,a0],0x10000001d000000000000005da0),
([c5,c7,K0,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,k6,f5,c6,b0,c0,a0],0x10000001d000000000000002dd0),
([c5,c7,Y7,c6,b0,c0,a0],0x100000019000000000000000),
([c5,e6,q5,c6,b0,c0,a0],0x100000019000000000000000),
([d8,c7,q5,c6,b0,c0,a0],0x100039800019000000000000000),
([c5,d0,y9,c6,b0,c0,a0],0x10000003000000000000000),
([c5,d0,v9,c6,b0,c0,a0],0x10000001f000000000000000),
([c5,o0,C8,c6,b0,c0,a0],0x10000003000000000000000),
([d8,c7,y9,c6,b0,c0,a0],0x100100001000000000000000),
([d8,c7,v9,c6,b0,c0,a0],0x10000001000000000000000),
([d7,d0,w3,c6,b0,c0,a0],0x10000001d000000000000000),
([d3,d0,w3,c6,b0,c0,a0],0x10006e0001f000000000000000),
([c8,c7,a0d,c6,b0,c0,a0],0x10000006802000006e00001ad06e068068d068d01ad),
([d7,d0,g9,c6,b0,c0,a0],0x10000001d000000000000000),
([d3,d0,g9,c6,b0,c0,a0],0x10006e0001f000000000000000),
([d7,c7,s5,c6,b0,c0,a0],0x10000002c0000000000000020),
([d3,c7,s5,c6,b0,c0,a0],0x1000000280000000000000020),
([d7,d0,u3,c6,b0,c0,a0],0x10000006000000000000000),
([d3,d0,u3,c6,b0,c0,a0],0x100029c0001f000000000000000),
([c8,c5,d5,c6,g0,c0,a0],0x10000001e0019a000019a019a19f01e00019a01a9039a039a039a),
([c8,c5,e4,c6,g0,c0,a0],0x10000007b0019a000019a019a07b0002bf02bf07b02bf019a),
([c8,c5,d5,l6,b0,c0,a0],0x1000000001ca00001ca01ca3d00001ca03d004fe01ca4fe),
([c8,c5,e4,l6,b0,c0,a0],0x1000000001ca00001ca01ca000039e039e0039e01ca),
([d7,g6,d5,c6,b0,c0,a0],0x10000001d00001ae00000000004a0),
([d3,g6,d5,c6,b0,c0,a0],0x10006e0001f004a001ae00000000004a0),
([d7,k0,d5,c6,b0,c0,a0],0x100000060000000000000040),
([d3,k0,d5,c6,b0,c0,a0],0x100029c0001f00400000000000040),
([d7,e8,d5,c6,b0,c0,a0],0x10000006000000000000000),
([d3,e8,d5,c6,b0,c0,a0],0x10000001f000000000000000),
([d7,d0,i7,c6,b0,c0,a0],0x10030000300004f0000064f000004f0),
([d7,d0,u4,c6,b0,c0,a0],0x10000001d000000000000000),
([d7,d0,f2,c6,b0,c0,a0],0x1000000600000006000000040),
([d3,d0,i7,c6,b0,c0,a0],0x1004f05d00019004f004f000005d000004f0),
([d3,d0,u4,c6,b0,c0,a0],0x10005d0001f000000000000000),
([d7,c7,i7,c6,b0,c0,a0],0x100300003000000000000007f0),
([d7,c7,f2,c6,b0,c0,a0],0x100000060000000000000040),
([d3,c7,i7,c6,b0,c0,a0],0x1004f000019000000000000004f0),
([n7,d0,d5,c6,b0,c0,a0],0x10400000604f006001a900604a005f903f018f000),
([j9,d0,d5,c6,b0,c0,a0],0x100000030000000000003000),
([d0,j6,d5,c6,b0,c0,a0],0x10000001d000000000000000),
([c7,j6,d5,c6,b0,c0,a0],0x10000001d000000000000000),
([d0,f5,d5,c6,b0,c0,a0],0x10000001d000000000000000),
([c5,q1,d5,c6,b0,c0,a0],0x100000040000000400003980398000),
([d0,j8,d5,c6,b0,c0,a0],0x100038d0001f000000000000000),
([c8,a06,f2,c6,b0,c0,a0],0x10000003e00001e0006000000001e8),
([c8,s5,K9,c6,b0,c0,a0],0x10000007b002000002000000007dd),
([c8,a08,f2,c6,b0,c0,a0],0x10402bc0000604f0604af002060000402aa0604fa04fa01e84fa),
([c8,i7,f2,c6,b0,c0,a0],0x1004f00001e005d04f0005d0201e0005d04f04fb04fb01e84fb),
([c8,i7,K9,c6,b0,c0,a0],0x1007f00007f005d030000207f0000068f0068f),
([c5,d0,J5,c6,b0,c0,a0],0x104000001bd00069001a9001bd04a001bd001bd000),
([c7,k7,u7,c6,b0,c0,a0],0x10002af000400000002af000000001e9),
([d0,d5,J5,c6,b0,c0,a0],0x104000004004018f004f0040001a900404a00),
([c5,d0,K7,c6,b0,c0,a0],0x100000030003000000000000),
([d0,d5,K3,c6,b0,c0,a0],0x1040038d00040018f04004f038d00006f00404a00),
([d0,d5,K7,c6,b0,c0,a0],0x100000030003000000000000),
([c5,g7,c9,c6,d1,c0,a0],0x101800706d02a6d02a6d0002a00018006d006d0002a1b806d0),
([q7,c7,i9,c6,b0,c0,a0],0x100000029f0000000000000700),
([c5,g7,o6,c6,b0,c0,a0],0x100002a06d06d0076d00003d006d06d06d00006d0),
([c8,f2,c9,c6,b0,c0,a0],0x101ed01ed001ed01a0603e01a0000001e01e01ed01a0602bb02bb02bb),
([c8,f2,e7,c6,b0,c0,a0],0x10000003e0003e0000001e000001e80),
([c5,d9,c7,k8,b0,c0,a0],0x100100100010000010000000100),
([c5,c7,c6,Z9,b0,c0,a0],0x10000000004f8000000000001bb0),
([c5,c7,c6,X6,b0,c0,a0],0x10000000003f9000000000000),
([c5,c7,c6,a03,b0,c0,a0],0x10000000002c0000000000070),
([c5,c7,c9,q6,d1,c0,a0],0x101800707901058e02c0202c000300002c0007d0180),
([c5,c7,c6,k8,d1,c0,a0],0x1018001dd00002a0102a01990018000101000100),
([c5,c7,e3,k8,b0,c0,a0],0x1010101dd0101dd007001fe01fe001dd000101dd000100),
([c5,c7,c6,Y8,b0,c0,a0],0x1000001002a0101fb01fb003d0010101000100),
([c5,c7,c6,Z7,b0,c0,a0],0x100002a01002a01010003d000101000100),
([c5,d0,c6,k8,b0,c0,a0],0x1001801dd03d01dd004801dd06c06c0001fe03d001dd0001800),
([d8,c7,c6,k8,b0,c0,a0],0x100101fc0100001dd02a902a9001dd0000000100),
([c5,c7,c6,q6,d1,c0,a0],0x101800700002c02a02c019900300002c00002a0),
([c5,c7,c6,X8,b0,c0,a0],0x10000000002c0003001002c00000),
([c5,d0,c6,q6,b0,c0,a0],0x103030703000304806c06c0003030480300004803),
([c5,c7,e7,q6,b0,c0,a0],0x1002c0700000702c02c00300002c00000),
([d8,c7,c6,q6,b0,c0,a0],0x1002c038f02c0002c002a902a9003000000000),
([c5,g5,c7,j0,b0,c0,a0],0x100000000000000000002b00),
([c5,d9,c7,j0,b0,c0,a0],0x1000000000000000000000),
([c5,c7,c9,D0,b0,c0,a0],0x10280280028004f80280280000190000280000180),
([c5,c7,c6,D0,b0,c0,a0],0x10000000004f80000000000070),
([c5,c7,c9,j0,d1,c0,a0],0x10190002807901000100019000028000180280),
([c5,c7,i9,j0,b0,c0,a0],0x10000001fe00000000000002b800),
([c5,c7,c9,K4,b0,c0,a0],0x100280002801fb000000190000280000280),
([c5,c7,c9,K5,b0,c0,a0],0x10028001fb01f01fb0000001f00002800001f0),
([c5,d0,c9,j0,b0,c0,a0],0x1019019001902b806c002b8000001f01f002b802b8002b801f01f),
([d8,c7,c9,j0,b0,c0,a0],0x10028002801fd02a90000002b800000001fc01fc2801fc),
([c5,d0,c9,q2,b0,c0,a0],0x1049049001aa01906c0380380000038038038049000301e038),
([c5,c7,e3,j0,b0,c0,a0],0x1000000000000000000000),
([c5,c7,c6,K4,b0,c0,a0],0x10000001fb0001fb000000000000),
([c5,c7,c6,K5,b0,c0,a0],0x10000001fb0001fb000000000000),
([c5,d0,c6,j0,b0,c0,a0],0x10000006c0006c000000000000),
([d8,c7,c6,j0,b0,c0,a0],0x10000000002a9000000000000),
([c5,d0,c6,q2,b0,c0,a0],0x10000006c0006c0000000000070),
([c5,d0,c7,g8,b0,d2,a0],0x1004000040004d000000000004d0),
([c5,c7,c6,y6,b0,d2,a0],0x100100000001000000000000),
([c5,d0,c6,j7,b0,d2,a0],0x100300001d90003000000000000),
([c5,g6,d0,f6,b0,c0,a0],0x1000700000000000000004804a0),
([c5,d9,d0,f6,b0,c0,a0],0x1000000000000000000000),
([c5,g5,c7,f6,b0,c0,a0],0x1000000000000000000000),
([c5,d9,c7,u2,b0,c0,a0],0x10000001000000000000000),
([c5,d9,c7,s2,b0,c0,a0],0x10000001000000000000000),
([c5,g6,c7,f6,b0,c0,a0],0x10000001000000000000000),
([c5,d9,e6,f6,b0,c0,a0],0x10000001000000000000000),
([c5,o0,c7,g8,b0,c0,a0],0x10000004000000000000000),
([c5,c7,c6,s4,b0,d2,a0],0x1001000000028000000000007c0),
([c5,c7,e3,g8,b0,d2,a0],0x10010000100000000000007c00),
([c5,c7,e3,f6,b0,d2,a0],0x10010000100000000000007c00),
([c5,d0,c6,g8,b0,d2,a0],0x1001800000001900000000001cc01cc0),
([c5,d0,c6,f6,b0,d2,a0],0x1001800000001900000000001cc00),
([c5,d0,c6,j2,b0,d2,a0],0x10030000300049000000000001cc0),
([c5,c7,s4,g8,b0,d2,a0],0x10010000100000000000007c00),
([c5,c7,c9,y6,b0,c0,a0],0x1010103f901003f90070000700003f9000010),
([c5,c7,c6,X7,b0,c0,a0],0x10000000001000000000000),
([c5,c7,c6,Y5,b0,c0,a0],0x10000000001000000000000),
([d8,c7,c6,y6,b0,c0,a0],0x10000000003f9000000000000),
([c5,c7,c9,B9,b0,c0,a0],0x1002c0702c001d0000001d00002c00001d0),
([c5,c7,c6,Y3,b0,c0,a0],0x10000000002c000000000000),
([c5,c7,c6,Y4,b0,c0,a0],0x10000000001d000000000000),
([d8,c7,c6,B9,b0,c0,a0],0x10000000002c000000000000),
([c5,c7,i9,I3,b0,c0,a0],0x10000001fe00000000000001bb00),
([c5,c7,c9,C7,d1,c0,a0],0x101900702c01079000000300002c0002a02c0),
([c5,c7,c9,j7,d1,c0,a0],0x101900702c01079000000300002980002a02c0),
([c5,c7,c9,y7,b0,c0,a0],0x1002c0700102c000000300002c00002c0),
([c5,c7,c9,v8,b0,c0,a0],0x1002c0700106a0000001d00002c00001d0),
([c5,d0,c9,j7,b0,c0,a0],0x1030303eb030706c001d000003eb048003eb0004801d01d),
([c5,c7,o6,C7,b0,c0,a0],0x100000102c0072c000030002c02c00002c0),
([c5,d0,c6,y7,b0,c0,a0],0x100000030003000000000000),
([d8,c7,c6,y7,b0,c0,a0],0x10000002c0002c000000000000),
([c5,d0,c6,v8,b0,c0,a0],0x1000000690001d000000000000),
([d8,c7,c6,v8,b0,c0,a0],0x10000001cb0002c000000000000),
([d8,d0,c6,j7,b0,c0,a0],0x10000002cb0003eb000000000000),
([d0,d5,c6,j7,b0,c0,a0],0x100000018f0001d000000000000),
([c5,c7,c9,s4,b0,c0,a0],0x1028028002800102807000070000280000280),
([c5,c7,c6,Y9,b0,c0,a0],0x100000000028000000000000),
([c5,c7,e7,s4,b0,c0,a0],0x10000000002801d800000000000),
([d8,c7,c6,s4,b0,c0,a0],0x100000000028000000000000),
([c5,c7,c9,f6,d1,c0,a0],0x101900028079010002a000190000280002a0280),
([c5,c7,i9,f6,b0,c0,a0],0x10000001fe00000000000001bb00),
([c5,c7,c9,u2,b0,c0,a0],0x100280002801000000190000280000280),
([c5,c7,c9,s2,b0,c0,a0],0x100280006a010000001f00002800001f0),
([c5,d0,c9,f6,b0,c0,a0],0x1019019001901aa06c004ae000001f048004ae0004801f01f),
([d8,c7,c9,f6,b0,c0,a0],0x10028002801fd02a90000004ae00000000280),
([c5,d0,c9,j2,b0,c0,a0],0x1049049001aa0706c03807000003804803804900048038038),
([c5,c7,c6,a0m,b0,j4,a0],0x100000000000000000002f800),
([c5,c7,c6,f6,b0,j4,a0],0x100000000000000000001fc00),
([c5,c7,e3,u2,b0,c0,a0],0x100000010000700000000000),
([c5,c7,e3,s2,b0,c0,a0],0x10000001000000000000000),
([c5,c7,r8,g8,b0,c0,a0],0x10000001000000000000000),
([c5,d0,c6,u2,b0,c0,a0],0x100070003d00019000000000000),
([d8,c7,c6,u2,b0,c0,a0],0x1000000100028000000000000),
([c5,d0,c6,s2,b0,c0,a0],0x100070003d0001f000000000000),
([d8,c7,c6,s2,b0,c0,a0],0x1000000100028000000000000),
([c5,c7,c6,Z0,b0,c0,a0],0x1000000000000000000000),
([c5,c7,k5,K6,b0,c0,a0],0x100000000000000000001fc00),
([c5,c7,c6,K6,b0,c0,a0],0x1000000000000000000000),
([c5,c7,k5,f6,b0,c0,a0],0x1000000000000000000038e00),
([c5,p0,c6,f6,b0,c0,a0],0x100000000000000000001fc00),
([d0,d5,c6,f6,b0,c0,a0],0x10002cc0000001f0004a000000000),
([c5,d0,e7,j2,b0,c0,a0],0x1000000300038000000000000),
([d8,d0,c6,j2,b0,c0,a0],0x1000000300049000000000000),
([d0,d5,c6,j2,b0,c0,a0],0x1000000300038000000000000),
([c8,c7,c9,d6,p8,c0,a0],0x1001800580004af01a00001a0002b000007ce02b),
([c8,d9,e4,f8,b0,c0,a0],0x100489006f0002ba00000068068000004bb00),
([c8,c7,c9,d6,a0g,c0,a0],0x10018005800019e01a00001a0002b000002d902d9),
([c8,c5,c7,d6,b0,g4,a0],0x10000007e001e00007e19e07e001e007a07e02ec02ec02ec),
([c8,c5,l7,d6,b0,c0,a0],0x10000001af0000001af6b01af00006b01af048d001af48d),
([d7,g5,c7,d6,b0,c0,a0],0x1002c06802c002b01d01d002b02c01d00002b02b002b02b03bd),
([d3,g5,c7,d6,b0,c0,a0],0x1002800280001f01f002b02801f00002b002b02b02b01f),
([c8,a09,c7,f3,b0,c0,a0],0x1005c003e0003e03e001e03e01a3e0680005c0106807db03e01be3e),
([c8,d0,c7,f3,b0,c0,a0],0x105c05c000005c01a0601e03e00601e005c01a0602d803e2d801be3e),
([c8,e6,c7,f3,b0,c0,a0],0x1000000003e05b03e001a3e05b01e000105b07da03e01be3e),
([c8,d0,c9,d6,b0,d2,a0],0x1003001e0005c01900003903903903904901903048b048b048b),
([c8,d0,c6,d6,b0,d2,a0],0x1003001e0005c019048b03900003903904901903048b039039),
([c8,g5,e4,d6,b0,c0,a0],0x1007b007b006807b00007b000002b02b02b02b02b0),
([d7,c7,c9,u5,b0,c0,a0],0x1002c05f02c000000001d000000003fc02b),
([d3,c7,c9,u5,b0,c0,a0],0x100280028000000001a000000001f02b),
([c8,d0,c9,d6,d1,c0,a0],0x1019000490005c029030000290290290490190307ea029029),
([h7,c7,c9,d6,d1,c0,a0],0x1018001ee02c001802c02c0100030002c003c8001803c82c01),
([d7,c7,c9,d6,d1,c0,a0],0x1018001ee02c001802c02c0100030002c03c803c80299018029901),
([d3,c7,c9,d6,d1,c0,a0],0x1019000280002802801000190002803c8003c801802801),
([d7,c7,i9,d6,b0,c0,a0],0x102c02c05f02c001802c000001d0001d02c0198001803aa01d),
([d3,c7,i9,d6,b0,c0,a0],0x1028028002800028000001a0001f0280019801803aa01f),
([c8,d0,c9,i8,b0,c0,a0],0x1019049000005c03e0061e0003e01e03e04901903048a048a048a),
([d7,c7,c9,i8,b0,c0,a0],0x105802c04c0005802c02c004c003005802c03b903b9005801df01),
([d3,c7,c9,i8,b0,c0,a0],0x10190280000028028003b580019005802803b9003b905802801),
([d7,c7,c9,u6,b0,c0,a0],0x1002c04c04c0002c01d00001d0002b000003fd02b),
([d3,c7,c9,u6,b0,c0,a0],0x1002800280002801f00001f0002b000001f02b),
([c8,d0,c9,f3,b0,c0,a0],0x1049049003e0004901a00000603e03e04901a0602d802d802d8),
([d7,d0,c9,d6,b0,c0,a0],0x10303060300180301d00000601d01d02c901980018028901d),
([d3,d0,c9,d6,b0,c0,a0],0x1019019029c019018001901a000001f01f01f02c9002c901801f0289),
([e0,d0,c9,d6,b0,c0,a0],0x104904900490005c0380000038038038002c902c90302c938038),
([d3,c7,c9,f3,b0,c0,a0],0x1002800280002801a00001a00028028e0028e01802828e01),
([n8,c7,c9,d6,b0,c0,a0],0x10018005801a007a01a00001a0002b05fa07803b000),
([j9,c7,c9,d6,b0,c0,a0],0x1001bf001bf0001bf01bf000030002b07801902f000),
([c7,f5,c9,d6,b0,c0,a0],0x100102df01002b0101d00010078002b02b01d02df02b01d0),
([c7,j8,c9,d6,b0,c0,a0],0x1001001000101f000107801ad002b001f0002b0),
([c7,j1,c9,d6,b0,c0,a0],0x100399003990003990380007801901ad002b03803802b002b0),
([d7,c7,e3,d6,b0,c0,a0],0x102c0002c0001ee005f0001d0001ae000001d01ae),
([d3,c7,e3,d6,b0,c0,a0],0x1028000280001ee001a0001a0001ae000003ff01ae),
([c8,d0,c6,i8,b0,c0,a0],0x10190000005c03e048a01e00001e03e04901903048a03e03e),
([d7,c7,c6,i8,b0,c0,a0],0x105800000002c01df000300000005800),
([d3,c7,c6,i8,b0,c0,a0],0x101900000002803b900019000000018b00),
([c8,d0,c6,f3,b0,c0,a0],0x1049049003e0004901a0606000603e03e04901a0602d802d802d8),
([d7,d0,c6,d6,b0,c0,a0],0x10300030004a01d02890000001d000004a01d),
([d3,d0,c6,d6,b0,c0,a0],0x10190029c0190004a01a02c90000001f000004a0289),
([e0,d0,c6,d6,b0,c0,a0],0x1049000490004a03802c900000038000004a038),
([d3,c7,c6,f3,b0,c0,a0],0x10028000002801a01be03b001a00000001800),
([c5,c7,q2,d6,b0,c0,a0],0x1000000001800001e0000038f038f0038f02b),
([c7,c9,j0,d6,b0,c0,a0],0x1002800280002807801a8002801f000001f0002b01f),
([c7,c6,j0,d6,b0,c0,a0],0x10000280002807800001f01a8001a8001f00001f),
([c7,c9,j7,d6,b0,c0,a0],0x1002c029802c0002c0101a8002c01d000001d00001d),
([c7,c9,f6,d6,b0,c0,a0],0x1002800280002807801a8002801f000001f00001f),
([c8,c7,a0b,f3,b0,c0,a0],0x102bd018005805fd05f02005f0001a0003e01801a05f04fc04fc04fc),
([c8,c7,i8,f3,b0,c0,a0],0x105800005804c00204c0001e003e01e005804c04fd04fd04fd),
([c8,c5,c7,e5,b0,g4,a0],0x10000007e005e00007e07e005e002f802f802f805e07e),
([c8,c5,l7,e5,b0,c0,a0],0x10000001af0000001af01af00003ed03ed03ed001af),
([c8,c7,s5,L0,b0,c0,a0],0x1000000200200005e000000007de0),
([c8,d9,f7,e5,b0,c0,a0],0x104880002b900028a000006e0006e000004ba0),
([c8,g6,d5,e5,b0,c0,a0],0x105e0005e0005e06e0005e000001ae01ae01ae01ae01ae0),
([c8,g5,e4,e5,b0,c0,a0],0x1005e005e006805e00005e0000000000),
([c8,d9,e4,m5,b0,c0,a0],0x102b9000006f05e02b900005e05e0000004bb00),
([c8,g6,e4,e5,b0,c0,a0],0x105e0005e0005e06e0005e0000000000),
([c8,d9,m0,e5,b0,c0,a0],0x1002ba005e002ba0028a00005e05e00000004ba0),
([c8,c7,i8,L0,b0,c0,a0],0x1018b00001904c00200001e003e01e0000069d069d),
([c7,c6,k8,u8,b0,c0,a0],0x100101dd01000101dd10000101a8001a80018000101),
([c7,c9,d6,J9,b0,c0,a0],0x100180298001807805800298007a018000001800002b),
([c5,c7,c9,K1,b0,c0,a0],0x100180006a007a02b800002b80002b01fc01fc0000),
([c5,c7,c9,K8,b0,c0,a0],0x1001bf006a0200000003000038f00000),
([c7,c9,d6,K1,b0,c0,a0],0x10018000780180580180007a018000001800002b),
([c7,c9,d6,K8,b0,c0,a0],0x1001bf00780190101bf00001bf01bf00000300002b),
([c8,c7,f3,x9,b0,c0,a0],0x1000003e02cf0000003e02cf003e00001be04ec0),
([c8,f2,c6,x7,b0,c0,a0],0x10000003e0003e00000000001e800),
([c8,f2,c6,l4,b0,c0,a0],0x10000003e0003e00000000001e800),
([c8,c7,f3,l4,b0,c0,a0],0x1000003e02cf0000003e00000001be07cf0),
([c8,g5,d6,H6,b0,c0,a0],0x1007b007b0007b02b01ad007b000002b02b02b02b02b0),
([c8,c7,f3,a0a,b0,c0,a0],0x1007d007d04f02cf0000001e02cf001e00001be04ec0),
([c8,c9,i8,z8,b0,c0,a0],0x105807b0005800058058007b07b007b01e07b05805802fd02fd02fd),
([c8,c9,d6,z8,b0,c0,a0],0x1007b0001f9002fd02b01ad02b07b07b002b002b02b02b02fd02fd02fd),
([c8,c6,i8,z8,b0,c0,a0],0x1018b000018b00018b018b007b07b02fd001e000002fd07b),
([c8,g6,d5,H2,b0,c0,a0],0x105e0005e0005e029b01ae005e000001ae01ae01ae01ae01ae0),
([c8,d0,i7,z6,b0,c0,a0],0x105e04f00004f004f04f005e005e05e01e05e04f04f02fc02fc02fc),
([c8,d0,d5,z6,b0,c0,a0],0x105e000004f02fc029b04a04a05e005e04a004a04a04a02fc02fc02fc),
([c8,c7,i7,z6,b0,c0,a0],0x1007f00007f007f07f005e02fc05e007f000002fc05e),
([c8,f2,c6,a07,b0,c0,a0],0x101e0001e0058007d801e0000001e00001e8005df),
([q7,c7,c6,d4,b0,d2,a0],0x10029f000000029f000000000000),
([c5,c7,g8,d4,b0,d2,a0],0x100100000001000000000000),
([q7,c7,c6,d4,d1,c0,a0],0x100000029f000000000000000),
([c5,g7,c6,d4,d1,c0,a0],0x100000071000000000000000),
([a0j,c7,c6,f9,b0,c0,a0],0x10000000001000000000000),
([q7,c7,c6,f9,b0,c0,a0],0x100000000029f000000000000),
([a0i,c7,c6,d4,b0,c0,a0],0x10000000006aa00000000006aa0202),
([a0c,c7,c6,d4,b0,c0,a0],0x10000000003b00000000003b00),
([c5,a0k,c6,f9,b0,c0,a0],0x10000000001000000000000),
([c5,g7,c6,f9,b0,c0,a0],0x10000000001000000000000),
([c5,g7,c9,d1,b0,c0,a0],0x1020010071000006d00200001b8001b80010),
([c5,l8,c6,d1,b0,c0,a0],0x10200007200001803d000000205f80000),
([c5,w4,c6,d1,b0,c0,a0],0x1020000700001010039b002ea00100000),
([d8,g7,c6,d1,b0,c0,a0],0x10201b80002ca00001b86d06d01020000001b801b801b801b8),
([c8,f2,c6,d1,b0,c0,a0],0x102d0000000061ed03e04f002bc0219f0002d06039f3068a068a),
([c8,d5,c6,g0,b0,c0,a0],0x100019a0000003030002bc19f060000303039a039a),
([c8,d5,c6,i5,b0,c0,a0],0x100019a0000002929d029d00000000002eb0),
([c5,c7,a0l,f9,b0,c0,a0],0x10000000001000000000000),
([c5,c7,g8,f9,b0,c0,a0],0x10000000001000000000000),
([c8,c7,d6,d1,i0,c0,a0],0x1018001001ee1000001800302902900010101069e069e),
([c8,c7,d6,i0,b0,c0,a0],0x1000189100100000003029000000002d9),
([n8,c7,c6,b0,m6,c0,a0],0x102d002d0000000002d00002002000),
([c5,a04,c6,b0,m6,c0,a0],0x102002000000000200001b8001b8000),
([C1,c7,c6,b0,i3,c0,a0],0x100203a000000029e003a000000000),
([c8,c5,d0,c9,n9,d2,a0],0x1002e1b000390000002e0003903901b0202e03903902e),
([c8,c5,d0,c9,z0,c0,a0],0x101b5000029029000290060002902901b050302902906),
([c8,c5,d0,c9,k9,c0,a0],0x101b06000290290290002901b0002901e01b01903038c038c038c),
([c8,c5,c7,c9,k9,c0,a0],0x101b000029029029038c02902901b0002901e01b0101038c038c038c),
([e0,c5,d0,c9,n9,c0,a0],0x101b01b0003800000019b00038038000038038019b),
([c5,q1,c6,b0,n9,c0,a0],0x100000000003800000000000),
([c8,d5,c6,b0,k9,c0,a0],0x100000000030300002bc000030304ff04ff),
([c8,d5,c6,b0,d2,h9,a0],0x1000040029d000019000400000000),
([c8,d5,c6,b0,h9,c0,a0],0x1000001ac000001900000000000),
([c5,c7,l9,b0,d2,c0,a0],0x101000203ea1020010100040400020003ea00),
([c5,c7,w5,b0,d2,c0,a0],0x1000020000002da00000000000),
([c5,d0,g8,b0,d2,c0,a0],0x10000201d800000200000001d80000),
([d8,c7,g8,b0,d2,c0,a0],0x101d800020029e0000200000001d801d8001d801d8),
([c8,c7,f3,b0,d2,c0,a0],0x100001c01c01c05802bd0219e0001a5c03e00001a0228e01c068c068c),
([c8,c7,d6,b0,g4,c0,a0],0x1000007e101002bd19e01a00019019000019019002ec02ec),
([c8,c7,d6,b0,i6,c0,a0],0x1000007e101000000391ee01ee000000002d9),
([n7,c7,c6,b0,c0,m7,a0],0x1003f001c01c000001c0003f0002020000),
([c5,c7,a05,b0,c0,m7,a0],0x1001d8002020000020001d80001d801d80000),
([B7,c7,c6,b0,c0,i4,a0],0x10200002f000002f0002ca00000000),
([c8,c5,d0,c9,b0,z3,a0],0x1004950003900039039001a00039039049020503903901a),
([c8,c5,d0,c9,b0,l0,a0],0x101a04900390000390390390490001e03904901903048c048c048c),
([c8,c5,d0,c9,d1,o5,a0],0x103c49000002900029003c0002902904903c0302902903c),
([e0,c5,d0,c9,b0,o5,a0],0x1049049000000038001b900038038001b90703803801b9),
([c8,c5,d0,c6,b0,l0,a0],0x100000048c000000001e0000048c00),
([c5,c7,q2,b0,c0,o5,a0],0x10000000000700000000000),
([c8,c7,d6,b0,c0,l0,a0],0x100000010002bd000190190000190190058b058b),
([c8,d5,c9,b0,c0,a0,k3],0x1001901b0301b00000061b01b00001b01b01903007df),
([c8,d5,c9,b0,c0,a0,n0],0x100190029d01b0000002b601b00001ff02b02b02b001ff),
([c5,j6,c6,b0,c0,a0,k3],0x1000010000001000000000001a9),
([c5,f5,c6,b0,c0,a0,k3],0x1000010000006d0700000000002dd),
([d7,d5,c6,b0,c0,a0,k3],0x10000300000030600000000001a9),
([d3,d5,c6,b0,c0,a0,k3],0x10000001ac0000190006f000000006f),
([c5,c7,j0,b0,c0,a0,k4],0x100000000002fb00000000007a0),
([c5,c7,f6,b0,c0,a0,k4],0x100000000002fb000000000038e0),
([c8,d0,d6,b0,c0,a0,k4],0x1001905c0305c0065c05c000000005c05c0190307e90),
([d7,c7,d6,b0,c0,a0,k4],0x1002c002c02c0189018902c007a01d2c0030003be03be03be007a01),
([d3,c7,d6,b0,c0,a0,k4],0x100190028028003b280280001f2800190003be03be003be07a01),
([c8,d0,d6,b0,c0,a0,n4],0x1001ee05c030004a605c000000004a04a04a04a04a0),
([c5,g7,c6,d1,c0,a0,n5],0x1000000000000000001b80000),
([c5,c7,g8,b0,d2,a0,n6],0x1000010100000100000001d80000),
([c8,c7,c6,e5,b0,m6,d2,c0],0x1000000000001ce0000019f000000000000),
([c8,c7,e4,c6,d1,b0,c0,m7],0x100000000019e0000000001cd0000000000),
([c8,c5,d9,f7,c6,d4,b0,a0],0x10000000000000000000000000000),
([c8,c7,f7,c6,e5,d4,b0,a0],0x10000000000000000000000000000),
([c8,c5,c7,f7,c9,d1,c0,a0],0x1040000004002000000600000290000007900),
([c8,c5,g5,f7,c9,b0,c0,a0],0x1000000000028a000000000000000000),
([c8,c5,d9,f7,c9,b0,c0,a0],0x100000000003d000000000000000000),
([c8,c5,e8,f7,c6,d1,c0,a0],0x1040000004000000000000000000000),
([c8,c5,g5,f7,c6,b0,c0,a0],0x10000000000000000000000000000),
([c5,c7,k7,c9,c6,b0,c0,a0],0x10000000000000003d0000000000000),
([c5,d0,c7,c6,k8,b0,c0,a0],0x100000000000000000003d0100000000),
([c8,c5,d9,c7,f8,d4,c0,a0],0x10000000000000000000000000000),
([c8,c7,e4,c6,f8,d4,c0,a0],0x10000000000000000000000000000),
([c8,c5,g6,d0,f8,b0,c0,a0],0x100000000006f0000000000000070000),
([c8,c5,d9,d0,f8,b0,c0,a0],0x100000000006b000000000000000000),
([c8,c5,g6,c7,f8,b0,c0,a0],0x10000000000000000000000000000),
([c8,c5,c7,e3,f8,b0,d2,a0],0x1001800180000000000000000000070000),
([c8,c5,d0,c6,f8,b0,d2,a0],0x10018001802000002e000000000390000070000),
([c8,c7,e4,e3,f8,b0,c0,a0],0x10000000000000000000000000000),
([c8,c7,f7,c6,f8,b0,c0,a0],0x1000000000000006f00000000000000),
([c8,d0,d5,c6,f8,b0,c0,a0],0x10000000000000000000000000000),
([c8,d0,e4,c6,f8,b0,c0,a0],0x10000000000000000000000000000),
([c8,c7,f7,c9,d6,b0,c0,a0],0x1000000000000000000000000000780),
([c8,c7,f7,c9,e5,b0,c0,a0],0x10000000000000000000000000000),
([c8,e8,f7,c6,e5,b0,c0,a0],0x10000000000000000000000000000),
([c8,d0,d5,c6,L1,b0,c0,a0],0x10000000000000000000000000000),
([c8,c7,c9,d6,L3,b0,c0,a0],0x1000000000000000000000000078000),
([c8,c5,d0,c6,J2,b0,d2,a0],0x1001801f900000002e00000000000000007ec00),
([d3,c5,d0,c6,g0,b0,c0,a0],0x100019a0000001901f000000000000000000),
([c5,c7,l8,c6,d1,b0,c0,a0],0x1040000700000000000000000000000),
([c5,c7,k7,c6,d1,b0,c0,a0],0x1040000700000000000000000000000),
([c5,l8,g7,c6,d1,b0,c0,a0],0x10400007000000000000001000000000),
([c5,c7,q5,c6,d1,b0,c0,a0],0x10400003980000190000000000000000000),
([c8,c5,d5,c6,g0,b0,c0,a0],0x10000000001e00000000019a19f0000001a9000039a),
([c8,c5,e4,c6,g0,b0,c0,a0],0x10000000007b00000000019a0000002bf0000),
([d3,d0,d5,c6,d1,b0,c0,a0],0x1040000000019004f00000000000000000),
([d3,c7,d5,c6,d1,b0,c0,a0],0x100000000019004f00000000000000000),
([c8,d9,e4,e5,d4,b0,c0,a0],0x10000000000000000000000000000),
([c8,d9,e4,e5,d1,b0,c0,a0],0x100000000048906f02ba00000005e0000000000),
([c8,c5,c7,c9,d1,I7,c0,a0],0x104000039c02900000003c000000000000007f80),
([d3,c5,d0,c6,b0,k9,c0,a0],0x10000000001f019000000000000000002ea0),
([c8,c5,d5,c6,b0,k9,c0,a0],0x100000000001e000000000000000002ea04ff),
([c8,c5,e4,c6,b0,k9,c0,a0],0x100000000001e000000000000000002ea0),
([d7,c5,c7,c9,b0,g4,c0,a0],0x1000007e0000000301d000000000028f00000),
([c5,c7,c6,l9,b0,d2,c0,a0],0x100001800000000101000000000000000),
([c5,c7,c6,k8,b0,d2,c0,a0],0x10000180000000010000000000000000),
([c5,c7,c6,q6,b0,d2,c0,a0],0x10000180000000000000300000000000),
([c5,c7,l9,g8,b0,d2,c0,a0],0x10000180000106ab0000000000000000000),
([c8,c5,c7,d6,b0,g4,c0,a0],0x10000000000001e000007e19e0000007a000002ec),
([d7,c7,c9,d6,b0,d2,c0,a0],0x100001800058000002c00000300000000000),
([d7,c7,c6,d6,b0,d2,c0,a0],0x1000000058000002c00000300000000000),
([c8,d9,e4,e5,b0,d2,c0,a0],0x100000002b900000488028a00005e00000000000),
([c8,c5,c7,e5,b0,g4,c0,a0],0x10000000000005e000007e0000002f800000),
([d7,c5,c7,c9,b0,c0,l0,a0],0x10002c0000000001d0300000000000003fe00),
([c8,c5,c7,d6,b0,c0,l0,a0],0x100000000000001e00000000000000058b),
([c8,c5,c7,e5,b0,c0,l0,a0],0x100000000000001e000000000000000),
([c8,c5,c7,c9,y3,c0,r9,a0],0x10000029039c00000000000000000007007ef0),
([c8,c5,d0,c6,b0,y5,s0,a0],0x107000001f9000000000000000000007eb00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D6 : List StD := ([
([h7,c5,d0,c9,d1,d2],0x1070000000030303a80030302),
([d7,c5,d0,c9,d1,d2],0x102e0000000030303a801ab01ab0302e),
([h8,c5,d0,c9,d1,d2],0x100000000019019003a801901902),
([d3,c5,d0,c9,d1,d2],0x10000000001901903a803a801901ab03c),
([c8,d8,d0,c9,d1,d2],0x100490001b00002e4902e1b020304901b02e),
([e0,c5,d0,c9,d1,d2],0x10000000004901b03a803a804901b03),
([c8,c5,z4,c9,d1,d2],0x100000000019d00101019d019d03c),
([c8,d0,d5,c9,d1,d2],0x100000019d01903019d00190305ef05ef019d),
([c8,d0,i7,c9,d1,c0],0x1007c900001e00301b01e0190303ba03ba03ba),
([c8,c7,i7,c9,d1,c0],0x10000007f03ba0301b07f0190303ba03ba01b),
([c8,c5,d0,z5,d1,d2],0x1000000000000000),
([c8,d0,c9,d6,d1,d2],0x100001903000019d019d0190307cb019d019d),
([c8,d0,c9,i8,b0,d2],0x1000019001e003ee01e03ee0190303ef03ef03ef),
([c8,d0,c6,i8,b0,d2],0x100001903ef01e0001e03ee0190303ef03ee03ee),
([q7,c7,c6,d4,d1,d2],0x100029f000000000000),
([c5,g7,c6,d4,d1,d2],0x10001000000000000),
([c5,l8,c6,d1,b0,d2],0x102070001800000000004),
([c5,w4,c6,d1,b0,d2],0x1020700010000000000),
([c8,f2,c6,d1,b0,d2],0x102e00002e1ed0004000202e0305ea05ea),
([c5,c7,g8,d4,d1,d2],0x10001000000000000),
([c5,d0,g8,d1,b0,d2],0x10201d80001800000000004),
([c8,c5,d0,c9,z0,d2],0x100000000019d019d0203019d019d02e),
([c5,g7,c9,d1,d2,c0],0x10020706d00040000000180),
([c5,c7,l9,d1,d2,c0],0x100203ea0100040000000180),
([c5,c7,w5,d1,d2,c0],0x10020000000000000),
([c8,c7,f3,d1,d2,c0],0x1003c00180003c5c00003c020205eb05eb),
([c8,c5,d0,c9,d1,z3],0x100000000019d019d0203019d019d03c),
([c5,w1,d0,c9,b0,a0],0x10300005de0000300003030),
([B6,d0,d5,c6,b0,a0],0x100029c04f029c0000000000),
([w1,d0,d5,c6,b0,a0],0x10003000000000000),
([d0,d5,a0r,c6,b0,a0],0x10004040004f040001a90404a00),
([d0,d5,a0y,c6,b0,a0],0x10003000000000000),
([d0,f7,K3,c6,b0,a0],0x10004004004029d0006f0404a00),
([c5,w0,d0,c9,c0,a0],0x103005dd00000048030003030),
([C0,c7,c9,d6,c0,a0],0x1005803ec000003ec0000000),
([w0,c7,c9,d6,c0,a0],0x10038a004af04af00030000000),
([c7,c9,d6,a0v,c0,a0],0x100180058018007a0180000180002b),
([c7,c9,d6,a0z,c0,a0],0x10038a0038a00038a038a000030002b),
([c7,c9,f8,J9,c0,a0],0x10001801801ee007a0180000180002b),
([c8,f2,c9,b0,d2,a0],0x1002e1b0001ed0000001b0202e05e905e9),
([c5,l8,c9,d1,c0,a0],0x10200720020700000205f800180),
([c5,w4,c9,d1,c0,a0],0x10200700107003bb038c00100010),
([d8,g7,c9,d1,c0,a0],0x102002ca06d0001020000001b86d01b8),
([c8,d5,c9,b0,h9,a0],0x1001b000001b0002b02b02b02b01ff01ff),
([c8,f2,c9,d1,c0,a0],0x103c1b0001b03c01b01e00001b03c0305e805e8),
([c8,d5,L2,g0,c0,a0],0x101b0290029029001b0002901b0190305ed05ed),
([c8,d5,z2,i5,c0,a0],0x10029000001b0002b02b02b02b01ff01ff),
([c8,d5,c9,g0,c0,a0],0x101b00002902901b0002901b0190305ec05ec),
([c8,d5,c9,i5,c0,a0],0x10000001ff01b0002b02b02b02b01ff01ff),
([e0,f2,c9,b0,c0,a0],0x101b01b0001b900000001b9019b01ed03),
([q1,d5,c9,b0,c0,a0],0x101b01b00038001b00038002c80300),
([j1,d5,c9,b0,c0,a0],0x1001b000001b000002c8029d00),
([c7,u7,c9,b0,c0,a0],0x10002af000000001ff02c802af06b0),
([d7,f2,c6,b0,d2,a0],0x1002e00002e0000000004),
([h8,f2,c6,b0,d2,a0],0x100205cf000200400000004),
([q5,d5,c6,b0,d2,a0],0x1004029d000190040000000),
([c5,g7,c6,d1,j4,a0],0x1000000000001b80000),
([c5,g7,k5,d1,c0,a0],0x1000000000000000),
([c5,a0A,c6,d1,c0,a0],0x1000000000001b80000),
([c5,w4,c6,g0,c0,a0],0x100000010000000001a9),
([c5,j6,c6,g0,c0,a0],0x100000010000000001a9),
([c5,g7,c6,g0,c0,a0],0x10000006d0000000002bf),
([c5,f5,c6,g0,c0,a0],0x10000006d0000000002bf),
([c5,j6,l6,b0,c0,a0],0x10000001d0000000003d),
([c5,f5,l6,b0,c0,a0],0x10000001d00000000039e),
([D1,d5,c6,g0,c0,a0],0x100000030000000001a9),
([d7,d5,c6,g0,c0,a0],0x100000030000000001a9),
([d3,d5,c6,g0,c0,a0],0x100019a00019006f00000006f),
([d7,d5,l6,b0,c0,a0],0x10000001d0000000003d),
([d3,d5,l6,b0,c0,a0],0x10001ca0001f003d00000003d),
([C9,d5,c6,b0,c0,a0],0x10000003000000000),
([s3,d5,c6,b0,c0,a0],0x100000029d000000000),
([j6,f2,c6,b0,c0,a0],0x10000001bd00000000039f),
([f5,f2,c6,b0,c0,a0],0x10000004ea000000000),
([c5,a0o,c6,b0,c0,a0],0x102000005d90000007ba000),
([e8,u7,c6,b0,c0,a0],0x10000002af000000000),
([c7,u9,c6,b0,c0,a0],0x1000000000000000),
([c7,a0p,c6,b0,c0,a0],0x10002af0002af000000000),
([f2,a0q,c6,b0,c0,a0],0x104000001bd07bb0401e800001bd00),
([f2,a0w,c6,b0,c0,a0],0x100000030003000000),
([c5,d0,l9,b0,d2,a0],0x1002020000002002003ea004),
([c5,d0,w5,b0,d2,a0],0x100200002f9000000000),
([c5,c7,w5,b0,g4,a0],0x100000028f000000007a0),
([c5,c7,j0,b0,g4,a0],0x100000028f000000007a0),
([c5,l7,j0,b0,c0,a0],0x10000003a9000000006b0),
([d8,d0,g8,b0,d2,a0],0x1002029e0002000000001d801d8),
([c5,c7,g8,j5,d2,a0],0x100100001000001d80000),
([c5,c7,a0B,b0,d2,a0],0x100100001000001d80000),
([c5,k6,g8,b0,d2,a0],0x100100001000000000),
([d0,d5,g8,b0,d2,a0],0x1004029d00040040000000),
([c5,c7,g8,b0,g4,a0],0x100000028f000000002f80),
([c5,c7,f6,b0,g4,a0],0x100000028f000000002f80),
([c5,l7,f6,b0,c0,a0],0x10000003a9000000003ed0),
([f2,c6,j7,b0,c0,a0],0x10000001e80003eb000000),
([g6,d5,f6,b0,c0,a0],0x100029b000004a001ae00000),
([f2,c6,j2,b0,c0,a0],0x100000030001ed000000),
([c8,d0,f3,b0,d2,a0],0x1002e5c001e0005c05c02e005c0202e07c805c),
([c8,L4,d6,b0,g4,a0],0x103905c005c00039003903905c0190307cd039),
([c8,d0,d6,b0,g4,a0],0x1005c005c00003903903905c0190307ca039),
([d7,c7,d6,b0,g4,a0],0x1002c07e02c007a00300038b038b007a01),
([D2,c7,d6,b0,g4,a0],0x10028002800001900038b0038b07a01),
([d3,c7,d6,b0,g4,a0],0x10028002800001900038b038b038b07a01),
([c8,z1,d6,b0,i6,a0],0x10390005c0000004a04a04a04a03f803f8),
([c8,d0,d6,b0,i6,a0],0x100005c00004a004a04a04a04a04a039),
([c8,d0,f3,d1,c0,a0],0x103c5c000000005c005c03c0307bf05c),
([h7,c7,f3,d1,c0,a0],0x102005d80001800300004eb001801),
([d3,c7,f3,d1,c0,a0],0x103c00000003c0004eb004eb01801),
([c8,d0,d6,i0,c0,a0],0x105c0005c0000004a04a04a04a04a029),
([e0,d0,f3,b0,c0,a0],0x105c05c000000019b0001b9019b0305c),
([d7,l7,d6,b0,c0,a0],0x1002c01af02c006b001d0004ac04ac006b01d),
([d3,l7,d6,b0,c0,a0],0x10028002800001f0004ac004ac06b01f),
([g5,f5,d6,b0,c0,a0],0x1006d01ad06d002b06d0002b06d01d000),
([c7,j8,f3,b0,c0,a0],0x100100000101be05db0004ad000),
([c7,j1,f3,b0,c0,a0],0x1005c000001be01901b8005c05c000),
([g7,c9,d6,d1,c0,a0],0x1018001ee06d001806d06d01000180006d),
([c7,q6,d6,d1,c0,a0],0x1018001ee02c001800100003000),
([c7,D0,d6,b0,c0,a0],0x10280280028000007be00019000),
([c7,j0,f3,b0,c0,a0],0x10028000002801be028e028e002b8000),
([d0,q2,d6,b0,c0,a0],0x1049049004900001902c90000380380),
([c7,s4,d6,b0,c0,a0],0x1028000280000010001ee000),
([c7,f6,f3,b0,c0,a0],0x10028000002801be028e0004ae000),
([d0,j2,d6,b0,c0,a0],0x10490004900001ee02c9000000),
([c7,e3,u8,b0,c0,a0],0x10100010001ee005dc0001dd0001ae),
([c7,c6,v0,b0,c0,a0],0x100000000103b9000000),
([d0,c6,u8,b0,c0,a0],0x10001dd00004a01dd02c90000003d),
([c7,c6,a0t,b0,c0,a0],0x100101fc000001dd028e01fc001dd000),
([c5,c7,a0s,b0,c0,a0],0x10020000007bc000005db00),
([c7,f3,a0u,b0,c0,a0],0x10018007bd01be018002b800002b8000),
([c7,f3,a0x,b0,c0,a0],0x1001bf001be0190101bf000003000),
([c8,d0,L9,b0,c0,a0],0x105c05c000005c003e03e05c0190304b804b8),
([c8,c7,L9,b0,c0,a0],0x1005c000005c04b803e03e05c0190304b803e),
([c8,c9,M0,b0,c0,a0],0x101ed01ed000005c03e003e01ed0190304b904b9),
([c8,c6,M0,b0,c0,a0],0x101ed0000005c03e04b903e01ed0190304b903e),
([c8,f3,z8,b0,c0,a0],0x1007b000200000000004ec),
([c8,f2,z6,b0,c0,a0],0x105e0000020000000005df),
([c5,q1,c9,n9,c0,a0],0x101b01b000380000005d9000380),
([c8,d5,c9,k9,c0,a0],0x101b00002902901b0002901b0190305ee05ee),
([c5,d0,q2,b0,o5,a0],0x10000007000000000),
([c8,d0,d6,b0,l0,a0],0x1004900490000390390390490190307cc039),
([c8,c7,f7,c6,f8,d4,a0],0x10000000006f000000000000),
([c8,d9,f7,e5,d4,b0,a0],0x1000000000000000000000),
([c5,c7,l8,c9,d1,c0,a0],0x104007000000000000000000),
([c5,c7,k7,c9,d1,c0,a0],0x104007000000000000000000),
([c5,l8,g7,c9,d1,c0,a0],0x1040070000000000100000000),
([c5,g5,k7,c9,b0,c0,a0],0x100000000006b00000000006b0),
([c5,d9,k7,c9,b0,c0,a0],0x100000000003d00000000000),
([c5,d0,L5,c6,b0,c0,a0],0x10000000040001a90000000000),
([d0,d5,L5,c6,b0,c0,a0],0x1000000004000000001a9000040),
([d0,d5,L8,c6,b0,c0,a0],0x100000000004a0000006f000040),
([c5,g6,d0,k8,b0,c0,a0],0x1000700000003d0000000003d00),
([c5,d9,d0,k8,b0,c0,a0],0x100000000003d00000000000),
([c5,d0,c6,l9,b0,d2,a0],0x100180000000000000000000),
([c5,d0,c6,k8,b0,d2,a0],0x100180000000000000000000),
([d0,d5,c6,k8,b0,c0,a0],0x10001dd000000000000000000),
([c5,d0,l9,g8,b0,d2,a0],0x100180000000000000000000),
([c8,d9,e4,f8,d4,c0,a0],0x1000000000000000000000),
([c8,d9,f7,f8,b0,c0,a0],0x100000000006f00000000000),
([c8,g6,d5,f8,b0,c0,a0],0x10000000000000000001ae000),
([c8,g6,e4,f8,b0,c0,a0],0x1000000000000000000000),
([c8,g5,f7,d6,b0,c0,a0],0x1000000000000000002b0000),
([c7,k7,c9,d6,b0,c0,a0],0x10002af000000000000000000),
([c8,g5,f7,e5,b0,c0,a0],0x1000000000000000000000),
([c7,c9,d6,L6,b0,c0,a0],0x10000001000007a00018000002b00),
([c5,c7,c9,L7,b0,c0,a0],0x10000001807a00000000000000),
([c7,c9,d6,L7,b0,c0,a0],0x100000018000007a000180000000),
([c8,g6,d5,L1,b0,c0,a0],0x10000000000000000001ae000),
([c8,g5,d6,L3,b0,c0,a0],0x1000000000000000002b0000),
([d3,d5,c6,g0,b0,c0,a0],0x100019a0000001901f00000000000),
([c7,s6,c6,d1,b0,c0,a0],0x10000029b0000000000000000),
([c7,u7,c6,d1,b0,c0,a0],0x1000005da0000000000000000),
([l8,s6,c6,d1,b0,c0,a0],0x104000029b0000000000000000),
([g7,s6,c6,d1,b0,c0,a0],0x10000029b0000000000000000),
([c5,l8,c6,b0,k9,c0,a0],0x100070000003d000000000000),
([d3,d5,c6,b0,k9,c0,a0],0x10000000001f01900000000000),
([d7,c7,d6,b0,g4,c0,a0],0x1000007e0000000301d000038b0000),
([c7,c6,s7,b0,d2,c0,a0],0x10000001ad0000001000000000),
([c7,c6,u8,b0,d2,c0,a0],0x10000001fc0000001000000000),
([c7,l9,s7,b0,d2,c0,a0],0x1000018001ad0000001000000000),
([c7,g8,s7,b0,d2,c0,a0],0x10000001ad0000001000000000),
([c5,c7,l9,b0,c0,l0,a0],0x100010000000006b000000000),
([d7,c7,d6,b0,c0,l0,a0],0x10002c0000000001d0300000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D5 : List StD := ([
([c5,l8,c9,d1,d2],0x107000000001804),
([c5,w4,c9,d1,d2],0x1070000000010),
([c8,f2,c9,d1,d2],0x1001ed0000020305ce05ce),
([c5,d0,l9,d1,d2],0x103ea000000001804),
([c5,d0,w5,d1,d2],0x10000000000),
([c8,d0,f3,d1,d2],0x1000005c0020307b905c),
([f2,a0C,c6,b0,a0],0x10005cc0400005cc00),
([f2,a0E,c6,b0,a0],0x100030000000),
([c7,f3,a0D,c0,a0],0x100180005cd0005cd00),
([c7,f3,a0F,c0,a0],0x10038a000000300),
([f2,g8,b0,d2,a0],0x100205cf000200400),
([g7,f3,d1,c0,a0],0x102005d80001800200),
([c7,u9,c6,d1,b0,c0],0x1000002ee0000000000),
([l8,u9,c6,d1,b0,c0],0x1000002ee0000000000),
([g7,u9,c6,d1,b0,c0],0x1000002ee0000000000),
([c7,c6,v0,b0,d2,c0],0x10000000100002ef0000),
([c7,l9,v0,b0,d2,c0],0x10000000100002ef0000),
([c7,g8,v0,b0,d2,c0],0x10000000100002ef0000),
([d0,f7,L8,c6,b0,a0],0x1000000000006f0000),
([c8,d9,f7,f8,d4,a0],0x10000006f000000000),
([c7,c9,f8,L6,c0,a0],0x100000007a00000000),
([c7,s6,c9,d1,c0,a0],0x100029b00002ee00000000),
([c7,u7,c9,d1,c0,a0],0x100029b00002ee00000000),
([l8,s6,c9,d1,c0,a0],0x1040029b00002ee0000004e900),
([g7,s6,c9,d1,c0,a0],0x100029b00002ee00000000),
([c7,u9,c9,b0,c0,a0],0x1002ee000000007a00000),
([g6,d5,k8,b0,c0,a0],0x100029b00000001ae00000),
([g5,k7,d6,b0,c0,a0],0x10001ad00000002b00000),
([d0,c6,s7,b0,d2,a0],0x10001ad02ef00000000000),
([d0,c6,u8,b0,d2,a0],0x10001ad02ef00000000000),
([d0,l9,s7,b0,d2,a0],0x1001801ad02ef00004e80000000),
([d0,g8,s7,b0,d2,a0],0x10001ad02ef00000000000),
([d0,c6,v0,b0,c0,a0],0x102ef00000000000001a90),
([c5,l8,c9,k9,c0,a0],0x100070000000000004e9),
([s6,c6,b0,k9,c0,a0],0x10000000003d04e900000),
([c5,d0,l9,b0,l0,a0],0x1000000000000004e80),
([c7,s7,b0,c0,l0,a0],0x100010000000006b04e800)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D4 : List StD := ([
([u9,c6,b0,k9,c0],0x1000003d02ee0000),
([c7,v0,b0,c0,l0],0x1010000006b02ef00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN false b15_T 3 b15_D3 := by intro s h; cases h
theorem b15_C4x0:lv false b15_T b15_t 3 b15_D3 b15_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN false b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 24 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_C5x0:lv false b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
theorem b15_C5x1:lv false b15_T b15_t 4 b15_D4 b15_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN false b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  · exact b15_C5x1
  ))
theorem b15_C6x0:lv false b15_T b15_t 5 b15_D5 b15_D6 0:=lF (by decide +kernel)
theorem b15_C6x1:lv false b15_T b15_t 5 b15_D5 b15_D6 1:=lF (by decide +kernel)
theorem b15_C6x2:lv false b15_T b15_t 5 b15_D5 b15_D6 2:=lF (by decide +kernel)
theorem b15_C6x3:lv false b15_T b15_t 5 b15_D5 b15_D6 3:=lF (by decide +kernel)
theorem b15_C6x4:lv false b15_T b15_t 5 b15_D5 b15_D6 4:=lF (by decide +kernel)
theorem b15_C6x5:lv false b15_T b15_t 5 b15_D5 b15_D6 5:=lF (by decide +kernel)
theorem b15_C6x6:lv false b15_T b15_t 5 b15_D5 b15_D6 6:=lF (by decide +kernel)
theorem b15_C6x7:lv false b15_T b15_t 5 b15_D5 b15_D6 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN false b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 24 b15_D6 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  · exact b15_C6x1
  · exact b15_C6x2
  · exact b15_C6x3
  · exact b15_C6x4
  · exact b15_C6x5
  · exact b15_C6x6
  · exact b15_C6x7
  ))
theorem b15_C7x0:lv false b15_T b15_t 6 b15_D6 b15_D7 0:=lF (by decide +kernel)
theorem b15_C7x1:lv false b15_T b15_t 6 b15_D6 b15_D7 1:=lF (by decide +kernel)
theorem b15_C7x2:lv false b15_T b15_t 6 b15_D6 b15_D7 2:=lF (by decide +kernel)
theorem b15_C7x3:lv false b15_T b15_t 6 b15_D6 b15_D7 3:=lF (by decide +kernel)
theorem b15_C7x4:lv false b15_T b15_t 6 b15_D6 b15_D7 4:=lF (by decide +kernel)
theorem b15_C7x5:lv false b15_T b15_t 6 b15_D6 b15_D7 5:=lF (by decide +kernel)
theorem b15_C7x6:lv false b15_T b15_t 6 b15_D6 b15_D7 6:=lF (by decide +kernel)
theorem b15_C7x7:lv false b15_T b15_t 6 b15_D6 b15_D7 7:=lF (by decide +kernel)
theorem b15_C7x8:lv false b15_T b15_t 6 b15_D6 b15_D7 8:=lF (by decide +kernel)
theorem b15_C7x9:lv false b15_T b15_t 6 b15_D6 b15_D7 9:=lF (by decide +kernel)
theorem b15_C7x10:lv false b15_T b15_t 6 b15_D6 b15_D7 10:=lF (by decide +kernel)
theorem b15_C7x11:lv false b15_T b15_t 6 b15_D6 b15_D7 11:=lF (by decide +kernel)
theorem b15_C7x12:lv false b15_T b15_t 6 b15_D6 b15_D7 12:=lF (by decide +kernel)
theorem b15_C7x13:lv false b15_T b15_t 6 b15_D6 b15_D7 13:=lF (by decide +kernel)
theorem b15_C7x14:lv false b15_T b15_t 6 b15_D6 b15_D7 14:=lF (by decide +kernel)
theorem b15_C7x15:lv false b15_T b15_t 6 b15_D6 b15_D7 15:=lF (by decide +kernel)
theorem b15_C7x16:lv false b15_T b15_t 6 b15_D6 b15_D7 16:=lF (by decide +kernel)
theorem b15_C7x17:lv false b15_T b15_t 6 b15_D6 b15_D7 17:=lF (by decide +kernel)
theorem b15_C7x18:lv false b15_T b15_t 6 b15_D6 b15_D7 18:=lF (by decide +kernel)
theorem b15_C7x19:lv false b15_T b15_t 6 b15_D6 b15_D7 19:=lF (by decide +kernel)
theorem b15_C7x20:lv false b15_T b15_t 6 b15_D6 b15_D7 20:=lF (by decide +kernel)
theorem b15_C7x21:lv false b15_T b15_t 6 b15_D6 b15_D7 21:=lF (by decide +kernel)
theorem b15_C7x22:lv false b15_T b15_t 6 b15_D6 b15_D7 22:=lF (by decide +kernel)
theorem b15_C7x23:lv false b15_T b15_t 6 b15_D6 b15_D7 23:=lF (by decide +kernel)
theorem b15_C7x24:lv false b15_T b15_t 6 b15_D6 b15_D7 24:=lF (by decide +kernel)
theorem b15_C7x25:lv false b15_T b15_t 6 b15_D6 b15_D7 25:=lF (by decide +kernel)
theorem b15_C7x26:lv false b15_T b15_t 6 b15_D6 b15_D7 26:=lF (by decide +kernel)
theorem b15_C7x27:lv false b15_T b15_t 6 b15_D6 b15_D7 27:=lF (by decide +kernel)
theorem b15_C7x28:lv false b15_T b15_t 6 b15_D6 b15_D7 28:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I7 : LevelN false b15_T 7 b15_D7 := levelStep b15_B b15_W b15_I6 (chunks 24 b15_D7 29 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C7x0
  · exact b15_C7x1
  · exact b15_C7x2
  · exact b15_C7x3
  · exact b15_C7x4
  · exact b15_C7x5
  · exact b15_C7x6
  · exact b15_C7x7
  · exact b15_C7x8
  · exact b15_C7x9
  · exact b15_C7x10
  · exact b15_C7x11
  · exact b15_C7x12
  · exact b15_C7x13
  · exact b15_C7x14
  · exact b15_C7x15
  · exact b15_C7x16
  · exact b15_C7x17
  · exact b15_C7x18
  · exact b15_C7x19
  · exact b15_C7x20
  · exact b15_C7x21
  · exact b15_C7x22
  · exact b15_C7x23
  · exact b15_C7x24
  · exact b15_C7x25
  · exact b15_C7x26
  · exact b15_C7x27
  · exact b15_C7x28
  ))
theorem b15_C8x0:lv false b15_T b15_t 7 b15_D7 b15_D8 0:=lF (by decide +kernel)
theorem b15_C8x1:lv false b15_T b15_t 7 b15_D7 b15_D8 1:=lF (by decide +kernel)
theorem b15_C8x2:lv false b15_T b15_t 7 b15_D7 b15_D8 2:=lF (by decide +kernel)
theorem b15_C8x3:lv false b15_T b15_t 7 b15_D7 b15_D8 3:=lF (by decide +kernel)
theorem b15_C8x4:lv false b15_T b15_t 7 b15_D7 b15_D8 4:=lF (by decide +kernel)
theorem b15_C8x5:lv false b15_T b15_t 7 b15_D7 b15_D8 5:=lF (by decide +kernel)
theorem b15_C8x6:lv false b15_T b15_t 7 b15_D7 b15_D8 6:=lF (by decide +kernel)
theorem b15_C8x7:lv false b15_T b15_t 7 b15_D7 b15_D8 7:=lF (by decide +kernel)
theorem b15_C8x8:lv false b15_T b15_t 7 b15_D7 b15_D8 8:=lF (by decide +kernel)
theorem b15_C8x9:lv false b15_T b15_t 7 b15_D7 b15_D8 9:=lF (by decide +kernel)
theorem b15_C8x10:lv false b15_T b15_t 7 b15_D7 b15_D8 10:=lF (by decide +kernel)
theorem b15_C8x11:lv false b15_T b15_t 7 b15_D7 b15_D8 11:=lF (by decide +kernel)
theorem b15_C8x12:lv false b15_T b15_t 7 b15_D7 b15_D8 12:=lF (by decide +kernel)
theorem b15_C8x13:lv false b15_T b15_t 7 b15_D7 b15_D8 13:=lF (by decide +kernel)
theorem b15_C8x14:lv false b15_T b15_t 7 b15_D7 b15_D8 14:=lF (by decide +kernel)
theorem b15_C8x15:lv false b15_T b15_t 7 b15_D7 b15_D8 15:=lF (by decide +kernel)
theorem b15_C8x16:lv false b15_T b15_t 7 b15_D7 b15_D8 16:=lF (by decide +kernel)
theorem b15_C8x17:lv false b15_T b15_t 7 b15_D7 b15_D8 17:=lF (by decide +kernel)
theorem b15_C8x18:lv false b15_T b15_t 7 b15_D7 b15_D8 18:=lF (by decide +kernel)
theorem b15_C8x19:lv false b15_T b15_t 7 b15_D7 b15_D8 19:=lF (by decide +kernel)
theorem b15_C8x20:lv false b15_T b15_t 7 b15_D7 b15_D8 20:=lF (by decide +kernel)
theorem b15_C8x21:lv false b15_T b15_t 7 b15_D7 b15_D8 21:=lF (by decide +kernel)
theorem b15_C8x22:lv false b15_T b15_t 7 b15_D7 b15_D8 22:=lF (by decide +kernel)
theorem b15_C8x23:lv false b15_T b15_t 7 b15_D7 b15_D8 23:=lF (by decide +kernel)
theorem b15_C8x24:lv false b15_T b15_t 7 b15_D7 b15_D8 24:=lF (by decide +kernel)
theorem b15_C8x25:lv false b15_T b15_t 7 b15_D7 b15_D8 25:=lF (by decide +kernel)
theorem b15_C8x26:lv false b15_T b15_t 7 b15_D7 b15_D8 26:=lF (by decide +kernel)
theorem b15_C8x27:lv false b15_T b15_t 7 b15_D7 b15_D8 27:=lF (by decide +kernel)
theorem b15_C8x28:lv false b15_T b15_t 7 b15_D7 b15_D8 28:=lF (by decide +kernel)
theorem b15_C8x29:lv false b15_T b15_t 7 b15_D7 b15_D8 29:=lF (by decide +kernel)
theorem b15_C8x30:lv false b15_T b15_t 7 b15_D7 b15_D8 30:=lF (by decide +kernel)
theorem b15_C8x31:lv false b15_T b15_t 7 b15_D7 b15_D8 31:=lF (by decide +kernel)
theorem b15_C8x32:lv false b15_T b15_t 7 b15_D7 b15_D8 32:=lF (by decide +kernel)
theorem b15_C8x33:lv false b15_T b15_t 7 b15_D7 b15_D8 33:=lF (by decide +kernel)
theorem b15_C8x34:lv false b15_T b15_t 7 b15_D7 b15_D8 34:=lF (by decide +kernel)
theorem b15_C8x35:lv false b15_T b15_t 7 b15_D7 b15_D8 35:=lF (by decide +kernel)
theorem b15_C8x36:lv false b15_T b15_t 7 b15_D7 b15_D8 36:=lF (by decide +kernel)
theorem b15_C8x37:lv false b15_T b15_t 7 b15_D7 b15_D8 37:=lF (by decide +kernel)
theorem b15_C8x38:lv false b15_T b15_t 7 b15_D7 b15_D8 38:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I8 : LevelN false b15_T 8 b15_D8 := levelStep b15_B b15_W b15_I7 (chunks 24 b15_D8 39 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C8x0
  · exact b15_C8x1
  · exact b15_C8x2
  · exact b15_C8x3
  · exact b15_C8x4
  · exact b15_C8x5
  · exact b15_C8x6
  · exact b15_C8x7
  · exact b15_C8x8
  · exact b15_C8x9
  · exact b15_C8x10
  · exact b15_C8x11
  · exact b15_C8x12
  · exact b15_C8x13
  · exact b15_C8x14
  · exact b15_C8x15
  · exact b15_C8x16
  · exact b15_C8x17
  · exact b15_C8x18
  · exact b15_C8x19
  · exact b15_C8x20
  · exact b15_C8x21
  · exact b15_C8x22
  · exact b15_C8x23
  · exact b15_C8x24
  · exact b15_C8x25
  · exact b15_C8x26
  · exact b15_C8x27
  · exact b15_C8x28
  · exact b15_C8x29
  · exact b15_C8x30
  · exact b15_C8x31
  · exact b15_C8x32
  · exact b15_C8x33
  · exact b15_C8x34
  · exact b15_C8x35
  · exact b15_C8x36
  · exact b15_C8x37
  · exact b15_C8x38
  ))
theorem b15_C9x0:lv false b15_T b15_t 8 b15_D8 b15_D9 0:=lF (by decide +kernel)
theorem b15_C9x1:lv false b15_T b15_t 8 b15_D8 b15_D9 1:=lF (by decide +kernel)
theorem b15_C9x2:lv false b15_T b15_t 8 b15_D8 b15_D9 2:=lF (by decide +kernel)
theorem b15_C9x3:lv false b15_T b15_t 8 b15_D8 b15_D9 3:=lF (by decide +kernel)
theorem b15_C9x4:lv false b15_T b15_t 8 b15_D8 b15_D9 4:=lF (by decide +kernel)
theorem b15_C9x5:lv false b15_T b15_t 8 b15_D8 b15_D9 5:=lF (by decide +kernel)
theorem b15_C9x6:lv false b15_T b15_t 8 b15_D8 b15_D9 6:=lF (by decide +kernel)
theorem b15_C9x7:lv false b15_T b15_t 8 b15_D8 b15_D9 7:=lF (by decide +kernel)
theorem b15_C9x8:lv false b15_T b15_t 8 b15_D8 b15_D9 8:=lF (by decide +kernel)
theorem b15_C9x9:lv false b15_T b15_t 8 b15_D8 b15_D9 9:=lF (by decide +kernel)
theorem b15_C9x10:lv false b15_T b15_t 8 b15_D8 b15_D9 10:=lF (by decide +kernel)
theorem b15_C9x11:lv false b15_T b15_t 8 b15_D8 b15_D9 11:=lF (by decide +kernel)
theorem b15_C9x12:lv false b15_T b15_t 8 b15_D8 b15_D9 12:=lF (by decide +kernel)
theorem b15_C9x13:lv false b15_T b15_t 8 b15_D8 b15_D9 13:=lF (by decide +kernel)
theorem b15_C9x14:lv false b15_T b15_t 8 b15_D8 b15_D9 14:=lF (by decide +kernel)
theorem b15_C9x15:lv false b15_T b15_t 8 b15_D8 b15_D9 15:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I9 : LevelN false b15_T 9 b15_D9 := levelStep b15_B b15_W b15_I8 (chunks 24 b15_D9 16 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C9x0
  · exact b15_C9x1
  · exact b15_C9x2
  · exact b15_C9x3
  · exact b15_C9x4
  · exact b15_C9x5
  · exact b15_C9x6
  · exact b15_C9x7
  · exact b15_C9x8
  · exact b15_C9x9
  · exact b15_C9x10
  · exact b15_C9x11
  · exact b15_C9x12
  · exact b15_C9x13
  · exact b15_C9x14
  · exact b15_C9x15
  ))
theorem b15_C10x0:lv false b15_T b15_t 9 b15_D9 b15_D10 0:=lF (by decide +kernel)
theorem b15_C10x1:lv false b15_T b15_t 9 b15_D9 b15_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I10 : LevelN false b15_T 10 b15_D10 := levelStep b15_B b15_W b15_I9 (chunks 24 b15_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C10x0
  · exact b15_C10x1
  ))
theorem b15_C11x0:lv false b15_T b15_t 10 b15_D10 b15_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I11 : LevelN false b15_T 11 b15_D11 := levelStep b15_B b15_W b15_I10 (chunks 24 b15_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C11x0
  ))
theorem b15_L : LowN false b15_R b15_T 12 := lowSearch b15_B b15_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b15_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b15_T
theorem graph_proper : proper graph := (baseOK_ok b15_B).prop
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
  have b := baseOK_ok b15_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b15_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b15_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340277113539103766012615654165071265792 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.and, [15, 17]⟩]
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
  exact excludes b15_L k (lt_of_le_of_lt (hk.trans le) small) run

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

end PEqualNP.Outside.V_meta_109474__k12

theorem PEqualNP.Outside.V_meta_109474__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113539103766012615654165071265792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113539103766012615654165071265792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109474__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109474__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109474__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109474__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
