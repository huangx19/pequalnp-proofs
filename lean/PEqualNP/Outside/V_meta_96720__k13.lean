import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96720__k13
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
  bif Nat.blt i 217 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 218 then (match t.seps[i-217]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 243 then (match t.kws[i-218]? with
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
  | i::l,c => bif Nat.blt i 217 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 218 then (match t.seps[i-217]? with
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
    cases h1 : Nat.blt i 217
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 218
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-217]? with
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
      cases h1 : Nat.blt i 217
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 218
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 243
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-218]? with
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
          cases hg : t.seps[i-217]? with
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
    (fun i _ ih c => bi (Nat.blt i 217)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 218)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 217))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 217)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 218)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 217))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 217 = i - 217 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-217]? <;> rfl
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
  bi (Nat.blt i 243) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 243
  · have g : ¬ i < 243 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 217 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 218 = false := by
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
def c6:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def y6:=oA c6 a0
def y7:=oO c6 a0
def E4:=oD c6 a0
def E3:=oD a0 c6
def e4:=oA c5 a0
def i6:=oO c5 a0
def E6:=oD c5 a0
def E5:=oD a0 c5
def d5:=oA c5 c6
def h8:=oO c5 c6
def i8:=oD c5 c6
def i7:=oD c6 c5
def e7:=oA c0 a0
def k2:=oO c0 a0
def y3:=oD c0 a0
def E7:=oD a0 c0
def k6:=oA c0 c6
def m5:=oO c0 c6
def p3:=oD c0 c6
def e9:=oD c6 c0
def d0:=oA c0 c5
def i9:=oO c0 c5
def p4:=oD c0 c5
def f2:=oD c5 c0
def f4:=oA b0 a0
def e5:=oO b0 a0
def y4:=oD b0 a0
def E8:=oD a0 b0
def d9:=oA b0 c6
def Q0:=oO b0 c6
def n6:=oD b0 c6
def l9:=oD c6 b0
def d1:=oA b0 c5
def f5:=oO b0 c5
def h9:=oD b0 c5
def k3:=oD c5 b0
def d8:=oA b0 c0
def e8:=oO b0 c0
def e6:=oD b0 c0
def g9:=oD c0 b0
def d3:=oA c7 a0
def j2:=oO c7 a0
def d4:=oA c7 c6
def j5:=oD c7 c6
def d6:=oA c7 c5
def l6:=oO c7 c5
def q7:=oD c7 c5
def d2:=oA c7 c0
def m6:=oO c7 c0
def g0:=oD c7 c0
def c9:=oA c7 b0
def e3:=oO c7 b0
def q1:=oA c8 a0
def l7:=oA c8 c5
def m7:=oA c8 c0
def B2:=oA c8 b0
def m8:=oA c8 c7
def y8:=oO y6 c5
def Q1:=oD c5 y6
def y9:=oA y7 b0
def Q2:=oD y7 b0
def T2:=oD y7 y6
def z0:=oO e4 c6
def Q3:=oD c6 e4
def r6:=oA e4 c0
def I9:=oO e4 c0
def J0:=oA e4 b0
def B3:=oO e4 b0
def r7:=oA e4 c7
def B4:=oO e4 c7
def R0:=oO e4 y6
def f7:=oA i6 c0
def Q4:=oD i6 c0
def B5:=oA i6 b0
def f8:=oA i6 c7
def s9:=oA i6 c8
def o8:=oA i6 y7
def T3:=oD i6 e4
def R1:=oO E6 E4
def Q9:=oO E5 E3
def M9:=oA d5 c0
def q4:=oO d5 c0
def s0:=oD d5 c0
def C9:=oD c0 d5
def f9:=oA d5 b0
def D0:=oO d5 b0
def N0:=oD d5 b0
def g6:=oD b0 d5
def g8:=oA d5 c7
def j1:=oD c7 d5
def i0:=oA h8 c0
def z2:=oD h8 c0
def z3:=oA h8 b0
def R2:=oD h8 b0
def F1:=oA h8 c7
def j9:=oD h8 d5
def G2:=oA i8 b0
def z6:=oD b0 i8
def G4:=oA i8 c7
def w1:=oD c7 i8
def F7:=oA i7 b0
def w0:=oD b0 i7
def F9:=oA i7 c7
def z5:=oD c7 i7
def a1S:=oO e7 c5
def J1:=oA e7 b0
def p5:=oO e7 b0
def Q5:=oD b0 e7
def n9:=oA e7 c7
def B6:=oO e7 c7
def R4:=oO e7 E3
def F0:=oO e7 e4
def j0:=oA k2 c5
def Q6:=oD k2 c5
def q3:=oA k2 b0
def M3:=oD k2 b0
def k5:=oA k2 c7
def B7:=oA k2 c8
def u9:=oA k2 y7
def R6:=oD k2 E4
def v9:=oA k2 i6
def T4:=oD k2 e7
def M4:=oO y3 b0
def M5:=oD b0 y3
def R3:=oD y7 y3
def v4:=oD i6 y3
def S4:=oO y3 E6
def R7:=oO E7 y6
def p6:=oO E7 E3
def n7:=oO E7 E5
def N1:=oD c5 k6
def N2:=oA k6 b0
def D1:=oO k6 b0
def N3:=oD k6 b0
def D2:=oD b0 k6
def F2:=oD c7 k6
def i5:=oO k6 d5
def N8:=oO k6 i7
def i3:=oA m5 c5
def F3:=oD m5 c5
def w2:=oA m5 b0
def F4:=oA m5 c7
def S3:=oA m5 h8
def T6:=oD m5 k6
def R8:=oO p3 b0
def E9:=oD b0 p3
def F6:=oD c7 p3
def G0:=oO p3 i8
def R5:=oO e9 c5
def D3:=oD c5 e9
def v0:=oA e9 b0
def N4:=oO e9 b0
def N5:=oD e9 b0
def D4:=oD b0 e9
def F5:=oA e9 c7
def D8:=oO e9 i7
def v2:=oA d0 b0
def s2:=oO d0 b0
def N7:=oD d0 b0
def v3:=oD b0 d0
def o0:=oA d0 c7
def o5:=oO d0 c7
def U0:=oD c7 d0
def A0:=oA i9 b0
def q8:=oA i9 c7
def r8:=oA i9 c8
def G1:=oD b0 p4
def U1:=oD c7 p4
def y5:=oA f2 b0
def D9:=oO f2 b0
def N9:=oD f2 b0
def E0:=oD b0 f2
def A1:=oA f2 c7
def a1T:=oO f4 c5
def v8:=oO f4 c0
def Q7:=oD c0 f4
def J2:=oA f4 c7
def J3:=oO f4 c7
def S1:=oO f4 y6
def a1X:=oO f4 e4
def S6:=oO f4 E5
def q6:=oO f4 e7
def X3:=oD f4 k6
def a2B:=oO f4 d0
def a0v:=oD f4 d0
def z1:=oA e5 c6
def Q8:=oD e5 c6
def x3:=oA e5 c5
def u8:=oA e5 c0
def M6:=oD e5 c0
def t0:=oA e5 c7
def R9:=oA e5 y7
def s3:=oA e5 i6
def S8:=oD e5 E6
def m0:=oA e5 k2
def a2H:=oA e5 d0
def a2I:=oA e5 i9
def T5:=oD e5 f4
def M7:=oO y4 c0
def M8:=oD c0 y4
def v1:=oD y7 y4
def S2:=oO y4 E4
def S5:=oD i6 y4
def o9:=oO y4 y3
def S0:=oO E8 E3
def S9:=oO E8 e4
def v5:=oO E8 E7
def z4:=oO d9 c5
def h7:=oD c5 d9
def s1:=oO d9 c0
def D5:=oD c0 d9
def k7:=oA d9 c7
def k8:=oD c7 d9
def E1:=oO d9 i7
def k4:=oO d9 k6
def O3:=oO d9 e9
def H5:=oA d9 i9
def a03:=oD i9 d9
def A2:=oA Q0 h8
def v6:=oA Q0 m5
def F8:=oD c5 n6
def G8:=oA n6 c7
def T8:=oD c7 n6
def S7:=oD h8 n6
def s5:=oO n6 p3
def N6:=oD c5 l9
def D6:=oO l9 c0
def D7:=oD c0 l9
def w4:=oO l9 d5
def g7:=oO l9 i7
def s7:=oO l9 k6
def n4:=oO l9 e9
def s4:=oO d1 c0
def O0:=oD c0 d1
def k1:=oA d1 c7
def C0:=oO d1 c7
def j7:=oD c7 d1
def W6:=oO d1 i7
def a2p:=oO d1 e7
def H1:=oA d1 m5
def Y3:=oD m5 d1
def j4:=oO d1 d0
def a0D:=oD i9 d1
def O4:=oO d1 f2
def t7:=oA f5 c0
def C1:=oA f5 c7
def V3:=oD f5 i8
def a2q:=oA f5 e7
def a2u:=oA f5 k2
def q5:=oA f5 i9
def T7:=oD f5 d1
def T0:=oO h9 c0
def T1:=oD c0 h9
def G9:=oA h9 c7
def U2:=oD c7 h9
def s6:=oO h9 p4
def O1:=oO k3 c0
def O2:=oD c0 k3
def p0:=oO k3 d0
def n5:=oO k3 f2
def w7:=oA d8 c7
def C3:=oO d8 c7
def G6:=oD c7 d8
def C4:=oO d8 c8
def a29:=oO d8 e4
def a2e:=oA d8 i6
def f3:=oA e8 c7
def a2a:=oA e8 e4
def a2i:=oA e8 i6
def Y0:=oD e8 p3
def v7:=oD e8 d8
def A3:=oA e6 c7
def A4:=oD c7 e6
def V4:=oO e6 d5
def V5:=oD d5 e6
def B8:=oO d3 c5
def r5:=oO d3 c0
def B9:=oO d3 b0
def a1U:=oA d3 c8
def a1Z:=oO d3 e4
def a21:=oO d3 e7
def X5:=oD d3 k6
def a24:=oA d3 d0
def l8:=oO d3 d0
def a0x:=oD d3 d0
def a2U:=oA d3 i9
def x9:=oO d3 f4
def a2V:=oO d3 d1
def a2W:=oA d3 f5
def a2Y:=oO d3 d8
def K9:=oA d3 e8
def J4:=oA j2 c5
def J5:=oA j2 c0
def a1V:=oA j2 b0
def a1W:=oA j2 c8
def a1Y:=oA j2 i6
def C5:=oA j2 k2
def a31:=oA j2 d0
def a32:=oA j2 i9
def C6:=oA j2 e5
def a33:=oA j2 f5
def a35:=oA j2 e8
def z8:=oO d4 c5
def i4:=oD c5 d4
def z9:=oO d4 c0
def j6:=oD b0 d4
def X1:=oO d4 i8
def Y2:=oD m5 d4
def H7:=oA d4 i9
def a0l:=oD i9 d4
def a0d:=oO d4 n6
def U8:=oA d4 d1
def r0:=oO d4 d1
def a0m:=oD d4 d1
def a0h:=oD d1 d4
def a0n:=oO d4 h9
def a0o:=oD d4 h9
def H8:=oO d4 e6
def a0p:=oD d4 e6
def w3:=oD c5 j5
def T9:=oD b0 j5
def V2:=oO j5 d5
def a02:=oO j5 d9
def a0t:=oO j5 d1
def a0q:=oD d1 j5
def a0u:=oO j5 h9
def G3:=oO d6 c6
def j8:=oD c6 d6
def w5:=oO d6 c0
def x5:=oO d6 b0
def k9:=oD b0 d6
def a2r:=oO d6 e7
def C7:=oA d6 k2
def H3:=oA d6 m5
def Y4:=oD m5 d6
def J7:=oO d6 d0
def a2C:=oO d6 f4
def a2J:=oA d6 e5
def a04:=oO d6 d9
def Z9:=oD d6 d9
def a05:=oD d9 d6
def a0e:=oO d6 n6
def a0a:=oD d6 n6
def n0:=oO d6 d1
def a17:=oO d6 h9
def a3l:=oO d6 d8
def L4:=oA d6 e8
def a1b:=oO d6 e6
def a1c:=oD d6 e6
def j3:=oA l6 c0
def q2:=oA l6 b0
def C2:=oA l6 c8
def K3:=oA l6 e7
def a2v:=oA l6 k2
def m9:=oA l6 i9
def a2K:=oA l6 e5
def p7:=oA l6 f5
def a0W:=oD l6 k3
def a3n:=oA l6 e8
def G5:=oD c6 q7
def U3:=oD b0 q7
def a06:=oO q7 d9
def a07:=oD d9 q7
def a0f:=oO q7 n6
def o6:=oO d2 b0
def G7:=oD b0 d2
def K0:=oO d2 e4
def t9:=oA d2 i6
def a2E:=oO d2 f4
def a2L:=oA d2 e5
def a3g:=oO d2 d1
def a3h:=oA d2 f5
def d7:=oO d2 d8
def a1m:=oO d2 e6
def k0:=oA m6 b0
def a2b:=oA m6 e4
def a2j:=oA m6 i6
def a0C:=oD m6 p4
def a2M:=oA m6 e5
def a3i:=oA m6 f5
def A6:=oA m6 e8
def a1f:=oD m6 g9
def q9:=oD c6 g0
def w6:=oD c5 g0
def A5:=oD b0 g0
def V6:=oO g0 d5
def V7:=oD d5 g0
def a08:=oO g0 d9
def a09:=oD d9 g0
def I2:=oO g0 d1
def a0X:=oD d1 g0
def e0:=oO c9 c6
def g4:=oD c6 c9
def g5:=oD c5 c9
def H0:=oD c0 c9
def x8:=oO c9 c8
def a3N:=oO c9 y7
def a2c:=oO c9 e4
def a2h:=oA c9 i6
def p8:=oO c9 d5
def U9:=oD c9 d5
def A7:=oD d5 c9
def V8:=oA c9 h8
def L9:=oO c9 h8
def W2:=oD h8 c9
def X2:=oO c9 i8
def W8:=oD c9 i8
def W7:=oO c9 i7
def W3:=oD c9 i7
def a2s:=oO c9 e7
def Y1:=oO c9 k6
def X7:=oD c9 k6
def Y6:=oA c9 m5
def Z0:=oD m5 c9
def Z8:=oO c9 p3
def Z5:=oD c9 p3
def H9:=oO c9 d0
def a0z:=oD c9 d0
def a0F:=oA c9 i9
def a0J:=oD i9 c9
def a0R:=oO c9 p4
def a0O:=oD c9 p4
def J8:=oA e3 c8
def a2d:=oA e3 e4
def a2k:=oA e3 i6
def K4:=oA e3 e7
def a2y:=oA e3 k2
def y2:=oA e3 d0
def a3e:=oA e3 i9
def x4:=oO q1 b0
def J6:=oO q1 c7
def a38:=oO q1 c9
def f6:=oO l7 c6
def x6:=oO l7 b0
def a20:=oO l7 c7
def a3r:=oO l7 y7
def a2D:=oO l7 f4
def a3t:=oO l7 Q0
def a2X:=oO l7 d3
def a3z:=oO l7 c9
def x7:=oO m7 b0
def a22:=oO m7 c7
def a2F:=oO m7 f4
def a2Z:=oO m7 d3
def a3M:=oO m7 c9
def a3T:=oA m7 e3
def J9:=oO B2 c7
def a30:=oO B2 d3
def y0:=oO m8 b0
def a2G:=oO m8 f4
def a23:=oO r6 b0
def t8:=oO r6 c7
def a39:=oO r6 f4
def a2l:=oO r6 d1
def a25:=oO r6 d8
def L3:=oO r6 d3
def a2o:=oO r6 d6
def a28:=oO r6 d2
def y1:=oA I9 m6
def a3f:=oO J0 d3
def a2z:=oO J0 d6
def a26:=oA B3 c7
def a3c:=oO B3 e7
def K5:=oO B3 d0
def a3m:=oO B3 d3
def a34:=oO B3 d6
def a27:=oA B3 e3
def a2P:=oO r7 d0
def a3j:=oO r7 f4
def a2S:=oO r7 d1
def a2t:=oO B4 d0
def K1:=oO f7 b0
def a2f:=oO f7 c7
def u3:=oA f7 l6
def a3X:=oA f7 e3
def L0:=oA B5 k2
def a2N:=oA B5 l6
def a2g:=oO f8 c0
def K2:=oO f8 b0
def u4:=oA f8 k2
def a40:=oA f8 e8
def a2O:=oA s9 l6
def a41:=oO s9 c9
def O9:=oO M9 b0
def P0:=oD b0 M9
def P7:=oO M9 d9
def U4:=oA q4 b0
def U5:=oA q4 c7
def P1:=oA q4 e8
def U6:=oD b0 s0
def U7:=oD c7 s0
def P5:=oO s0 k3
def P2:=oO C9 g9
def w8:=oO f9 c7
def l0:=oD c7 f9
def a1y:=oD h8 f9
def a0U:=oO f9 k6
def E2:=oO f9 d0
def a1z:=oO f9 j5
def w9:=oA D0 e3
def P9:=oO N0 e9
def V0:=oD c7 g6
def a1C:=oA g6 h8
def A9:=oD g6 k6
def H2:=oD g6 d0
def l4:=oD b0 g8
def a1A:=oD h8 g8
def a19:=oO g8 k6
def a0j:=oO g8 d0
def I3:=oO g8 l9
def a1B:=oO g8 h9
def H6:=oO g8 k3
def V1:=oD b0 j1
def a1E:=oA j1 h8
def I0:=oD j1 k6
def A8:=oD j1 d0
def a0Y:=oD j1 l9
def a0b:=oD j1 k3
def a0S:=oA z2 Q0
def a0g:=oA z2 l6
def V9:=oD c7 z3
def W0:=oD b0 F1
def a1D:=oD b0 j9
def a1F:=oD c7 j9
def W9:=oD c7 z6
def a0s:=oO G4 k3
def X0:=oD b0 w1
def a00:=oD w1 k3
def W4:=oD c7 w0
def a1e:=oO F9 l9
def W5:=oD b0 z5
def a0T:=oD z5 l9
def u2:=oA a1S l6
def a3A:=oO J1 d3
def a2A:=oO J1 d2
def a2m:=oA p5 c7
def a3E:=oO p5 d3
def a36:=oO p5 d2
def a2n:=oA p5 e3
def a3D:=oO n9 f4
def a2T:=oO n9 d8
def a2w:=oO q3 c5
def O5:=oD c5 q3
def K8:=oA q3 m6
def a2x:=oO k5 c5
def K6:=oO k5 b0
def L1:=oA v9 e5
def u6:=oA v9 j2
def a3o:=oO v9 d2
def O6:=oA M4 c6
def X4:=oD b0 p6
def X6:=oD c7 p6
def a0w:=oD b0 n7
def a0y:=oD c7 n7
def a1g:=oD N1 l9
def P3:=oO N1 k3
def X8:=oD c7 D2
def X9:=oD b0 F2
def a1h:=oD F2 l9
def P8:=oO N8 d9
def a0K:=oO N8 l9
def Y5:=oD c5 w2
def Y7:=oD c7 w2
def a0k:=oA w2 m6
def Y8:=oD c5 F4
def Y9:=oD b0 F4
def a01:=oA F4 e8
def L2:=oA S3 Q0
def Z6:=oD c7 E9
def Z7:=oD b0 F6
def P4:=oO D3 d1
def Z1:=oO D3 k3
def Z2:=oD c7 v0
def a1i:=oO v0 i7
def Z3:=oD c5 F5
def Z4:=oD b0 F5
def a1p:=oO F5 i7
def a1r:=oO F5 l9
def P6:=oO D8 l9
def u5:=oO v2 c7
def a3B:=oO v2 d6
def r9:=oO v2 d2
def C8:=oO v2 c9
def a3a:=oA s2 c7
def a3F:=oO s2 d6
def L5:=oO s2 d2
def a3b:=oA s2 e3
def a0A:=oD c7 v3
def L8:=oO o0 d1
def a3k:=oO o0 d8
def a0B:=oD b0 U0
def a1j:=oD U0 k3
def a0E:=oD c6 A0
def a0G:=oD c7 A0
def a1a:=oA A0 m6
def a0H:=oD c6 q8
def a3d:=oO q8 b0
def a0I:=oD b0 q8
def a0V:=oA q8 e8
def a0P:=oD c7 G1
def a0Q:=oD b0 U1
def a0L:=oD c7 y5
def a0M:=oD c6 A1
def a0N:=oD b0 A1
def a1n:=oO A1 i8
def a1s:=oO A1 k3
def a2Q:=oA a1T l6
def a2R:=oA v8 m6
def K7:=oO J2 c6
def x2:=oO J2 y6
def I5:=oO J2 e4
def a1v:=oO J2 E7
def M2:=oO J2 y8
def a43:=oO J2 v2
def O7:=oD c6 u8
def a3p:=oO s3 c9
def a3R:=oO m0 d2
def a3G:=oO m0 c9
def O8:=oA M7 c5
def n8:=oA z4 l6
def a1H:=oD z4 f9
def p9:=oD c5 k7
def I6:=oO k7 i7
def a1t:=oO k7 k6
def a0i:=oO k7 h9
def a1P:=oO k7 j9
def H4:=oD c5 k8
def a1K:=oD A2 f9
def a0r:=oO G8 h9
def a0c:=oD c5 T8
def l5:=oO k1 c6
def q0:=oD c6 k1
def a3O:=oO k1 d5
def I4:=oO k1 i8
def a1u:=oO k1 d0
def a18:=oO k1 n6
def I1:=oD c6 j7
def I7:=oD c7 H1
def a3S:=oO q5 d2
def a3H:=oO q5 c9
def a1Q:=oO T7 g8
def a1d:=oO G9 n6
def a0Z:=oD c6 U2
def L6:=oO w7 c6
def a3P:=oO w7 k6
def a3I:=oO C4 c9
def a3W:=oO a2e c9
def a3C:=oO f3 a0
def L7:=oO f3 c5
def a1w:=oO A3 c6
def B0:=oD c6 A3
def a1x:=oO A3 c5
def B1:=oD c5 A3
def a1o:=oO A3 n6
def a1q:=oO A3 h9
def a1k:=oD c6 A4
def a1l:=oD c5 A4
def a3V:=oO a1U f4
def a37:=oO a1U c9
def a4d:=oO K9 c5
def a1I:=oD z8 g8
def I8:=oD b0 H7
def a1L:=oD G3 g8
def a1N:=oD p7 k1
def M1:=oO t9 d8
def M0:=oO t9 c9
def a1O:=oD A6 w7
def a3Q:=oA e0 c8
def u7:=oO e0 c8
def a42:=oA e0 i6
def a4b:=oO e0 l7
def a1M:=oD e0 k7
def a3x:=oA x8 C1
def a3K:=oA x8 f3
def a3Z:=oO a2h c6
def a3Y:=oO a2h d8
def s8:=oA p8 a0
def a1G:=oD c5 Z5
def a1J:=oD c6 a0O
def a4h:=oO y2 a0
def a4f:=oO y2 e4
def a3w:=oA x4 a1X
def a3J:=oA x4 q6
def a3y:=oA J6 a1Z
def a3L:=oA J6 a21
def a3U:=oA J6 x9
def a3q:=oA f6 a0
def a3s:=oA f6 b0
def a3u:=oA f6 c7
def a3v:=oO f6 c7
def a44:=oA f6 j2
def a47:=oA a3r c7
def a45:=oA a3t e5
def a49:=oA a3t e3
def a4j:=oA x7 e3
def a4g:=oO a3T q1
def a4i:=oO a3T l7
def a1R:=oO I1 j5
def a4c:=oO a3x c6
def a4e:=oO a3K c6
def a4a:=oO a3y y6
def a46:=oO a3q c7
def a48:=oO a3s c7
def b0_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([a0,c6,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
([a0,c6,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
def b2_T : Nat := 0xffc8e000ffc8e000ffc8e000ffc8e000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0),(0,12),(0,6)],0xdc0e0000dc0e0000dc0e0000dc0e0000000000000000000000000000000000071c8e00071c8e00071c8e00071c8e00000000000000000000000000000000000002000ff002000ff002000ff00200000000000000000000000000000000000001fc800001fc800001fc800001fc80000000000000000000000000000000000003708e0003708e0003708e0003708e000000000000000000000000000000000000340e0000340e0000340e0000340e0000000000000000000000000000000000000c8600000c8600000c8600000c860000000000000000000000000000000000000482000004820000048200000482000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,243]
def b2_P : List Nat := []
noncomputable def b2_D7 : List StD := ([
([a0,c6,c5,c0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D6 : List StD := ([
([l9,a0,c6,c5,c0,b0],0x1000000000000000),
([k3,a0,c6,c5,c0,b0],0x1000000000000000),
([g9,a0,c6,c5,c0,b0],0x1000000000000000),
([e9,a0,c6,c5,c0,b0],0x1000000000000000),
([f2,a0,c6,c5,c0,b0],0x1000000000000000),
([e6,a0,c6,c5,c0,b0],0x1000000000000000),
([y3,a0,c6,c5,c0,b0],0x1000000000000000),
([y4,a0,c6,c5,c0,b0],0x1000000000000000),
([a0,d5,c6,c5,c0,b0],0x1000000000000000),
([a0,k6,c6,c5,c0,b0],0x1000000000000000),
([a0,d9,c6,c5,c0,b0],0x1000000000000000),
([a0,c6,d0,c5,c0,b0],0x1000000000000000),
([a0,c6,d1,c5,c0,b0],0x1000000000000000),
([a0,c6,c5,d8,c0,b0],0x1000000000000000),
([a0,c6,c5,c0,k2,b0],0x1000000000000000),
([a0,c6,c5,c0,b0,e5],0x1000000000000000),
([a0,c6,c5,c0,b0,e8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([g9,e6,a0,c6,c5],0x10000000000),
([n5,a0,c6,c0,b0],0x10000000000),
([n4,a0,c5,c0,b0],0x10000000000),
([o9,c6,c5,c0,b0],0x10000000000),
([a0,c6,j4,c0,b0],0x10000000000),
([a0,k4,c5,c0,b0],0x10000000000),
([v1,c6,c5,c0,b0],0x10000000000),
([v4,c6,c5,c0,b0],0x10000000000),
([c6,o8,c5,c0,b0],0x10000000000),
([c6,u9,c5,c0,b0],0x10000000000),
([c6,c5,s3,c0,b0],0x10000000000),
([c6,c5,c0,m0,b0],0x10000000000),
([l9,g9,a0,c6,c5,c0],0x1000000000000000),
([g9,e6,a0,c6,c5,c0],0x1000000000000000),
([g9,e6,a0,c6,c5,b0],0x1000000000000000),
([f2,e6,a0,c6,c5,b0],0x1000000000000000),
([g9,a0,d9,c6,c5,c0],0x1000000000000000),
([k3,f2,a0,c6,c0,b0],0x1000000000000000),
([e6,a0,c6,d0,c5,b0],0x1000000000000000),
([k3,a0,d5,c6,c0,b0],0x1000000000000000),
([l9,e9,a0,c5,c0,b0],0x1000000000000000),
([l9,a0,c6,c5,d8,c0],0x1000000000000000),
([e6,a0,c6,c5,d8,c0],0x1000000000000000),
([e9,a0,d5,c5,c0,b0],0x1000000000000000),
([f2,a0,c6,d0,c0,b0],0x1000000000000000),
([e9,a0,k6,c5,c0,b0],0x1000000000000000),
([g9,a0,c6,c5,d8,b0],0x1000000000000000),
([k3,a0,c6,d1,c0,b0],0x1000000000000000),
([l9,a0,d9,c5,c0,b0],0x1000000000000000),
([N5,a0,c6,c5,c0,b0],0x1000000000000000),
([N9,a0,c6,c5,c0,b0],0x1000000000000000),
([N0,a0,c6,c5,c0,b0],0x1000000000000000),
([N3,a0,c6,c5,c0,b0],0x1000000000000000),
([N7,a0,c6,c5,c0,b0],0x1000000000000000),
([g9,a0,c6,c5,c0,b0],0x1000000000000000),
([M3,a0,c6,c5,c0,b0],0x1000000000000000),
([l9,v1,c6,c5,c0,b0],0x1000000000000000),
([f2,a0,c6,c5,d8,b0],0x1000000000000000),
([s0,a0,c6,c5,c0,b0],0x1000000000000000),
([v0,a0,c6,c5,c0,b0],0x1000000000000000),
([n4,a0,c6,c5,c0,b0],0x1000000000000000),
([y5,a0,c6,c5,c0,b0],0x1000000000000000),
([n5,a0,c6,c5,c0,b0],0x1000000000000000),
([g9,a0,c6,c5,c0,e8],0x1000000000000000),
([e6,a0,c6,c5,c0,b0],0x1000000000000000),
([M6,a0,c6,c5,c0,b0],0x1000000000000000),
([f2,v4,c6,c5,c0,b0],0x1000000000000000),
([g7,a0,c6,c5,c0,b0],0x1000000000000000),
([D8,a0,c6,c5,c0,b0],0x1000000000000000),
([O0,a0,c6,c5,c0,b0],0x1000000000000000),
([v3,a0,c6,c5,c0,b0],0x1000000000000000),
([a0,d9,c6,c5,d8,c0],0x1000000000000000),
([h7,a0,c6,c5,c0,b0],0x1000000000000000),
([N1,a0,c6,c5,c0,b0],0x1000000000000000),
([D5,a0,c6,c5,c0,b0],0x1000000000000000),
([D2,a0,c6,c5,c0,b0],0x1000000000000000),
([C9,a0,c6,c5,c0,b0],0x1000000000000000),
([g6,a0,c6,c5,c0,b0],0x1000000000000000),
([e6,a0,c6,c5,b0,e8],0x1000000000000000),
([M8,a0,c6,c5,c0,b0],0x1000000000000000),
([a0,M5,c6,c5,c0,b0],0x1000000000000000),
([a0,d5,c6,d0,c0,b0],0x1000000000000000),
([a0,M9,c6,c5,c0,b0],0x1000000000000000),
([a0,d5,d9,c5,c0,b0],0x1000000000000000),
([a0,f9,c6,c5,c0,b0],0x1000000000000000),
([a0,k6,d9,c5,c0,b0],0x1000000000000000),
([a0,N2,c6,c5,c0,b0],0x1000000000000000),
([a0,s7,c6,c5,c0,b0],0x1000000000000000),
([a0,N8,c6,c5,c0,b0],0x1000000000000000),
([a0,O3,c6,c5,c0,b0],0x1000000000000000),
([a0,E1,c6,c5,c0,b0],0x1000000000000000),
([a0,k4,c6,c5,c0,b0],0x1000000000000000),
([n5,a0,c6,d8,c0,b0],0x1000000000000000),
([s6,a0,c6,c0,b0,e8],0x1000000000000000),
([d5,c6,o8,c5,c0,b0],0x1000000000000000),
([a0,c6,d0,c5,d8,b0],0x1000000000000000),
([a0,c6,d0,d1,c0,b0],0x1000000000000000),
([a0,c6,v2,c5,c0,b0],0x1000000000000000),
([a0,c6,p0,c5,c0,b0],0x1000000000000000),
([a0,c6,D3,c5,c0,b0],0x1000000000000000),
([a0,c6,O4,c5,c0,b0],0x1000000000000000),
([a0,c6,N6,c5,c0,b0],0x1000000000000000),
([a0,c6,j4,c5,c0,b0],0x1000000000000000),
([k6,c6,u9,c5,c0,b0],0x1000000000000000),
([n4,a0,c5,d8,c0,b0],0x1000000000000000),
([v5,c6,c5,d8,c0,b0],0x1000000000000000),
([s5,a0,c5,c0,b0,e8],0x1000000000000000),
([o9,c6,c5,c0,b0,e8],0x1000000000000000),
([a0,c6,c5,d8,c0,b0],0x1000000000000000),
([a0,c6,c5,O2,c0,b0],0x1000000000000000),
([a0,c6,c5,D7,c0,b0],0x1000000000000000),
([a0,c6,c5,u8,c0,b0],0x1000000000000000),
([a0,c6,c5,c0,D6,b0],0x1000000000000000),
([a0,c6,c5,c0,O1,b0],0x1000000000000000),
([a0,c6,c5,d8,c0,e8],0x1000000000000000),
([a0,c6,c5,c0,E0,b0],0x1000000000000000),
([a0,c6,c5,c0,D4,b0],0x1000000000000000),
([a0,c6,c5,c0,M7,b0],0x1000000000000000),
([c6,d1,c5,s3,c0,b0],0x1000000000000000),
([a0,c6,c5,c0,q3,b0],0x1000000000000000),
([a0,c6,c5,c0,q4,b0],0x1000000000000000),
([a0,c6,c5,c0,s1,b0],0x1000000000000000),
([a0,c6,c5,c0,s4,b0],0x1000000000000000),
([a0,c6,c5,c0,b0,N4],0x1000000000000000),
([a0,c6,c5,c0,b0,D9],0x1000000000000000),
([a0,c6,c5,c0,b0,M4],0x1000000000000000),
([a0,c6,c5,c0,b0,D0],0x1000000000000000),
([a0,c6,c5,c0,b0,D1],0x1000000000000000),
([a0,c6,c5,d8,b0,e8],0x1000000000000000),
([a0,c6,c5,c0,b0,s2],0x1000000000000000),
([a0,c6,j4,c0,b0,e8],0x1000000000000000),
([a0,k4,c5,c0,b0,e8],0x1000000000000000),
([q6,c6,c5,c0,b0,e8],0x1000000000000000),
([a0,c6,c5,c0,b0,e8],0x1000000000000000),
([a0,c6,d8,c0,q5,b0],0x1000000000000000),
([a0,c5,d8,c0,v6,b0],0x1000000000000000),
([c6,c5,d8,c0,m0,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([g9,e6,a0,c6,c5],0x10000000000),
([g9,v7,a0,c6,c5],0x10000000000),
([e6,v7,a0,c6,c5],0x10000000000),
([k3,g6,a0,c6,c0],0x10000000000),
([e9,C9,a0,c5,b0],0x10000000000),
([n4,n5,a0,c0,b0],0x10000000000),
([s6,s5,a0,c0,b0],0x10000000000),
([v5,n5,c6,c0,b0],0x10000000000),
([g9,a0,k4,c5,c0],0x10000000000),
([g9,a0,c6,c5,D6],0x10000000000),
([v7,a0,c6,c5,c0],0x10000000000),
([P0,a0,c6,c5,c0],0x10000000000),
([e6,a0,c6,j4,b0],0x10000000000),
([e6,a0,c6,c5,D9],0x10000000000),
([v7,a0,c6,c5,b0],0x10000000000),
([P2,a0,c6,c5,b0],0x10000000000),
([s6,o9,c6,c0,b0],0x10000000000),
([v5,n4,c5,c0,b0],0x10000000000),
([k3,a0,c6,c0,E0],0x10000000000),
([O5,a0,c6,c0,b0],0x10000000000),
([P5,a0,c6,c0,b0],0x10000000000),
([n5,a0,c6,c0,b0],0x10000000000),
([k3,v4,c6,c0,b0],0x10000000000),
([s6,a0,k4,c0,b0],0x10000000000),
([P3,a0,c6,c0,b0],0x10000000000),
([s5,o9,c5,c0,b0],0x10000000000),
([l9,a0,c5,c0,D4],0x10000000000),
([e9,a0,c5,D7,b0],0x10000000000),
([O7,a0,c5,c0,b0],0x10000000000),
([P9,a0,c5,c0,b0],0x10000000000),
([n4,a0,c5,c0,b0],0x10000000000),
([e9,v1,c5,c0,b0],0x10000000000),
([P6,a0,c5,c0,b0],0x10000000000),
([k3,c6,o8,c0,b0],0x10000000000),
([s5,a0,j4,c0,b0],0x10000000000),
([n5,a0,c0,v6,b0],0x10000000000),
([n4,a0,c0,q5,b0],0x10000000000),
([o9,c6,j4,c0,b0],0x10000000000),
([o9,k4,c5,c0,b0],0x10000000000),
([a0,k4,c5,d8,c0],0x10000000000),
([k3,c6,s3,c0,b0],0x10000000000),
([e9,o8,c5,c0,b0],0x10000000000),
([e9,u9,c5,c0,b0],0x10000000000),
([n5,c6,c0,m0,b0],0x10000000000),
([v4,c6,d0,c0,b0],0x10000000000),
([a0,c6,O8,c0,b0],0x10000000000),
([a0,c6,E2,c0,b0],0x10000000000),
([a0,c6,j4,d8,b0],0x10000000000),
([v1,d9,c5,c0,b0],0x10000000000),
([a0,O6,c5,c0,b0],0x10000000000),
([a0,P7,c5,c0,b0],0x10000000000),
([a0,k4,j4,c0,b0],0x10000000000),
([q6,c6,j4,c0,b0],0x10000000000),
([a0,c6,j4,c0,b0],0x10000000000),
([a0,c6,P4,c0,b0],0x10000000000),
([q6,k4,c5,c0,b0],0x10000000000),
([a0,k4,c5,c0,b0],0x10000000000),
([a0,P8,c5,c0,b0],0x10000000000),
([a0,d9,c5,c0,D0],0x10000000000),
([a0,c6,c5,c0,O9],0x10000000000),
([a0,d9,c5,c0,D1],0x10000000000),
([a0,c6,d0,q4,b0],0x10000000000),
([a0,c6,d0,s4,b0],0x10000000000),
([a0,c6,c5,P1,b0],0x10000000000),
([n4,c5,c0,m0,b0],0x10000000000),
([c6,o8,d0,c0,b0],0x10000000000),
([d9,o8,c5,c0,b0],0x10000000000),
([d9,u9,c5,c0,b0],0x10000000000),
([c6,d0,s3,c0,b0],0x10000000000),
([a0,c0,v6,q5,b0],0x10000000000),
([c6,c0,m0,q5,b0],0x10000000000),
([c5,c0,m0,v6,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
theorem b2_C4x1:lv true b2_T b2_t 3 b2_D3 b2_D4 1:=lF (by decide +kernel)
theorem b2_C4x2:lv true b2_T b2_t 3 b2_D3 b2_D4 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  · exact b2_C4x1
  · exact b2_C4x2
  ))
theorem b2_C5x0:lv true b2_T b2_t 4 b2_D4 b2_D5 0:=lF (by decide +kernel)
theorem b2_C5x1:lv true b2_T b2_t 4 b2_D4 b2_D5 1:=lF (by decide +kernel)
theorem b2_C5x2:lv true b2_T b2_t 4 b2_D4 b2_D5 2:=lF (by decide +kernel)
theorem b2_C5x3:lv true b2_T b2_t 4 b2_D4 b2_D5 3:=lF (by decide +kernel)
theorem b2_C5x4:lv true b2_T b2_t 4 b2_D4 b2_D5 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  · exact b2_C5x2
  · exact b2_C5x3
  · exact b2_C5x4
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
def b3_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(14,0),(8,0)],0x1000fc001000fc001000fc00100000000000000000000000000000000000000200073b0200073b0200073b020000000000000000000000000000000000000004ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [243]
def b3_P : List Nat := []
noncomputable def b3_D6 : List StD := ([
([a0,c6,c5,c0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([E8,a0,c6,c5,c0,b0],0x1000000000000000),
([l9,a0,c6,c5,c0,b0],0x1000000000000000),
([k3,a0,c6,c5,c0,b0],0x1000000000000000),
([g9,a0,c6,c5,c0,b0],0x1000000000000000),
([E7,a0,c6,c5,c0,b0],0x1000000000000000),
([e9,a0,c6,c5,c0,b0],0x1000000000000000),
([f2,a0,c6,c5,c0,b0],0x1000000000000000),
([e6,a0,c6,c5,c0,b0],0x1000000000000000),
([E5,a0,c6,c5,c0,b0],0x1000000000000000),
([i7,a0,c6,c5,c0,b0],0x1000000000000000),
([p4,a0,c6,c5,c0,b0],0x1000000000000000),
([h9,a0,c6,c5,c0,b0],0x1000000000000000),
([E3,a0,c6,c5,c0,b0],0x1000000000000000),
([i8,a0,c6,c5,c0,b0],0x1000000000000000),
([p3,a0,c6,c5,c0,b0],0x1000000000000000),
([n6,a0,c6,c5,c0,b0],0x1000000000000000),
([E4,a0,c6,c5,c0,b0],0x1000000000000000),
([E6,a0,c6,c5,c0,b0],0x1000000000000000),
([y3,a0,c6,c5,c0,b0],0x1000000000000000),
([y4,a0,c6,c5,c0,b0],0x1000000000000000),
([y6,a0,c6,c5,c0,b0],0x1000000000000000),
([e4,a0,c6,c5,c0,b0],0x1000000000000000),
([e7,a0,c6,c5,c0,b0],0x1000000000000000),
([f4,a0,c6,c5,c0,b0],0x1000000000000000),
([a0,d5,c6,c5,c0,b0],0x1000000000000000),
([a0,k6,c6,c5,c0,b0],0x1000000000000000),
([a0,d9,c6,c5,c0,b0],0x1000000000000000),
([a0,c6,y7,c5,c0,b0],0x1000000000000000),
([a0,c6,d0,c5,c0,b0],0x1000000000000000),
([a0,c6,d1,c5,c0,b0],0x1000000000000000),
([a0,c6,c5,i6,c0,b0],0x1000000000000000),
([a0,c6,c5,h8,c0,b0],0x1000000000000000),
([a0,c6,c5,d8,c0,b0],0x1000000000000000),
([a0,c6,c5,c0,k2,b0],0x1000000000000000),
([a0,c6,c5,c0,m5,b0],0x1000000000000000),
([a0,c6,c5,c0,i9,b0],0x1000000000000000),
([a0,c6,c5,c0,b0,e5],0x1000000000000000),
([a0,c6,c5,c0,b0,Q0],0x1000000000000000),
([a0,c6,c5,c0,b0,f5],0x1000000000000000),
([a0,c6,c5,c0,b0,e8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([g9,e6,a0,c6,c5],0x10000000000),
([k3,h9,a0,c6,c0],0x10000000000),
([f2,p4,a0,c6,b0],0x10000000000),
([l9,n6,a0,c5,c0],0x10000000000),
([e9,p3,a0,c5,b0],0x10000000000),
([E8,y4,c6,c5,c0],0x10000000000),
([i7,i8,a0,c0,b0],0x10000000000),
([E7,y3,c6,c5,b0],0x10000000000),
([Q2,a0,c6,c5,c0],0x10000000000),
([R2,a0,c6,c5,c0],0x10000000000),
([v3,a0,c6,c5,c0],0x10000000000),
([Q4,a0,c6,c5,b0],0x10000000000),
([z2,a0,c6,c5,b0],0x10000000000),
([Q5,a0,c6,c5,c0],0x10000000000),
([D5,a0,c6,c5,b0],0x10000000000),
([Q7,a0,c6,c5,b0],0x10000000000),
([E5,E6,c6,c0,b0],0x10000000000),
([a0,c6,E9,c5,c0],0x10000000000),
([Q6,a0,c6,c0,b0],0x10000000000),
([s6,a0,c6,c0,b0],0x10000000000),
([h7,a0,c6,c0,b0],0x10000000000),
([E3,E4,c5,c0,b0],0x10000000000),
([Q1,a0,c6,c0,b0],0x10000000000),
([a0,c6,y9,c5,c0],0x10000000000),
([a0,c6,T1,c5,b0],0x10000000000),
([D8,a0,c5,c0,b0],0x10000000000),
([Q8,a0,c5,c0,b0],0x10000000000),
([s5,a0,c5,c0,b0],0x10000000000),
([Q3,a0,c5,c0,b0],0x10000000000),
([v5,c6,c5,c0,b0],0x10000000000),
([n7,c6,c5,c0,b0],0x10000000000),
([S0,c6,c5,c0,b0],0x10000000000),
([a0,c6,c5,f7,b0],0x10000000000),
([a0,c6,c5,z3,c0],0x10000000000),
([Q9,c6,c5,c0,b0],0x10000000000),
([R1,c6,c5,c0,b0],0x10000000000),
([S4,c6,c5,c0,b0],0x10000000000),
([S2,c6,c5,c0,b0],0x10000000000),
([o9,c6,c5,c0,b0],0x10000000000),
([a0,c6,c5,i0,b0],0x10000000000),
([R7,c6,c5,c0,b0],0x10000000000),
([S9,c6,c5,c0,b0],0x10000000000),
([a0,c6,D3,c0,b0],0x10000000000),
([a0,c6,j0,c0,b0],0x10000000000),
([R0,c6,c5,c0,b0],0x10000000000),
([R4,c6,c5,c0,b0],0x10000000000),
([F0,c6,c5,c0,b0],0x10000000000),
([a0,E1,c5,c0,b0],0x10000000000),
([a0,z1,c5,c0,b0],0x10000000000),
([S6,c6,c5,c0,b0],0x10000000000),
([S1,c6,c5,c0,b0],0x10000000000),
([a0,c6,j4,c0,b0],0x10000000000),
([a0,k4,c5,c0,b0],0x10000000000),
([q6,c6,c5,c0,b0],0x10000000000),
([S5,c6,c5,c0,b0],0x10000000000),
([a0,S7,c5,c0,b0],0x10000000000),
([a0,c6,c5,c0,R8],0x10000000000),
([f4,c6,c5,c0,e5],0x10000000000),
([a0,c6,c5,c0,p5],0x10000000000),
([a0,c6,d1,c0,f5],0x10000000000),
([R3,c6,c5,c0,b0],0x10000000000),
([a0,c6,c5,c0,s2],0x10000000000),
([a0,c6,R5,c0,b0],0x10000000000),
([a0,c6,c5,T0,b0],0x10000000000),
([S8,c6,c5,c0,b0],0x10000000000),
([R6,c6,c5,c0,b0],0x10000000000),
([e7,c6,c5,k2,b0],0x10000000000),
([a0,c6,c5,v8,b0],0x10000000000),
([a0,k6,c5,m5,b0],0x10000000000),
([a0,c6,c5,s1,b0],0x10000000000),
([y6,y7,c5,c0,b0],0x10000000000),
([a0,c6,y8,c0,b0],0x10000000000),
([e4,c6,i6,c0,b0],0x10000000000),
([a0,z0,c5,c0,b0],0x10000000000),
([a0,c6,z4,c0,b0],0x10000000000),
([c6,o8,c5,c0,b0],0x10000000000),
([c6,R9,c5,c0,b0],0x10000000000),
([a0,c5,S3,c0,b0],0x10000000000),
([c6,c5,v9,c0,b0],0x10000000000),
([c6,c5,c0,m0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([T7,a0,c6,c0],0x1000000),
([T6,a0,c5,b0],0x1000000),
([T5,c6,c5,c0],0x1000000),
([T4,c6,c5,b0],0x1000000),
([f4,z1,c5,c0],0x1000000),
([e7,c6,j0,b0],0x1000000),
([y6,y9,c5,c0],0x1000000),
([T3,c6,c0,b0],0x1000000),
([e4,c6,f7,b0],0x1000000),
([T2,c5,c0,b0],0x1000000),
([c6,c5,k2,p5],0x1000000),
([c6,c5,v8,e5],0x1000000),
([y7,y8,c0,b0],0x1000000),
([z0,i6,c0,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D2 : List StD := ([
([z1,c5,v8],0x1000),
([c6,j0,p5],0x1000),
([y9,y8,c0],0x1000),
([z0,f7,b0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
theorem b3_C4x1:lv true b3_T b3_t 3 b3_D3 b3_D4 1:=lF (by decide +kernel)
theorem b3_C4x2:lv true b3_T b3_t 3 b3_D3 b3_D4 2:=lF (by decide +kernel)
theorem b3_C4x3:lv true b3_T b3_t 3 b3_D3 b3_D4 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  · exact b3_C4x1
  · exact b3_C4x2
  · exact b3_C4x3
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
theorem b3_C5x1:lv true b3_T b3_t 4 b3_D4 b3_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  · exact b3_C5x1
  ))
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xe800e800e800e800e800e800e800e800
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0xe800e800e800e800e800e800e800e800000000000000000000000000000000006800680068006800680068006800680000000000000000000000000000000000480048004800480048004800480048000000000000000000000000000000000028002800280028002800280028002800))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([a0,c6,c5,c0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfeaacc80f0800000feaacc80f0800000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,20,28),(4,7,23),(5,7,39)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa,8,[3, 1, 2, 4, 5]) := mkSlice (w:=1) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xffff0000ffff0000,7,[1, 0, 3, 2, 5]) := mkSlice (w:=16) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xffffffff00000000,7,[2, 0, 3, 1, 4]) := mkSlice (w:=32) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xaa00aa00aa00aa00,4,[1, 2, 4, 5]) := mkSlice (w:=9) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0xcc00cc00cc00cc,5,[2, 4, 5, 0]) := mkSlice (w:=2) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0xf000f000f000f0,5,[1, 4, 5, 0]) := mkSlice (w:=4) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[3, 1, 2, 4, 5]),(0xffff0000ffff0000,7,[1, 0, 3, 2, 5]),(0xffffffff00000000,7,[2, 0, 3, 1, 4]),(0xaa00aa00aa00aa00,4,[1, 2, 4, 5]),(0xcc00cc00cc00cc,5,[2, 4, 5, 0]),(0xf000f000f000f0,5,[1, 4, 5, 0])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(3,[]),(1,[]),(2,[]),(0,[]),(1,[(0,0,4)]),(1,[(0,0,3)]),(2,[(0,0,3)]),(2,[(0,0,4)]),(1,[(0,3,4)]),(2,[(0,3,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(1,[(1,0,3)]),(2,[(1,0,3)]),(0,[(2,1,2)]),(1,[(2,0,3)]),(2,[(3,0,3)]),(0,[(3,1,2)]),(1,[(3,0,3)]),(2,[(2,0,3)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(2,[(0,2,3)]),(0,[(1,0,1)]),(1,[(1,0,2)]),(2,[(1,2,3)]),(0,[(3,0,1)]),(1,[(2,0,2)]),(2,[(3,2,3)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(2,[(2,2,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(2,[(3,3,4)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(1,[(3,0,4)]),(0,[(0,0,2)]),(1,[(0,2,3)]),(2,[(0,0,2)]),(0,[(1,0,2)]),(1,[(1,2,3)]),(2,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,2,3)]),(2,[(2,0,2)]),(0,[(2,0,2)]),(1,[(2,2,3)]),(2,[(3,0,2)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(2,[(3,0,4)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(1,[(3,3,4)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(2,[(3,2,4)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(1,[(3,2,4)]),(0,[(0,3,4)]),(0,[(0,1,2),(0,3,5)]),(0,[(0,1,2),(2,3,5)]),(2,[(0,0,3),(2,4,5)]),(0,[(0,1,2),(0,4,5)]),(0,[(0,1,2),(2,4,5)]),(1,[(0,0,3),(2,4,5)]),(0,[(0,1,2),(1,1,2)]),(1,[(0,0,3),(1,0,3)]),(2,[(0,0,3),(1,0,3)]),(0,[(0,1,2),(0,1,4)]),(0,[(0,1,2),(3,1,4)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,1,2),(3,2,3)]),(0,[(1,1,2),(0,0,5)]),(1,[(1,0,3),(0,2,5)]),(2,[(1,0,3),(0,2,5)]),(0,[(1,1,2),(3,0,5)]),(1,[(1,0,3),(3,2,5)]),(2,[(1,0,3),(3,2,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(2,1,2),(2,1,5)]),(0,[(2,1,2),(2,3,5)]),(0,[(2,1,2),(2,4,5)]),(0,[(2,1,2),(3,1,2)]),(1,[(2,0,3),(3,0,3)]),(2,[(3,0,3),(2,0,3)]),(0,[(2,1,2),(0,2,3)]),(0,[(3,1,2),(2,3,5)]),(0,[(3,1,2),(2,4,5)]),(0,[(3,1,2),(0,1,4)]),(1,[(0,0,2),(2,1,5)]),(2,[(0,2,3),(2,1,5)]),(0,[(0,0,1),(2,3,5)]),(2,[(0,2,3),(2,4,5)]),(0,[(0,0,1),(2,4,5)]),(0,[(0,0,1),(3,0,3)]),(0,[(1,0,1),(0,1,4)]),(0,[(1,0,1),(0,2,5)]),(1,[(1,0,2),(0,3,5)]),(2,[(1,2,3),(0,0,5)]),(0,[(1,0,1),(3,2,5)]),(1,[(1,0,2),(3,3,5)]),(2,[(1,2,3),(3,0,5)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(0,4,5)]),(0,[(3,0,1),(2,0,1)]),(1,[(2,0,2),(3,0,2)]),(2,[(3,2,3),(2,2,3)]),(0,[(3,0,1),(0,1,4)]),(0,[(2,0,1),(2,3,5)]),(0,[(2,0,1),(2,4,5)]),(0,[(0,1,3),(2,2,5)]),(2,[(0,3,4),(2,0,5)]),(0,[(0,1,3),(0,4,5)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,1,3),(0,1,4)]),(0,[(0,1,3),(3,1,4)]),(0,[(3,1,3),(2,2,5)]),(0,[(3,1,3),(2,4,5)]),(0,[(3,1,3),(0,1,4)]),(0,[(0,1,4),(2,2,5)]),(1,[(0,0,4),(2,3,5)]),(0,[(0,1,4),(2,3,5)]),(0,[(0,1,4),(0,3,4)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(2,3,5)]),(1,[(0,2,3),(2,1,5)]),(2,[(0,0,2),(2,1,5)]),(0,[(0,0,2),(2,3,5)]),(0,[(0,0,2),(2,4,5)]),(1,[(0,2,3),(2,4,5)]),(0,[(0,0,2),(3,0,4)]),(0,[(1,0,2),(0,1,5)]),(1,[(1,2,3),(0,0,5)]),(2,[(1,0,2),(0,3,5)]),(0,[(1,0,2),(3,1,5)]),(1,[(1,2,3),(3,0,5)]),(2,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(0,2,3)]),(0,[(1,0,2),(0,3,5)]),(0,[(1,0,2),(0,4,5)]),(0,[(3,0,2),(2,0,2)]),(1,[(3,2,3),(2,2,3)]),(2,[(2,0,2),(3,0,2)]),(0,[(3,0,2),(0,2,3)]),(0,[(2,0,2),(2,3,5)]),(0,[(2,0,2),(2,4,5)]),(0,[(0,2,3),(2,1,5)]),(2,[(0,0,4),(2,3,5)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,3),(0,2,4)]),(0,[(0,2,3),(3,2,4)]),(0,[(0,2,3),(0,3,4)]),(0,[(3,2,3),(2,1,5)]),(0,[(3,2,3),(2,4,5)]),(0,[(3,2,3),(0,2,4)]),(0,[(0,2,4),(2,1,5)]),(1,[(0,3,4),(2,0,5)]),(0,[(0,2,4),(2,3,5)]),(0,[(3,2,4),(2,1,5)]),(0,[(3,2,4),(2,3,5)]),(0,[(0,0,3),(2,4,5)]),(0,[(0,0,3),(3,0,4)]),(0,[(3,0,3),(2,1,5)]),(2,[(3,2,4),(2,3,5)]),(0,[(3,0,3),(2,2,5)]),(2,[(3,2,4),(2,0,5)]),(1,[(0,2,4)]),(0,[(3,0,3),(2,4,5)]),(0,[(3,0,3),(0,0,4)]),(0,[(0,0,4),(2,3,5)]),(0,[(3,0,4),(2,1,5)]),(1,[(3,2,4),(2,0,5)]),(0,[(3,0,4),(2,2,5)]),(1,[(3,2,4),(2,3,5)]),(2,[(0,2,4)]),(0,[(3,0,4),(2,3,5)]),(1,[(1,0,4)]),(1,[(2,0,4)]),(0,[(0,3,4),(2,1,5)]),(2,[(2,3,4)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(0,[(0,3,4),(2,2,5)]),(2,[(2,0,4)]),(1,[(1,2,4)]),(2,[(1,2,4)]),(1,[(2,2,4)]),(0,[(0,1,2),(1,1,2),(3,5,6)]),(1,[(0,0,3),(1,0,3),(3,5,6)]),(2,[(0,0,3),(1,0,3),(3,5,6)]),(0,[(0,1,2),(1,1,2),(0,0,6)]),(1,[(0,0,3),(1,0,3),(0,2,6)]),(2,[(0,0,3),(1,0,3),(0,2,6)]),(1,[(0,0,3),(1,4,5)]),(0,[(1,0,1),(0,1,4),(0,2,5)]),(2,[(0,3,4),(1,0,5)]),(1,[(0,0,4),(1,3,5)]),(2,[(0,0,4),(1,3,5)]),(0,[(1,0,2),(0,1,5),(0,2,3)]),(1,[(0,3,4),(1,0,5)]),(1,[(2,0,4),(3,0,4)]),(1,[(2,3,4),(3,3,4)]),(1,[(0,2,4),(1,2,4)]),(1,[(2,2,4),(3,2,4)]),(1,[(3,2,4),(1,0,5)]),(1,[(3,2,4),(1,3,5)]),(1,[(0,0,3),(1,0,3),(1,4,5)]),(1,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(0,0,3),(1,0,3),(0,2,6),(1,4,5)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(6,0),(4,0),(14,0),(28,0),(17,0),(0,15)],0x98aa8480f080000098aa8480f080000000000000000000000000000000000000010121000001fd55010121000000000000000000000000000000000000000000010000000f6aacc80100000000000000000000000000000000000000000000000100302000003faa0100302000000000000000000000000000000000000000000004000f0800000f0004000f08000000000000000000000000000000000000000011203c0000003f0011203c00000000000000000000000000000000000000000e2acc80000000000e2acc800000000000000000000000000000000000000000322a0c00f0800000322a0c00f08000000000000000000000000000000000000054224c007080000054224c00708000000000000000000000000000000000000014020480f080000014020480f0800000000000000000000000000000000000000400cc80308000000400cc80308000000000000000000000000000000000000002aa44801080000002aa448010800000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,243]
def b5_P : List Nat := [139,105,64,196,17,63,197,72,104,21,199,73,70,140,20,60,12,37,52,200,67,18,103,39,57,138,44,34,55,195,97,204,127,132,133,207,164,14,27,26,36,54,47,174,16,19,22,25,28,31,38,40,43,46,49,53,59,62,198,82,90,96,186,203,118,205,154,190,179,181,71,15,23,30,29,116,45,151,50,13,35,56,58,61,79,99,107,83,91,136,142,171,173,74,76,78,81,84,85,87,89,92,94,95,100,102,106,109,110,111,114,33,32,121,124,125,126,128,129,130,134,42,41,141,144,145,146,147,150,153,156,157,158,159,160,167,170,172,175,178,180,182,183,185,189,192,48,216,214,215,201,202,206,208,209,210,211,212,213,65,66,68,69,75,77,80,86,88,93,98,101,108,112,113,115,117,119,120,122,123,131,135,137,143,148,149,152,155,161,162,163,165,166,168,169,176,177,184,187,188,191,193,194,24,51]
noncomputable def b5_D9 : List StD := ([
([a0,c6,c5,c0,b0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D8 : List StD := ([
([e9,a0,c6,c5,c0,b0,c7],0x1019b19a00019a019b000000690690069000000069),
([f2,a0,c6,c5,c0,b0,c7],0x105b2ab0000002ab05b0006e06e0006e0000006e),
([e6,a0,c6,c5,c0,b0,c7],0x100002800028000079000790790280000079),
([g0,a0,c6,c5,c0,b0,c7],0x1000006000600007a007a07a00600007a),
([i7,a0,c6,c5,c0,b0,c7],0x1052e0000002e050005d05d0005d0000005d),
([p4,a0,c6,c5,c0,b0,c7],0x1019f39d00000000006f06f006f00000006f),
([h9,a0,c6,c5,c0,b0,c7],0x100000005a0000780007807800000078),
([q7,a0,c6,c5,c0,b0,c7],0x1000000003900001aa0001aa0000001aa),
([i8,a0,c6,c5,c0,b0,c7],0x101f1a0001a01f0000005e05e005e00000005e),
([p3,a0,c6,c5,c0,b0,c7],0x101e91e800000000006a06a0006a0000006a),
([n6,a0,c6,c5,c0,b0,c7],0x100005900000001a90001a900000001a9),
([j5,a0,c6,c5,c0,b0,c7],0x1000003800000006b006b06b0000006b),
([a0,d5,c6,c5,c0,b0,c7],0x1000000000000000029029029029029029),
([a0,k6,c6,c5,c0,b0,c7],0x1019939c0000000000000005f05f0005f05f),
([a0,d9,c6,c5,c0,b0,c7],0x100000000000000003c003c03c03c03c),
([a0,d4,c6,c5,c0,b0,c7],0x100000000000000002a02a02a02a02a02a),
([a0,c6,d0,c5,c0,b0,c7],0x101fb1fa0000000000000006c06c006c06c0),
([a0,c6,d1,c5,c0,b0,c7],0x100000000000000002b02b02b02b02b02b),
([a0,c6,d6,c5,c0,b0,c7],0x1000000000000000003d03d03d03d03d),
([a0,c6,c5,h8,c0,b0,c7],0x104e1980000000000000001a801a8001a800),
([a0,c6,c5,d8,c0,b0,c7],0x100000000000000001ab01ab001ab00),
([a0,c6,c5,d2,c0,b0,c7],0x100000000000000001ac01ac001ac00),
([a0,c6,c5,c0,m5,b0,c7],0x10584f0000004f058000000006806806800680),
([a0,c6,c5,c0,i9,b0,c7],0x103b19d000000000019d03b00006d06d06d0006d),
([a0,c6,c5,c0,c9,b0,c7],0x10000000000000000003030303)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([f2,p4,a0,c6,b0,c7],0x102f92fa00028802880000000000),
([e9,p3,a0,c5,b0,c7],0x102dd2de0001de01de0000000000),
([i7,i8,a0,c0,b0,c7],0x107d1b90001cd01cd0000000000),
([z2,a0,c6,c5,b0,c7],0x107c1b80000001c901c90000000),
([F3,a0,c6,c0,b0,c7],0x101af2dc0000001db01db0000000),
([G0,a0,c5,c0,b0,c7],0x101bb2f80000001fc01fc0000000),
([n7,c6,c5,c0,b0,c7],0x104a4b00000000004b04a000),
([p6,c6,c5,c0,b0,c7],0x107e3f00000000003f07e000),
([a0,c6,c5,i0,b0,c7],0x101ad2ce00000000001c801c8000),
([a0,c6,i3,c0,b0,c7],0x1019200020190000002f02f002f0),
([a0,i5,c5,c0,b0,c7],0x1011e0000001e010003a03a0003a),
([a0,d5,h8,c0,b0,c7],0x10181c0000001c01800018f018f00018f),
([e9,f2,a0,c6,c5,b0,c7],0x1000000000000000000000),
([e9,e6,a0,c6,c5,b0,c7],0x1000000000000000000000),
([f2,g0,a0,c6,c5,b0,c7],0x1000000000000000000000),
([e6,g0,a0,c6,c5,b0,c7],0x1000000000000000000000),
([e6,a0,k6,c6,c5,b0,c7],0x1000000000000002db0000000),
([g0,a0,c6,d0,c5,b0,c7],0x100000000000002ef00000000),
([h9,a0,d5,c6,c0,b0,c7],0x10000000000000002cd000000),
([j5,a0,d5,c5,c0,b0,c7],0x10000000000000002cc000000),
([g4,a0,c6,c5,c0,b0,c7],0x1000000038f02a800000007f0000007f),
([g5,a0,c6,c5,c0,b0,c7],0x1000039902a900000000018c000000018c),
([g0,a0,c6,c5,d8,b0,c7],0x1000000000000638b000000000),
([s0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([v0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([e9,a0,d4,c5,c0,b0,c7],0x1019a00000000001df00000000001df),
([F5,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([f2,a0,c6,d1,c0,b0,c7],0x105b00000000000289000000000289),
([y5,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([A1,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([e6,a0,c6,c5,d2,b0,c7],0x1000000000002838c0000000000),
([A3,a0,c6,c5,c0,b0,c7],0x1000000000000000028060000),
([G7,a0,c6,c5,c0,b0,c7],0x10280000000000000005c0000038d),
([G6,a0,c6,c5,c0,b0,c7],0x10600000000000000006000038a),
([i7,a0,c6,d1,c0,b0,c7],0x105000000000001ce0000000001ce),
([j8,a0,c6,c5,c0,b0,c7],0x100000002e04d00000000000002ff),
([g7,a0,c6,c5,c0,b0,c7],0x1000000018b05000000028a00000028a),
([q7,a0,c6,d1,c0,b0,c7],0x100000000000028d00000000028d),
([h9,a0,c6,d6,c0,b0,c7],0x1000000000000002fe0000000),
([k9,a0,c6,c5,c0,b0,c7],0x105a00000000000000000000388),
([j7,a0,c6,c5,c0,b0,c7],0x1039000000000028b000000000028b),
([v3,a0,c6,c5,c0,b0,c7],0x1000000000000001f900000001f9),
([U0,a0,c6,c5,c0,b0,c7],0x101fa1ba000000000000000000002ee),
([i8,a0,d4,c5,c0,b0,c7],0x101a00000000001d800000000001d8),
([i4,a0,c6,c5,c0,b0,c7],0x100001a0490000000001ed00000001ed),
([h7,a0,c6,c5,c0,b0,c7],0x1000018901f00000000000000002e8),
([j5,a0,d9,c5,c0,b0,c7],0x10000000000000002eb000000),
([n6,a0,d4,c5,c0,b0,c7],0x1000000000001ec00000000001ec),
([j6,a0,c6,c5,c0,b0,c7],0x1059000000000001ee0000000001ee),
([k8,a0,c6,c5,c0,b0,c7],0x1038000000000000000000002ea),
([D2,a0,c6,c5,c0,b0,c7],0x101991ae000000000000000000002da),
([F2,a0,c6,c5,c0,b0,c7],0x10000000000000001d90000001d9),
([g6,a0,c6,c5,c0,b0,c7],0x102d000000000000000000002c9),
([j1,a0,c6,c5,c0,b0,c7],0x101d000000000000000000002cb),
([a0,d5,c6,d1,c0,b0,c7],0x1000000000000000001bf00001bf),
([a0,f9,c6,c5,c0,b0,c7],0x10000000000000000000002c8),
([a0,d5,d4,c5,c0,b0,c7],0x100000000000000001be000001be),
([a0,g8,c6,c5,c0,b0,c7],0x10000000000000000000002ca),
([a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000002cf),
([a0,G5,c6,c5,c0,b0,c7],0x1000000000000000000000389),
([a0,w3,c6,c5,c0,b0,c7],0x100000000000000000001f8001f8),
([a0,w4,c6,c5,c0,b0,c7],0x10000000000000000000028f028f),
([a0,F8,c6,c5,c0,b0,c7],0x10000000000000000000002ec),
([a0,d4,c6,c5,c0,c9,b0],0x1000000000000000001ef0001ef0),
([a0,q9,c6,c5,c0,b0,c7],0x10000000018d00000000000029c029c),
([a0,s7,c6,c5,c0,b0,c7],0x100000001bc00000000000002990299),
([a0,i5,c6,c5,c0,b0,c7],0x100000001e010000000000003a03a),
([a0,d9,d4,c5,c0,b0,c7],0x100000000000000001ea000001ea),
([a0,k7,c6,c5,c0,b0,c7],0x10000000000000000000002e9),
([a0,T9,c6,c5,c0,b0,c7],0x10000000000000000000002ed),
([a0,c6,T8,c5,c0,b0,c7],0x100000000000000001eb00001eb0),
([a0,c6,E9,c5,c0,b0,c7],0x1000000000000000000002df0),
([a0,c6,F6,c5,c0,b0,c7],0x101e800000000000000019c000019c019c),
([a0,c6,z6,c5,c0,b0,c7],0x1000001f0000000000000002d90),
([a0,c6,w1,c5,c0,b0,c7],0x101a0001a0000000000001cf00001cf0),
([a0,c6,w6,c5,c0,b0,c7],0x10000018e0000000000000029d029d0),
([a0,c6,p0,c5,c0,b0,c7],0x100001bd00000000000000029a029a0),
([a0,c6,i3,c5,c0,b0,c7],0x100002019000000000000002f02f0),
([a0,c6,d1,c5,c0,c9,c7],0x10000000000000000028e0028e00),
([a0,c6,d1,d6,c0,b0,c7],0x10000000000000000028c0028c00),
([a0,c6,k1,c5,c0,b0,c7],0x1000000000000000000002fc0),
([a0,c6,U3,c5,c0,b0,c7],0x1000000000000000002980002980),
([a0,c6,c5,U2,c0,b0,c7],0x100000000000000000002fd00),
([a0,c6,c5,G1,c0,b0,c7],0x1019f000000000000000019e0019e019e0),
([a0,c6,c5,U1,c0,b0,c7],0x100000000000000000002fb00),
([a0,c6,c5,w0,c0,b0,c7],0x105000000000005000001cc001cc00),
([a0,c6,c5,z5,c0,b0,c7],0x1000000000002e000000002d800),
([a0,c6,c5,z3,c0,b0,c7],0x104e00000000000000001ca001ca00),
([a0,c6,c5,F1,c0,b0,c7],0x101980000000000000001cb0001cb00),
([a0,c6,c5,A5,c0,b0,c7],0x1029e000000000000000029f0029f00),
([a0,c6,c5,c0,A4,b0,c7],0x105c00000000000000029b0029b000),
([a0,c6,c5,c0,q4,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,w2,b0,c7],0x105800000000000000001dc01dc000),
([a0,c6,c5,c0,s1,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,F4,b0,c7],0x104f0000000000000001dd001dd000),
([a0,d4,c5,c0,m5,b0,c7],0x104f0000000000000001da001da000),
([a0,c6,c5,c0,z9,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,A0,b0,c7],0x103b00000000000000001fe01fe000),
([a0,c6,d1,c0,i9,b0,c7],0x103b00000000000000001fd01fd000),
([a0,c6,c5,c0,s4,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,q8,b0,c7],0x1019d0000000000000001ff001ff000),
([a0,c6,c5,c0,w5,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,A6,c7],0x1000039a002aa000000000000000),
([q7,n6,a0,c6,c5,c0,b0,c7],0x100005900003900000000000000000000),
([h9,j5,a0,c6,c5,c0,b0,c7],0x10000038005a000000000000000000000),
([s0,a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([e6,a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g6,a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([j1,a0,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,q9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([e6,a0,s7,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([v0,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([F5,a0,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([f2,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([f2,a0,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([e6,a0,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([F7,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([i7,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([F9,a0,d4,c6,c5,c0,b0,c7],0x100000002e000000000000000000000),
([i7,a0,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([q7,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([h9,a0,d4,c6,c5,c0,b0,c7],0x100000005a000000000000000000000),
([h7,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([i4,a0,d4,c6,c5,c0,b0,c7],0x100000001a000000000000000000000),
([k8,a0,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([j6,a0,d4,c6,c5,c0,b0,c7],0x1000000059000000000000000000000),
([a0,f9,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,g8,d5,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,f9,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d5,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,g8,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d5,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,k7,d9,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,k7,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d9,d4,c6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,c6,w6,c5,c0,b0,c7],0x10000000000000000000000000000),
([e6,a0,c6,p0,c5,c0,b0,c7],0x10000000000000000000000000000),
([e9,a0,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([e9,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([y5,a0,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([A1,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([e6,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g7,a0,c6,d1,c5,c0,b0,c7],0x100000500000000000000000000000),
([j8,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([j7,a0,c6,d1,c5,c0,b0,c7],0x1000003900000000000000000000000),
([k9,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([G2,a0,c6,d1,c5,c0,b0,c7],0x1000001f00000000000000000000000),
([i8,a0,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([G4,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([i8,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([j5,a0,c6,d1,c5,c0,b0,c7],0x1000003800000000000000000000000),
([n6,a0,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,f9,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d5,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,g8,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d5,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d4,c6,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,d9,c6,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,c6,k1,d1,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,c6,k1,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([a0,c6,d1,d6,c5,c0,b0,c7],0x10000000000000000000000000000),
([g0,a0,c6,c5,A5,c0,b0,c7],0x10029e00000000000000000000000000),
([e6,a0,c6,c5,c0,A4,b0,c7],0x1000005c00000000000000000000000),
([a0,d9,c6,c5,z4,c0,b0,c7],0x10000000000000000000000000000),
([a0,d4,c6,c5,z8,c0,b0,c7],0x10000000000019800000000000000000),
([g4,a0,c6,c5,c0,c9,b0,c7],0x102a8000000000000000000000000000),
([g5,a0,c6,c5,c0,c9,b0,c7],0x102a9000000000000000000000000000),
([H0,a0,c6,c5,c0,c9,b0,c7],0x1039b0000000000000000000000000003),
([e9,a0,c6,c5,c0,c9,b0,c7],0x1019b000000000000000000000000000),
([f2,a0,c6,c5,c0,c9,b0,c7],0x105b000000000000000000000000000),
([A3,a0,c6,c5,c0,c9,b0,c7],0x106000000000000000000000000000),
([i7,a0,c6,c5,c0,c9,b0,c7],0x105000000000000000000000000000),
([p4,a0,c6,c5,c0,c9,b0,c7],0x1019f000000000000000000000000000),
([G9,a0,c6,c5,c0,c9,b0,c7],0x1039000000000000000000000000000),
([i8,a0,c6,c5,c0,c9,b0,c7],0x101f000000000000000000000000000),
([p3,a0,c6,c5,c0,c9,b0,c7],0x101e9000000000000000000000000000),
([G8,a0,c6,c5,c0,c9,b0,c7],0x1038000000000000000000000000000),
([a0,d5,c6,c5,c0,q4,b0,c7],0x10000000000000000000000000000),
([a0,c6,d1,c5,A2,c0,b0,c7],0x1000000004e00000000000000000000),
([a0,c6,d6,c5,G3,c0,b0,c7],0x10000000000000000000000000000),
([a0,d9,c6,c5,c0,s1,b0,c7],0x10000000000000000000000000000),
([a0,d4,c6,c5,c0,z9,b0,c7],0x10000000000000000000000000000),
([a0,d5,c6,c5,c0,c9,b0,c7],0x10000000000000000000000000000),
([a0,d9,c6,c5,c0,i9,b0,c7],0x10000000000000000000000000000),
([a0,d4,c6,c5,c0,i9,b0,c7],0x10000000000000000000000000000),
([a0,k6,c6,c5,c0,c9,b0,c7],0x101990000000000000000000000000003),
([a0,k7,c6,c5,c0,c9,b0,c7],0x10000000000000000000000000000),
([a0,c6,d1,c5,c0,m5,b0,c7],0x10000000000000000000000000000),
([a0,c6,d6,c5,c0,m5,b0,c7],0x10000000000000000000000000000),
([a0,c6,d1,c5,c0,s4,b0,c7],0x10000000000000000000000000000),
([a0,c6,d6,c5,c0,w5,b0,c7],0x10000000000000000000000000000),
([a0,c6,d0,c5,c0,c9,b0,c7],0x101fb0000000000000000000000000030),
([a0,c6,k1,c5,c0,c9,b0,c7],0x10000000000000000000000000000),
([a0,c6,c5,h8,c0,c9,b0,c7],0x104e000000000000000000000000000),
([a0,c6,c5,w7,c0,c9,b0,c7],0x105c000000000000000000000000000),
([a0,c6,c5,c0,m5,c9,b0,c7],0x1058000000000000000000000000000),
([a0,c6,c5,c0,i9,c9,b0,c7],0x103b000000000000000000000000000),
([a0,c6,c5,c0,c9,b0,e0,c7],0x10038e000000000000000000000300000),
([a0,c6,c5,c0,c9,b0,p7,c7],0x100398000000000000000000000300000),
([a0,c6,c5,c0,c9,b0,A6,c7],0x1002aa00000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([j9,a0,c0,b0,c7],0x10470003e03e00704003e),
([a0,d5,i0,b0,c7],0x101b2c0002c01b007b07b007b),
([l0,a0,c6,c5,c0,b0],0x1000000000000000),
([l4,a0,c6,c5,c0,c7],0x1000000000000000),
([j9,a0,d5,c0,b0,c7],0x10000704000003e00000),
([p9,a0,c6,c0,b0,c7],0x1000000000000000),
([q0,a0,c5,c0,b0,c7],0x1000000000000000),
([a0,c6,B1,c0,b0,c7],0x1000000000000000),
([a0,B0,c5,c0,b0,c7],0x1000000000000000),
([a0,d4,i3,c0,b0,c7],0x1020002000000022b80000),
([a0,i5,d1,c0,b0,c7],0x10100000001000012b9000),
([g0,j7,a0,c6,c5,c0,b0],0x1000000000000000000000),
([e6,j6,a0,c6,c5,c0,c7],0x1000000000000000000000),
([j7,j5,a0,c6,c5,c0,b0],0x1000000000000000000000),
([q7,k8,a0,c6,c5,c0,b0],0x1000000000000000000000),
([k9,n6,a0,c6,c5,c0,c7],0x1000000000000000000000),
([h9,j6,a0,c6,c5,c0,c7],0x1000000000000000000000),
([H0,A3,a0,c6,c5,b0,c7],0x102bd00000000000000000000),
([e9,f2,a0,c6,d1,b0,c7],0x1000000000000000000000),
([e9,f2,a0,d4,c5,b0,c7],0x1000000000000000000000),
([f2,g0,a0,c6,d1,b0,c7],0x1000000000000000000000),
([e9,e6,a0,d4,c5,b0,c7],0x1000000000000000000000),
([g0,v3,a0,c6,c5,b0,c7],0x1000000000000000000000),
([e6,F2,a0,c6,c5,b0,c7],0x1000000000000000000000),
([l0,a0,f9,c6,c5,c0,b0],0x1000000000000000000000),
([j1,a0,d5,d4,c5,c0,b0],0x1000000000000000000000),
([j1,a0,g8,c6,c5,c0,b0],0x100000001d00000000000000),
([l0,a0,d5,c6,c5,c0,b0],0x1000000000000000000000),
([g6,a0,d5,c6,d1,c0,c7],0x1000000000000000000000),
([g6,a0,f9,c6,c5,c0,c7],0x100000002d00000000000000),
([l4,a0,g8,c6,c5,c0,c7],0x1000000000000000000000),
([l4,a0,d5,c6,c5,c0,c7],0x1000000000000000000000),
([k8,a0,d9,d4,c5,c0,b0],0x1000000000000000000000),
([k8,a0,k7,c6,c5,c0,b0],0x1000000000000000000000),
([j6,a0,d4,c6,c5,c0,c9],0x1000000000000000000000),
([k8,a0,d4,c6,c5,c0,b0],0x1000000000000000000000),
([j6,a0,d9,d4,c5,c0,c7],0x1000000000000000000000),
([j6,a0,k7,c6,c5,c0,c7],0x1000000000000000000000),
([j6,a0,d9,c6,c5,c0,c7],0x1000000000000000000000),
([l0,a0,d9,c6,c5,c0,b0],0x1000000000000000000000),
([j1,a0,d4,c6,c5,c0,b0],0x1000000000000000000000),
([g6,a0,d9,c6,c5,c0,c7],0x1000000000000000000000),
([l4,a0,d4,c6,c5,c0,c7],0x100002d00000000000000000),
([f2,a0,q9,c6,c5,b0,c7],0x1000000000000000000000),
([e6,a0,q9,c6,c5,b0,c7],0x1000000000000000000000),
([a0g,a0,d4,c6,c5,b0,c7],0x100001b800000000000000000),
([e6,a0,c6,Y0,c5,b0,c7],0x1000000000000000000000),
([h9,j5,a0,d5,c0,b0,c7],0x1000000000000000000000),
([g5,p4,a0,c6,c0,b0,c7],0x1000000000000000000000),
([g5,G9,a0,c6,c0,b0,c7],0x102bb00000000000000000000),
([j8,h9,a0,c6,c0,b0,c7],0x1000000000000000000000),
([f2,p4,a0,c6,c9,b0,c7],0x1000000000000000000000),
([g5,i8,a0,c6,c0,b0,c7],0x1000000000000000000000),
([f2,i4,a0,c6,c0,b0,c7],0x1000000000000000000000),
([F9,i4,a0,c6,c0,b0,c7],0x100001b900000000000000000),
([i7,i4,a0,c6,c0,b0,c7],0x1000000000000000000000),
([F7,h7,a0,c6,c0,b0,c7],0x1000000000000000000000),
([i7,h7,a0,c6,c0,b0,c7],0x1000000000000000000000),
([h9,j1,a0,c6,c0,b0,c7],0x1000000000000000000000),
([j7,a0,c6,d1,c5,c0,c9],0x1000000000000000000000),
([j7,a0,c6,d1,d6,c0,b0],0x1000000000000000000000),
([j7,a0,c6,k1,c5,c0,b0],0x1000000000000000000000),
([j7,a0,c6,d6,c5,c0,b0],0x1000000000000000000000),
([k9,a0,c6,d1,d6,c0,c7],0x1000000000000000000000),
([k9,a0,c6,k1,c5,c0,c7],0x1000000000000000000000),
([k9,a0,c6,d1,c5,c0,c7],0x1000000000000000000000),
([l0,a0,c6,d1,c5,c0,b0],0x1001d0000000000000000000),
([j1,a0,c6,d6,c5,c0,b0],0x1000000000000000000000),
([g6,a0,c6,d1,c5,c0,c7],0x1000000000000000000000),
([l4,a0,c6,d6,c5,c0,c7],0x1000000000000000000000),
([e9,a0,c6,p0,c5,b0,c7],0x1000000000000000000000),
([g0,a0,c6,p0,c5,b0,c7],0x1000000000000000000000),
([a0S,a0,c6,d1,c5,b0,c7],0x10007c000000000000000000),
([g0,a0,c6,c5,a0C,b0,c7],0x1000000000000000000000),
([a0,d4,c6,d1,c5,c0,c9],0x1000000000000000000000),
([a0,c6,w1,d6,c5,c0,b0],0x1000000000000000000000),
([a0,c6,z6,d1,c5,c0,c7],0x1000000000000000000000),
([h9,a0,d5,d4,c0,b0,c7],0x1000000000000000000000),
([h9,a0,g8,c6,c0,b0,c7],0x1000000000000000000000),
([h9,a0,w3,c6,c0,b0,c7],0x1000000000000000000000),
([h7,a0,f9,c6,c0,b0,c7],0x1000000000000000000000),
([i4,a0,d5,d4,c0,b0,c7],0x1000000000000000000000),
([i4,a0,g8,c6,c0,b0,c7],0x1000000000000000000000),
([i4,a0,d5,c6,c0,b0,c7],0x1000000000000000000000),
([h7,a0,d5,c6,c0,b0,c7],0x1000000000000000000000),
([p9,a0,k7,c6,c0,b0,c7],0x1000000000000000000000),
([p9,a0,d9,c6,c0,b0,c7],0x1000000000000000000000),
([p9,a0,d4,c6,c0,b0,c7],0x1000018900000000000000000),
([a0,d4,c6,c5,z5,c0,b0],0x1000000000000000000000),
([a0,d9,c6,c5,w0,c0,c7],0x1000000000000000000000),
([g4,i7,a0,c5,c0,b0,c7],0x1000000000000000000000),
([e9,g7,a0,c5,c0,b0,c7],0x1000000000000000000000),
([g4,p3,a0,c5,c0,b0,c7],0x1000000000000000000000),
([g4,G8,a0,c5,c0,b0,c7],0x102ba00000000000000000000),
([j8,G4,a0,c5,c0,b0,c7],0x1000000000000000000000),
([j8,i8,a0,c5,c0,b0,c7],0x1000000000000000000000),
([g7,G2,a0,c5,c0,b0,c7],0x1000007d0000000000000000),
([g7,i8,a0,c5,c0,b0,c7],0x1000000000000000000000),
([a0,d5,c6,V3,c0,b0,c7],0x1000000000000000000000),
([h7,j5,a0,c5,c0,b0,c7],0x1000000000000000000000),
([e9,p3,a0,c5,c9,b0,c7],0x1000000000000000000000),
([j5,g6,a0,c5,c0,b0,c7],0x1000000000000000000000),
([a0v,n7,c6,c5,c0,b0,c7],0x10000000000004a000000000),
([a0x,n7,c6,c5,c0,b0,c7],0x1000000000004b0000000000),
([X3,p6,c6,c5,c0,b0,c7],0x1000000000000000000000),
([X5,p6,c6,c5,c0,b0,c7],0x1000000000003f0000000000),
([i7,i8,a0,c0,c9,b0,c7],0x107d00000000000000000000),
([g7,a0,d5,d1,c0,b0,c7],0x1000000000000000000000),
([g7,a0,f9,c5,c0,b0,c7],0x1000000000000000000000),
([j8,a0,g8,c5,c0,b0,c7],0x1000000000000000000000),
([j8,a0,d5,c5,c0,b0,c7],0x1000000000000000000000),
([g7,a0,d5,c5,c0,b0,c7],0x1000000000000000000000),
([j5,a0,d5,d1,c0,b0,c7],0x1000000000000000000000),
([j5,a0,f9,c5,c0,b0,c7],0x1000000000000000000000),
([j5,a0,w4,c5,c0,b0,c7],0x1000000000000000000000),
([g5,a0,c6,d0,c0,b0,c7],0x10000000000000018c0000000),
([g4,a0,k6,c5,c0,b0,c7],0x10000000000000007f000000),
([g4,a0,d4,c5,c0,c9,b0],0x1000000000000000000000),
([e9,a0,d4,c5,c0,c9,b0],0x1000000000000000000000),
([G6,a0,c6,c5,c0,c9,b0],0x1000000000000000000000),
([g5,a0,c6,d1,c0,c9,c7],0x1000000000000000000000),
([g5,a0,c6,k1,c0,b0,c7],0x1000000000000000000000),
([g5,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([g4,a0,k7,c5,c0,b0,c7],0x1000000000000000000000),
([g4,a0,d9,c5,c0,b0,c7],0x1000000000000000000000),
([A7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([g4,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([g4,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([g5,a0,c6,d6,c0,b0,c7],0x1000000000000000000000),
([g5,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([W2,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Z0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0J,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0H,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0E,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0I,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0G,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y8,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y5,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y9,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([s0,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([s0,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([v0,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a1k,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1r,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([f2,a0,c6,d1,c0,c9,c7],0x1000000000000000000000),
([A1,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a1l,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1s,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([G7,a0,c6,c5,c0,c9,c7],0x1000000000000000000000),
([W0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([V9,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([H2,a0,c6,i3,c0,b0,c7],0x100000190000000000000000),
([A8,a0,c6,i3,c0,b0,c7],0x10000200000000000000000),
([i7,a0,c6,d1,c0,c9,c7],0x1000000000000000000000),
([j8,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([g7,a0,d9,c5,c0,b0,c7],0x1000000000000000000000),
([a05,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0Z,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([W5,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([j8,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([j8,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0m,a0,c6,c5,c0,b0,c7],0x1000000018b00000000000000),
([a1e,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([g7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([q0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([W4,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([j7,a0,c6,c5,c0,c9,b0],0x1000000000000000000000),
([a1i,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1p,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0D,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0Q,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0P,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y4,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y3,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([k9,a0,c6,c5,c0,c9,c7],0x1000000000000000000000),
([H2,a0,c6,c5,c0,b0,c7],0x100000190000000000000000),
([A8,a0,c6,c5,c0,b0,c7],0x10000200000000000000000),
([a0z,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1q,a0,c6,c5,c0,b0,c7],0x10000018e0000000000000000),
([a1j,a0,c6,c5,c0,b0,c7],0x100001bd00000000000000000),
([i8,a0,d4,c5,c0,c9,b0],0x1000000000000000000000),
([h7,a0,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0h,a0,c6,c5,c0,b0,c7],0x100000490000000000000000),
([a0c,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([X0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([i4,a0,c6,d6,c0,b0,c7],0x1000000000000000000000),
([i4,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([h7,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([Z9,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0s,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([h7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([p9,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([W9,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([k8,a0,c6,c5,c0,c9,b0],0x1000000000000000000000),
([a1g,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1n,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([A9,a0,i5,c5,c0,b0,c7],0x10000000010000000000000),
([I0,a0,i5,c5,c0,b0,c7],0x100000001e00000000000000),
([Z7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([Y2,a0,d4,c5,c0,b0,c7],0x1000000000000000000000),
([Z6,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0l,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a03,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([j6,a0,c6,c5,c0,c9,c7],0x1000000000000000000000),
([A9,a0,c6,c5,c0,b0,c7],0x10000000010000000000000),
([I0,a0,c6,c5,c0,b0,c7],0x100000001e00000000000000),
([X7,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1o,a0,c6,c5,c0,b0,c7],0x10000000018d0000000000000),
([a1h,a0,c6,c5,c0,b0,c7],0x100000001bc00000000000000),
([j1,a0,c6,d1,c0,b0,c7],0x101d00000000000000000000),
([g6,a0,d4,c5,c0,b0,c7],0x102d00000000000000000000),
([U9,a0,c6,c5,c0,b0,c7],0x101d00000000000000000000),
([a0r,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a1d,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([l4,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0b,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0f,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0Y,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0u,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([l0,a0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([e9,a0,d4,c5,z9,b0,c7],0x1000000000000000000000),
([f2,a0,c6,d1,s4,b0,c7],0x1000000000000000000000),
([z2,a0,c6,c5,c9,b0,c7],0x107c00000000000000000000),
([g0,a0,c6,c5,b0,a1f,c7],0x1000000000000000000000),
([e6,a0,c6,c5,b0,a1m,c7],0x1000000000000000000000),
([a0,d5,c6,w6,c0,b0,c7],0x1000000000000000000000),
([a0,d5,c6,p0,c0,b0,c7],0x1000000000000000000000),
([a0,d5,q9,c5,c0,b0,c7],0x1000000000000000000000),
([a0,d5,s7,c5,c0,b0,c7],0x1000000000000000000000),
([a0,d5,d4,c5,c0,c9,b0],0x1000000000000000000000),
([a0,V7,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,V5,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,d5,c6,d1,c0,c9,c7],0x1000000000000000000000),
([a0,d5,d4,d1,c0,b0,c7],0x1000000000000000000000),
([a0,g8,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0,G5,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0,w3,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0,f9,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,U8,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a07,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,I1,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0q,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,H4,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,V1,c6,c5,c0,b0,c7],0x101d00000000000000000000),
([a0,f9,c6,c5,c0,b0,w8],0x1000000000000000000000),
([a0,w4,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0o,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,I3,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,F8,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0a,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,H6,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,V0,c6,c5,c0,b0,c7],0x102d00000000000000000000),
([a0,g8,c6,c5,c0,w9,c7],0x1000000000000000000000),
([a0,V4,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,V6,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,s7,d9,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a09,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,X9,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,q9,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0p,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,B0,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,X8,c6,c5,c0,b0,c7],0x101ae00000000000000000000),
([a0,a0M,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0K,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,F6,c5,c0,c9,b0],0x1000000000000000000000),
([a0,H5,i5,c5,c0,b0,c7],0x1000000000000000000000),
([a0,H7,i5,c5,c0,b0,c7],0x100000001e000001000000000),
([a0,i5,c6,d1,c0,b0,c7],0x1000000000000000000000),
([a0,i5,d9,c5,c0,b0,c7],0x1000000000000000000000),
([a0,H5,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a0U,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,i5,d4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,H7,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a19,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,I6,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,a1t,c6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,Z5,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a08,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,H8,c5,c0,b0,c7],0x1000000000000000000000),
([g6,a0,d5,h8,c0,b0,c7],0x100000000180000000000000),
([j1,a0,d5,h8,c0,b0,c7],0x100000001c00000000000000),
([p6,c6,X4,c5,c0,b0,c7],0x1000000000000000007e0000),
([p6,c6,X6,c5,c0,b0,c7],0x100000000000000003f00000),
([a0,c6,w1,c5,c0,c9,b0],0x1000000000000000000000),
([a0,c6,W8,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0i,c5,c0,b0,c7],0x100000490000000000000000),
([a0,d4,z6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a00,c5,c0,b0,c7],0x1000018900000000000000000),
([a0,c6,a06,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0n,c5,c0,b0,c7],0x1000000000000000000000),
([g5,a0,c6,h8,c0,b0,c7],0x1000000000000000000000),
([q0,a0,k1,c5,c0,b0,c7],0x1000000000000000000000),
([q0,a0,d1,c5,c0,b0,c7],0x1000004d0000000000000000),
([q0,a0,d6,c5,c0,b0,c7],0x1000000000000000000000),
([a0,f9,d5,h8,c0,b0,c7],0x100000000180001c0000000000),
([a0,g8,d5,h8,c0,b0,c7],0x100000001c0000018000000000),
([F3,a0,c6,c0,c9,b0,c7],0x101af00000000000000000000),
([i4,a0,c6,c0,i9,b0,c7],0x1000000000000000000000),
([p9,a0,c6,c0,c9,b0,c7],0x104900000000000000000000),
([n7,c6,c5,a0w,c0,b0,c7],0x1000000000000000004a0000),
([n7,c6,c5,a0y,c0,b0,c7],0x100000000000000004b00000),
([a0,f9,c6,z4,c0,b0,c7],0x1000000000001880000000000),
([a0,d5,d4,z8,c0,b0,c7],0x1000000000000000000000),
([a0,g8,c6,z8,c0,b0,c7],0x100000001c0000048000000000),
([a0,c6,p0,d1,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0X,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0B,c5,c0,b0,c7],0x101ba00000000000000000000),
([a0,c6,w6,d6,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a1c,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,B1,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0A,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,H1,i3,c0,b0,c7],0x1000001900200000000000000),
([a0,c6,H3,i3,c0,b0,c7],0x1000000000000000000000),
([a0,c6,Z3,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,Z1,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,i3,d1,c0,b0,c7],0x1000000000000000000000),
([a0,c6,H1,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,E2,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,i3,d6,c0,b0,c7],0x1000000000000000000000),
([a0,c6,H3,c5,c0,b0,c7],0x1000000000000000000000),
([a0,d4,i3,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,a0j,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,I4,c5,c0,b0,c7],0x1000000000000000000000),
([a0,k7,c6,n8,c0,b0,c7],0x1000000000000000000000),
([a0,d9,c6,n8,c0,b0,c7],0x1000000000001880000000000),
([a0,d4,c6,n8,c0,b0,c7],0x100000001880000048000000000),
([a0,c6,a1u,c5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,G1,c0,c9,c7],0x1000000000000000000000),
([a0,c6,c5,a0O,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,I2,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,a1b,c0,b0,c7],0x1000000000000000000000),
([a0,d5,c5,V2,c0,b0,c7],0x1000000000000000000000),
([g4,a0,c5,h8,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,w0,c0,c9,c7],0x1000000000000000000000),
([a0,c6,c5,W3,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,a18,c0,b0,c7],0x10000000000004d000000000),
([a0,c6,c5,a0T,c0,b0,c7],0x10000000000018b0000000000),
([a0,c6,c5,a0t,c0,b0,c7],0x1000000000000000000000),
([a0,c6,d1,z5,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,a0e,c0,b0,c7],0x1000000000000000000000),
([g7,a0,c5,c0,m5,b0,c7],0x1000000000000000000000),
([q0,a0,c5,c0,c9,b0,c7],0x104d00000000000000000000),
([G0,a0,c5,c0,c9,b0,c7],0x101bb00000000000000000000),
([a0,d5,d1,A2,c0,b0,c7],0x1000000000000000000000),
([a0,f9,c5,A2,c0,b0,c7],0x1000000001800018a0000000000),
([a0,g8,c5,G3,c0,b0,c7],0x10000000000004c000000000),
([n7,c6,c5,c0,c9,b0,c7],0x1000000000000000000000),
([a0,c6,c5,F1,c0,c9,b0],0x1000000000000000000000),
([p6,c6,c5,c0,c9,b0,c7],0x1000000000000000000000),
([a0,c6,d1,W6,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,z3,c0,c9,c7],0x1000000000000000000000),
([a0,c6,c5,V8,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,r0,c0,b0,c7],0x1000000004800018a0000000000),
([a0,c6,c5,a04,c0,b0,c7],0x1000000000000000000000),
([a0,d4,c5,X1,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,A4,c9,b0],0x1000000000000000000000),
([a0,c6,c5,i0,c9,b0,c7],0x101ad00000000000000000000),
([a0,c6,c5,A5,c0,c9,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a0N,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a0L,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,Z4,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,Z2,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,U6,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,U7,b0,c7],0x1000000000000000000000),
([a0,k1,c5,l5,c0,b0,c7],0x1000000000000000000000),
([a0,d1,c5,l5,c0,b0,c7],0x1000000004c00018a0000000000),
([a0,d6,c5,l5,c0,b0,c7],0x10000000000004c000000000),
([a0,c6,c5,c0,U4,b0,c7],0x1000000000000000000000),
([a0,c6,d1,c0,q4,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,U5,b0,c7],0x1000000000000000000000),
([a0,d4,c5,c0,q4,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,F4,c9,b0],0x1000000000000000000000),
([a0,d4,c5,c0,m5,c9,b0],0x1000000000000000000000),
([a0,c6,c5,c0,w2,c9,c7],0x1000000000000000000000),
([a0,c6,c5,c0,Y6,b0,c7],0x1000000000000000000000),
([a0,d4,c5,c0,w2,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a0k,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a01,b0,c7],0x1000000000000000000000),
([a0,d4,c5,c0,s1,b0,c7],0x1000000000000000000000),
([a0,c6,B1,c0,c9,b0,c7],0x1018e00000000000000000000),
([a0,c6,c5,c0,q8,c9,b0],0x1000000000000000000000),
([a0,c6,c5,c0,A0,c9,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a0F,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a1a,b0,c7],0x1000000000000000000000),
([a0,c6,d1,c0,i9,c9,c7],0x1000000000000000000000),
([a0,c6,d1,c0,q8,b0,c7],0x1000000000000000000000),
([a0,c6,d1,c0,w5,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,a0V,b0,c7],0x1000000000000000000000),
([a0,B0,c5,c0,c9,b0,c7],0x1018d00000000000000000000),
([a0,c6,i3,c0,c9,b0,c7],0x101900000000000000000000),
([a0,d4,c5,c0,c9,b0,e0],0x1000000000000000000000),
([a0,i5,c5,c0,c9,b0,c7],0x10100000000000000000000),
([a1v,c6,c5,c0,c9,b0,c7],0x1000000000000000000000),
([x2,c6,c5,c0,c9,b0,c7],0x1000000000000000000000),
([I5,c6,c5,c0,c9,b0,c7],0x1000000000000000000000),
([a0,c6,d1,c0,b0,a0W,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,W7,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,a0R,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,X2,c7],0x1000000000000000000000),
([a0,d9,c5,c0,b0,a02,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,Z8,c7],0x1000000000000000000000),
([a0,c6,a1x,c0,c9,b0,c7],0x102bf00000000000000000000),
([a0,a1w,c5,c0,c9,b0,c7],0x102be00000000000000000000),
([a0,c6,c5,c0,b0,p8,c7],0x1002af0000000000000000000),
([a0,k7,c5,c0,b0,e0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,Y1,c7],0x1000000000000000000000),
([a0,d4,c5,c0,b0,a0d,c7],0x1000000000000000000000),
([a0,c6,c5,w7,b0,A6,c7],0x1002bc0000000000000000000),
([a0,c6,d1,c0,c9,p7,c7],0x1000000000000000000000),
([a0,c6,k1,c0,b0,p7,c7],0x1000000000000000000000),
([a0,c6,c5,c0,b0,H9,c7],0x1000000000000000000000),
([a0,c6,d6,c0,b0,a17,c7],0x1000000000000000000000),
([a0,d5,h8,c0,c9,b0,c7],0x101800000000000000000000),
([a0,c6,n8,c0,c9,b0,c7],0x104800000000000000000000),
([a0,c5,l5,c0,c9,b0,c7],0x104c00000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([k9,j7,a0,c6,c5,c0],0x1000000000000000),
([j6,k8,a0,c6,c5,c0],0x1000000000000000),
([g5,j7,a0,c6,c0,b0],0x1000000000000000),
([g5,k9,a0,c6,c0,c7],0x1000000000000000),
([i4,j1,a0,c6,c0,b0],0x1000000000000000),
([h7,g6,a0,c6,c0,c7],0x1000000000000000),
([q7,a0,H4,c6,c0,b0],0x1000000000000000),
([j7,a0,w3,c6,c0,b0],0x1000000000000000),
([h9,a0,H6,c6,c0,c7],0x1000000000000000),
([g5,a0,c6,w1,c0,b0],0x1000000000000000),
([g4,k8,a0,c5,c0,b0],0x1000000000000000),
([g4,j6,a0,c5,c0,c7],0x1000000000000000),
([j8,j1,a0,c5,c0,b0],0x1000000000000000),
([g7,g6,a0,c5,c0,c7],0x1000000000000000),
([j8,i4,a0,c0,b0,c7],0x1000000000000000),
([g7,h7,a0,c0,b0,c7],0x1000000000000000),
([a1C,j9,a0,c0,b0,c7],0x1000000000000000),
([a1E,j9,a0,c0,b0,c7],0x1000000000000000),
([j9,g6,a0,c0,b0,c7],0x1000000000000000),
([j9,j1,a0,c0,b0,c7],0x1000000000000000),
([j5,a0,I1,c5,c0,b0],0x1000000000000000),
([n6,a0,I3,c5,c0,c7],0x1000000000000000),
([j6,a0,w4,c5,c0,c7],0x1000000000000000),
([A8,a0,d4,i3,c0,b0],0x1000000000000000),
([I7,a0,c6,i3,c0,b0],0x1000000000000000),
([I7,a0,c6,c5,c0,b0],0x1000000000000000),
([A9,a0,i5,d1,c0,c7],0x1000000000000000),
([I8,a0,i5,c5,c0,c7],0x1000000000000000),
([I8,a0,c6,c5,c0,c7],0x1000000000000000),
([l0,a0,c6,c5,c0,b0],0x1000000000000000),
([j1,a0,c6,c5,c0,w9],0x1000000000000000),
([l4,a0,c6,c5,c0,c7],0x1000000000000000),
([g6,a0,c6,c5,c0,w8],0x1000000000000000),
([a1O,a0,c6,c5,b0,c7],0x102ae00000000000000),
([f2,a0,c6,I2,b0,c7],0x1000000000000000),
([e9,a0,H8,c5,b0,c7],0x1000000000000000),
([a0,d5,d4,d1,c0,c9],0x1000000000000000),
([l0,a0,d5,h8,c0,b0],0x1000000000000000),
([l4,a0,d5,h8,c0,c7],0x1000000000000000),
([g6,a0,d5,i0,b0,c7],0x1000001b0000000000),
([j1,a0,d5,i0,b0,c7],0x100002c00000000000),
([k8,a0,c6,n8,c0,b0],0x1000000000000000),
([j6,a0,c6,n8,c0,c7],0x1000000000000000),
([g5,a0,c6,i0,b0,c7],0x1000000000000000),
([g4,a0,c5,w0,c0,c7],0x1000000000000000),
([j9,a0,f9,c0,b0,c7],0x10000700000000000),
([j9,a0,g8,c0,b0,c7],0x10000040000000000),
([a1A,a0,d5,c0,b0,c7],0x10000700000000000),
([a1y,a0,d5,c0,b0,c7],0x10000040000000000),
([j9,a0,a1D,c0,b0,c7],0x10000000000004000),
([j9,a0,a1F,c0,b0,c7],0x10000000000070000),
([a1N,a0,c6,c0,b0,c7],0x1000000000000000),
([a0,f9,d5,i0,b0,c7],0x1000001b002c00000000),
([a0,g8,d5,i0,b0,c7],0x100002c00001b0000000),
([i4,a0,i5,c0,b0,c7],0x1000000000000000),
([a1G,a0,c6,c0,b0,c7],0x1000000000000000),
([i8,a0,I6,c0,b0,c7],0x1000000000000000),
([p9,a0,c6,c0,b0,c7],0x1000000000000000),
([h7,a0,c6,c0,b0,w8],0x1000000000000000),
([i4,a0,c6,c0,w9,c7],0x1000000000000000),
([a1I,a0,c6,c0,b0,c7],0x10000700000000000),
([a1H,a0,c6,c0,b0,c7],0x1000000000000000),
([j7,a0,c5,l5,c0,b0],0x1000000000000000),
([k9,a0,c5,l5,c0,c7],0x1000000000000000),
([g4,a0,c5,i0,b0,c7],0x1000000000000000),
([a0,c6,a1B,c0,b0,c7],0x1000000000000000),
([g7,a0,i3,c0,b0,c7],0x1000000000000000),
([a1J,a0,c5,c0,b0,c7],0x1000000000000000),
([i7,a0,I4,c0,b0,c7],0x1000000000000000),
([q0,a0,c5,c0,b0,c7],0x1000000000000000),
([g7,a0,c5,c0,b0,w8],0x1000000000000000),
([j8,a0,c5,c0,w9,c7],0x1000000000000000),
([a1M,a0,c5,c0,b0,c7],0x1000000000000000),
([a1L,a0,c5,c0,b0,c7],0x1000000000000000),
([a1K,a0,c5,c0,b0,c7],0x10000040000000000),
([g5,a0,l5,c0,b0,c7],0x1000000000000000),
([g4,a0,n8,c0,b0,c7],0x1000000000000000),
([A7,a0,h8,c0,b0,c7],0x1000000000000000),
([n7,c6,c5,v8,b0,c7],0x1000000000000000),
([a0,c6,c5,r0,c0,c9],0x1000000000000000),
([p6,c6,c5,r5,b0,c7],0x1000000000000000),
([j9,a0,c0,c9,b0,c7],0x10400000000000000),
([a0,d4,c5,c0,w2,c9],0x1000000000000000),
([a0,c6,d1,c0,q8,c9],0x1000000000000000),
([a0,d4,i3,c0,c9,b0],0x1000000000000000),
([x2,d4,c5,c0,c9,b0],0x1000000000000000),
([a0,d4,c5,c0,b0,p8],0x1000000000000000),
([a0,i5,d1,c0,c9,c7],0x1000000000000000),
([I5,c6,d1,c0,c9,c7],0x1000000000000000),
([s8,c6,c5,c0,b0,c7],0x1000000000000000),
([a0,c6,d1,c0,p8,c7],0x1000000000000000),
([a0,d5,r0,c0,b0,c7],0x1000000000000000),
([a0,d5,i0,c9,b0,c7],0x101b00000000000000),
([a0,c5,a1z,c0,b0,c7],0x1000000000000000),
([a0,h8,c0,b0,p8,c7],0x1002ad0000000000000),
([a0,n8,c0,b0,e0,c7],0x1000000000000000),
([a0,l5,c0,b0,p7,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([j9,l0,a0,c0,b0],0x10000000000),
([j9,l4,a0,c0,c7],0x10000000000),
([l0,a0,d5,i0,b0],0x10000000000),
([l4,a0,d5,i0,c7],0x10000000000),
([a0,c6,a1Q,c0,c7],0x10000000000),
([A7,a0,i0,b0,c7],0x10000000000),
([s8,d4,c5,c0,b0],0x10000000000),
([a0,d4,d1,c0,p8],0x10000000000),
([s8,c6,d1,c0,c7],0x10000000000),
([a0,d5,r0,c0,c9],0x10000000000),
([a0,c5,a1R,c0,b0],0x10000000000),
([a0,a1P,c0,b0,c7],0x10000000000),
([a0,i0,b0,p8,c7],0x1002ac00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([s8,d4,d1,c0],0x1000000),
([a0,r0,c0,p8],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D2 : List StD := ([
([s8,r0,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 24 b5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  ))
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
theorem b5_C5x1:lv true b5_T b5_t 4 b5_D4 b5_D5 1:=lF (by decide +kernel)
theorem b5_C5x2:lv true b5_T b5_t 4 b5_D4 b5_D5 2:=lF (by decide +kernel)
theorem b5_C5x3:lv true b5_T b5_t 4 b5_D4 b5_D5 3:=lF (by decide +kernel)
theorem b5_C5x4:lv true b5_T b5_t 4 b5_D4 b5_D5 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  · exact b5_C5x2
  · exact b5_C5x3
  · exact b5_C5x4
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
theorem b5_C6x1:lv true b5_T b5_t 5 b5_D5 b5_D6 1:=lF (by decide +kernel)
theorem b5_C6x2:lv true b5_T b5_t 5 b5_D5 b5_D6 2:=lF (by decide +kernel)
theorem b5_C6x3:lv true b5_T b5_t 5 b5_D5 b5_D6 3:=lF (by decide +kernel)
theorem b5_C6x4:lv true b5_T b5_t 5 b5_D5 b5_D6 4:=lF (by decide +kernel)
theorem b5_C6x5:lv true b5_T b5_t 5 b5_D5 b5_D6 5:=lF (by decide +kernel)
theorem b5_C6x6:lv true b5_T b5_t 5 b5_D5 b5_D6 6:=lF (by decide +kernel)
theorem b5_C6x7:lv true b5_T b5_t 5 b5_D5 b5_D6 7:=lF (by decide +kernel)
theorem b5_C6x8:lv true b5_T b5_t 5 b5_D5 b5_D6 8:=lF (by decide +kernel)
theorem b5_C6x9:lv true b5_T b5_t 5 b5_D5 b5_D6 9:=lF (by decide +kernel)
theorem b5_C6x10:lv true b5_T b5_t 5 b5_D5 b5_D6 10:=lF (by decide +kernel)
theorem b5_C6x11:lv true b5_T b5_t 5 b5_D5 b5_D6 11:=lF (by decide +kernel)
theorem b5_C6x12:lv true b5_T b5_t 5 b5_D5 b5_D6 12:=lF (by decide +kernel)
theorem b5_C6x13:lv true b5_T b5_t 5 b5_D5 b5_D6 13:=lF (by decide +kernel)
theorem b5_C6x14:lv true b5_T b5_t 5 b5_D5 b5_D6 14:=lF (by decide +kernel)
theorem b5_C6x15:lv true b5_T b5_t 5 b5_D5 b5_D6 15:=lF (by decide +kernel)
theorem b5_C6x16:lv true b5_T b5_t 5 b5_D5 b5_D6 16:=lF (by decide +kernel)
theorem b5_C6x17:lv true b5_T b5_t 5 b5_D5 b5_D6 17:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 18 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  · exact b5_C6x1
  · exact b5_C6x2
  · exact b5_C6x3
  · exact b5_C6x4
  · exact b5_C6x5
  · exact b5_C6x6
  · exact b5_C6x7
  · exact b5_C6x8
  · exact b5_C6x9
  · exact b5_C6x10
  · exact b5_C6x11
  · exact b5_C6x12
  · exact b5_C6x13
  · exact b5_C6x14
  · exact b5_C6x15
  · exact b5_C6x16
  · exact b5_C6x17
  ))
theorem b5_C7x0:lv true b5_T b5_t 6 b5_D6 b5_D7 0:=lF (by decide +kernel)
theorem b5_C7x1:lv true b5_T b5_t 6 b5_D6 b5_D7 1:=lF (by decide +kernel)
theorem b5_C7x2:lv true b5_T b5_t 6 b5_D6 b5_D7 2:=lF (by decide +kernel)
theorem b5_C7x3:lv true b5_T b5_t 6 b5_D6 b5_D7 3:=lF (by decide +kernel)
theorem b5_C7x4:lv true b5_T b5_t 6 b5_D6 b5_D7 4:=lF (by decide +kernel)
theorem b5_C7x5:lv true b5_T b5_t 6 b5_D6 b5_D7 5:=lF (by decide +kernel)
theorem b5_C7x6:lv true b5_T b5_t 6 b5_D6 b5_D7 6:=lF (by decide +kernel)
theorem b5_C7x7:lv true b5_T b5_t 6 b5_D6 b5_D7 7:=lF (by decide +kernel)
theorem b5_C7x8:lv true b5_T b5_t 6 b5_D6 b5_D7 8:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 9 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  · exact b5_C7x1
  · exact b5_C7x2
  · exact b5_C7x3
  · exact b5_C7x4
  · exact b5_C7x5
  · exact b5_C7x6
  · exact b5_C7x7
  · exact b5_C7x8
  ))
theorem b5_C8x0:lv true b5_T b5_t 7 b5_D7 b5_D8 0:=lF (by decide +kernel)
theorem b5_C8x1:lv true b5_T b5_t 7 b5_D7 b5_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 24 b5_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  · exact b5_C8x1
  ))
theorem b5_C9x0:lv true b5_T b5_t 8 b5_D8 b5_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I9 : LevelN true b5_T 9 b5_D9 := levelStep b5_B b5_W b5_I8 (chunks 24 b5_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C9x0
  ))
theorem b5_L : LowN true b5_R b5_T 10 := lowSearch b5_B b5_I9 (by decide +kernel)
def b6_T : Nat := 0xfaaafaa8f8a8a8a8faaac888f8888888
def b6_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x33333333333333333333333333333333,10,[6, 3, 5, 4, 0, 2]) := mkSlice (w:=0) b6_B b5_B b5_L (by decide +kernel)
def b6_Z : List SliceD := [(0x33333333333333333333333333333333,10,[6, 3, 5, 4, 0, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x322000202020000000000000000000000000000000000000000000000000020252000000202002224000000000000000000000000000000000000000000000020200500000003222000070000000000000000000000000000000000000005000520050000000502240007000000000000000000000000000000000000000500050207020202050024000700000000000000000000000000000000000000010001008180808081000c88818888888000000000000000000000000000000000aaa0aa808a8a8a80aaa488808888888))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D10 : List StD := ([
([a0,c6,c5,c0,b0,c7,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D9 : List StD := []
theorem b6_I9 : LevelN true b6_T 9 b6_D9 := by intro s h; cases h
theorem b6_C10x0:lv true b6_T b6_t 9 b6_D9 b6_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I10 : LevelN true b6_T 10 b6_D10 := levelStep b6_B b6_W b6_I9 (chunks 24 b6_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C10x0
  ))
theorem b6_L : LowN true b6_R b6_T 11 := lowSearch b6_B b6_I10 (by decide +kernel)
def b7_T : Nat := 0xffa8c080ffa8c080ffa8c080ffa8c080
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xff00ff,5,[1, 2, 4, 0]) := mkSlice (w:=0) b7_B b4_B b4_L (by decide +kernel)
def b7_Z : List SliceD := [(0xff00ff,5,[1, 2, 4, 0])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3f2800003f2800003f2800003f2800000000000000000000000000000000000057284000572840005728400057284000000000000000000000000000000000000520c0800520c0800520c0800520c080000000000000000000000000000000000108c0800108c0800108c0800108c0800000000000000000000000000000000000a8408000a8408000a8408000a84080))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D5 : List StD := ([
([a0,c6,c5,c0,b0],0x100000000100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D4 : List StD := []
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := by intro s h; cases h
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
theorem b7_L : LowN true b7_R b7_T 6 := lowSearch b7_B b7_I5 (by decide +kernel)
def b8_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := []
noncomputable def b8_D4 : List StD := ([
([a0,c6,c5,c0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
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
def b9_T : Nat := 0xf880f880f880f880f880f880f880f880
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b9_B b1_B b1_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D4 : List StD := ([
([a0,c6,c5,c0],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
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
def b10_T : Nat := 0xffeac000ffeac000ffeac000ffeac000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
def b10_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fea00003fea00003fea00003fea000000000000000000000000000000000000152ac000152ac000152ac000152ac000000000000000000000000000000000000142c0000142c0000142c0000142c000000000000000000000000000000000000040c0000040c0000040c0000040c00000000000000000000000000000000000002a4000002a4000002a4000002a4000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D5 : List StD := ([
([a0,c6,c5,c0,b0],0x10000001010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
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
def b11_T : Nat := 0xfaaafaa8f8a8a8a8faaac888f8888888
def b11_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0x33333333333333333333333333333333,10,[6, 3, 5, 4, 0, 2]) := mkSlice (w:=0) b11_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x22222222222222222222222222222222,7,[3, 2, 5, 4, 6]) := mkSlice (w:=1) b11_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0x30303030303030303030303030303030,7,[5, 0, 3, 4, 6]) := mkSlice (w:=4) b11_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b11_S3 : SliceN false b11_R b11_T (0x33003300330033003300330033003300,6,[6, 0, 5, 4, 2]) := mkSlice (w:=8) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S4 : SliceN false b11_R b11_T (0x33330000333300003333000033330000,5,[6, 3, 5, 0, 2]) := mkSlice (w:=16) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S5 : SliceN false b11_R b11_T (0x33333333000000003333333300000000,6,[6, 2, 3, 4, 0]) := mkSlice (w:=32) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S6 : SliceN false b11_R b11_T (0x33333333333333330000000000000000,8,[4, 3, 5, 0, 2]) := mkSlice (w:=64) b11_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b11_S7 : SliceN false b11_R b11_T (0xf0f0f0f0f0f0f0f0,7,[5, 0, 3, 4, 1]) := mkSlice (w:=4) b11_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b11_S8 : SliceN false b11_R b11_T (0xff000000ff000000ff000000ff00,6,[6, 2, 5, 1, 0]) := mkSlice (w:=8) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S9 : SliceN false b11_R b11_T (0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]) := mkSlice (w:=8) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S10 : SliceN false b11_R b11_T (0xff00ff00ff00ff00,7,[5, 0, 2, 4, 1]) := mkSlice (w:=8) b11_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b11_S11 : SliceN false b11_R b11_T (0xffff000000000000ffff00000000,6,[6, 2, 3, 1, 0]) := mkSlice (w:=32) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S12 : SliceN false b11_R b11_T (0xffff000000000000ffff0000,5,[6, 1, 3, 2, 0]) := mkSlice (w:=16) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S13 : SliceN false b11_R b11_T (0xffff0000ffff0000000000000000,6,[1, 3, 5, 2, 0]) := mkSlice (w:=64) b11_B b10_B (lower_down b10_L) (by decide +kernel)
def b11_Z : List SliceD := [(0x33333333333333333333333333333333,10,[6, 3, 5, 4, 0, 2]),(0x22222222222222222222222222222222,7,[3, 2, 5, 4, 6]),(0x30303030303030303030303030303030,7,[5, 0, 3, 4, 6]),(0x33003300330033003300330033003300,6,[6, 0, 5, 4, 2]),(0x33330000333300003333000033330000,5,[6, 3, 5, 0, 2]),(0x33333333000000003333333300000000,6,[6, 2, 3, 4, 0]),(0x33333333333333330000000000000000,8,[4, 3, 5, 0, 2]),(0xf0f0f0f0f0f0f0f0,7,[5, 0, 3, 4, 1]),(0xff000000ff000000ff000000ff00,6,[6, 2, 5, 1, 0]),(0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]),(0xff00ff00ff00ff00,7,[5, 0, 2, 4, 1]),(0xffff000000000000ffff00000000,6,[6, 2, 3, 1, 0]),(0xffff000000000000ffff0000,5,[6, 1, 3, 2, 0]),(0xffff0000ffff0000000000000000,6,[1, 3, 5, 2, 0])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,b11_S8,b11_S9,b11_S10,b11_S11,b11_S12,b11_S13,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(11,[]),(1,[]),(5,[]),(2,[]),(7,[]),(9,[]),(10,[]),(12,[]),(0,[]),(6,[]),(0,[(0,4,5)]),(6,[(0,3,4)]),(0,[(0,1,4)]),(6,[(0,1,3)]),(0,[(0,3,4)]),(13,[]),(6,[(1,0,3)]),(0,[(0,2,4)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(0,[(0,1,5)]),(6,[(0,1,4)]),(0,[(0,3,5)]),(0,[(0,2,5)]),(6,[(0,2,4)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(0,1,2)]),(6,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(6,[(1,0,2)]),(0,[(0,4,5),(0,1,6)]),(0,[(0,4,5),(0,3,6)]),(4,[]),(1,[(1,1,3)]),(7,[(1,1,3)]),(0,[(0,4,5),(1,3,6)]),(6,[(0,3,4),(1,0,5)]),(0,[(0,4,5),(0,2,6)]),(1,[(1,1,2)]),(10,[(0,1,2)]),(7,[(0,0,1)]),(0,[(0,4,5),(0,1,5)]),(1,[(0,0,1)]),(6,[(0,3,4),(0,1,4)]),(0,[(0,4,5),(0,1,3)]),(1,[(0,0,3)]),(2,[(0,2,3)]),(6,[(1,3,4)]),(1,[(1,0,3)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(0,2,3)]),(2,[(0,0,3)]),(1,[(1,2,3)]),(2,[(1,0,3)]),(0,[(0,1,4),(0,3,6)]),(10,[(1,1,3)]),(0,[(0,1,4),(1,3,6)]),(6,[(0,1,3),(1,0,5)]),(0,[(0,1,4),(0,2,6)]),(2,[(0,1,3)]),(0,[(0,1,4),(0,1,5)]),(6,[(0,1,3),(0,1,4)]),(0,[(0,1,4),(0,3,5)]),(2,[(1,1,2)]),(0,[(0,3,4),(0,2,6)]),(7,[(0,1,3)]),(0,[(0,3,4),(0,1,5)]),(10,[(0,1,3)]),(0,[(0,3,4),(0,3,5)]),(0,[(0,3,4),(0,1,3)]),(1,[(1,0,1)]),(1,[(0,0,4)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(0,[(0,2,4),(1,3,6)]),(1,[(0,2,4)]),(10,[(0,0,1)]),(0,[(0,2,4),(0,1,5)]),(0,[(0,2,4),(0,3,5)]),(0,[(0,2,4),(0,2,5)]),(10,[(1,0,2)]),(1,[(0,1,4)]),(0,[(0,2,4),(0,1,2)]),(0,[(0,2,4),(1,2,3)]),(2,[(1,0,1)]),(10,[(1,0,1)]),(7,[(1,0,1)]),(7,[(0,0,3)]),(6,[(0,0,2)]),(10,[(0,0,3)]),(7,[(1,0,3)]),(7,[(1,1,2)]),(6,[(0,1,4),(1,3,5)]),(10,[(1,1,2)]),(0,[(0,1,5),(0,3,6)]),(7,[(0,2,3)]),(10,[(0,2,3)]),(0,[(0,1,5),(1,3,6)]),(2,[(0,0,2)]),(0,[(0,1,5),(0,2,6)]),(1,[(0,1,3)]),(0,[(0,1,5),(0,1,3)]),(3,[]),(0,[(0,1,5),(1,1,3)]),(0,[(0,1,5),(0,1,2)]),(6,[(0,1,4),(0,1,2)]),(0,[(0,1,5),(0,2,3)]),(0,[(0,1,5),(1,2,3)]),(10,[(1,0,3)]),(0,[(0,3,5),(0,2,6)]),(0,[(0,3,5),(0,1,2)]),(0,[(0,3,5),(0,2,3)]),(6,[(1,0,4)]),(6,[(0,2,4),(1,3,5)]),(0,[(0,2,5),(1,3,6)]),(6,[(0,2,4),(1,0,5)]),(0,[(0,1,3),(0,2,6)]),(6,[(0,0,1)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(1,1,3),(0,4,6)]),(0,[(1,1,3),(0,5,6)]),(0,[(1,1,3),(0,2,6)]),(6,[(0,1,2),(1,3,5)]),(0,[(0,1,2),(1,3,6)]),(6,[(0,1,2),(1,0,5)]),(0,[(0,1,2),(0,2,3)]),(0,[(1,1,2),(0,4,6)]),(0,[(1,1,2),(0,5,6)]),(0,[(1,1,2),(0,3,6)]),(6,[(1,0,1)]),(0,[(1,2,3),(0,4,6)]),(0,[(1,2,3),(0,5,6)]),(0,[(1,2,3),(0,1,6)]),(6,[(1,0,2),(0,1,5)]),(10,[(0,1,2),(1,0,5)]),(0,[(0,4,5),(0,1,3),(1,6,7)]),(6,[(1,3,4),(0,1,5)]),(6,[(1,3,4),(0,2,5)]),(1,[(1,2,3),(0,0,5)]),(0,[(0,1,4),(1,3,6),(0,1,5)]),(6,[(0,1,3),(1,0,5),(0,1,4)]),(1,[(1,0,3),(0,2,5)]),(0,[(0,1,4),(0,3,5),(1,6,7)]),(2,[(1,0,3),(0,2,5)]),(0,[(0,3,4),(0,1,5),(1,6,7)]),(2,[(1,1,3)]),(1,[(1,0,1),(0,4,5)]),(1,[(0,1,2),(1,0,5)]),(1,[(1,1,2),(0,0,5)]),(1,[(1,1,2),(0,4,5)]),(1,[(0,0,2),(1,1,5)]),(2,[(0,0,1),(1,2,5)]),(1,[(0,0,1),(1,2,5)]),(0,[(0,2,4),(0,1,5),(1,6,7)]),(10,[(0,0,1),(1,2,5)]),(7,[(0,0,1),(1,2,5)]),(0,[(0,2,4),(0,1,5),(0,1,2)]),(0,[(0,2,4),(0,3,5),(1,6,7)]),(1,[(0,1,4),(1,2,5)]),(6,[(0,2,3),(1,4,5)]),(2,[(0,2,3),(1,0,5)]),(0,[(0,2,4),(1,2,3),(0,5,7)]),(0,[(0,2,4),(1,2,3),(0,1,7)]),(7,[(0,0,3),(1,4,5)]),(10,[(0,0,3),(1,4,5)]),(7,[(1,1,2),(0,3,5)]),(10,[(1,1,2),(0,3,5)]),(2,[(1,1,2),(0,0,5)]),(10,[(1,1,2),(0,0,5)]),(7,[(1,1,2),(0,0,5)]),(7,[(0,2,3),(1,1,5)]),(10,[(0,2,3),(1,1,5)]),(0,[(0,1,5),(0,3,6),(1,2,7)]),(10,[(0,2,3),(1,0,5)]),(7,[(0,2,3),(1,0,5)]),(0,[(0,1,5),(0,2,6),(1,4,7)]),(0,[(0,1,5),(1,1,3),(0,4,7)]),(0,[(0,1,5),(1,1,3),(0,2,7)]),(0,[(0,1,5),(0,1,2),(1,3,7)]),(6,[(0,1,4),(0,1,2),(1,0,6)]),(0,[(0,1,5),(0,1,2),(0,2,3)]),(0,[(0,1,5),(1,2,3),(0,6,7)]),(10,[(1,0,3),(0,2,5)]),(7,[(1,0,3),(0,2,5)]),(0,[(0,1,5),(1,2,3),(0,1,7)]),(1,[(1,0,2),(0,3,5)]),(1,[(1,1,2),(0,3,5)]),(10,[(0,1,4)]),(7,[(1,3,4)]),(10,[(1,3,4)]),(1,[(0,0,3),(1,4,5)]),(0,[(0,1,3),(0,1,2),(0,2,3)]),(3,[(1,0,3)]),(0,[(0,2,3),(0,4,6)]),(0,[(1,2,3),(0,1,6),(0,5,7)]),(0,[(0,2,4),(0,1,5),(1,6,7),(0,1,2)]),(10,[(1,0,1),(0,4,5)]),(7,[(0,1,4),(1,3,5)]),(10,[(0,1,4),(1,3,5)]),(7,[(0,1,4),(1,0,5)]),(10,[(0,1,4),(1,0,5)]),(13,[(0,1,2)]),(6,[(0,0,2),(0,3,5)]),(13,[(0,0,4)]),(13,[(1,0,3)]),(13,[(0,0,4),(1,3,5)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[(3,21)],[(105,118,122,3,97,28),(49,78,118,3,45,28),(69,122,78,3,89,28),(49,78,118,3,21,46),(46,89,45,3,122,28),(105,21,89,49,97,28),(46,89,45,3,78,105),(28,97,89,69,45,49),(46,97,45,3,118,105),(46,21,45,3,118,28),(69,122,118,3,89,28),(105,21,89,49,45,69),(69,122,78,3,89,46),(69,122,78,3,97,28),(69,122,78,105,89,28),(28,97,89,69,21,105),(46,21,45,3,122,28),(49,78,122,3,45,28),(46,97,45,3,78,105),(105,118,122,49,97,28),(46,89,45,3,122,69),(105,78,122,3,89,46),(69,122,78,105,89,46),(46,21,45,3,78,49),(28,97,21,105,45,49)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(17,0),(115,0),(90,0),(20,0),(75,0),(40,0),(94,0),(61,0),(72,0),(0,28),(0,7),(119,0),(28,0),(76,0)],0x40005000000000000000000000000000000000000000000000000000000000005000002070204000500000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000aa82aa80a8a8a880aa8a8880b88888800000000000000000000000000000000070207020700000207022400070000000000000000000000000000000000000000040005000000000000000000000000000000000000000000000000000000000055501110711111100000000000000000000000000000000000000000000000004000002000000000000000000000000000000000000000000000000000000000000005202400050000000000000000000000000000000000000000000000000044405440444400000000000000000000000000000000000000000000000000000050002020702040005000000000000000000000000000000000000000000000140000200000000000000000000000000000000000000000000000000000000044000000000000000000000000000000000000000000000000000000000000005510151015155550111311101100000000000000000000000000000000000000000322000202020000000000000000000000000000000000000000000000000020252000000202002224000000000000000000000000000000000000000000000020200500000003222000070000000000000000000000000000000000000005000520050000000502240007000000000000000000000000000000000000000500050207020202050024000700000000000000000000000000000000000000010001008180808081000c88818888888000000000000000000000000000000000aaa0aa808a8a8a80aaa488808888888))
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,218,5,6,219,7,220,8,243]
def b11_P : List Nat := [222,221,46,10,227,224,229,223,144,16,44,57,226,78,56,53,38,95,49,55,92,232,42,70,236,58,169,189,93,94,75,77,19,170,234,52,113,239,149,147,81,17,76,225,37,12,138,127,60,91,31,33,50,28,86,68,152,139,99,9,158,54,72,36,89,90,26,22,25,29,109,27,14,122,134,21,32,64,151,193,105,137,18,24,154,157,230,187,200,65,80,20,112,129,11,13,173,166,208,231,69,168,107,238,184,190,197,199,39,45,61,74,84,87,88,117,119,123,124,125,131,15,23,30,233,171,176,217,188,207,142,143,145,96,159,85,167,178,183,186,196,34,35,41,48,59,63,67,71,73,79,82,100,104,106,108,111,115,121,126,132,133,136,201,160,202,203,205,209,141,148,150,153,235,156,162,163,237,180,182,110,240,194,195,43,51,228,83,102,103,114,116,135,211,241,242,204,206,210,140,146,155,161,164,165,172,174,175,177,179,181,185,191,192,198,40,47,62,66,97,98,101,118,120,128,130]
noncomputable def b11_D11 : List StD := ([
([a0,c6,c5,c0,b0,c7,c8],0x10404004000400007c07c07c07c07c04000007c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D10 : List StD := ([
([e4,a0,c6,c5,c0,b0,c7,c8],0x105e05e005e00000001bf01bf01bf01bf0000000045e000001bf0),
([e7,a0,c6,c5,c0,b0,c7,c8],0x1019901990000019900001c801c801c8001c800000004199000001c80),
([f4,a0,c6,c5,c0,b0,c7,c8],0x1001a000001a00001fa001fa001fa000000041a000001fa0),
([d3,a0,c6,c5,c0,b0,c7,c8],0x104904900490004900001ab01ab01ab01ab01ab0000000449000001ab0),
([q1,a0,c6,c5,c0,b0,c7,c8],0x1004000000000404040000000000000040),
([a0,c6,d0,c5,c0,b0,c7,c8],0x1018c018c00000000018c0000019c019c019c019c019c019c018c00000019c),
([a0,c6,d1,c5,c0,b0,c7,c8],0x1001a00000000041a000001fb001fb0001fb01a0000001fb),
([a0,c6,d6,c5,c0,b0,c7,c8],0x1018d018d0018d000000018d000001ac01ac01ac01ac001ac018d0000001ac),
([a0,c6,l7,c5,c0,b0,c7,c8],0x10040000000000000040404000400000004),
([a0,c6,c5,i6,c0,b0,c7,c8],0x1000000000000000000007c00000000),
([a0,c6,c5,d8,c0,b0,c7,c8],0x1001a0000041a00001a0000018b018b018b018b018b018b01a00000018b),
([a0,c6,c5,d2,c0,b0,c7,c8],0x1018e018e0000018e000018e000006e06e06e06e06e06e018e0000006e),
([a0,c6,c5,m7,c0,b0,c7,c8],0x1000000000000000040404004000000004),
([a0,c6,c5,c0,k2,b0,c7,c8],0x100000000000000000007c000000000),
([a0,c6,c5,c0,i9,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,c9,b0,c7,c8],0x1001a0041a00000001a000006b06b06b06b06b06b01a0000006b),
([a0,c6,c5,c0,B2,b0,c7,c8],0x10040000000000000040404040000000004),
([a0,c6,c5,c0,b0,e5,c7,c8],0x105a0005a0005a00005a00000000000000000),
([a0,c6,c5,c0,b0,f5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,e8,c7,c8],0x10000000000000000198019800198001980000000198),
([a0,c6,c5,c0,b0,m8,c7,c8],0x10400000000000000040404040000000004),
([a0,c6,c5,c0,b0,c7,j2,c8],0x100001bc0001bc00001bc0000007c00000000000),
([a0,c6,c5,c0,b0,c7,l6,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,c7,m6,c8],0x100000000000000001fc0001fc001fc00000001fc),
([a0,c6,c5,c0,b0,c7,e3,c8],0x1040006c0006c00006c0000019d019d019d019d019d019d06c00000019d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D9 : List StD := ([
([a0,c6,c5,s9,c0,b0,c7],0x1000000000000000000000),
([a0,c6,c5,f8,c0,b0,c8],0x1000000000000000000000),
([a0,c6,c5,B5,c0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,f7,b0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,c0,B7,b0,c7],0x1000000000000000000000),
([a0,c6,c5,c0,k5,b0,c8],0x1000000000000000000000),
([a0,c6,c5,c0,q3,c7,c8],0x1000000000000000000000),
([a0,c6,c5,c0,r8,b0,c7],0x1000000000000000000000),
([a0,c6,j0,c0,b0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,c0,b0,f3,c8],0x10000000000068068068006800000068),
([a0,c6,c5,c0,b0,c7,a1W],0x1000000000000000000000),
([a0,c6,c5,c0,b0,c7,C2],0x1000000000000000000000),
([a0,c6,c5,c0,q2,c7,c8],0x1000000000000000000000),
([a0,c6,c5,j3,b0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,c0,k0,c7,c8],0x10000000000019b0019b0019b00000019b),
([a0,c6,c5,d7,b0,c7,c8],0x1007a007a0007a00005f05f05f05f05f07a000005f),
([a0,c5,f6,c0,b0,c7,c8],0x100400000400000000000000),
([a0,c5,c0,b0,e0,c7,c8],0x1003d06b03d006b000003d000003d00000),
([d3,a0,c6,d6,c5,c0,b0,c8],0x100001b01807000001e90001e9001b0001804801e900001e001e90),
([f4,a0,c6,d1,c5,c0,c7,c8],0x1000000000002ae000003800019e002ae0000002ae0),
([e7,a0,c6,d0,c5,b0,c7,c8],0x1003bb0500020002001ba001ba01ba00050600301ba00020001ba0),
([d3,a0,c6,c5,d2,c0,b0,c8],0x100000005901af0001ea00001ea05900028028101ea0000001ea0),
([f4,a0,c6,c5,d8,c0,c7,c8],0x100000007f00001e800001e807f00002b101e80000001e80),
([e4,a0,c6,d0,c0,b0,c7,c8],0x1003b90100020002001de001de01de0001010303000020001de0),
([r6,a0,c6,c5,c0,b0,c7,c8],0x10000000000029e000000000029e040000029e0),
([J0,a0,c6,c5,c0,b0,c7,c8],0x10000000000029f000000000029f040000029f0),
([r7,a0,c6,c5,c0,b0,c7,c8],0x1000000000002a800000000002a804000002a80),
([J1,a0,c6,c5,c0,b0,c7,c8],0x1000000000002aa00000000002aa04000002aa0),
([n9,a0,c6,c5,c0,b0,c7,c8],0x10000000002002ab0000002800002ab04000002ab0),
([F0,a0,c6,c5,c0,b0,c7,c8],0x1000100000000000000103f00000020000),
([J2,a0,c6,c5,c0,b0,c7,c8],0x1000000000001cd000001a00002c01cd04000001cd0),
([a1X,a0,c6,c5,c0,b0,c7,c8],0x1000001010000000000010010000001000),
([q6,a0,c6,c5,c0,b0,c7,c8],0x10000000050001f800001f8004c04c004c101f800000601f80),
([a1Z,a0,c6,c5,c0,b0,c7,c8],0x10000010100000000000102f01000010101000),
([a21,a0,c6,c5,c0,b0,c7,c8],0x1000000000002c900002c90007e007e1000000602c90),
([x9,a0,c6,c5,c0,b0,c7,c8],0x100000001000602cb00002cb01001c001c100400001802cb0),
([d3,a0,c6,c5,c0,b0,e3,c8],0x10000000101800701eb001eb001eb0100001c10000001d01eb0),
([a0,c6,v2,c5,c0,b0,c7,c8],0x100000002b900004000007b007b007b07b01a00002007b),
([a0,c6,d0,c5,d2,b0,c7,c8],0x1002ed0000000000000018f018f018f018f018f000000002fe),
([a0,c6,o0,c5,c0,b0,c7,c8],0x1000000000004000002ba02ba00002ba0000001802fe),
([a0,c6,j0,c5,c0,b0,c7,c8],0x1000180000000000000000000000000),
([a0,c6,d1,c5,c0,c9,c7,c8],0x100000000000000003880038800002d00001f001f),
([a0,c6,k1,c5,c0,b0,c7,c8],0x1000000000004000002ff000002ff00000001f),
([a0,c6,x3,c5,c0,b0,c7,c8],0x10000290020000204000200000000000000),
([a0,c6,j4,c5,c0,b0,c7,c8],0x100000000000000002c800002c802c8001d000001cf),
([a0,c6,J4,c5,c0,b0,c7,c8],0x100000000000400000000000000000),
([a0,c6,J7,c5,c0,b0,c7,c8],0x100000000000000002ca00002ca02ca001d00000),
([a0,c6,n0,c5,c0,b0,c7,c8],0x100002a00500007040007001aa01aa01aa01aa01aa01aa02a01d0051803a0180),
([a0,c6,d0,c5,b0,e8,c7,c8],0x1000005000000000002bc0002bc02bc000500600601cf),
([a0,c6,c5,f7,c0,b0,c7,c8],0x100065c000200020000000000000000000),
([a0,c6,c5,B5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,f8,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,d2,c0,c9,b0,c8],0x1000000000003e000001f9001f90001f903e000010601f9),
([a0,c6,c5,d8,c0,c9,c7,c8],0x1000000000003e000001ef001ef0001ef03e00000601ef),
([a0,c6,c5,d8,d2,b0,c7,c8],0x100000000000000001ee001ee0001ee00001001d01ee),
([a0,c6,c5,w7,c0,b0,c7,c8],0x1000000040000000002bf00002bf000000002bf),
([a0,c6,c5,d8,c0,b0,c7,C4],0x10000000000019a0000019a0019a0019a019a019a000002019a),
([a0,c6,c5,u8,c0,b0,c7,c8],0x10000000400006902002020000000000000),
([a0,c6,c5,t7,c0,b0,c7,c8],0x1000000000000000000000001010000),
([a0,c6,c5,J5,c0,b0,c7,c8],0x100000004000000000000000000000),
([a0,c6,c5,j3,c0,b0,c7,c8],0x10000000000000000000000002fb0000),
([a0,c6,c5,d7,c0,b0,c7,c8],0x100007a000400004d00070705f05f05f05f05f05f04d001001015c0),
([a0,c6,c5,c0,q3,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k5,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,A0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,q8,b0,c7,c8],0x1000000000000000000000001001000),
([a0,c6,c5,c0,c9,b0,c7,x8],0x100000000000000003d0003d0003d00000603d),
([a0,c6,c5,c0,a1V,b0,c7,c8],0x100004000000000000000000000000),
([a0,c6,c5,c0,q2,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k0,b0,c7,c8],0x10000400000000000019b0019b019b0000000060),
([a0,c6,c5,c0,b0,B3,c7,c8],0x1004003b8000290020200000201dd001dd01dd01dd002900005d205d0188),
([a0,c6,c5,c0,b0,p5,c7,c8],0x1004003ba000000069020200201df001df01df001df06904c0000204c),
([a0,c6,c5,c0,b0,t0,c7,c8],0x100400000000000000000000000000),
([a0,c6,c5,c0,b0,B9,c7,c8],0x10040000000000000202af002af02af0002000001c01c),
([a0,c6,c5,c0,b0,x4,c7,c8],0x100000000000000005a005a05a000005a0000188),
([a0,c6,c5,c0,b0,s2,c7,c8],0x1004000000000000002fd002fd0000000000188),
([a0,c6,c5,c0,b0,C1,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,x5,c7,c8],0x1004003c800000000000701ed01ed01ed01ed0002a000003a03a),
([a0,c6,c5,c0,b0,x6,c7,c8],0x100000000000000001ec001ec0000000000188),
([a0,c6,c5,c0,b0,f3,c7,c8],0x1000000000000000068068068000000100001cf),
([a0,c6,c5,c0,b0,o6,c7,c8],0x1004003ca00000004d00500701be01be01be01be001be04d0000050188),
([a0,c6,c5,c0,b0,x7,c7,c8],0x100000000000000003890038900000100000188),
([a0,c6,c5,c0,b0,c7,B4,c8],0x1000000000000000000000000002f00),
([a0,c6,c5,c0,b0,c7,B6,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,c7,J3,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,c7,J6,c8],0x100000000000000000000000400000),
([a0,c6,c5,c0,b0,c7,o5,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,c7,C0,c8],0x100000000000000000000002a000003a0),
([a0,c6,c5,c0,b0,c7,a20,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,c7,C3,c8],0x100000000000000000000004d000005c0),
([a0,c6,c5,c0,b0,c7,a22,c8],0x10000000000000000000000000000),
([a0,c6,c5,d7,b0,c7,e3,c8],0x1000000000000000700000001000010180),
([a0,c6,c5,c0,b0,c7,y0,c8],0x1000400000000000006c06c006c000000000188),
([a0,c6,c5,c0,b0,c7,J9,c8],0x10000000000000000000000000000),
([a0,c5,c0,c9,b0,e0,c7,c8],0x1001a000003d0000000000000001a002e00006),
([r6,e4,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([J0,e4,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([r7,e4,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([r6,e7,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([e4,e7,a0,c6,c5,c0,b0,c7,c8],0x100000000000000000000000020000000200000),
([e4,f4,a0,c6,c5,c0,b0,c7,c8],0x10000001000010000000000000002f900000000000),
([r7,d3,a0,c6,c5,c0,b0,c7,c8],0x100000000000000000480000000000000000000),
([e4,d3,a0,c6,c5,c0,b0,c7,c8],0x10001001000180010000000000000002f9010001b010000001),
([J1,e7,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000001990000000),
([n9,e7,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([e7,f4,a0,c6,c5,c0,b0,c7,c8],0x1000000000060000000000000000000000019e000),
([n9,d3,a0,c6,c5,c0,b0,c7,c8],0x10000000000500000002800000000000000001e000),
([e7,d3,a0,c6,c5,c0,b0,c7,c8],0x100000000005000000000000000000000001b000),
([J2,d3,a0,c6,c5,c0,b0,c7,c8],0x1000000000000000000000000001d0004900001e000),
([f4,d3,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000019e00000001b000),
([f4,q1,a0,c6,c5,c0,b0,c7,c8],0x103801a0038001a0380038000000000000000380019e00041a01a00000041a),
([a1U,d3,a0,c6,c5,c0,b0,c7,c8],0x100000001b00000000001bb0000049000000000001e000),
([d3,q1,a0,c6,c5,c0,b0,c7,c8],0x101b0490101b059001b01b0000000000000001b0001b00049001a20000049),
([r6,a0,c6,d0,c5,c0,b0,c7,c8],0x1000000000000020000000000000030000200000),
([e4,a0,c6,d0,c5,c0,b0,c7,c8],0x1000000000200002000000000000000000200000),
([e7,a0,c6,d0,c5,c0,b0,c7,c8],0x100000020000000000000000000000000200000),
([f4,a0,c6,d0,c5,c0,b0,c7,c8],0x10000380007f0000000002ad00002ad0000060100018c00000602ad0),
([d3,a0,c6,d0,c5,c0,b0,c7,c8],0x1000701b00505907001e00700002b80002b802b8000300501000002050000),
([e4,a0,c6,d1,c5,c0,b0,c7,c8],0x100000000002000020000000000000000000000),
([r7,a0,c6,d6,c5,c0,b0,c7,c8],0x100000000000000000000000000048000000000),
([e4,a0,c6,d6,c5,c0,b0,c7,c8],0x100000000000000000000000180000000000000),
([e7,a0,c6,d1,c5,c0,b0,c7,c8],0x1000000000020000002ac002ac00000000000020000202ac0),
([e7,a0,c6,d6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([d3,a0,c6,d1,c5,c0,b0,c7,c8],0x1000001af00018000000002fc002fc000000000000002001d00),
([f4,a0,c6,d6,c5,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([f4,a0,c6,l7,c5,c0,b0,c7,c8],0x1000038007f00007f00000000000038000000040000000),
([d3,a0,c6,d6,c5,c0,b0,c7,c8],0x1000000001e000000000000000480000000000000),
([d3,a0,c6,l7,c5,c0,b0,c7,c8],0x101b0490101b059001e01b00590000004900000491b01b06f00001b001b00001b0100),
([a0,c6,v2,d0,c5,c0,b0,c7,c8],0x100002b90003be00001a2b907000018c0000007b007b007b06d7b0000020206030),
([a0,c6,o0,d0,c5,c0,b0,c7,c8],0x1000000000000070000070000000000007000018030),
([a0,c6,d0,d1,c5,c0,b0,c7,c8],0x1000000000000000000000000000000002020301a90),
([a0,c6,o0,d6,c5,c0,b0,c7,c8],0x10000000000000000000000000000000000180480),
([a0,c6,d0,d6,c5,c0,b0,c7,c8],0x100000000000007000000000000000007000030480),
([a0,c6,k1,d6,c5,c0,b0,c7,c8],0x1000000000000000018d000000000000000000180480),
([a0,c6,d1,d6,c5,c0,b0,c7,c8],0x10000000000000000000000000000001800001a90480),
([e7,a0,c6,c5,a1S,c0,b0,c7,c8],0x10000000000000000000000000000000200000),
([f4,a0,c6,c5,a1T,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([d3,a0,c6,c5,B8,c0,b0,c7,c8],0x10001d00001b01e01e01e01b01e00001e00001b01b002f00010100001d00000),
([e4,a0,c6,c5,d8,c0,b0,c7,c8],0x10001001005e2000000020202a9002a90000001000000020202002a90),
([e4,a0,c6,c5,d2,c0,b0,c7,c8],0x10001000100010000000000000010000000000000),
([e7,a0,c6,c5,d8,c0,b0,c7,c8],0x1000000019900000002000000000000000000006d00),
([n9,a0,c6,c5,d2,c0,b0,c7,c8],0x100000000000000000000000000280000000000),
([e7,a0,c6,c5,d2,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([d3,a0,c6,c5,d8,c0,b0,c7,c8],0x10000000490000000000000000000000000006d00),
([f4,a0,c6,c5,d2,c0,b0,c7,c8],0x100000000000000019e000000000000000000000),
([f4,a0,c6,c5,m7,c0,b0,c7,c8],0x1000000000003800038000000003800000000000000),
([d3,a0,c6,c5,d2,c0,b0,c7,c8],0x10000000000001cc0001e00000000280000000000000),
([d3,a0,c6,c5,m7,c0,b0,c7,c8],0x1000000000001b0001b000000001b05b0000000000000),
([a0,c6,d0,c5,v9,c0,b0,c7,c8],0x1000028e0060303030303bd0007803028e3bc018060000300030303030030303003030),
([a0,c6,d1,c5,s3,c0,b0,c7,c8],0x100000000000000001a0000001a9001a900001a900000000),
([a0,c6,d6,c5,a1Y,c0,b0,c7,c8],0x1000000048048000000006a3bf001805c00048048000480048004800000480),
([e4,a0,c6,c5,c0,I9,b0,c7,c8],0x1000000200020000000000000000000000200000),
([d3,a0,c6,c5,c0,r5,b0,c7,c8],0x1000000000000000000000007e0000000000000),
([d3,a0,c6,c5,c0,i9,b0,c7,c8],0x10000000000000001e000000003f00100000000000),
([e4,a0,c6,c5,c0,c9,b0,c7,c8],0x100005e00001010000001000000000000000000000),
([e4,a0,c6,c5,c0,b0,B3,c7,c8],0x1000000000200000020000000000000000002000),
([e4,a0,c6,c5,c0,b0,e8,c7,c8],0x10000000000000000000000001000000000000),
([e4,a0,c6,c5,c0,b0,c7,B4,c8],0x10000000000000000000000001000000000000),
([e4,a0,c6,c5,c0,b0,c7,m6,c8],0x10000000000000000000000010000000000000),
([e4,a0,c6,c5,c0,b0,c7,e3,c8],0x10000000010000000100000000101000000000000),
([e7,a0,c6,c5,c0,c9,b0,c7,c8],0x1000019900000000000600000000000000000001f00),
([d3,a0,c6,c5,c0,c9,b0,c7,c8],0x100004900000000001e000000000000000000001f00),
([q1,a0,c6,c5,c0,c9,b0,c7,c8],0x102d03d003d0002d03e01a002d002d0003d0001a3d0002c0001a0000002d02d001f00),
([d3,a0,c6,c5,c0,B2,b0,c7,c8],0x100490000000000000000000000000000000000),
([e7,a0,c6,c5,c0,b0,p5,c7,c8],0x1000000000000020020000000000000000000200),
([d3,a0,c6,c5,c0,b0,B9,c7,c8],0x100000000000001d00000000001c00000000000200),
([e7,a0,c6,c5,c0,b0,f5,c7,c8],0x10000000000000000000000001000000000000),
([e7,a0,c6,c5,c0,b0,c7,B6,c8],0x1000000000000000000000000000000000000),
([e7,a0,c6,c5,c0,b0,c7,l6,c8],0x100000000000000000000000100000000020000),
([e7,a0,c6,c5,c0,b0,c7,e3,c8],0x10000000000005000500000000000000000003a00),
([f4,a0,c6,c5,c0,b0,f5,c7,c8],0x1000000000000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,f5,c7,c8],0x1000000000000000000000005d01000000000000),
([d3,a0,c6,c5,c0,b0,e8,c7,c8],0x100000000000001d005000000004c0000000000000),
([f4,a0,c6,c5,c0,b0,m8,c7,c8],0x100000000000000000000003800000000000000),
([d3,a0,c6,c5,c0,b0,m8,c7,c8],0x104900000000001b001e0000000001b01bb00000040000000),
([d3,a0,c6,c5,c0,b0,c7,l6,c8],0x101b000000001cc00001e000000000010000000000298000),
([d3,a0,c6,c5,c0,b0,c7,m6,c8],0x10000000000001d000000000000000000000000),
([d3,a0,c6,c5,c0,b0,c7,e3,c8],0x10000000000001d00000000000000000000003a00),
([x9,a0,c6,c5,c0,b0,c7,e3,c8],0x10000000000001800000000000000000000003a00),
([q1,a0,c6,c5,c0,b0,c7,e3,c8],0x102a02a006c0002a010002a02a00006c006c06c0001c01010000002a00003a00),
([a0,c6,d0,c5,d8,c0,b0,c7,c8],0x1000000018c0000000000000002bb002bb0002bb000002030202b0),
([a0,c6,o0,c5,d2,c0,b0,c7,c8],0x10000000000000000000000000000000001800280),
([a0,c6,d0,c5,d2,c0,b0,c7,c8],0x10000000007000000000000000000000000300280),
([a0,c6,d6,c5,d8,c0,b0,c7,c8],0x1000000018d0000000000000000000000000048002b0),
([a0,c6,d1,c5,d2,c0,b0,c7,c8],0x100000000000000000000002be002be002be00001af0001a9200280),
([a0,c6,d6,c5,d2,c0,b0,c7,c8],0x10000000000000000000000000000000004800280),
([a0,c6,d6,c5,c0,k2,b0,c7,c8],0x1000000000000000000000000000000000000),
([a0,c6,d6,c5,c0,w5,b0,c7,c8],0x1000000000000000000000000000000000005c0),
([a0,c6,d0,c5,c0,c9,b0,c7,c8],0x1000018c0002d00003e000000000002bd0002bd002bd000003060102c0),
([a0,c6,d0,c5,c0,b0,e5,c7,c8],0x1000300002900320606900320029000320000300030303000000303030),
([a0,c6,d0,c5,c0,b0,s2,c7,c8],0x1000000000000000000000000000000060000180),
([a0,c6,d0,c5,c0,b0,c7,j2,c8],0x10300003006a03005018a030001890007000030303003030000300303030),
([a0,c6,d0,c5,c0,b0,c7,o5,c8],0x100000070000000000000000000000000700000),
([a0,c6,d0,c5,c0,b0,c7,e3,c8],0x100000002a0700504d070003a0070700001bd001bd01bd01bd01bd00036070050101c0),
([a0,c6,d6,c5,c0,c9,b0,c7,c8],0x1000018d00000000000000000000000000000002c0),
([a0,c6,l7,c5,c0,c9,b0,c7,c8],0x1000040002d03e03e0000003e000000000000002d0000002c0),
([a0,c6,d1,c5,c0,b0,e5,c7,c8],0x1000000000000000000000000000000000000),
([a0,c6,d6,c5,c0,b0,e5,c7,c8],0x1000000000000000000000000000000000000),
([a0,c6,l7,c5,c0,b0,e5,c7,c8],0x100000002900690000006900000000000000290000000),
([a0,c6,d6,c5,c0,b0,x5,c7,c8],0x100000000000000000000000000000000000180),
([a0,c6,d6,c5,c0,b0,e8,c7,c8],0x1000000000000000000000000000000000004c0),
([a0,c6,d6,c5,c0,b0,c7,j2,c8],0x10000000000000000000018a000000000004800000),
([a0,c6,l7,c5,c0,b0,c7,j2,c8],0x100000006a0000000018a0000018a0000000006f006f00000),
([a0,c6,d6,c5,c0,b0,c7,m6,c8],0x1000000000000000000000000000000000007e0),
([a0,c6,d6,c5,c0,b0,c7,e3,c8],0x1000000000000000000000000000000000001c0),
([a0,c6,n0,c5,c0,b0,c7,e3,c8],0x1000000007000000000000700000000001801800001c0),
([a0,c6,l7,c5,c0,b0,c7,e3,c8],0x100000002a04d00000004d000000000000002a010100001c0),
([a0,c6,c5,i6,d8,c0,b0,c7,c8],0x10006001d0022fa05c0002b02b02b0202b000006d002b002b00018b2b02b0002b002b000),
([a0,c6,c5,i6,d2,c0,b0,c7,c8],0x100060001d00050000000000000000006e00028000000),
([a0,c6,c5,w7,d2,c0,b0,c7,c8],0x10000000000018e0000000000000000000000102800),
([a0,c6,c5,d8,d2,c0,b0,c7,c8],0x10000000000018e0000000006d00000000000002b02800),
([a0,c6,c5,i6,c0,c9,b0,c7,c8],0x100002fa60000606002c02c02c02c060001f01f0002c0002c6006b2c02c00002c0000),
([a0,c6,c5,i6,c0,b0,e8,c7,c8],0x100000000000000000000000000019800004c00000),
([a0,c6,c5,i6,c0,b0,c7,m6,c8],0x100000600000000000000000000000007e000000),
([a0,c6,c5,i6,c0,b0,c7,e3,c8],0x1000000005c0001c01801c01c05c003a000001c001c01c001c01c001c01c00000),
([a0,c6,c5,d8,c0,m0,b0,c7,c8],0x1000000000001a00000000200102b002b0002b000000002b0),
([a0,c6,c5,d2,c0,C5,b0,c7,c8],0x10001028028000010018a3c90010000000018028028006e2800280002800002800),
([a0,c6,c5,d8,c0,q5,b0,c7,c8],0x100000000000000000000000000000000200100),
([a0,c6,c5,d2,c0,m9,b0,c7,c8],0x10000000000000500000000000000000000000),
([a0,c6,c5,d2,c0,c9,b0,c7,c8],0x1000018e000000000000000001f0000000000028002c00),
([a0,c6,c5,m7,c0,c9,b0,c7,c8],0x1000040000000000002d00002d0000000002d0005b0000),
([a0,c6,c5,d8,c0,b0,e5,c7,c8],0x1000000000005a0000000200002b0002b00000000000),
([a0,c6,c5,d2,c0,b0,e5,c7,c8],0x100000000000000000000029028028000028000000000),
([a0,c6,c5,m7,c0,b0,e5,c7,c8],0x1005b05b00000000002902900290029002902905a0005a005a0029000002900),
([a0,c6,c5,d8,c0,b0,f5,c7,c8],0x1000000000001ec0000000000000000000010005d00),
([a0,c6,c5,d2,c0,b0,f5,c7,c8],0x1000000000000000000000000000000010005d00),
([a0,c6,c5,d2,c0,b0,o6,c7,c8],0x100000000000000000000050000000000000100),
([a0,c6,c5,d2,c0,b0,c7,j2,c8],0x1000000000006a0000000000189006e00000000280002800),
([a0,c6,c5,m7,c0,b0,c7,j2,c8],0x105b00005b001bc000005b06a01006a00006a018905b01bc05b0005b005b005b0005b00),
([a0,c6,c5,d2,c0,b0,c7,l6,c8],0x1000000000000000000000000000000101cc0002f00),
([a0,c6,c5,d2,c0,b0,c7,e3,c8],0x10000000000000000000003a00000000000001c00),
([a0,c6,c5,d7,c0,b0,c7,e3,c8],0x100000000000000000700070700000000000001c00),
([a0,c6,c5,m7,c0,b0,c7,e3,c8],0x100000000000000002a02a0002a0000000002a05b000000),
([a0,c6,c5,c0,k2,b0,f5,c7,c8],0x100000000000000000000000000000005d00000),
([a0,c6,c5,c0,k2,b0,c7,l6,c8],0x1078000078002f02f7802f02f0078000000002f002f02f0002f02f0002f000000),
([a0,c6,c5,c0,k2,b0,c7,e3,c8],0x10000000000000000018000180000000000000000),
([a0,c6,c5,c0,i9,b0,e5,c7,c8],0x10003f000029003f000000000290002903f0003f000000003f000),
([a0,c6,c5,c0,i9,b0,c7,j2,c8],0x103f00003f006a03f0101890000000000018903f03f03f003f000003f003f000),
([a0,c6,c5,c0,i9,b0,c7,e3,c8],0x1000000000000000003a00003a0000000003f0001000),
([a0,c6,c5,c0,c9,b0,C6,c7,c8],0x1000000000000000000000000000000000000),
([a0,c6,c5,c0,c9,b0,e5,c7,c8],0x100000005a00000000000000000000000000000),
([a0,c6,c5,c0,B2,b0,e5,c7,c8],0x100005a00000000000000000000000000000000),
([a0,c6,c5,c0,c9,b0,p7,c7,c8],0x1000000000000000000000000000000000001f0),
([a0,c6,c5,c0,c9,b0,f5,c7,c8],0x100000001ec00000000000000000000000000000),
([a0,c6,c5,c0,c9,b0,m8,c7,c8],0x100000004004000000000000000000002d0000000),
([a0,c6,c5,c0,b0,e5,f5,c7,c8],0x10000000000000100000000000000000000000),
([a0,c6,c5,c0,b0,e5,e8,c7,c8],0x1002900000000000000000200604c0000000004c00000),
([a0,c6,c5,c0,b0,e5,m8,c7,c8],0x100000000000000000000000000000290000000),
([a0,c6,c5,c0,b0,e5,c7,l6,c8],0x10000000000002fb00200000000000000002f000000),
([a0,c6,c5,c0,b0,e5,c7,m6,c8],0x10000000000000000000000000000007e000000),
([a0,c6,c5,c0,b0,e5,c7,e3,c8],0x100000000000010000000000000000001c000000),
([a0,c6,c5,c0,b0,f5,e8,c7,c8],0x10000000000000000000000000000000010000),
([a0,c6,c5,c0,b0,f5,c7,j2,c8],0x1000000000000001000000000000000005d00000),
([a0,c6,c5,c0,b0,f5,c7,m6,c8],0x1000000000000000000000000000000000000),
([a0,c6,c5,c0,b0,f5,c7,e3,c8],0x1000000000000000000000000000000000000),
([a0,c6,c5,c0,b0,e8,c7,j2,c8],0x100006a0018a000000000000018900504c0198004c0000004c04c0000),
([a0,c6,c5,c0,b0,e8,c7,l6,c8],0x100000000000000000000000000000010050000),
([a0,c6,c5,c0,b0,e8,c7,e3,c8],0x100000000000000000500005000000000000000),
([a0,c6,c5,c0,b0,m8,c7,j2,c8],0x1000000000000006a00000000040000001bb001bb01bb0000),
([a0,c6,c5,c0,b0,m8,c7,e3,c8],0x1000000000000000000000000000002a0000000),
([a0,c6,c5,c0,b0,c7,J8,e3,c8],0x1000000000000000000000000000002a0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D8 : List StD := ([
([d3,a0,c6,c5,d7,b0,c8],0x10000100701ce01ce001ce0100190191000001d01ce0),
([a0,c6,d0,c5,b0,f3,c8],0x100050000000029b0029b029b00050600601cf),
([a0,c6,c5,d8,d2,c9,c8],0x100000003e00001db01db0001db03e00100601db),
([a0,c6,c5,c0,C8,c7,c8],0x1000000000000000000000),
([a0,c6,c5,r9,b0,c7,c8],0x100000000004f0000003c0001d804f0),
([a0,c6,c5,c0,k0,c7,a3I],0x1000000000001a000001a0000603af),
([a0,c6,c5,d7,b0,c7,c8],0x1000000000070000004d00010180),
([a0,c6,c5,c0,b0,t8,c8],0x1000000000000000000000),
([a0,c6,c5,c0,b0,u5,c8],0x100000000000000002eb00001ca0),
([a0,K7,c5,c0,b0,c7,c8],0x1000000000001a000001a00002c01cd),
([a0,d1,c5,c0,e0,c7,c8],0x1001a000000000000003b002ee001f0),
([a0,c5,L2,c0,b0,c7,c8],0x100000001a000000000000070),
([a0,c5,l5,c0,b0,c7,c8],0x100000001a0000000000000180),
([a0,c5,d2,c0,b0,e0,c8],0x1000000000004a04e00004a02e000106),
([a0,c5,d8,c0,e0,c7,c8],0x1001a0000000004a004e0004a002e0006),
([a0,c5,c0,L6,b0,c7,c8],0x100001a0000000000000001800),
([a0,c5,c0,b0,e0,c7,x8],0x1003d000000000000003d002e0006),
([a0,c5,c0,b0,e0,c7,u7],0x103d0000000001a00001a04e03d002e0001fd),
([e4,e7,a0,c6,d0,b0,c7,c8],0x100000000000000000020000000000),
([d3,a0,c6,d0,c5,d2,b0,c8],0x10005059004b000002e80002e800000100000003900),
([d3,a0,c6,o0,c5,c0,b0,c8],0x10000000000000000000000000000),
([d3,a0,c6,n0,c5,c0,b0,c8],0x1000010000070029902990029900000100000001d00),
([n9,a0,c6,d0,c5,b0,c7,c8],0x100000000000000000000000020000),
([q6,a0,c6,d0,c5,b0,c7,c8],0x1000000000002ec0002ec000001000050200600),
([d3,a0,c6,c5,a2O,c0,b0,c7],0x101059000001e00000001e0039a0000000100000),
([d3,a0,c6,c5,a2N,c0,c7,c8],0x10001af000001e0001e00000000000000000),
([d3,a0,c6,c5,u3,b0,c7,c8],0x10001d00001b01e001e01e00001e001ad000100001d0000),
([d3,a0,c6,c5,d8,d2,b0,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,d7,c0,b0,c8],0x1000000000707000000000000000000),
([a0,c6,d0,c5,u4,c0,b0,c8],0x1003a806000039f001c900060000300300300003030300),
([a0,c6,d0,c5,L0,c0,c7,c8],0x1001fe0000039e00001a1fe0180000300003030003003030),
([d3,a0,c6,c5,d2,r5,b0,c8],0x100000000039000000000000000003900),
([d3,a0,c6,c5,c0,K8,c7,c8],0x1000000000000000000000000001d00),
([e4,a0,c6,d0,d2,b0,c7,c8],0x10001000100000000000100000000000),
([d3,a0,c6,c5,c0,r8,b0,c7],0x100000000001e00000079000000000000),
([d3,a0,c6,c5,c0,q8,b0,c8],0x100000000001e000000000000000000),
([a24,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([r6,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([r6,a0,c6,c5,c0,b0,t8,c8],0x10000000000000000000000000000),
([e4,a0,c6,c5,c0,b0,f3,c8],0x10000000000000000000000000000),
([e4,a0,c6,j4,c0,b0,c7,c8],0x10000000000000000000000000000),
([a2a,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,c5,c0,k0,c7,c8],0x10000000000000000000000000000),
([r7,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,J7,c0,b0,c7,c8],0x10000000000000000000000000000),
([a2b,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,c5,d7,b0,c7,c8],0x10000000000100000001000000001000),
([e4,a0,c6,n0,c0,b0,c7,c8],0x1000000000010000000100000000000),
([a2d,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,c5,c0,b0,t8,c8],0x10000000000000000000000000000),
([e7,a0,c6,c5,t7,b0,c7,c8],0x10000000000000000000000000000),
([a2q,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e7,a0,c6,c5,c0,q2,c7,c8],0x10000000000000000000000000000),
([K3,a0,c6,c5,j3,b0,c7,c8],0x10000000000000000000000000000),
([e7,a0,c6,c5,j3,b0,c7,c8],0x10000000000000000000000000000),
([n9,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([K3,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([K4,a0,c6,c5,d7,b0,c7,c8],0x10000000000500000000000000004f00),
([e7,a0,c6,c5,d7,b0,c7,c8],0x10000000000500000000000000004f00),
([K4,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([e7,a0,c6,c5,c0,b0,t8,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,C1,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,x5,c8],0x1000000001800000000000000000000),
([a2U,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([K9,a0,c6,c5,c0,b0,f3,c8],0x10000000000500000005800000000000),
([d3,a0,c6,c5,c0,b0,f3,c8],0x100000000005000000000000000000),
([d3,a0,c6,c5,c0,b0,o6,c8],0x10000000018005000000000000000000),
([a39,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a2W,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a3j,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a3w,a0,c6,c5,c0,b0,c7,c8],0x10000007f0000000000000000000000),
([K9,a0,c6,c5,c0,b0,c7,c8],0x10000000000500000005800000000000),
([a3D,a0,c6,c5,c0,b0,c7,c8],0x100000000006000000000000000000),
([a3J,a0,c6,c5,c0,b0,c7,c8],0x10000000380038038000000000000000000),
([d3,a0,c6,c5,c0,b0,c7,C2],0x100000590001e00000000000000000000),
([d3,a0,c6,c5,c0,q2,c7,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,j3,b0,c7,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,k0,c7,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,d7,b0,c7,c8],0x1000000000000000000000000004f00),
([L3,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a3f,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a3y,a0,c6,c5,c0,b0,c7,c8],0x100000590001b00000000000000000000),
([a3A,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a3L,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([x9,a0,c6,c5,d7,b0,c7,c8],0x1000000000000000000000000004f00),
([q1,a0,c6,c5,d7,b0,c7,c8],0x104d07a004d0004d00007a07a07a000190100000000104f00),
([a3V,a0,c6,c5,c0,b0,c7,c8],0x1000000038000000000000000000000),
([a3U,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([x9,a0,c6,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,B4,c8],0x10000000000000000000000000398000),
([d3,a0,c6,c5,c0,b0,B6,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,J3,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,J6,c8],0x1000000001b00000000000000000000),
([d3,a0,c6,c5,c0,b0,C0,c8],0x1000000001800000000000000000000),
([d3,a0,c6,c5,c0,b0,C3,c8],0x1000000001d0000000000000000001ca00),
([d3,a0,c6,c5,d7,b0,e3,c8],0x1000000001800000000000000000000),
([d3,a0,c6,c5,c0,b0,J9,c8],0x10000000000000000000000000000),
([d3,a0,c6,c5,c0,b0,e3,c8],0x1000000001800000000000000000000),
([f4,a0,c6,c5,c0,x4,c7,c8],0x10000000000000000000000000000),
([f4,a0,c6,c5,c0,c7,y0,c8],0x1000000000000000038000000000000),
([e4,a0,c6,d0,I9,b0,c7,c8],0x10000000000000000000000000000),
([r7,a0,c6,c5,y1,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,c5,y1,b0,c7,c8],0x10000000000000000000000000000),
([e4,a0,c6,d0,b0,e8,c7,c8],0x100000000000000000010000000000),
([d3,a0,c6,c5,y1,b0,c7,c8],0x1000000000000000002dd00000000000),
([n9,a0,c6,c5,r5,b0,c7,c8],0x1000000000000000000000000001ae00),
([d3,a0,c6,c5,a2R,b0,c7,c8],0x1000000000000000000000000001d00),
([a0,c6,c5,t9,f8,c0,b0,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2h,f8,c0,b0,c8],0x1000000028c000001f0000000000000000),
([a0,c6,c5,a2e,f7,b0,c7,c8],0x10006001d0028b205c00000006d02b002b0002b0002b002b00),
([a0,c6,c5,t9,f7,b0,c7,c8],0x100060001d0005000000000000002800000),
([n9,a0,c6,u2,c0,b0,c7,c8],0x10000000000000000000000000000),
([e7,a0,c6,u2,c0,b0,c7,c8],0x10000000000000000000000000000),
([d3,a0,c6,u2,c0,b0,c7,c8],0x100000001e0001e00000002df00000000000),
([d3,a0,c6,a2Q,c0,b0,c7,c8],0x10000000000000000000000000000),
([d3,a0,K7,c5,c0,b0,c7,c8],0x1000000000000000000000000001d00),
([a0,c6,C7,c5,c0,k5,b0,c8],0x10000000000000000000000000000),
([a0,c6,d6,c5,c0,k5,b0,c8],0x10000000000000000000000000000),
([a0,c6,d6,c5,c0,q3,c7,c8],0x10000000000000000000000000000),
([a0,c6,d0,c5,d2,c9,b0,c8],0x100000003e0004b00000029c0029c0029c000000100),
([a0,c6,C7,j0,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,d0,c5,u8,b0,c7,c8],0x100000020690000000003003003000000300),
([a0,c6,d0,x3,c0,b0,c7,c8],0x100002904b02000020000003003030000003000),
([a0,c6,a2H,c5,c0,b0,c7,c8],0x1000001d000000020000300300000000030),
([a0,c6,d0,c5,J5,b0,c7,c8],0x1000000500000000000000000300000),
([a0,c6,d0,c5,c0,C8,c7,c8],0x100000000000000000000000000060),
([a0,c6,d0,J4,c0,b0,c7,c8],0x100000000000000000000000300000),
([a0,c6,o0,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,a31,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,y2,c5,d7,b0,c7,c8],0x100003c005010004f00700001b901b901b901b901b9000700501070),
([a0,c6,d0,c5,d7,b0,c7,c8],0x1000000504d000007007001da01da01da001da000700010190),
([a0,c6,y2,c5,c0,b0,c7,c8],0x100003c00502890004f00700001b801b801b801b801b8000700501070),
([a0,c6,d0,c5,c0,b0,t8,c8],0x10000000000000000000000000007d0),
([a0,c6,d0,c5,d2,b0,o5,c8],0x1000000700000000000000000390000390),
([a0,c6,o0,c5,c0,b0,o5,c8],0x10000000000000000000000000007d0),
([a0,c6,d0,c5,c0,b0,u5,c8],0x100002eb0003aa000007000029a0029a0029a00000202060),
([a0,c6,j0,d6,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,C7,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,d6,c5,c0,b0,t0,c8],0x10000000000000000000000000000),
([a0,c6,L4,c5,c0,b0,f3,c8],0x1000000000000000000000000000580),
([a0,c6,a2l,c5,c0,b0,c7,c8],0x100000000000000200000000000000),
([a0,c6,d6,c5,c0,b0,f3,c8],0x1000000000000000000000000000580),
([a0,c6,x3,d6,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,a2J,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,a2S,c5,c0,b0,c7,c8],0x100000000000000200000000000000),
([a0,c6,L4,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,L8,c5,c0,b0,c7,c8],0x10000000000000070000000001800000),
([a0,c6,d6,c5,c0,k0,c7,c8],0x10000000000000000000000000003ad0),
([a0,c6,d6,c5,d7,b0,c7,c8],0x1000000000000000000000000000190),
([a0,c6,a2o,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,a2z,c5,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,a3B,c5,c0,b0,c7,c8],0x10000000000000070000000001d00000),
([a0,c6,n0,c5,d7,b0,c7,c8],0x1000000000000007000000000180000190),
([a0,c6,l7,c5,d7,b0,c7,c8],0x100003c00000010000000000003c010000190),
([a0,c6,n0,l7,c0,b0,c7,c8],0x100002a0000000000289000000002a0100000),
([a0,c6,n0,c5,c0,b0,c7,c8],0x10000000000000070000000001800000),
([a0,c6,d6,c5,c0,b0,o5,c8],0x10000000000000000000000000007d0),
([a0,c6,c5,f8,d8,c0,b0,c8],0x1000028c00000000006d00000000000000),
([a0,c6,c5,f8,d2,c0,b0,c8],0x10000000000000000000000000000),
([a0,c6,c5,B5,d2,c0,c7,c8],0x1000000000000000000000002800000),
([a0,c6,d6,c5,y1,b0,c7,c8],0x10000000000000000000000000002dd0),
([a0,c6,d0,c5,b0,p5,c7,c8],0x100003990006900000000028d00028d028d000000200),
([a0,c6,d0,c5,b0,f3,c7,c8],0x100000505000000000000000005050000),
([a0,c6,d0,c5,b0,o6,c7,c8],0x1000503ac0004d000007050001d901d9001d901d900050600100),
([a3q,a0,c5,f6,c0,b0,c7,c8],0x101a805e001a80005e01801801a805e0001a805e01a802ea000005e01801801a8005e0),
([f4,a0,c5,f6,c0,b0,c7,c8],0x1000038007f000000007f00380000004000000),
([d3,a0,c5,f6,c0,b0,c7,c8],0x101b0490101b05900490180001e01b0059001b06f0002ea001b000001b0),
([a0,c6,c5,f7,d8,b0,c7,c8],0x100060228b05c000002b00006d002b002b0002b0002b0000),
([a0,c6,c5,f7,d2,b0,c7,c8],0x100060005000000000000000002800000),
([a0,c6,c5,t9,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2B,c0,b0,c7,c8],0x100000000000000002dc000002dc0000000),
([a0,c6,c5,l8,c0,b0,c7,c8],0x10007039b005000002cd07001ae0028f00028f0028f007d0050010),
([a0,c6,c5,f8,c0,a2g,b0,c8],0x10000000000000000000000000000),
([a0,c6,c5,s9,c0,c9,b0,c7],0x10000000000001f0000000000000000),
([a0,c6,c5,f8,c0,c9,b0,c8],0x10028c00000000001f0000000000000000),
([a0,c6,c5,a2p,c0,b0,c7,c8],0x1000000000000002002db002db0000000000),
([a0,c6,c5,a2r,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,f8,c0,b0,K2,c8],0x10000000000003a0000000000000000),
([a0,c6,c5,a2V,c0,b0,c7,c8],0x1000000000020000002e9002e90000000000),
([a0,c6,c5,i6,c0,b0,f3,c8],0x1000000000000000000006800000000),
([a0,c6,c5,f8,c0,b0,e8,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2C,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2D,c0,b0,c7,c8],0x1000000000000000000000038000000),
([a0,c6,c5,a2i,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2X,c0,b0,c7,c8],0x10039d010000000000000000000039c00000),
([a0,c6,c5,i6,c0,k0,c7,c8],0x100600000000000000000000000000),
([a0,c6,c5,a2j,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,s9,c0,b0,c7,e3],0x1000000000003a00000000000000000),
([a0,c6,c5,i6,d7,b0,c7,c8],0x100000001901901905c00000019019019001901900190019000),
([a0,c6,c5,a2k,c0,b0,c7,c8],0x1000000001c01c05c0000001c01c01c0001c001c00000),
([a0,c6,c5,f8,c0,b0,m6,c8],0x10000000000000000000000000000),
([a0,c6,c5,f8,c0,b0,e3,c8],0x10000000000003a0000000000000000),
([a0,c6,c5,f7,c9,b0,c7,c8],0x1000028b6000060600001f01f002c0002c6002c00002c000),
([a0,c6,c5,f7,b0,K1,c7,c8],0x10000000000000000000000004c0000),
([a0,c6,c5,f7,b0,e8,c7,c8],0x10000000000000000000000004c0000),
([a0,c6,c5,f7,b0,c7,a2f,c8],0x10000060000000000000000007e00000),
([a0,c6,c5,f7,b0,c7,m6,c8],0x10000060000000000000000007e00000),
([a0,c6,c5,f7,b0,c7,e3,c8],0x1000000005c00003a00001c001c01c001c001c01c0000),
([e4,a0,c5,c0,b0,e0,c7,c8],0x10000000010010000010000000000000),
([e7,a0,c5,c0,b0,e0,c7,c8],0x100000000000000060000000000001f0),
([x2,a0,c5,c0,b0,e0,c7,c8],0x1002e01dc0001dc002e02e02e0002e02ee002e0000003d2e01dc006b1dc02e02e0),
([d3,a0,c5,c0,b0,e0,c7,c8],0x10000000000000000000000000001f0),
([q1,a0,c5,c0,b0,e0,c7,c8],0x103b03d003d0003b04a001a03b0003b002c002e00000003b001f0),
([a0,c6,c5,d2,c0,b0,t0,c8],0x10000000000000000000000000000),
([a0,c6,c5,d2,c0,b0,C1,c8],0x10000000000000000000000000000),
([a0,c6,c5,a25,c0,b0,c7,c8],0x100000000000000020000000000000),
([a0,c6,c5,u8,d2,b0,c7,c8],0x10000000000000001d0000000000000),
([a0,c6,c5,a2L,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2T,c0,b0,c7,c8],0x1000000000000002020000000000000),
([a0,c6,c5,t7,d2,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a3h,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a3k,c0,b0,c7,c8],0x100000000000000070000000000000),
([a0,c6,c5,d2,c0,q2,c7,c8],0x1000000000000000000000000003ae00),
([a0,c6,c5,d2,j3,b0,c7,c8],0x1000000000000000000000000001d800),
([a0,c6,c5,d2,d7,b0,c7,c8],0x1000000000000000500000000000100),
([a0,c6,c5,a28,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,a2A,c0,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,r9,c0,b0,c7,c8],0x100000000000000070000000000000),
([a0,c6,c5,a3T,d7,b0,c7,c8],0x1000000000003c0003c000000003c00001900),
([a0,c6,c5,d7,m7,b0,c7,c8],0x1000000000003c00003c00000003c000000),
([a0,c6,c5,d7,c0,b0,c7,c8],0x1000000000000007070000000000000),
([a0,c6,c5,d2,c0,b0,o5,c8],0x1000000000000000000000000007d00),
([c6,d0,c5,L1,c0,b0,c7,c8],0x100001ff000000303a90000301a1ff0180003003003000303),
([c6,o0,c5,u6,c0,b0,c7,c8],0x1000000000000000000000000003ab00),
([c6,d0,c5,u6,c0,b0,c7,c8],0x10000000030000000000700000000300),
([c6,d6,c5,u6,c0,b0,c7,c8],0x1000000000000000000000000004800),
([a0,d0,c5,L2,c0,b0,c7,c8],0x100000000000000000000000000006),
([a0,c6,c5,c0,k5,a2x,b0,c8],0x10000000000000000000000002f0000),
([a0,c6,c5,c0,q3,a2w,c7,c8],0x10000000000000000000000005d0000),
([a0,c6,c5,c0,a29,b0,c7,c8],0x100000000000000002da002da0000000000),
([a0,c6,c5,c0,K0,b0,c7,c8],0x10001000000100000000000000100000),
([a0,c6,c5,c0,k5,b0,f5,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,a2Y,b0,c7,c8],0x100000000000000200000000000000),
([a0,c6,c5,c0,m0,b0,c7,C4],0x10000000000000020029d0029d00000000029d0),
([a0,c6,c5,c0,a2u,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k5,b0,K6,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,a2E,b0,c7,c8],0x100000000000000070000000000000),
([a0,c6,c5,c0,a2F,b0,c7,c8],0x10000000000038000038000000038000000),
([a0,c6,c5,c0,a2v,b0,c7,c8],0x1000028e02f01cc00007800002f002f00002f00000000),
([a0,c6,c5,j3,a3o,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,j3,k2,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,a2Z,b0,c7,c8],0x100000000000000000000001b000000),
([a0,c6,c5,c0,B7,b0,c7,e3],0x10000000000000000000000000000),
([a0,c6,c5,c0,a2y,b0,c7,c8],0x1000000000000001800000000000000),
([a0,c6,c5,d7,a3R,b0,c7,c8],0x100001901901900000000180019019019019019000190000190),
([a0,c6,c5,d7,k2,b0,c7,c8],0x1000000000000001800000000000000),
([a0,c6,c5,c0,k5,b0,l6,c8],0x1000000000000000000000002f00000),
([a0,c6,c5,c0,k5,b0,e3,c8],0x10000000000000000000000000000),
([a0,d6,c5,l5,c0,b0,c7,c8],0x1000000000000000000000000000018),
([a0,c6,c5,c0,q3,f5,c7,c8],0x10000000000000000000000005d0000),
([a0,c6,d0,d2,m9,b0,c7,c8],0x10004b0000005000000000000004b0004b00),
([a0,c6,c5,c0,r8,b0,e5,c7],0x1079000002900000019f00019f00019f019f000000000),
([a0,c6,c5,c0,a2I,b0,c7,c8],0x10000000000000002903f003f0000000000),
([a0,c6,c5,c0,a3l,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,q5,b0,c7,C4],0x10000000000000000000000000000),
([a0,c6,c5,c0,a3g,b0,c7,c8],0x100000000000000050000000000000),
([a0,c6,c5,c0,r8,b0,c7,j2],0x10079007900000000000189079079007900007900000),
([a0,c6,c5,c0,a32,b0,c7,c8],0x1000000000000000000000003f00000),
([a0,c6,c5,c0,r8,b0,c7,e3],0x1000000000003a00003a000000079000000),
([a0,c6,c5,c0,a3e,b0,c7,c8],0x10000000000000003a0000000000000),
([a0,c6,c5,d7,a3S,b0,c7,c8],0x10000000000000004f00000000001000),
([a0,c6,c5,d7,i9,b0,c7,c8],0x10000000000000004f00000000001000),
([a0,c6,j0,c0,b0,K5,c7,c8],0x10000000000000000000000005d0000),
([a0,c6,j0,c0,b0,f5,c7,c8],0x10000000000000000000000005d0000),
([a0,c6,j0,c0,b0,c7,a2t,c8],0x1000000000000000000000002f00000),
([a0,c6,j0,c0,b0,c7,l6,c8],0x1000000000000000000000002f00000),
([a0,c6,j0,c0,b0,c7,e3,c8],0x1000000000000180000000000000000),
([a0,c6,c5,c0,b0,a23,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a26,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a2c,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a27,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,B3,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,e5,f3,c8],0x100000000000002006058000000000000),
([a0,c6,c5,c0,b0,a2m,c7,c8],0x1000000000000000000000005800000),
([a0,c6,c5,c0,b0,a2s,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a2n,c7,c8],0x100000000000000020000000000000),
([a0,c6,c5,c0,b0,p5,c7,c8],0x100000000000000020000000000000),
([a0,c6,c5,c0,b0,a3c,c7,c8],0x100000000000000019f019f000000000000),
([a0,c6,c5,c0,b0,a37,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,e5,c7,C2],0x1000000000690000000000000000000),
([a0,c6,c5,c0,b0,a38,c7,c8],0x100000002d0000000000000000040000),
([a0,c6,c5,c0,c9,x4,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,C6,c7,x8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a2K,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,q2,a3p,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,q2,e5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,j3,b0,e5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a2M,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k0,a3G,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k0,e5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a30,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,B9,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,d7,b0,e5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3m,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3E,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,t0,e3,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,f5,f3,c8],0x100000000000000000000000010000),
([a0,c6,c5,c0,b0,a3a,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,H9,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3b,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,s2,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,K5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3x,c7,c8],0x100000000000000000000002d000000),
([a0,c6,c5,c0,b0,a33,c7,c8],0x1000000000000000000000005d00000),
([a0,c6,c5,c0,b0,a3z,c7,c8],0x100000002d03e003e000003e00000002d000000),
([a0,c6,c5,c0,b0,p7,c7,x8],0x10000000000000000000000000002d0),
([a0,c6,c5,c0,b0,a3i,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k0,a3H,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,k0,f5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,x5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a34,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,d7,b0,f5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3F,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,K1,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,K2,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,f3,o6,c8],0x1000000000000500050000000000000),
([a0,c6,c5,t7,b0,e8,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,f3,a3C,c8],0x105800000000000000505806858058000000580000),
([a0,c6,c5,c0,b0,f3,L7,c8],0x100000000000000000000000100000),
([a0,c6,c5,c0,b0,a3K,c7,c8],0x1000000000002d0002d02d00000002d0100000),
([a0,c6,c5,c0,b0,a35,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3n,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,j3,b0,L5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,j3,b0,e8,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3M,c7,c8],0x1000000000002d00002d00000002d000000),
([a0,c6,c5,d7,b0,o6,c7,c8],0x100000000000000050000000000000),
([a0,c6,c5,c0,b0,o6,c7,c8],0x100000000000000050000000000000),
([a0,c6,c5,c0,b0,a36,c7,c8],0x100000000000000050000000000000),
([a0,c6,c5,d7,b0,e8,c7,c8],0x100000000000000050000000000000),
([a0,c6,c5,c0,b0,L5,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,f3,j2,c8],0x10000000000000005058068058000000580000),
([a0,c6,c5,c0,b0,f3,l6,c8],0x100000000000000000000000100000),
([a0,c6,c5,c0,b0,f3,e3,c8],0x1000000000000500050000000000000),
([a0,c6,c5,c0,b0,K6,c7,c8],0x10000000000000000000000000000),
([a0,c6,c5,c0,b0,a3d,c7,c8],0x10000000000000003a0000000000000),
([a0,c6,c5,d7,b0,m8,c7,c8],0x100000000000000000000003c000000),
([a0,c6,c5,c0,b0,c7,a2G,c8],0x1000000000000000000000038000000),
([a0,c6,c5,c0,c9,c7,y0,c8],0x100000000000000000000002d000000),
([a0,c6,c5,d7,b0,c7,J8,c8],0x100000000000000000000003c000000),
([a0,c6,c5,c0,e5,x6,c7,c8],0x1000000000000000000000029000000),
([a0,c6,c5,c0,e5,x7,c7,c8],0x1000000000002900029029018800000029000000),
([a0,c6,c5,c0,x6,c7,e3,c8],0x100000000000000000000002a000000),
([a0,c6,c5,c0,x7,c7,e3,c8],0x1000000000002a02a0002a00000002a000000),
([a0,c6,u2,d2,c0,b0,c7,c8],0x1000000000000000000000000002df00),
([a0,c5,a3s,f6,c0,b0,c7,c8],0x10000000002880000000000000000000),
([a0,c5,a3u,f6,c0,b0,c7,c8],0x100000000000000000000000180001800),
([a0,d0,c5,c0,b0,e0,c7,c8],0x1004e000003b00004a004e000000000000060102c),
([a0,a3O,c5,c0,b0,e0,c7,c8],0x100000000000000003d000000002e00002c),
([a0,d6,c5,c0,b0,e0,c7,c8],0x100000000000000000000000000002c),
([a0,l7,c5,c0,b0,e0,c7,c8],0x100000003b04a004a000004a00000003b0000002c),
([a0,c5,f6,a3r,c0,b0,c7,c8],0x10000000000000000000000000000),
([c6,c5,u6,d2,c0,b0,c7,c8],0x1000000000000000000000000000280),
([a0,c5,i6,c0,b0,e0,c7,c8],0x1001fd000000600602c02c02c02c060001f01f000000000),
([a0,c5,f6,c0,c9,b0,c7,c8],0x1000040002d03e03e000000000003e002d000000),
([a0,c5,f6,c0,b0,e5,c7,c8],0x100000002900690000000000069006f000000),
([a0,c5,f6,c0,b0,a3t,c7,c8],0x1004000002ef0002f8000028800004002f8002ef001000180),
([a0,c5,f6,c0,b0,c7,j2,c8],0x100000006a000000000000018a006f006f0000),
([a0,c5,f6,c0,b0,c7,a3v,c8],0x1000000000000000000000001d00000),
([a0,c5,f6,c0,b0,c7,e3,c8],0x100000002a04d0000000000004d002a01010000),
([a0,c5,d2,c0,L6,b0,c7,c8],0x100000000000000000000000000010),
([a0,c5,a3P,c0,b0,e0,c7,c8],0x1000000000003d00000000000002e0000),
([a0,c5,d2,c0,b0,e0,c7,c8],0x10000000000000000000001f0000002c0),
([a0,c5,m7,c0,b0,e0,c7,c8],0x100000000000000003b00003b003b000000),
([a0,c5,c0,b0,C6,e0,c7,c8],0x10000000000000000000000000000),
([a0,c5,c0,b0,e5,e0,c7,c8],0x10000000000000000000000000000),
([a0,c5,c0,b0,a3Q,e0,c7,c8],0x10000000000000000000000000000),
([a0,c5,c0,b0,e0,a3N,c7,c8],0x10000000000000000000000000000),
([a0,c5,c0,b0,e0,p7,c7,c8],0x100000000000000000000000000001f),
([a0,c5,c0,b0,e0,f5,c7,c8],0x10000000000000000000000000000),
([a0,c5,c0,b0,e0,L9,c7,c8],0x10000000000004e0004e0000004e000500001f),
([a0,c5,c0,b0,e0,m8,c7,c8],0x100000000000000000000003b000000),
([d3,a0,c6,d0,c5,d2,c0,b0,c8],0x1000000000000000000000000000000000000),
([f4,a0,c6,d0,c5,d2,b0,c7,c8],0x1000000000019e000000000000000000000070000),
([d3,a0,c6,d0,c5,d2,b0,c7,c8],0x100000000001e00000000000000000000000000),
([L3,a0,c6,d0,c5,c0,b0,c7,c8],0x100000390000000000000000000000000000000),
([d3,a0,c6,a2P,c5,c0,b0,c7,c8],0x100000390000000000000000000000000000000),
([d3,a0,c6,c5,B8,d2,c0,b0,c8],0x100000005901af000000000000000000000003902f0000),
([a0,c6,v2,d0,c5,d2,b0,c7,c8],0x100000000006d00000000000000000000000000),
([a0,c6,d0,d1,c5,d2,b0,c7,c8],0x10000000000000050000000000000000000000),
([d3,a0,c6,c5,u3,c0,b0,c7,c8],0x1000000000000000000000000000000002de0000),
([d3,a0,c6,c5,l8,c0,b0,c7,c8],0x10000039000001e000000000000000000000050000),
([d3,a0,c6,c5,d2,c0,m9,b0,c8],0x100590000000000004b0000000000000000000298000),
([a0,c6,d0,c5,v9,d2,b0,c7,c8],0x1000000000000007800039007800000000000000000),
([a0,c6,d0,c5,u4,c0,b0,c7,c8],0x1000000000000000000000000000000000000),
([a0,c6,d0,c5,l8,c0,b0,c7,c8],0x10000039000300000000070000000000000000000),
([a0,c6,d0,c5,d8,d2,b0,c7,c8],0x10000000000700006d0000000000000000000000),
([a0,c6,x3,c5,d2,c0,b0,c7,c8],0x1000000000000004b000001d050000000000000000),
([a0,c6,L8,c5,d2,c0,b0,c7,c8],0x10000000000000005000000000000000000000),
([a0,c6,n0,c5,d2,c0,b0,c7,c8],0x10000000000000003a000000000000000000000),
([a0,c6,d0,c5,d2,C5,b0,c7,c8],0x10000000000000004b000001d80000018f00000000000),
([a0,c6,d0,c5,d2,c9,b0,c7,c8],0x100002ed000000000001f000000000000000000000),
([a0,c6,d0,c5,d2,b0,e5,c7,c8],0x100000000000004b00290001d000000000000000000),
([a0,c6,d0,c5,d2,b0,o6,c7,c8],0x10000000000000005000000000000000000000),
([a0,c6,d0,c5,d2,b0,c7,j2,c8],0x10000000000000001890000000018f0000000000000),
([a0,c6,d0,c5,c0,b0,c7,u5,c8],0x10000000000000000070000000000000000000),
([a0,c6,d0,c5,c0,b0,c7,C0,c8],0x10000000000000000070000000000000000000),
([a0,c6,d0,c5,d2,b0,c7,e3,c8],0x10000000000000003a000000000000000000000),
([a0,c6,d0,c5,c0,b0,c7,C3,c8],0x100000000700000000070000000000000000000),
([a0,c6,c5,B8,c0,r5,b0,c7,c8],0x1000002f01d003900000002de000000000000000000000),
([a0,c6,c5,v9,c0,b0,c7,o5,c8],0x10000060007803900000000000000000000007d00000),
([a0,c6,c5,d2,c0,m9,c9,b0,c8],0x100003e00000000000000004b0000000000000000),
([a0,c6,c5,d8,d2,m9,b0,c7,c8],0x10000000000000005000000000000000000000),
([a0,c6,c5,c0,C5,m9,b0,c7,c8],0x1000018a00002980000001d800000004b000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([a0,c5,d8,d2,e0,c8],0x1028a0000004a04e0004a02e01006),
([d3,a0,c6,c5,d2,K8,c8],0x100000000000000000001d00),
([d3,a0,c6,c5,r9,b0,c8],0x1000000000000000000000),
([d3,a0,c6,c5,d7,b0,c8],0x1000000000000000000000),
([e4,a0,c6,d0,b0,f3,c8],0x1000000000000000000000),
([a0,c6,d0,c5,d2,C8,c8],0x10000000000000000000060),
([a0,c6,c5,l8,d2,b0,c8],0x10005003903902cd004b002cc00002cc0000010),
([a0,c6,c5,f8,c0,a3Y,c8],0x1000000000000000000000),
([a0,c6,c5,f8,M1,b0,c8],0x1000000000000000000000),
([a0,c6,c5,a40,c0,b0,c8],0x1000000000000000000000),
([a0,c6,c5,s9,d7,b0,c7],0x1000000000000000000000),
([a0,c6,c5,f8,c0,k0,c8],0x1000000000000000000000),
([a0,c6,c5,f8,d7,b0,c8],0x1000000000000000000000),
([a0,c6,c5,f7,b0,M0,c8],0x1000000000000000000000),
([a0,c6,c5,f7,b0,f3,c8],0x1000000000000000000000),
([a0,c6,c5,f7,a3W,c7,c8],0x10060000000000000000000),
([a0,c6,c5,f7,k0,c7,c8],0x10060000000000000000000),
([a0,c6,c5,a3X,b0,c7,c8],0x1000000000001901901900190019001900),
([x2,a0,c5,c0,b0,c7,u7],0x101cb00002e02d90002d9001cb0000001cb01cb02e02e0),
([a0,c6,c5,d7,a4g,b0,c7],0x100000000000000001900000),
([a0,c6,c5,d7,B7,b0,c7],0x1000000000000000000000),
([a0,c6,c5,j3,k5,b0,c8],0x1000000000000000000000),
([a0,c6,c5,d7,k5,b0,c8],0x1000000000000000000000),
([a0,c6,c5,d7,a4i,b0,c7],0x100000000004f00000000000),
([a0,c6,c5,d7,r8,b0,c7],0x100000000004f00000000000),
([a0,c6,j0,j3,b0,c7,c8],0x1000000000000000000000),
([a0,c6,a4f,d7,b0,c7,c8],0x1000000000001901901901900019000190),
([a0,c6,j0,d7,b0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,d7,b0,t0,c8],0x1000000000000000000000),
([a0,c6,c5,c0,b0,M0,c8],0x1000000000000000000000),
([a0,c6,c5,c0,b0,a41,c7],0x1000000000000000000000),
([a0,c6,c5,t7,b0,f3,c8],0x1000000000000000000000),
([a0,c6,c5,j3,b0,f3,c8],0x1000000000000000000000),
([a0,c6,c5,d7,b0,f3,c8],0x10000000000500000000000),
([a0,c6,c5,M1,b0,c7,c8],0x1000000000000000000000),
([a0,c6,c5,d7,x6,c7,c8],0x100000000000000003c00000),
([a0,c6,c5,d7,a4j,c7,c8],0x100000003c0003c0000003c00000),
([a0,c6,c5,d7,x7,c7,c8],0x100000003c0003c0000003c00000),
([a0,c6,d0,K0,b0,c7,c8],0x100010000000000000010000),
([a0,c6,d0,b0,f3,L7,c8],0x10000000000000000010000),
([a0,c6,a4d,c0,b0,f3,c8],0x1000000000000000000000),
([a0,d0,c5,d2,b0,e0,c8],0x104e0000004a04b004b000000000010),
([a0,c6,u2,r5,b0,c7,c8],0x100000001ae00000000000000),
([a0,c5,f8,a3Z,c0,b0,c8],0x10000000000001f000000000),
([a0,c5,f6,a47,c0,b0,c8],0x1000000000000000000000),
([a0,c5,s9,c0,b0,e0,c7],0x100000000000001f00000000),
([a0,c5,f8,c0,b0,e0,c8],0x100000000000001f00000000),
([a0,c5,a42,c0,b0,c7,c8],0x100000606000000000000000),
([a0,c5,a44,c0,b0,c7,c8],0x100002ce00000000002ce006f06f0000),
([a4a,c5,f6,c0,b0,c7,c8],0x1000000000000000000000),
([a0,c5,f6,d7,b0,c7,c8],0x100003c00000000001003c010000),
([a0,n0,f6,c0,b0,c7,c8],0x100002a0000000000289002a010000),
([a0,c5,f6,c0,b0,a46,c8],0x100002d8000000000038e002d800000),
([a0,c5,f6,c0,b0,a48,c8],0x1000000000288000000000000),
([a0,c5,f7,b0,e0,c7,c8],0x1001fd00000060060001f01f0000000),
([a0,c5,f6,c0,a45,c7,c8],0x100002cf000000000038d002cf00000),
([a0,c5,f6,c0,a49,c7,c8],0x10000000000000000018000180),
([c6,c5,a4h,d7,b0,c7,c8],0x10000000190190190190000019019019019019019019),
([c6,c5,u6,c0,b0,o5,c8],0x1000000000000000000007d0),
([a0,c5,d2,c0,b0,e0,u7],0x100000028a0000004e028a04e0002e0000),
([a0,c5,c0,b0,a4c,c7,c8],0x100000000000000003b00000),
([a0,c5,c0,b0,a4b,c7,c8],0x100000003b04a004a000004a03b00000),
([a0,c5,c0,b0,L9,c7,u7],0x1000000004e0038f000004e00050003b),
([a0,c5,c0,b0,a4e,c7,c8],0x1000000000003b0003b03b03b010000),
([a0,c5,c0,x4,e0,c7,c8],0x1000000000000000000000),
([a0,c5,c0,e0,c7,y0,c8],0x100000000000000003b00000),
([a0,M2,c0,b0,e0,c7,c8],0x1000000002e002e00000000000),
([d3,a0,c6,c5,t9,u3,b0,c8],0x100000000000000000001ad000003901ad000),
([a0,c6,d0,c5,t9,u4,b0,c8],0x100000000001c90003901c900000000000000),
([d3,a0,c6,c5,u3,d2,b0,c8],0x10000000000000000000000001ad039000),
([a0,c6,d0,c5,u4,d2,b0,c8],0x10000000001c9000003900000000000000),
([a0,c6,d0,c5,L0,d2,c7,c8],0x10000000001fe0000000000000000000),
([a0,c6,c5,u4,l8,c0,b0,c8],0x1000006038b00039000000000000000007d00),
([a0,c6,c5,a43,l8,c0,c7,c8],0x10003900601d0000000000000000000000),
([a0,c6,c5,u3,l8,b0,c7,c8],0x1000001ad01d003900000001ae0000000000000),
([a0,c6,y2,c5,d2,b0,c7,c8],0x100000000005000000000000000000),
([a0,c6,y2,c5,r9,b0,c7,c8],0x100000000004f0000000000000000038c0),
([a0,c6,d0,c5,r9,b0,c7,c8],0x10000000000000000000000000000),
([a0,c6,d0,c5,d2,b0,u5,c8],0x100000000001ca000000000000000000),
([a0,c6,d0,c5,r9,b0,u5,c8],0x100000000001ca000000000000000000),
([a0,c6,c5,l8,d2,c0,b0,c8],0x10000000000000000000000000000),
([a0,c6,c5,l8,d2,b0,c7,c8],0x1000000000000001ae00000000000000),
([a0,c6,c5,l8,c0,b0,c7,c8],0x1000003900000000000000000000000),
([a0,c6,c5,d8,d2,m9,c9,c8],0x1003e00000000000000000000000000),
([c6,d0,c5,L1,d2,b0,c7,c8],0x1000000000000001ff00000000000000),
([a0,d0,c5,d2,b0,e0,c7,c8],0x10000000000000001f0000000000000),
([a0,c5,d2,c0,m9,b0,e0,c8],0x100004a00000000000000004b00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([a0,M2,c0,b0,c7,u7],0x1000002e038a000000000),
([a0,c5,d8,d2,m9,e0,c8],0x1004a0000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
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
theorem b11_C7x1:lv false b11_T b11_t 6 b11_D6 b11_D7 1:=lF (by decide +kernel)
theorem b11_C7x2:lv false b11_T b11_t 6 b11_D6 b11_D7 2:=lF (by decide +kernel)
theorem b11_C7x3:lv false b11_T b11_t 6 b11_D6 b11_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  · exact b11_C7x3
  ))
theorem b11_C8x0:lv false b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
theorem b11_C8x1:lv false b11_T b11_t 7 b11_D7 b11_D8 1:=lF (by decide +kernel)
theorem b11_C8x2:lv false b11_T b11_t 7 b11_D7 b11_D8 2:=lF (by decide +kernel)
theorem b11_C8x3:lv false b11_T b11_t 7 b11_D7 b11_D8 3:=lF (by decide +kernel)
theorem b11_C8x4:lv false b11_T b11_t 7 b11_D7 b11_D8 4:=lF (by decide +kernel)
theorem b11_C8x5:lv false b11_T b11_t 7 b11_D7 b11_D8 5:=lF (by decide +kernel)
theorem b11_C8x6:lv false b11_T b11_t 7 b11_D7 b11_D8 6:=lF (by decide +kernel)
theorem b11_C8x7:lv false b11_T b11_t 7 b11_D7 b11_D8 7:=lF (by decide +kernel)
theorem b11_C8x8:lv false b11_T b11_t 7 b11_D7 b11_D8 8:=lF (by decide +kernel)
theorem b11_C8x9:lv false b11_T b11_t 7 b11_D7 b11_D8 9:=lF (by decide +kernel)
theorem b11_C8x10:lv false b11_T b11_t 7 b11_D7 b11_D8 10:=lF (by decide +kernel)
theorem b11_C8x11:lv false b11_T b11_t 7 b11_D7 b11_D8 11:=lF (by decide +kernel)
theorem b11_C8x12:lv false b11_T b11_t 7 b11_D7 b11_D8 12:=lF (by decide +kernel)
theorem b11_C8x13:lv false b11_T b11_t 7 b11_D7 b11_D8 13:=lF (by decide +kernel)
theorem b11_C8x14:lv false b11_T b11_t 7 b11_D7 b11_D8 14:=lF (by decide +kernel)
theorem b11_C8x15:lv false b11_T b11_t 7 b11_D7 b11_D8 15:=lF (by decide +kernel)
theorem b11_C8x16:lv false b11_T b11_t 7 b11_D7 b11_D8 16:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 17 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  · exact b11_C8x1
  · exact b11_C8x2
  · exact b11_C8x3
  · exact b11_C8x4
  · exact b11_C8x5
  · exact b11_C8x6
  · exact b11_C8x7
  · exact b11_C8x8
  · exact b11_C8x9
  · exact b11_C8x10
  · exact b11_C8x11
  · exact b11_C8x12
  · exact b11_C8x13
  · exact b11_C8x14
  · exact b11_C8x15
  · exact b11_C8x16
  ))
theorem b11_C9x0:lv false b11_T b11_t 8 b11_D8 b11_D9 0:=lF (by decide +kernel)
theorem b11_C9x1:lv false b11_T b11_t 8 b11_D8 b11_D9 1:=lF (by decide +kernel)
theorem b11_C9x2:lv false b11_T b11_t 8 b11_D8 b11_D9 2:=lF (by decide +kernel)
theorem b11_C9x3:lv false b11_T b11_t 8 b11_D8 b11_D9 3:=lF (by decide +kernel)
theorem b11_C9x4:lv false b11_T b11_t 8 b11_D8 b11_D9 4:=lF (by decide +kernel)
theorem b11_C9x5:lv false b11_T b11_t 8 b11_D8 b11_D9 5:=lF (by decide +kernel)
theorem b11_C9x6:lv false b11_T b11_t 8 b11_D8 b11_D9 6:=lF (by decide +kernel)
theorem b11_C9x7:lv false b11_T b11_t 8 b11_D8 b11_D9 7:=lF (by decide +kernel)
theorem b11_C9x8:lv false b11_T b11_t 8 b11_D8 b11_D9 8:=lF (by decide +kernel)
theorem b11_C9x9:lv false b11_T b11_t 8 b11_D8 b11_D9 9:=lF (by decide +kernel)
theorem b11_C9x10:lv false b11_T b11_t 8 b11_D8 b11_D9 10:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN false b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 24 b11_D9 11 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  · exact b11_C9x1
  · exact b11_C9x2
  · exact b11_C9x3
  · exact b11_C9x4
  · exact b11_C9x5
  · exact b11_C9x6
  · exact b11_C9x7
  · exact b11_C9x8
  · exact b11_C9x9
  · exact b11_C9x10
  ))
theorem b11_C10x0:lv false b11_T b11_t 9 b11_D9 b11_D10 0:=lF (by decide +kernel)
theorem b11_C10x1:lv false b11_T b11_t 9 b11_D9 b11_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I10 : LevelN false b11_T 10 b11_D10 := levelStep b11_B b11_W b11_I9 (chunks 24 b11_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C10x0
  · exact b11_C10x1
  ))
theorem b11_C11x0:lv false b11_T b11_t 10 b11_D10 b11_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I11 : LevelN false b11_T 11 b11_D11 := levelStep b11_B b11_W b11_I10 (chunks 24 b11_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C11x0
  ))
theorem b11_L : LowN false b11_R b11_T 12 := lowSearch b11_B b11_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b11_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b11_T
theorem graph_proper : proper graph := (baseOK_ok b11_B).prop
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
  have b := baseOK_ok b11_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b11_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b11_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (7087593519070180778484524482678978423 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.not, [18]⟩]
theorem wfits : FanInTwo ⟨wg, 19⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 19⟩ (List.ofFn x) = ffun x := by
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
  exact excludes b11_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem mono_step (w v : List Bool) (hl : w.length = v.length)
    (h : ∀ i, w.getD i false = true → v.getD i false = true) (b c : Bool) (hbc : b = true → c = true) :
    ∀ i, (w ++ [b]).getD i false = true → (v ++ [c]).getD i false = true := by
  intro i
  have e : ∀ (u : List Bool) (d : Bool), (u ++ [d]).getD i false =
      if i < u.length then u.getD i false else if i = u.length then d else false := by
    intro u d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with a b
    · rfl
    · subst b; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  rw [e w, e v, hl]
  split_ifs with a b
  · exact h i
  · exact hbc
  · exact id

theorem gate_mono (w v : List Bool) (h : ∀ i, w.getD i false = true → v.getD i false = true) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true → g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_map, List.all_eq_true, Function.comp, id_eq]
    intro k x hx
    exact h x (k x hx)
  · simp only [List.any_map, List.any_eq_true, Function.comp, id_eq]
    rintro ⟨x, hx, k⟩
    exact ⟨x, hx, h x k⟩

def wst (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem mono_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ w v : List Bool, w.length = v.length → (∀ i, w.getD i false = true → v.getD i false = true) →
    (gs.foldl wst w).length = (gs.foldl wst v).length ∧
    ∀ i, (gs.foldl wst w).getD i false = true → (gs.foldl wst v).getD i false = true := by
  induction gs with
  | nil => intro w v hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro w v hl h
    exact ih (fun q hq => hg q (by simp [hq])) (wst w g) (wst v g) (by simp [wst, hl])
      (mono_step w v hl h _ _ (gate_mono w v h g (hg g (by simp))))

def z7 : Fin 7 → Bool := fun _ => false
def o7 : Fin 7 → Bool := fun _ => true

theorem low7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn z7).getD i false = true → (List.ofFn x).getD i false = true := by
  intro i hi
  exfalso
  revert hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, z7]
  split_ifs <;> simp

theorem high7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn x).getD i false = true → (List.ofFn o7).getD i false = true := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, o7]
  split_ifs <;> simp

theorem f0 : ffun z7 = true := by decide +kernel
theorem f1 : ffun o7 = false := by decide +kernel
theorem compl : ∀ x : Fin 7 → Bool, gfun x = !(ffun x) := by decide +kernel

theorem no_not (gs : List Gate) (o : ℕ) (h1 : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : False := by
  have m := (mono_fold gs h1 (List.ofFn z7) (List.ofFn o7) (by simp) (low7 o7)).2 o
  have m2 := m ((he z7).trans f0)
  exact Bool.noConfusion (((he o7).trans f1).symm.trans m2)

theorem one_not (p q : List Gate) (g : Gate) (o : ℕ) (hn : g.op = GateOp.not)
    (h1 : ∀ g ∈ p, g.op = GateOp.and ∨ g.op = GateOp.or) (h2 : ∀ g ∈ q, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨p ++ g :: q, o⟩ (List.ofFn x) = ffun x) :
    ∃ i, ∀ x : Fin 7 → Bool, Circuit.eval ⟨p, i⟩ (List.ofFn x) = gfun x := by
  let W1 : (Fin 7 → Bool) → List Bool := fun x => p.foldl wst (List.ofFn x)
  let U : (Fin 7 → Bool) → Bool := fun x => (g.inputs.map fun i => (W1 x).getD i false).headD false
  let H : (Fin 7 → Bool) → Bool → Bool := fun x b => (q.foldl wst (W1 x ++ [b])).getD o false
  have hH : ∀ x, ffun x = H x (!(U x)) := by
    intro x
    rw [← he x]
    change ((p ++ g :: q).foldl wst (List.ofFn x)).getD o false = _
    rw [List.foldl_append, List.foldl_cons]
    change (q.foldl wst (W1 x ++ [g.op.eval (g.inputs.map fun i => (W1 x).getD i false)])).getD o false = _
    rw [hn]
    rfl
  have mW : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      (W1 x).length = (W1 y).length ∧ ∀ i, (W1 x).getD i false = true → (W1 y).getD i false = true :=
    fun x y h => mono_fold p h1 _ _ (by simp) h
  have mH : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      ∀ b, H x b = true → H y b = true := by
    intro x y h b
    have m := mW x y h
    exact (mono_fold q h2 _ _ (by simp [m.1]) (mono_step _ _ m.1 m.2 b b id)).2 o
  have mU : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      U x = true → U y = true := by
    intro x y h
    have m := mW x y h
    change (g.inputs.map fun i => (W1 x).getD i false).headD false = true → (g.inputs.map fun i => (W1 y).getD i false).headD false = true
    cases g.inputs with
    | nil => exact id
    | cons a l => exact m.2 a
  have key : ∀ x, U x = !(ffun x) := by
    intro x
    cases hu : U x
    · cases hf : ffun x
      · exfalso
        have u0 : U z7 = false := by
          cases h : U z7
          · rfl
          · exact absurd (mU z7 x (low7 x) h) (by simp [hu])
        have a : H z7 true = true := by
          have t := hH z7
          rw [f0, u0] at t
          exact t.symm
        have b := mH z7 x (low7 x) true a
        have c := hH x
        rw [hu, hf] at c
        exact Bool.noConfusion (c.trans b)
      · rfl
    · cases hf : ffun x
      · rfl
      · exfalso
        have u1 : U o7 = true := mU x o7 (high7 x) hu
        have a := hH x
        rw [hu, hf] at a
        have b := mH x o7 (high7 x) false a.symm
        have c := hH o7
        rw [f1, u1] at c
        exact Bool.noConfusion (c.trans b)
  cases hi : g.inputs with
  | nil =>
    exfalso
    have a := key z7
    have b : U z7 = false := by
      change (g.inputs.map fun i => (W1 z7).getD i false).headD false = false
      rw [hi]; rfl
    have c := key o7
    have d : U o7 = false := by
      change (g.inputs.map fun i => (W1 o7).getD i false).headD false = false
      rw [hi]; rfl
    rw [d, f1] at c
    exact Bool.noConfusion c
  | cons i l =>
    refine ⟨i, fun x => ?_⟩
    have a := key x
    have b : U x = (W1 x).getD i false := by
      change (g.inputs.map fun i => (W1 x).getD i false).headD false = _
      rw [hi]; rfl
    rw [compl x, ← a, b]
    rfl

theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 13 ≤ gs.length := by
  have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
    obtain ⟨k,hk,run⟩ := physicalN ⟨gs, o⟩ hg (fun x => by rw [he x, compl x, Bool.not_not])
    by_contra! small
    exact excludes b6_L k (lt_of_le_of_lt hk small) run
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hn
    obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
    have e : (p ++ g :: q).countP (fun q => !isNot q) = p.countP (fun q => !isNot q) + q.countP (fun q => !isNot q) := by
      simp [List.countP_append, List.countP_cons, isNotOf g op]
    have l : (p ++ g :: q).length = p.length + q.length + 1 := by simp; omega
    have lp := List.countP_le_length (p := fun g => !isNot g) (l := p)
    have lq := List.countP_le_length (p := fun g => !isNot g) (l := q)
    by_cases hp : ∃ g ∈ p, g.op = GateOp.not
    · have := bc_lt p hp
      omega
    by_cases hq : ∃ g ∈ q, g.op = GateOp.not
    · have := bc_lt q hq
      omega
    have gp : ∀ i, FanInTwo ⟨p, i⟩ := fun i g m => hg g (by simp [m])
    have gq : FanInTwo ⟨q, 0⟩ := fun g m => hg g (by simp [m])
    have np := no_nots p 0 (gp 0) hp
    obtain ⟨i, hi⟩ := one_not p q g o op np (no_nots q 0 gq hq) he
    have := mono_low p i (gp i) np hi
    omega
  · exact (no_not gs o (no_nots gs o hg hn) he).elim

end PEqualNP.Outside.V_meta_96720__k13

theorem PEqualNP.Outside.V_meta_96720__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96720__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96720__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96720__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96720__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
