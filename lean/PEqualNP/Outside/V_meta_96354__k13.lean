import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96354__k13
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

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
    rw [this]
    exact r2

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
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 238 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 280 then (match t.seps[i-238]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 294 then (match t.kws[i-280]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-294]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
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
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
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
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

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
    rcases hk with hk | hk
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
      cases h1 : Nat.blt i 238
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 280
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 294
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-294]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-280]? with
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
          cases hg : t.seps[i-238]? with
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

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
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


def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P f y [] else frc (nth P (Nat.pred v)) fun h => rdS P f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0x88888888888888888888888888888888
def w5 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w6 : Nat := 0x22222222222222222222222222222222
def w7 : Nat := 0x44444444444444444444444444444444
def w8 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w9 : Nat := 0xfafafafafafafafafafafafafafafafa
def w10 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w11 : Nat := 0x50505050505050505050505050505050
def w12 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w13 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w14 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w15 : Nat := 0x55005500550055005500550055005500
def w16 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w17 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w18 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w19 : Nat := 0x30303030303030303030303030303030
def w20 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w21 : Nat := 0xffccffccffccffccffccffccffccffcc
def w22 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w23 : Nat := 0x33003300330033003300330033003300
def w24 : Nat := 0xf000f000f000f000f000f000f000f000
def w25 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w26 : Nat := 0xf000f000f000f000f000f000f000f0
def w27 : Nat := 0xf000f000f000f000f000f000f000f00
def w28 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w29 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w30 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w31 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w32 : Nat := 0xcececececececececececececececece
def w33 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w34 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w35 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w36 : Nat := 0xeecceecceecceecceecceecceecceecc
def w37 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w38 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w39 : Nat := 0x50f050f050f050f050f050f050f050f0
def w40 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w41 : Nat := 0x33223322332233223322332233223322
def w42 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w43 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w44 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w45 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w46 : Nat := 0xbabababababababababababababababa
def w47 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w48 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w49 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w50 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w51 : Nat := 0x30f030f030f030f030f030f030f030f0
def w52 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w53 : Nat := 0x55445544554455445544554455445544
def w54 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w55 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w56 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w57 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w58 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w59 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w60 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w61 : Nat := 0x55505550555055505550555055505550
def w62 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w63 : Nat := 0x33303330333033303330333033303330
def w64 : Nat := 0x66666666666666666666666666666666
def w65 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w66 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w67 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w68 : Nat := 0xffffffff00000000ffffffff00000000
def w69 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w70 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w71 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w72 : Nat := 0x33333333000000003333333300000000
def w73 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w74 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w75 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def w76 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w77 : Nat := 0xff00ff0000000000ff00ff00000000
def w78 : Nat := 0xffff000000000000ffff000000000000
def w79 : Nat := 0xffff000000000000ffff0000
def w80 : Nat := 0x55550000ffff000055550000ffff0000
def w81 : Nat := 0xcccccccceeeeeeeecccccccceeeeeeee
def w82 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w83 : Nat := 0x3030303000000000303030300000000
def w84 : Nat := 0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
def w85 : Nat := 0xfff00000fff00000fff00000fff00000
def w86 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w87 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w88 : Nat := 0x33333333303030303333333330303030
def w89 : Nat := 0x33333333330033003333333333003300
def w90 : Nat := 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w91 : Nat := 0xff000000ffff0000ff000000ffff0000
def w92 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w93 : Nat := 0xccccccccffffccccccccccccffffcccc
def w94 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w95 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w96 : Nat := 0x55550000555500005555000055550000
def w97 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w98 : Nat := 0xffffccccffffccccffffccccffffcccc
def w99 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w100 : Nat := 0x33330000333300003333000033330000
def w101 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w102 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w103 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w104 : Nat := 0xff000000ff000000ff000000ff000000
def w105 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w106 : Nat := 0xff000000ff000000ff000000ff00
def w107 : Nat := 0xff000000ff000000ff000000ff0000
def w108 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w109 : Nat := 0x70707070707070707070707070707070
def w110 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w111 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w112 : Nat := 0xecececececececececececececececec
def w113 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w114 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w115 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w116 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w117 : Nat := 0x55ff000055ff000055ff000055ff0000
def w118 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w119 : Nat := 0x5500ff005500ff005500ff005500ff00
def w120 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w121 : Nat := 0x33332222333322223333222233332222
def w122 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w123 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w124 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w125 : Nat := 0x54545454545454545454545454545454
def w126 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w127 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w128 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w129 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w130 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w131 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w132 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w133 : Nat := 0xf030f030f030f030f030f030f030f030
def w134 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w135 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w136 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w137 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w138 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w139 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w140 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w141 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w142 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w143 : Nat := 0x3300ff003300ff003300ff003300ff00
def w144 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w145 : Nat := 0x55554444555544445555444455554444
def w146 : Nat := 0xfffff000fffff000fffff000fffff000
def w147 : Nat := 0xfff00000fff00000fff00000fff0000
def w148 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w149 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w150 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w151 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w152 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w153 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w154 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w155 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w156 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w157 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w158 : Nat := 0x55555500555555005555550055555500
def w159 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w160 : Nat := 0x33333300333333003333330033333300
def w161 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w162 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w163 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w164 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w165 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w166 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w167 : Nat := 0xffffffffffffffff0000000000000000
def w168 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w169 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w170 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w171 : Nat := 0xcccccccc00000000cccccccc00000000
def w172 : Nat := 0xffffffffccccccccffffffffcccccccc
def w173 : Nat := 0xcccccccccccccccc0000000000000000
def w174 : Nat := 0xffffffffffffffffcccccccccccccccc
def w175 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w176 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w177 : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0
def w178 : Nat := 0xff00ff0000000000ff00ff0000000000
def w179 : Nat := 0xff00ff00ff00ff000000000000000000
def w180 : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w181 : Nat := 0xffffffffffff0000ffffffffffff0000
def w182 : Nat := 0xffff0000ffff00000000000000000000
def w183 : Nat := 0xffffffffffffffffffff0000ffff0000
def w184 : Nat := 0xffffffff000000000000000000000000
def w185 : Nat := 0xffffffffffffffffffffffff00000000
def w186 : Nat := 0xffffffffffffffff8888888888888888
def w187 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w188 : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w189 : Nat := 0xffffffffffffffffaa00aa00aa00aa00
def w190 : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def w191 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w192 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w193 : Nat := 0xffaaffaaffaaffaa0000000000000000
def w194 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w195 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w196 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w197 : Nat := 0xffffffffffffffffaaaa0000aaaa0000
def w198 : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w199 : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w200 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w201 : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w202 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w203 : Nat := 0xffffffffffffffffaaaaaaaa00000000
def w204 : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w205 : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w206 : Nat := 0xffaaffaaffaaffaaff00ff00ff00ff00
def w207 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w208 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w209 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w210 : Nat := 0xffffffffffffffffc0c0c0c0c0c0c0c0
def w211 : Nat := 0xfcfcfcfcfcfcfcfc0000000000000000
def w212 : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w213 : Nat := 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
def w214 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w215 : Nat := 0xfffffffffffffffff000f000f000f000
def w216 : Nat := 0xfff0fff0fff0fff00000000000000000
def w217 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w218 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w219 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w220 : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w221 : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w222 : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00
def w223 : Nat := 0xccccccccccccccccc0c0c0c0c0c0c0c0
def w224 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w225 : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w226 : Nat := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w227 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w228 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w229 : Nat := 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w230 : Nat := 0xffffff00ffffff00ff00ff00ff00ff00
def w231 : Nat := 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa
def w232 : Nat := 0xffffffffff00ff00ff00ff00ff00ff00
def w233 : Nat := 0xfffaffaafffaffaafffaffaafffaffaa
def w234 : Nat := 0xfffafffaffaaffaafffafffaffaaffaa
def w235 : Nat := 0xfffafffafffafffaffaaffaaffaaffaa
def w236 : Nat := 0xffffffaaffaaffaaffffffaaffaaffaa
def w237 : Nat := 0xffffffaaffffffaaffaaffaaffaaffaa
def w238 : Nat := 0xffffffffffaaffaaffaaffaaffaaffaa
def w239 : Nat := 0xcc88cc00cc88cc00cc88cc00cc88cc00
def w240 : Nat := 0xffeeffccffeeffccffeeffccffeeffcc
def w241 : Nat := 0xf0a0f000f0a0f000f0a0f000f0a0f000
def w242 : Nat := 0xfffafff0fffafff0fffafff0fffafff0
def w243 : Nat := 0xffaaff00ffaaff000000000000000000
def w244 : Nat := 0xffffffffffffffffffaaff00ffaaff00
def w245 : Nat := 0xeaeac0c0eaeac0c0eaeac0c0eaeac0c0
def w246 : Nat := 0xeeaacc00eeaacc00eeaacc00eeaacc00
def w247 : Nat := 0xeeeecccceeeeccccaaaa0000aaaa0000
def w248 : Nat := 0xfaaaf000faaaf000faaaf000faaaf000
def w249 : Nat := 0xfafaf0f0fafaf0f0aaaa0000aaaa0000
def w250 : Nat := 0xffaaff00ffaaff00aaaa0000aaaa0000
def w251 : Nat := 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w252 : Nat := 0xffffaaaaffffaaaaff00aa00ff00aa00
def w253 : Nat := 0xcc88cc88cc00cc00cc88cc88cc00cc00
def w254 : Nat := 0xffeeffeeffccffccffeeffeeffccffcc
def w255 : Nat := 0xf0a0f0a0f000f000f0a0f0a0f000f000
def w256 : Nat := 0xfffafffafff0fff0fffafffafff0fff0
def w257 : Nat := 0xffaaffaaff00ff000000000000000000
def w258 : Nat := 0xffffffffffffffffffaaffaaff00ff00
def w259 : Nat := 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
def w260 : Nat := 0xeeaaeeaacc00cc00eeaaeeaacc00cc00
def w261 : Nat := 0xeeeeeeeeccccccccaaaaaaaa00000000
def w262 : Nat := 0xfaaafaaaf000f000faaafaaaf000f000
def w263 : Nat := 0xfafafafaf0f0f0f0aaaaaaaa00000000
def w264 : Nat := 0xffaaffaaff00ff00aaaaaaaa00000000
def w265 : Nat := 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0
def w266 : Nat := 0xffffffffaaaaaaaaff00ff00aa00aa00
def w267 : Nat := 0xeaea0000eaea0000eaea0000eaea0000
def w268 : Nat := 0xffffeaeaffffeaeaffffeaeaffffeaea
def w269 : Nat := 0xeaeaeaea00000000eaeaeaea00000000
def w270 : Nat := 0xffffffffeaeaeaeaffffffffeaeaeaea
def w271 : Nat := 0xffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
def w272 : Nat := 0xffffcc00cc00cc00ffffcc00cc00cc00
def w273 : Nat := 0xffffccccff00cc00ffffccccff00cc00
def w274 : Nat := 0xffffff00cccccc00ffffff00cccccc00
def w275 : Nat := 0xffffccccccccccccffff000000000000
def w276 : Nat := 0xfffff000f000f000fffff000f000f000
def w277 : Nat := 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00
def w278 : Nat := 0xfff00000fff00000ff000000ff000000
def w279 : Nat := 0xfffffff0fffffff0ffffff00ffffff00
def w280 : Nat := 0xfff0fff000000000ff00ff0000000000
def w281 : Nat := 0xfffffffffff0fff0ffffffffff00ff00
def w282 : Nat := 0xfffff0f0f0f0f0f0ffff000000000000
def w283 : Nat := 0xffffff00ff00ff00ffff000000000000
def w284 : Nat := 0xffeaffc0ffeaffc0ffeaffc0ffeaffc0
def w285 : Nat := 0xfffffffffffffffff0a0f000f0a0f000
def w286 : Nat := 0xccc8ccc0ccc8ccc0ccc8ccc0ccc8ccc0
def w287 : Nat := 0xfffafff0fffafff00000000000000000
def w288 : Nat := 0xfffafff0fffafff0ffaaff00ffaaff00
def w289 : Nat := 0xfffafff0fffafff0f0f0f0f0f0f0f0f0
def w290 : Nat := 0xfefefcfcfefefcfcaaaa0000aaaa0000
def w291 : Nat := 0xfafaf0f0fafaf0f0eaeac0c0eaeac0c0
def w292 : Nat := 0xeeeaccc0eeeaccc0eeeaccc0eeeaccc0
def w293 : Nat := 0xfffafff0fffafff0aaaa0000aaaa0000
def w294 : Nat := 0xeeeecccceeeecccceaeac0c0eaeac0c0
def w295 : Nat := 0xffffeaeac0c0c0c0ffffeaeac0c0c0c0
def w296 : Nat := 0xffeaffeaffc0ffc0ffeaffeaffc0ffc0
def w297 : Nat := 0xfffffffffffffffff0a0f0a0f000f000
def w298 : Nat := 0xccc8ccc8ccc0ccc0ccc8ccc8ccc0ccc0
def w299 : Nat := 0xfffafffafff0fff00000000000000000
def w300 : Nat := 0xfffafffafff0fff0ffaaffaaff00ff00
def w301 : Nat := 0xfffafffafff0fff0f0f0f0f0f0f0f0f0
def w302 : Nat := 0xfefefefefcfcfcfcaaaaaaaa00000000
def w303 : Nat := 0xfafafafaf0f0f0f0eaeaeaeac0c0c0c0
def w304 : Nat := 0xeeeaeeeaccc0ccc0eeeaeeeaccc0ccc0
def w305 : Nat := 0xfffafffafff0fff0aaaaaaaa00000000
def w306 : Nat := 0xeeeeeeeecccccccceaeaeaeac0c0c0c0
def w307 : Nat := 0xffffc0c0eaeac0c0ffffc0c0eaeac0c0
def w308 : Nat := 0xffeaff00ffeaff00ffeaff00ffeaff00
def w309 : Nat := 0xffffffffeaea0000ffffffffeaea0000
def w310 : Nat := 0xffffeaea00000000ffffeaea00000000
def w311 : Nat := 0xffeaffeaff00ff00ffeaffeaff00ff00
def w312 : Nat := 0xffffeaeaffff0000ffffeaeaffff0000
def w313 : Nat := 0xffff0000eaea0000ffff0000eaea0000
def w314 : Nat := 0xffffeeeeeeeeeeeeffffaaaaaaaaaaaa
def w315 : Nat := 0xffffaaa0ffffaaa0ffffaa00ffffaa00
def w316 : Nat := 0xffffffffaaa0aaa0ffffffffaa00aa00
def w317 : Nat := 0xfffa0000fffa0000ffaa0000ffaa0000
def w318 : Nat := 0xfffafffa00000000ffaaffaa00000000
def w319 : Nat := 0xffffaaaaaaaaaaaaff00aa00aa00aa00
def b0_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_P : List Nat := [238,239,240,241,242,243,244,245,294,246,247,248,250,249,251,252]
noncomputable def b0_D5 : List StD := ([
([w0,w1,w2,w3],0x105671a190347181903456190127181901256190123419)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D4 : List StD := ([
([w4,w0,w1,w2,w3],0x105607180560271805602419071b0560301),
([w0,w1,w5,w2,w3],0x1056071a056037180356040171801560201319),
([w6,w0,w1,w2,w3],0x1056071805601718015601419071805190302),
([w7,w0,w1,w2,w3],0x10560371803560271805603219071805190401),
([w8,w0,w1,w2,w3],0x1071a0340340271802619034071c0503401),
([w0,w1,w2,w9,w3],0x107180571a060340340340171802015190134),
([w10,w0,w1,w2,w3],0x1071a03403401718016190134071805031902),
([w11,w0,w1,w2,w3],0x10571a0340340271805219034071a06031901),
([w12,w0,w1,w2,w3],0x105603403401181e01560134070519031902),
([w0,w1,w2,w3,w13],0x101805190560319034034010271e056034),
([w14,w0,w1,w2,w3],0x10560340340218190560340705603401),
([w15,w0,w1,w2,w3],0x1056034034017190156013401805603402),
([w0,w16,w1,w2,w3],0x1071a071804619071d0503012012012012),
([w0,w1,w2,w17,w3],0x107180571a06037180403519012012012012),
([w18,w0,w1,w2,w3],0x1071a0371803619012012012071805040119),
([w19,w0,w1,w2,w3],0x10571a071805419012012012071a06030119),
([w0,w20,w1,w2,w3],0x10560371f03560180519040120120120119),
([w0,w1,w2,w3,w21],0x10705190560304181f0560119012012012),
([w22,w0,w1,w2,w3],0x10560741905601201201201805603012),
([w23,w0,w1,w2,w3],0x105603181903560120120120705604012),
([w0,w1,w24,w2,w3],0x10572801a0603403403190120120119012),
([w0,w1,w2,w3,w25],0x10705061a2803190340340119012012012),
([w26,w0,w1,w2,w3],0x10761903403401201201201a05034012),
([w27,w0,w1,w2,w3],0x1051a190340340120120120706034012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D3 : List StD := ([
([w4,w5,w2,w3],0x10560271a0560171b0156019),
([w0,w1,w28,w3],0x10560340340171801560134),
([w0,w1,w29,w3],0x105607180354012012012),
([w6,w7,w2,w3],0x1056014014032032019),
([w0,w1,w30,w3],0x1056037180356012012012),
([w0,w31,w1,w3],0x1034056034027180340152),
([w8,w1,w9,w3],0x1027180340340171c0190134),
([w0,w32,w2,w3],0x10560340340171801560134),
([w0,w33,w2,w3],0x1071a034034012012012),
([w10,w11,w1,w3],0x10340160160520352019),
([w0,w34,w2,w3],0x10571a034034012012012),
([w35,w0,w2,w3],0x1056027180560340340132),
([w0,w36,w2,w3],0x105603403401181b01560134),
([w37,w0,w2,w3],0x1056012012034034012),
([w0,w1,w38,w3],0x105603403401181c01560134),
([w39,w0,w1,w3],0x1034012012056034012),
([w0,w40,w2,w3],0x10560340340271a0560132),
([w41,w0,w2,w3],0x1056012012034034012),
([w0,w1,w42,w3],0x1056034034027180152034),
([w43,w0,w1,w3],0x1034012012056034012),
([w14,w15,w1,w2],0x103405603401701701e),
([w0,w16,w17,w3],0x107180371d019012012012),
([w44,w1,w2,w3],0x1056037180356012012012),
([w45,w1,w2,w3],0x1071a034034012012012),
([w18,w19,w0,w3],0x101203601360540154019),
([w46,w1,w2,w3],0x10571a034034012012012),
([w47,w1,w2,w3],0x10560718056012012012),
([w1,w48,w2,w3],0x10560120120371b0356012),
([w49,w1,w2,w3],0x1056034034012012012),
([w0,w1,w50,w3],0x10560371d0356012012012),
([w51,w0,w1,w3],0x1034012012056034012),
([w52,w1,w2,w3],0x105604181a056012012012),
([w53,w1,w2,w3],0x1056034034012012012),
([w0,w1,w54,w3],0x105607180354012012012),
([w55,w0,w1,w3],0x1034012012056034012),
([w22,w23,w0,w2],0x1012056012031801201f),
([w1,w2,w56,w3],0x10120571c012034012034),
([w57,w1,w2,w3],0x1056034034012012012),
([w0,w2,w58,w3],0x10340571d034012012012),
([w59,w0,w2,w3],0x1056012012034034012),
([w60,w1,w2,w3],0x10181a034034012012012),
([w61,w1,w2,w3],0x1056034034012012012),
([w0,w62,w2,w3],0x1071a034034012012012),
([w63,w0,w2,w3],0x1056012012034034012),
([w26,w27,w0,w1],0x1012034012034012028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D2 : List StD := ([
([w64,w2,w3],0x1056012012),
([w65,w1,w3],0x1034012012),
([w66,w0,w3],0x10120340134)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C2x0 : levelOK true b0_T b0_t 1 (b0_D1.map Prod.fst) ((b0_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 16 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x1 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x2 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  · exact b0_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x0 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x1 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C5x0 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 16 b0_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  ))
theorem b0_L : LowN true b0_R b0_T 6 := lowSearch b0_B b0_I5 (by decide +kernel)
def b1_T : Nat := 0xfffee000fffee000fffee000fffee000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_P : List Nat := [0]
noncomputable def b1_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
def b1_D5 : List StD := []
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C6x0 : levelOK true b1_T b1_t 5 (b1_D5.map Prod.fst) ((b1_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 16 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfffffff8f8000000fffffff8f8000000
def b2_R : List Nat := [0, 1, 2, 3, 4, 5]
def b2_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,24,28),(3,19,27),(4,11,27),(5,3,35)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_P : List Nat := [0]
noncomputable def b2_D7 : List StD := ([
([w0,w1,w2,w3,w67,w68],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
def b2_D6 : List StD := []
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C7x0 : levelOK true b2_T b2_t 6 (b2_D6.map Prod.fst) ((b2_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 16 b2_D7 1 (by omega) (by decide +kernel) (by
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
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20)],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := [238,239,240,242,244,246,241,245,250,251,243,247,248,249,252,253]
noncomputable def b3_D5 : List StD := ([
([w0,w1,w2,w3,w67],0x10561f28041a619051841a0376190375180341d1e01261c01251801241b01237)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
def b3_D4 : List StD := []
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3_C5x0 : levelOK true b3_T b3_t 4 (b3_D4.map Prod.fst) ((b3_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 16 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
theorem b3_L : LowN true b3_R b3_T 6 := lowSearch b3_B b3_I5 (by decide +kernel)
def b4_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_P : List Nat := [238,240,243,245,239,241,242,244,246]
noncomputable def b4_D3 : List StD := ([
([w0,w1,w2,w3],0x102401319012407318026015)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C3x0 : levelOK true b4_T b4_t 2 (b4_D2.map Prod.fst) ((b4_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 16 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
theorem b4_L : LowN true b4_R b4_T 4 := lowSearch b4_B b4_I3 (by decide +kernel)
def b5_T : Nat := 0xfffcfefcffa00000fffcfefcffa00000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,20,21),(1,32,34),(2,17,21),(3,16,24),(4,5,21),(5,2,34)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x3333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xaa00aa00aa00aa,4,[1, 4, 2, 5]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xff000000ff0000,4,[0, 1, 5, 2]) := mkSlice (w:=16) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0x3333333333333333,6,[0, 2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]),(0xaa00aa00aa00aa,4,[1, 4, 2, 5]),(0xff000000ff0000,4,[0, 1, 5, 2])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(23,22),(34,32),(35,33),(41,40),(21,17),(36,32),(24,16),(24,8),(34,2),(23,19),(42,40),(50,48),(44,40),(28,20),(21,5),(36,4),(41,33),(41,9),(56,40),(51,49),(25,17),(51,19),(26,18),(26,10),(37,33),(21,20),(38,6),(42,10),(30,22),(23,7),(28,12),(52,48),(56,48),(21,49)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := [263,241,252,242,244,239,245,246,243,254,294,256,1,253,247,251,238,260,255,0,267,250,3,259,249,248,258,240,2,261,270,271,264,265,268,266,257,262,269]
noncomputable def b5_D7 : List StD := ([
([w0,w1,w2,w3,w67,w68],0x1032f181c1b051a3d2b1b0372f51a04191d1e1b04191d32f1b041d2e283d1b02c6181b02c63902c63a02c61f1b02921d181b02921d72f1b02921d53d02921d41902c2963c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D6 : List StD := ([
([w69,w0,w1,w2,w3,w67,w68],0x1071c051a051a04190419042e06181e073e052a041f0182b01d7053b0419063c0183803053b0419064d029),
([w70,w0,w1,w2,w3,w67,w68],0x1031c051a03704190419042e06181e033e052a041f01d1801370153b01419029102b032f1b051a044e063c02),
([w71,w0,w1,w2,w3,w67,w68],0x1031c051a03704190419042e06181e033e052a041f01d18037053b0419063c02b037053b0419062c1b01),
([w0,w2,w17,w3,w67,w68],0x1031c1838051a182b03751a06182b1b037639052a63a01d1f1e1b01d31f1b01d1f281b02c01d1201d1201d1201d1201d12),
([w72,w0,w2,w3,w67,w68],0x1031c1838051a184a03751a04191849041937042e52801218380123701253b01241902c031c639051a63a041961b01263c),
([w0,w1,w2,w3,w25,w67,w68],0x1031c0181e032f1b028182b037050181e0370401d2806181e033e063a0284c062e1b012012011d1b0120120129),
([w73,w0,w1,w2,w3,w67,w68],0x1031838051a034b0181e01d3052806181e032d052a06191b012012012012012901838070528040639011d1b),
([w0,w1,w2,w3,w67,w68,w74],0x1018037031c0528051a0370401d1e0370528062c1b061e49032d052a06191b011d1b0120120120120129),
([w75,w0,w1,w2,w3,w67,w68],0x1031c051a03701d1e043704528061e49032d052a041f0120120120120129018031c051a019062c1b012),
([w0,w1,w2,w3,w67,w68,w76],0x1018037031c0503d2b037041904190419042e062c1b062b4a032d063a041f0120120120120120129),
([w77,w0,w1,w2,w3,w67,w68],0x1031c03d2b03704190419042e062b4a032d052a041f0120120120120129018032f1b01a0419063a011d1b),
([w0,w1,w2,w3,w78,w67,w68],0x102f1803801c051a037053f04190419044f042e06181e032d0639052a041f012012011d1b0120120129),
([w79,w0,w1,w2,w3,w67,w68],0x102f18051a051a04190419042e06181e0639052a041f012012012012012903803051a0419062c1b012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D5 : List StD := ([
([w80,w0,w1,w2,w3,w68],0x1051a0419042e06181e052a041f0120120120129031c0370419032d012),
([w0,w81,w2,w3,w67,w68],0x1031c051a03704190419042e062c037053b041902920370292041901296),
([w0,w17,w3,w25,w67,w68],0x1031c01f181e031f1b028182b0370506182b037041f602863a012012011f1b012012),
([w73,w0,w17,w3,w67,w68],0x1031838051a034b06182b03639052a01201201201201f18380701f528041f39011f1b),
([w0,w17,w3,w67,w68,w74],0x1018037031c01f528051a037041f2c061e48037052a011f1b012012012012),
([w0,w2,w82,w3,w67,w68],0x1031c051a037018036390563a042b480437045280462c0120120120163c012),
([w83,w0,w2,w3,w67,w68],0x1031c051a03704181e04370452801201201201202b031c051a019012),
([w0,w2,w84,w3,w67,w68],0x1031c051a037062c03705280181e0370528040120120120163c012),
([w60,w1,w2,w3,w67,w68],0x1031c053f0370181e037052806181e032d052a06191b01201201d03d0129),
([w0,w1,w2,w3,w85,w68],0x1031c0281a0370181e02f0281a06181e032d0284c06191b0120120120120129),
([w86,w1,w2,w3,w67,w68],0x1031c051a0370181e037052806181e032d052a06191b01201d0120120129),
([w87,w1,w2,w3,w67,w68],0x1031c051a0370181e037052806181e032d052a06191b01d0120120120129),
([w88,w0,w2,w3,w67,w68],0x1031c051a03701f1903701f2e012012012012062c032d0528041f190129),
([w89,w0,w2,w3,w67,w68],0x1031c02a1a03704190419042e012012012012062c037052a1a0419012),
([w90,w1,w2,w3,w67,w68],0x1031c053f03704190419042e06181e032d052a041f03d0120120120129),
([w0,w1,w2,w91,w3,w68],0x1051a02f0370419042e041906181e052a032d041f0120120120120129),
([w92,w1,w2,w3,w67,w68],0x1031c051a03704190419042e06181e032d052a041f0120120120120129),
([w0,w93,w2,w3,w67,w68],0x102d1c051a02d3e04190419042e062c032d6051a0419012012012012012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D4 : List StD := ([
([w60,w17,w3,w67,w68],0x1031c053f03706182b037052a01201201d012),
([w0,w17,w3,w85,w68],0x1031c0281a03706182b04370281a012012012012),
([w86,w17,w3,w67,w68],0x1031c051a03706182b037052a01201d012012),
([w87,w17,w3,w67,w68],0x1031c051a037061848037052a01d012012012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C5x0 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C5x1 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 16 b5_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C6x0 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 16 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C7x0 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 16 b5_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  ))
theorem b5_L : LowN true b5_R b5_T 8 := lowSearch b5_B b5_I7 (by decide +kernel)
def b6_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20),(19,17),(13,5),(14,6),(28,24),(22,6),(26,24),(12,10),(11,25),(11,7),(12,20),(18,25),(12,7),(12,25)],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [238,239,240,244,241,242,245,251,294,246,253,249,243,248,250,247,254,252,255,257,256,259,258,260,263,261,262,265,264,266]
noncomputable def b6_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x1041a2a1b1906181a1f19047618190351a1f1903547190361e1c190121a2819012471901261d190123519)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D5 : List StD := ([
([w4,w0,w1,w2,w3,w67],0x1041b0618047051a1f047061e01a28047061d0521901a2804706190301),
([w0,w1,w5,w2,w3,w67],0x1041b061804701a19047061d032903290361e05011a2801470161d0201319),
([w6,w0,w1,w2,w3,w67],0x1041b0618047051a1f047061e011a2801470161d0151901a1f042b061d0302),
([w7,w0,w1,w2,w3,w67],0x1041b0618047032903290361e01a28047061d0321901a28042d061e0501),
([w8,w0,w1,w2,w3,w67],0x1041b062c047035035031c011a28014701619013501a1f042b01d031902),
([w0,w1,w2,w9,w3,w67],0x1041b01a28041901d1804706035035035031c01a280470101d219035),
([w10,w0,w1,w2,w3,w67],0x1041b062c047035035031c01a280470621903501a2804701d03501),
([w11,w0,w1,w2,w3,w67],0x1041b01d18047035035031c011a280147011d19013501a2f04706031c02),
([w12,w0,w1,w2,w3,w67],0x1071b06180618035035031c01a2807219061d03501a1904061d03501),
([w0,w1,w2,w3,w13,w67],0x101a28041a2a0706180619042b035035035031c011a2802014190161d0135),
([w14,w0,w1,w2,w3,w67],0x1071b06180618035035031c011a28017190161d013501a28040618032902),
([w15,w0,w1,w2,w3,w67],0x1041a2a0618042b035035031c01a2804219061d03501a2a07061d032e01),
([w69,w0,w1,w2,w3,w67],0x1041b0618047035035031c011a1901470161d013502804190618032902),
([w0,w1,w2,w3,w67,w94],0x101a047041b061d06180470319035035031c01028219047061d035),
([w95,w0,w1,w2,w3,w67],0x1041b0618047035035031c01a219047061d035028047061d03501),
([w96,w0,w1,w2,w3,w67],0x1041b0618047035035031c01281901470161d013501a041b062c03502),
([w0,w16,w1,w2,w3,w67],0x1041b06180470350350363801a2f042d01e01c0120120120120119),
([w0,w1,w2,w17,w3,w67],0x1041b01a19041901e1a1f0470601a1f0470301e1c380120120119012012),
([w18,w0,w1,w2,w3,w67],0x1041b061804701a1f047061c1901201201201201a1f04701e03012),
([w19,w0,w1,w2,w3,w67],0x1041b01e1a1f047035035031e1901201201201201a1f0470601c012),
([w0,w20,w1,w2,w3,w67],0x1071b06180618051a1f07519061e01a2a04061e03012012012012012),
([w0,w1,w2,w3,w21,w67],0x101a1f041a2a0706180618042d032e05034190361e012012012012012),
([w22,w0,w1,w2,w3,w67],0x1071b06180618032e037190361e01201201201201a1f040619050119),
([w23,w0,w1,w2,w3,w67],0x1041a2a0618042d051a1f04519061e01201201201201a1907061e030119),
([w0,w97,w1,w2,w3,w67],0x1041b0618047031f3a03470361e01a04190619050120120120120119),
([w0,w1,w2,w3,w67,w98],0x101f047041b061e061804703051a3a047061e0119012012012012),
([w99,w0,w1,w2,w3,w67],0x1041b0618047051f19047061e01201201201201a047061e03012),
([w100,w0,w1,w2,w3,w67],0x1041b0618047031a1903470361e01201201201201f041b061805012),
([w0,w1,w24,w2,w3,w67],0x1041a2a01a1f04183b01a190706035035031c03190120120120119012),
([w0,w1,w2,w3,w25,w67],0x101a1f071b04062c0180673b035035035031c0120119012012012),
([w26,w0,w1,w2,w3,w67],0x1041a2a062c04619035035031c01201201201201a1f07018031c012),
([w27,w0,w1,w2,w3,w67],0x1071b01a1f071819035035031c01201201201201a2a0406035012),
([w0,w1,w101,w2,w3,w67],0x1041b061a1904701f041b018035035031c031c012012012012012),
([w0,w1,w2,w3,w67,w102],0x101a047041b060181f19047035035035031c012012012012012),
([w103,w0,w1,w2,w3,w67],0x1041b01a1819047035035031c01201201201201f0470603190119),
([w73,w0,w1,w2,w3,w67],0x1041b061f19047035035031c01201201201201a04190180350119),
([w0,w1,w2,w104,w3,w67],0x1041a3902a01b0618047062c035035032e031c0120120119012012),
([w0,w1,w2,w3,w67,w105],0x101a0402a1b390619061806180319035035031c0119012012012012),
([w106,w0,w1,w2,w3,w67],0x101a1b1906180618035035031c01201201201202a040618035012),
([w107,w0,w1,w2,w3,w67],0x1042a190618047035035031c01201201201201a01b0618035012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D4 : List StD := ([
([w0,w1,w108,w3,w67],0x1041b061804618051a1f047033801a280470161d05219),
([w109,w0,w1,w3,w67],0x1041b0350350120120120618047031c012),
([w4,w5,w2,w3,w67],0x1041b0618047051a19047061d0129012901619019),
([w0,w1,w110,w2,w3],0x1047041a2a061803290361e032901470161d011a2801319),
([w111,w0,w1,w2,w3],0x1047035031c012012012047061d035012),
([w6,w7,w2,w3,w67],0x1041b0618047015015011c03290329032019),
([w0,w112,w2,w3,w67],0x1041b062c047035035031c011a280147016190135),
([w113,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w8,w1,w9,w3,w67],0x1041b012c0141903503501601d2042b019031d19),
([w0,w1,w2,w114,w67],0x1041b01d18047035035031c01a28014701d219035),
([w115,w0,w1,w2,w67],0x10618035031c012012012041b0470329012),
([w10,w11,w1,w3,w67],0x1041b035035062047031c01180118011d019),
([w0,w1,w2,w3,w116],0x10439061d0618031a1f035031c011a2807219061d035),
([w117,w0,w1,w2,w3],0x1047035031c012012012041b0618035012),
([w12,w1,w2,w13,w67],0x1072061806719035035031c011a19019012b012b),
([w0,w1,w42,w3,w67],0x1041a2a0618042b0350350361e011a28014190161d0135),
([w43,w0,w1,w3,w67],0x1041b0350350120120120618047035012),
([w14,w15,w1,w2,w67],0x10618035031c011b017017042042b0329019),
([w0,w1,w2,w118,w67],0x1041b0618047035035031c011a1901470161d0135),
([w119,w0,w1,w2,w67],0x10618035031c012012012041b047035012),
([w69,w1,w2,w3,w94],0x1011a012f04701319035031c01904281906180329),
([w0,w120,w2,w3,w67],0x1041b0618047035035031c028219047061d0135),
([w121,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w95,w96,w1,w2,w3],0x1047035031c041b062c0350128011f011f019),
([w1,w122,w2,w3,w67],0x1041b061804701201201203503503638012),
([w123,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w124,w1,w2,w3,w67],0x1041b062c047051a1f047061e012012012012),
([w125,w1,w2,w3,w67],0x1041b01d1804703290329031c012012012012),
([w0,w1,w2,w126,w67],0x1041b01e18047051a1f034701e18012012012012),
([w127,w0,w1,w2,w67],0x1062c031c031c012012012041b047031c012),
([w0,w1,w2,w128,w3],0x1041b047061a1f031c031c031c012012012012),
([w129,w0,w1,w2,w3],0x104704701e18012012012041b061e1a0351a012),
([w18,w19,w0,w3,w67],0x1041b0120120618047012035035012038),
([w0,w20,w2,w21,w67],0x107506180618032e019032d012012012012),
([w130,w1,w2,w3,w67],0x1041b0618047032903290361e012012012012),
([w131,w1,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w0,w1,w132,w3,w67],0x1071b06180467031c031c031c012012012012),
([w0,w1,w133,w3,w67],0x1041b06180470350350361e012012012012),
([w22,w23,w0,w2,w67],0x10618012012032e0370137045042d0142d019),
([w134,w1,w2,w3,w67],0x1041a2a0618042b035035031c012012012012),
([w135,w1,w2,w3,w67],0x1041b0618047051a1f047061e012012012012),
([w0,w1,w2,w3,w136],0x1041b061e042d0351a041b061e012012012012),
([w0,w1,w137,w2,w3],0x1047041a2a0618035031c035012012012012),
([w1,w138,w2,w3,w67],0x1041b0618047012012012032903290361e012),
([w139,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w1,w140,w3,w67],0x1041b0618047031c031c031c012012012012),
([w141,w0,w1,w3,w67],0x1041b03503501201201206180470361e012),
([w0,w1,w2,w142,w67],0x1041b0618047032e03470361e012012012012),
([w143,w0,w1,w2,w67],0x10618035031c012012012041b047035012),
([w144,w1,w2,w3,w67],0x1041b0618047051a3a047061e012012012012),
([w145,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w99,w100,w0,w2,w3],0x1047012012041b0618012031a032f01203a),
([w1,w2,w56,w3,w67],0x1041a2a01201201d18042b012035035012031c),
([w57,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w2,w58,w3,w67],0x1041a2a03503501e18042d031c012012012012),
([w59,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w0,w1,w2,w3,w146],0x1041b061a18041b035035031c012012012012),
([w147,w0,w1,w2,w3],0x1047035031c012012012041a2a0618035012),
([w60,w1,w2,w3,w67],0x1071b062c0673b035035031c012012012012),
([w61,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w26,w27,w0,w1,w67],0x1035012012042c0350120718031c01203b),
([w0,w1,w101,w3,w102],0x1047019041b035035031c012012012012),
([w148,w1,w2,w3,w67],0x1041b01d18047035035031c012012012012),
([w149,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w150,w2,w3,w67],0x1041b01e18047035035031c012012012012),
([w0,w151,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w103,w73,w0,w1,w3],0x1035012012041a2a035011a280470361e0161d019),
([w152,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w86,w1,w2,w3,w67],0x1041b062c047035035031c012012012012),
([w0,w1,w2,w153,w67],0x1041b062c047035031c031c012012012012),
([w0,w1,w154,w2,w67],0x10618041b047035031c035012012012012),
([w1,w2,w3,w155,w67],0x1012041a390120618012047035012035031c),
([w156,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w157,w1,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w158,w1,w2,w3,w67],0x1041b0618042b035035031c012012012012),
([w0,w159,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w160,w0,w2,w3,w67],0x1041b0618042d012012012035035031c012),
([w0,w1,w161,w3,w67],0x1041b0618041b035035031c012012012012),
([w162,w0,w1,w3,w67],0x1071b03503501201201206180467031c012),
([w106,w107,w0,w1,w2],0x1031c0120120618035012047035012039)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D3 : List StD := ([
([w5,w108,w3,w67],0x1041b01290129051a19047016),
([w64,w2,w3,w67],0x1041b0618047015015012),
([w4,w110,w2,w3],0x1047043d06180129016190129),
([w112,w9,w3,w67],0x1041b012c01419035035016),
([w65,w1,w3,w67],0x1041b035035012012016),
([w8,w1,w114,w67],0x1012c03501601d2012b031d19),
([w1,w2,w13,w116],0x1011a012b06719012b035031c),
([w163,w1,w2,w67],0x10618035031c012017017),
([w12,w1,w42,w67],0x1062035033c011a19012b012b),
([w1,w2,w118,w94],0x1011a012f04701319035031c),
([w164,w1,w2,w3],0x1047035031c011a012012),
([w69,w120,w2,w3],0x1047015011c04281906180129),
([w165,w0,w2,w67],0x10618012012035037013c),
([w166,w0,w1,w3],0x1035012012047035013e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D2 : List StD := ([
([w110,w108,w3],0x10129043d0129),
([w112,w114,w67],0x1012c035016),
([w1,w42,w116],0x1012b012b033c),
([w120,w2,w118],0x1047015011c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
def b6_D1 : List StD := []
theorem b6_I1 : LevelN true b6_T 1 b6_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C2x0 : levelOK true b6_T b6_t 1 (b6_D1.map Prod.fst) ((b6_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I2 : LevelN true b6_T 2 b6_D2 := levelStep b6_B b6_W b6_I1 (chunks 16 b6_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C3x0 : levelOK true b6_T b6_t 2 (b6_D2.map Prod.fst) ((b6_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := levelStep b6_B b6_W b6_I2 (chunks 16 b6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x1 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x2 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x3 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x4 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  · exact b6_C4x1
  · exact b6_C4x2
  · exact b6_C4x3
  · exact b6_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x0 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x1 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x2 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 16 b6_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  · exact b6_C5x1
  · exact b6_C5x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C6x0 : levelOK true b6_T b6_t 5 (b6_D5.map Prod.fst) ((b6_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 16 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_L : LowN true b6_R b6_T 7 := lowSearch b6_B b6_I6 (by decide +kernel)
def b7_T : Nat := 0xfffffffffcecf800fffffffffcecf800
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18),(5,0,32)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0xffffffff,7,[0, 1, 2, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_P : List Nat := [0]
noncomputable def b7_D7 : List StD := ([
([w0,w1,w2,w3,w67,w68],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
def b7_D6 : List StD := []
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C7x0 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 16 b7_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  ))
theorem b7_L : LowN true b7_R b7_T 8 := lowSearch b7_B b7_I7 (by decide +kernel)
def b8_T : Nat := 0xfffefefeff808080fffefefeff808080
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,8,24),(5,1,33)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xff000000ff,6,[0, 1, 2, 5]) := mkSlice (w:=0) b8_B b0_B b0_L (by decide +kernel)
def b8_Z : List SliceD := [(0xff000000ff,6,[0, 1, 2, 5])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [0]
noncomputable def b8_D7 : List StD := ([
([w0,w1,w2,w3,w67,w68],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
def b8_D6 : List StD := []
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x0 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 16 b8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  ))
theorem b8_L : LowN true b8_R b8_T 8 := lowSearch b8_B b8_I7 (by decide +kernel)
def b9_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b9_B b0_B b0_L (by decide +kernel)
def b9_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [0]
noncomputable def b9_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
def b9_D5 : List StD := []
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C6x0 : levelOK true b9_T b9_t 5 (b9_D5.map Prod.fst) ((b9_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 16 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xfff88000fff88000fff88000fff88000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := [0]
noncomputable def b10_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
def b10_D5 : List StD := []
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C6x0 : levelOK true b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b11_B b0_B b0_L (by decide +kernel)
def b11_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := [0]
noncomputable def b11_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
def b11_D5 : List StD := []
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x0 : levelOK true b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_L : LowN true b11_R b11_T 7 := lowSearch b11_B b11_I6 (by decide +kernel)
def b12_T : Nat := 0xfffaeeeaeeeaeee0ffeaeaeaeaeaeac0
def b12_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,1,33),(6,5,69)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0x33333333333333333333333333333333,8,[2, 6, 3, 4, 5, 0]) := mkSlice (w:=0) b12_B b2_B b2_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0xffff0000ffff0000ffff0000ffff,8,[6, 5, 3, 2, 1, 0]) := mkSlice (w:=0) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S2 : SliceN true b12_R b12_T (0xffff0000ffff0000ffff0000ffff0000,8,[6, 1, 5, 3, 2, 0]) := mkSlice (w:=16) b12_B b7_B b7_L (by decide +kernel)
theorem b12_S3 : SliceN true b12_R b12_T (0xffffffff00000000ffffffff,8,[6, 4, 3, 2, 1, 0]) := mkSlice (w:=0) b12_B b5_B b5_L (by decide +kernel)
theorem b12_S4 : SliceN true b12_R b12_T (0xffffffff00000000ffffffff00000000,8,[6, 1, 4, 3, 2, 0]) := mkSlice (w:=32) b12_B b7_B b7_L (by decide +kernel)
theorem b12_S5 : SliceN true b12_R b12_T (0xffffffffffffffff,8,[3, 4, 5, 1, 2, 0]) := mkSlice (w:=0) b12_B b8_B b8_L (by decide +kernel)
theorem b12_S6 : SliceN true b12_R b12_T (0x55550000555500005555000055550000,7,[6, 1, 5, 3, 2]) := mkSlice (w:=16) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S7 : SliceN true b12_R b12_T (0x55555555000000005555555500000000,7,[6, 1, 4, 3, 2]) := mkSlice (w:=32) b12_B b6_B b6_L (by decide +kernel)
theorem b12_S8 : SliceN true b12_R b12_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[4, 5, 6, 3, 0]) := mkSlice (w:=2) b12_B b9_B b9_L (by decide +kernel)
theorem b12_S9 : SliceN true b12_R b12_T (0x330033003300330033003300330033,7,[2, 6, 4, 5, 0]) := mkSlice (w:=0) b12_B b10_B b10_L (by decide +kernel)
theorem b12_S10 : SliceN true b12_R b12_T (0xf000f000f000f000f000f000f000f0,7,[4, 5, 6, 0, 1]) := mkSlice (w:=4) b12_B b11_B b11_L (by decide +kernel)
theorem b12_S11 : SliceN true b12_R b12_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[4, 5, 1, 3, 0]) := mkSlice (w:=64) b12_B b9_B b9_L (by decide +kernel)
theorem b12_S12 : SliceN true b12_R b12_T (0xff00ff00ff00ff0000000000000000,7,[4, 5, 1, 2, 0]) := mkSlice (w:=64) b12_B b9_B b9_L (by decide +kernel)
def b12_Z : List SliceD := [(0x33333333333333333333333333333333,8,[2, 6, 3, 4, 5, 0]),(0xffff0000ffff0000ffff0000ffff,8,[6, 5, 3, 2, 1, 0]),(0xffff0000ffff0000ffff0000ffff0000,8,[6, 1, 5, 3, 2, 0]),(0xffffffff00000000ffffffff,8,[6, 4, 3, 2, 1, 0]),(0xffffffff00000000ffffffff00000000,8,[6, 1, 4, 3, 2, 0]),(0xffffffffffffffff,8,[3, 4, 5, 1, 2, 0]),(0x55550000555500005555000055550000,7,[6, 1, 5, 3, 2]),(0x55555555000000005555555500000000,7,[6, 1, 4, 3, 2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[4, 5, 6, 3, 0]),(0x330033003300330033003300330033,7,[2, 6, 4, 5, 0]),(0xf000f000f000f000f000f000f000f0,7,[4, 5, 6, 0, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[4, 5, 1, 3, 0]),(0xff00ff00ff00ff0000000000000000,7,[4, 5, 1, 2, 0])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,b12_S11,b12_S12,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(8,[]),(10,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(11,[]),(9,[]),(2,[(1,3,5)]),(1,[(1,2,5)]),(4,[(1,3,5)]),(3,[(1,2,5)]),(12,[]),(6,[]),(7,[]),(1,[(3,2,5)])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(56,48),(17,16),(17,1),(56,40),(33,32),(33,1),(56,24),(69,68),(69,5),(74,10),(69,65),(14,12),(22,20),(38,36),(70,68),(14,10),(13,5),(21,5),(37,5),(81,65),(97,65),(22,18),(38,34),(73,65),(116,100),(116,84),(116,52),(25,24),(41,40),(74,66)],[],[[]])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := [9,2,240,238,15,14,242,246,243,249,252,247,1,239,241,16,244,270,3,4,0,10,294,250,253,5,6,12,11,255,256,257,273,8,271,272,268,269,13,260,265,266,259,7,254,267,17,245,248,251,258,261,262,263,264]
noncomputable def b12_D10 : List StD := ([
([w0,w1,w2,w3,w67,w68,w167],0x101a3a3b6f0182b2c6e0181c2b2c0192394a1b5c019292383a3b0192921c2b2c035d1d2033b1a23a6d032c1822b6c031d5b258042d1d6b042d1d48042d1d3f042d1d3e042d34a1d5d076a1b395c4a07691a383a3b0768181c2b2c02719292f01d31f2041e2d1d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D9 : List StD := ([
([w0,w1,w2,w3,w13,w67,w68,w167],0x1061a1b2a06181b2a0181c3d2e061b2a01a4f3c4e0183d2e4d01195e0119383c01191c2e01292f02630235a023590231f0119580164014480143f0141e0143e01230671b39071a383c4f07181c2e3d010172f0231f0141e),
([w14,w0,w1,w2,w3,w67,w68,w167],0x1061a1b2a06181b2a0181c51a285f01294901294901294902630235a02359015b20164014480143f0143e01230671b390751a284c075181c4b0172f0231f0141e061b3901a383a3b5280181c2b2c501192f0231f0141e01)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D8 : List StD := ([
([w14,w0,w1,w2,w13,w67,w68,w167],0x102861a0561805281806291b2a0281a4e05184d02630282305230231f01640281405140141e012305670574c0574b010521f0511e0561905193c05192e010521f0511e01)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
def b12_D7 : List StD := []
theorem b12_I7 : LevelN true b12_T 7 b12_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C8x0 : levelOK true b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN true b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 16 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C9x0 : levelOK true b12_T b12_t 8 (b12_D8.map Prod.fst) ((b12_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I9 : LevelN true b12_T 9 b12_D9 := levelStep b12_B b12_W b12_I8 (chunks 16 b12_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C9x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C10x0 : levelOK true b12_T b12_t 9 (b12_D9.map Prod.fst) ((b12_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I10 : LevelN true b12_T 10 b12_D10 := levelStep b12_B b12_W b12_I9 (chunks 16 b12_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C10x0
  ))
theorem b12_L : LowN true b12_R b12_T 11 := lowSearch b12_B b12_I10 (by decide +kernel)
def b13_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
def b13_Z : List SliceD := []
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  intro s h; cases h
def b13_C : List (Nat × List (Nat × Nat × Nat)) := []
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(18,21),(12,11),(12,7),(18,7),(25,11),(25,21),(12,21)],[],[[]])
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [239,240,241,238,242,243,244]
noncomputable def b13_D4 : List StD := ([
([w0,w1,w2,w3,w67],0x107030605020103020104)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
def b13_D3 : List StD := []
theorem b13_I3 : LevelN false b13_T 3 b13_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C4x0 : levelOK false b13_T b13_t 3 (b13_D3.map Prod.fst) ((b13_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN false b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 16 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN false b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xfffaeeeaeeeaeee0ffeaeaeaeaeaeac0
def b14_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,1,33),(6,5,69)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN false b14_R b14_T (0x33333333333333333333333333333333,8,[2, 6, 3, 4, 5, 0]) := mkSlice (w:=0) b14_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b14_S1 : SliceN false b14_R b14_T (0xffff0000ffff0000ffff0000ffff,8,[6, 5, 3, 2, 1, 0]) := mkSlice (w:=0) b14_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b14_S2 : SliceN false b14_R b14_T (0xffff0000ffff0000ffff0000ffff0000,8,[6, 1, 5, 3, 2, 0]) := mkSlice (w:=16) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S3 : SliceN false b14_R b14_T (0xffffffff00000000ffffffff,8,[6, 4, 3, 2, 1, 0]) := mkSlice (w:=0) b14_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b14_S4 : SliceN false b14_R b14_T (0xffffffff00000000ffffffff00000000,8,[6, 1, 4, 3, 2, 0]) := mkSlice (w:=32) b14_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b14_S5 : SliceN false b14_R b14_T (0xffffffffffffffff,8,[3, 4, 5, 1, 2, 0]) := mkSlice (w:=0) b14_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b14_S6 : SliceN false b14_R b14_T (0x55550000555500005555000055550000,7,[6, 1, 5, 3, 2]) := mkSlice (w:=16) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S7 : SliceN false b14_R b14_T (0x55555555000000005555555500000000,7,[6, 1, 4, 3, 2]) := mkSlice (w:=32) b14_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b14_S8 : SliceN false b14_R b14_T (0x303030303030303,6,[3, 4, 5, 0]) := mkSlice (w:=0) b14_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b14_S9 : SliceN false b14_R b14_T (0x30303030303030303030303030303030,7,[3, 6, 4, 5, 0]) := mkSlice (w:=4) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S10 : SliceN false b14_R b14_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[4, 5, 6, 3, 0]) := mkSlice (w:=2) b14_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b14_S11 : SliceN false b14_R b14_T (0x330033003300330033003300330033,7,[2, 6, 4, 5, 0]) := mkSlice (w:=0) b14_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b14_S12 : SliceN false b14_R b14_T (0x33333333333333330000000000000000,7,[2, 3, 4, 5, 0]) := mkSlice (w:=64) b14_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b14_S13 : SliceN false b14_R b14_T (0xcccccccccccccccc,7,[3, 4, 5, 0, 2]) := mkSlice (w:=2) b14_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b14_S14 : SliceN false b14_R b14_T (0xf000f000f000f000f000f000f000f0,7,[4, 5, 6, 0, 1]) := mkSlice (w:=4) b14_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b14_S15 : SliceN false b14_R b14_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[4, 5, 1, 3, 0]) := mkSlice (w:=64) b14_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b14_S16 : SliceN false b14_R b14_T (0xf0f0f0f0f0f0f0f0,7,[3, 4, 5, 0, 1]) := mkSlice (w:=4) b14_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b14_S17 : SliceN false b14_R b14_T (0xff000000ff000000ff000000ff,5,[6, 1, 5, 0, 2]) := mkSlice (w:=0) b14_B b13_B b13_L (by decide +kernel)
theorem b14_S18 : SliceN false b14_R b14_T (0xff00ff0000000000ff00ff,5,[6, 1, 4, 0, 2]) := mkSlice (w:=0) b14_B b13_B b13_L (by decide +kernel)
theorem b14_S19 : SliceN false b14_R b14_T (0xff00ff00ff00ff0000000000000000,7,[4, 5, 1, 2, 0]) := mkSlice (w:=64) b14_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b14_S20 : SliceN false b14_R b14_T (0xffff000000000000ffff,7,[6, 0, 1, 2, 3]) := mkSlice (w:=0) b14_B b6_B (lower_down b6_L) (by decide +kernel)
def b14_Z : List SliceD := [(0x33333333333333333333333333333333,8,[2, 6, 3, 4, 5, 0]),(0xffff0000ffff0000ffff0000ffff,8,[6, 5, 3, 2, 1, 0]),(0xffff0000ffff0000ffff0000ffff0000,8,[6, 1, 5, 3, 2, 0]),(0xffffffff00000000ffffffff,8,[6, 4, 3, 2, 1, 0]),(0xffffffff00000000ffffffff00000000,8,[6, 1, 4, 3, 2, 0]),(0xffffffffffffffff,8,[3, 4, 5, 1, 2, 0]),(0x55550000555500005555000055550000,7,[6, 1, 5, 3, 2]),(0x55555555000000005555555500000000,7,[6, 1, 4, 3, 2]),(0x303030303030303,6,[3, 4, 5, 0]),(0x30303030303030303030303030303030,7,[3, 6, 4, 5, 0]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[4, 5, 6, 3, 0]),(0x330033003300330033003300330033,7,[2, 6, 4, 5, 0]),(0x33333333333333330000000000000000,7,[2, 3, 4, 5, 0]),(0xcccccccccccccccc,7,[3, 4, 5, 0, 2]),(0xf000f000f000f000f000f000f000f0,7,[4, 5, 6, 0, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[4, 5, 1, 3, 0]),(0xf0f0f0f0f0f0f0f0,7,[3, 4, 5, 0, 1]),(0xff000000ff000000ff000000ff,5,[6, 1, 5, 0, 2]),(0xff00ff0000000000ff00ff,5,[6, 1, 4, 0, 2]),(0xff00ff00ff00ff0000000000000000,7,[4, 5, 1, 2, 0]),(0xffff000000000000ffff,7,[6, 0, 1, 2, 3])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN false b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,b14_S10,b14_S11,b14_S12,b14_S13,b14_S14,b14_S15,b14_S16,b14_S17,b14_S18,b14_S19,b14_S20,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(11,[]),(2,[]),(4,[]),(6,[]),(9,[]),(7,[]),(13,[]),(10,[]),(1,[]),(3,[]),(14,[]),(15,[]),(19,[]),(20,[]),(16,[]),(9,[(1,0,4)]),(12,[(1,1,4)]),(10,[(1,3,4)]),(5,[(1,0,5)]),(9,[(0,2,3)]),(10,[(0,0,1)]),(17,[]),(5,[(0,1,2)]),(12,[]),(14,[(0,0,1)]),(6,[(1,1,3)]),(7,[(1,1,3)]),(1,[(1,2,5)]),(3,[(1,2,5)]),(6,[(0,3,4)]),(7,[(0,3,4)]),(7,[(0,2,4)]),(6,[(0,2,4)]),(6,[(0,0,4)]),(7,[(0,0,4)]),(1,[(0,0,3)]),(3,[(0,0,3)]),(14,[(0,0,3)]),(7,[(0,2,3)]),(6,[(0,2,3)]),(6,[(0,0,3)]),(7,[(0,0,3)]),(12,[(0,2,3)]),(7,[(0,0,2)]),(6,[(0,0,2)]),(11,[(0,2,4)]),(19,[(0,0,4)]),(1,[(0,3,4)]),(4,[(0,1,4)]),(6,[(0,1,4)]),(8,[(0,1,3)]),(1,[(1,3,4)]),(4,[(1,1,4)]),(6,[(1,1,4)]),(4,[(0,1,3)]),(6,[(0,1,3)]),(9,[(0,2,4)]),(1,[(0,0,4)]),(4,[(0,0,1)]),(6,[(0,0,1)]),(1,[(1,0,4)]),(4,[(1,0,1)]),(6,[(1,0,1)]),(1,[(1,2,3)]),(4,[(1,3,4)]),(6,[(1,3,4)]),(15,[(0,0,4)]),(1,[(1,0,3)]),(4,[(1,0,4)]),(6,[(1,0,4)]),(1,[(1,0,2)]),(4,[(1,0,3)]),(6,[(1,0,3)]),(0,[(1,3,5)]),(11,[(1,2,4)]),(8,[(1,1,3)]),(3,[(0,3,4)]),(9,[(1,2,4)]),(3,[(1,3,4)]),(18,[]),(10,[(1,0,4)]),(3,[(1,2,4)]),(3,[(0,0,4)]),(3,[(1,0,4)]),(15,[(1,0,4)]),(3,[(1,2,3)]),(3,[(1,0,3)]),(3,[(1,0,2)]),(11,[(0,3,4)]),(14,[(0,1,3)]),(19,[(0,1,4)]),(8,[(0,2,3)]),(9,[(0,3,4)]),(15,[(0,1,4)]),(0,[(1,4,5)]),(7,[(0,1,4)]),(11,[(1,3,4)]),(8,[(1,2,3)]),(7,[(1,1,4)]),(9,[(1,3,4)]),(7,[(0,1,3)]),(10,[(1,1,4)]),(1,[(1,2,4)]),(7,[(0,0,1)]),(7,[(1,0,1)]),(15,[(1,1,4)]),(15,[(0,0,1)]),(19,[(0,0,1)]),(11,[(0,2,3)]),(0,[(1,3,4)]),(11,[(1,2,3)]),(8,[(1,1,2)]),(9,[(1,2,3)]),(10,[(1,0,1)]),(6,[(1,2,3)]),(8,[(1,0,2)]),(6,[(1,1,2)]),(4,[(1,2,3)]),(8,[(1,0,1)]),(15,[(1,0,1)]),(14,[(1,0,3)]),(14,[(1,1,3)]),(14,[(1,2,3)]),(19,[(1,0,4)]),(19,[(1,1,4)]),(20,[(1,1,4)]),(8,[(1,0,3)]),(1,[(0,0,3),(1,2,6)]),(2,[(0,0,4),(1,3,6)]),(3,[(0,0,3),(1,2,6)]),(4,[(0,0,4),(1,3,6)]),(6,[(0,0,4),(1,3,5)]),(7,[(0,0,4),(1,3,5)]),(5,[(0,1,5),(1,0,6)]),(8,[(0,1,3),(1,0,4)]),(9,[(0,2,4),(1,0,5)]),(12,[(0,2,4),(1,1,5)]),(15,[(0,0,4),(1,3,5)]),(0,[(0,3,5),(1,4,6)]),(11,[(0,2,4),(1,3,5)]),(8,[(0,1,3),(1,2,4)]),(9,[(0,2,4),(1,3,5)]),(10,[(0,0,4),(1,1,5)]),(15,[(0,0,4),(1,1,5)]),(10,[(0,0,4)]),(1,[(0,3,4),(1,2,6)]),(4,[(0,1,4),(1,3,6)]),(6,[(0,1,4),(1,3,5)]),(1,[(0,3,4),(1,0,6)]),(4,[(0,1,4),(1,0,6)]),(6,[(0,1,4),(1,0,5)]),(1,[(1,3,4),(0,0,6)]),(4,[(1,1,4),(0,0,6)]),(6,[(1,1,4),(0,0,5)]),(1,[(1,0,4),(0,3,6)]),(4,[(1,0,1),(0,4,6)]),(6,[(1,0,1),(0,4,5)]),(4,[(0,3,4),(1,0,6)]),(6,[(0,3,4),(1,0,5)]),(1,[(1,2,3),(0,4,6)]),(4,[(1,3,4),(0,1,6)]),(6,[(1,3,4),(0,1,5)]),(13,[(0,1,3)]),(1,[(1,2,3),(0,0,6)]),(4,[(1,3,4),(0,0,6)]),(6,[(1,3,4),(0,0,5)]),(1,[(1,0,3),(0,4,6)]),(4,[(1,0,4),(0,1,6)]),(6,[(1,0,4),(0,1,5)]),(4,[(0,0,3),(1,4,6)]),(6,[(0,0,3),(1,4,5)]),(3,[(0,3,4),(1,5,6)]),(3,[(0,3,4),(1,2,6)]),(3,[(0,3,4),(1,0,6)]),(0,[(1,3,5),(0,4,6)]),(11,[(1,2,4),(0,3,5)]),(8,[(1,1,3),(0,2,4)]),(3,[(1,3,4),(0,0,6)]),(9,[(1,2,4),(0,3,5)]),(10,[(1,0,4),(0,1,5)]),(3,[(1,0,4),(0,3,6)]),(3,[(1,2,3),(0,4,6)]),(3,[(1,2,3),(0,0,6)]),(15,[(1,0,4),(0,1,5)]),(3,[(1,0,3),(0,4,6)]),(12,[(1,2,4)]),(5,[(0,2,5),(1,0,6)]),(8,[(0,2,3),(1,0,4)]),(9,[(0,3,4),(1,0,5)]),(12,[(0,3,4),(1,1,5)]),(15,[(0,1,4),(1,3,5)]),(0,[(0,4,5),(1,3,6)]),(11,[(0,3,4),(1,2,5)]),(8,[(0,2,3),(1,1,4)]),(9,[(0,3,4),(1,2,5)]),(10,[(0,1,4),(1,0,5)]),(15,[(0,1,4),(1,0,5)]),(1,[(0,3,4),(1,5,6)]),(0,[(1,4,5),(0,3,6)]),(11,[(1,3,4),(0,2,5)]),(8,[(1,2,3),(0,1,4)]),(9,[(1,3,4),(0,2,5)]),(10,[(1,1,4),(0,0,5)]),(7,[(1,3,4)]),(15,[(1,1,4),(0,0,5)]),(7,[(1,0,3)]),(12,[(1,3,4)]),(20,[(0,2,3),(1,1,5)]),(0,[(0,3,4),(1,3,4)]),(11,[(0,2,3),(1,2,3)]),(8,[(0,1,2),(1,1,2)]),(9,[(0,2,3),(1,2,3)]),(10,[(0,0,1),(1,0,1)]),(15,[(0,0,1),(1,0,1)]),(8,[(0,0,3)]),(15,[(1,3,4)]),(15,[(0,0,3)]),(5,[(0,0,1)]),(20,[(0,0,3),(1,4,5)]),(15,[(0,1,3)]),(5,[(0,0,2)]),(16,[(0,1,3)]),(12,[(0,2,4)]),(20,[(0,2,3)]),(2,[(0,1,4),(1,2,6)]),(16,[(0,2,3)]),(12,[(0,3,4)]),(4,[(0,1,4),(1,2,6)]),(6,[(0,1,4),(1,2,5)]),(6,[(0,0,1),(1,2,5)]),(8,[(0,0,3),(1,1,4)]),(8,[(0,0,3),(1,2,4)]),(15,[(1,3,4),(0,0,5)]),(5,[(1,0,5),(0,1,6)]),(15,[(1,3,4),(0,1,5)]),(5,[(1,0,5),(0,2,6)]),(6,[(1,0,3),(0,2,5)])]
def b14_t : Tabs := (b14_C.map (mkCut false b14_Z),[(6,5),(9,26),(6,67),(9,92),(17,26),(74,67),(17,5),(56,42),(9,42),(33,5),(56,26),(69,5),(74,26),(69,67),(74,92),(6,92),(9,67),(6,52),(6,26),(9,5),(6,42),(74,114),(116,108),(116,92),(17,67),(33,67),(74,42),(116,114),(56,52),(116,52),(9,108),(33,52),(17,92),(17,114),(56,114),(6,108),(74,108),(56,108),(33,114),(33,42),(6,114),(56,92)],[(17,42,26,9,5,56),(69,26,92,9,67,6),(9,114,26,33,5,74),(17,108,92,9,5,56),(33,26,42,9,5,56),(33,26,52,9,5,56),(17,42,52,9,5,56),(74,5,92,6,67,9),(74,5,67,9,26,69),(69,26,67,6,5,74),(116,42,114,6,108,56),(74,5,92,6,26,69),(17,42,26,33,5,56),(74,52,92,6,114,56)],[[]])
theorem b14_W : TabsP false b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [253,256,239,241,250,0,240,254,244,255,294,247,262,259,263,257,238,252,249,4,248,245,251,246,258,264,279,261,243,260,242,275,1,6,9,271,10,278,266,51,41,50,92,8,5,2,11,3,56,76,98,46,89,277,109,20,30,112,66,171,26,14,135,22,267,188,34,73,273,268,162,24,12,269,60,21,13,211,63,177,201,166,70,141,194,42,132,159,157,280,148,272,54,28,75,97,38,96,169,115,48,151,80,90,176,200,18,25,210,154,274,58,127,35,95,29,64,111,74,172,198,287,77,265,36,110,23,31,7,128,140,193,83,47,68,160,71,61,86,91,209,37,108,101,27,52,82,87,100,164,88,167,170,175,182,130,199,19,103,65,69,43,119,116,155,139,183,192,84,78,146,129,185,72,79,149,133,117,118,136,173,181,189,104,55,57,113,152,270,174,178,131,53,62,106,284,59,293,134,187,85,202,107,142,179,195,212,161,165,168,49,283,120,282,67,208,126,105,15,281,94,205,286,121,122,124,125,99,145,204,93,158,203,102,288,219,276,137,190,153,156,230,144,184,197,289,214,17,180,224,213,231,232,123,138,191,215,217,220,16,229,233,235,143,147,150,285,196,206,291,218,221,81,114,234,236,163,186,207,32,33,39,40,44,45,290,222,223,225,226,227,228,237,216,292]
noncomputable def b14_D11 : List StD := ([
([w0,w1,w2,w3,w67,w68,w167],0x101f3a1b051d1b0192d1c2e1b0182b51b01e3c1b01e3e1b072b51b01c391b02191b02281b012b51b02d1a1b012e1b01181b02f2a1b042b51b0381c2d1b03192e1b03f3d1b0741b02931b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D10 : List StD := ([
([w4,w0,w1,w2,w3,w67,w68,w167],0x1063a02c1902c190650491e02c19067063902c19062061061a02c19061062f02c402c38032c049280670296062b1b061f68061d5e06184907600),
([w0,w1,w5,w2,w3,w67,w68,w167],0x102893a028950192d4a1c1b0289501e3c4a4901e3e2c4905c705c3905c205c205c618905c2d4d05c2e4b05c494f05c1fc05c2905c2905c2905c2902892f5c002892b0382c1c4a032c192e03f3d2c1b0765d00296),
([w8,w0,w1,w2,w3,w67,w68,w167],0x104a1c02c1902c1906504a1c02c1906704a1c02c1906206104a1c02c19061062a02c402c3802c302c307602c302c2b602c1c6802c1902c281b002c2960),
([w0,w1,w2,w9,w3,w67,w68,w167],0x101f3a4a601d52c60192d4a1c1b05f1805f4f05f4f05d5605d2d4d05d2e4b05d4f4905d705d705d705d7005d105d1a05d1a05d105d2a05d2f042c2b199018e2c1c4a042c192e03d5f007605d29),
([w12,w0,w1,w2,w3,w67,w68,w167],0x104a1c02c1902c190493d04a1c02c1905f204a1c02c190494f049104a1c02c1904910492902c2fd02c19a02c19a03f2c02c5f02c3f02c1991b02c681b02c191b002c5d1b02c5c1b0),
([w0,w1,w2,w3,w13,w67,w68,w167],0x101f3a4a1b01d52c1b0192d4a1c1b02b18919d61b03c4a4d1b03e2c4b1b01849519d03c4a284903e2c28490075f51b0391c4a1b02192c1b025f61b02285f0149519d01a1f4a4901a1d2c49029495c1b01184902f2a495f042c2b19d0382c1c4a032c192e003f2c0742c5f02932c1b),
([w69,w0,w1,w2,w3,w67,w68,w167],0x104a1c04b3e04b2e0182b51b04a1c04b2e072b51b04a1c04b3e02281b012b51b04a1c04b2e01181b02f2a1b02c402c3802c302c302c402c304b1991b04b681b004b1b04b5d1b04b5c1b0),
([w0,w1,w2,w3,w67,w94,w68,w167],0x101f3a4a7e05e5605e4d1b05e1905e1900182b51b01e3c4a7e05e3d4905e19072b51b0391c4a7e05e2605e1902281b012b51b01a1f4a7e05e29605e1901181b02f2a1b02c402c19a002c302c302c402c3),
([w70,w0,w1,w2,w3,w67,w68,w167],0x104d3c02c1904d2d0182b51b04d2d02c19072b51b04d3c02c1902281b012b51b04d2d02c1901181b02f2a1b02c404a3802c302c302c402c304d1991b004d5e1b04d1b04d5d1b04d5c1b0),
([w0,w1,w2,w3,w67,w68,w168,w167],0x1068560681c001d52c7e0684b1b0681c0182b51b0683d490681c01e3e2c7e072b51b068260681c02192c7e02281b012b51b0682960681c01a1d2c7e01181b02f2a1b04a18e004a3804a19a04a3804a18e04a38),
([w169,w0,w1,w2,w3,w67,w68,w167],0x104a1c02c1902c1906504a1c02c1906704a1c02c1906206104a1c02c19061062f042c02c3802c302c302c402c3002c1f6802c1d02c181b02c7602c61b0),
([w0,w1,w2,w3,w67,w68,w167,w170],0x1001992d4d01992b01992e4b01992b0192d4a1c1b01994f4901992b019d4f019d4f01997019970199390199201992019929601992b01a1f4a601a1d2c6019d18019920042c018e2c1c4a042c192e019d28019970296289),
([w0,w16,w1,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f062b5061fc061fc065d062b5065c062a062a062f062b1b06681b065e1b06491b00062b0381c2d1b03192e1b04928062f065c061b),
([w0,w1,w2,w17,w3,w67,w68,w167],0x1063a0650192d1c2e1b06505f4f05f4f062b1b065d065d065d06706390620620061061a061a0610062f062b0381c2d1b03192e1b05f28065d0670629),
([w0,w20,w1,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f0670639062062061061a061a0491062f062b5062d68062e5e00620062b0381c2d1b03192e1b0492806706290631b),
([w0,w1,w2,w3,w21,w67,w68,w167],0x102893a028950192d1c2e1b05c4905c4905c49049180491e0491e005c705c3905c205c2f05c205c105c105c10049105c2f02892b0381c2d1b03192e1b05c490491805c705c1),
([w0,w97,w1,w2,w3,w67,w68,w167],0x1063a04b1d04b2e0650494f04b2e067063904b19062061061a01a6061062f04b5604b2d68004b1e4904b260062b07e1c04b1904928067062904b31b),
([w0,w1,w2,w3,w67,w98,w68,w167],0x102893a05e2b605e1c4d05e1d05e1d00289501e3c491b05e284905e1d05c705c3905e2f605e1d05c205c1a05c1a001a605c1a05c2f02c402c3805e32c05e2e02c302c402c3),
([w0,w171,w1,w2,w3,w67,w68,w167],0x104d1f06504d2d06504d2d0494f06704d1c06206206101a6061a061062f04d3a6004d2e5e04d1e4904d3960062b04d1c07e1904928067062904d381b),
([w0,w1,w2,w3,w67,w68,w172,w167],0x10682b60681f002895068194b0681f0289506828490681f01e3e491b05c70682f60681f05c205c205c1a001a605c1a05c1a05c2f04a406832c0682d04a304a304a404a3),
([w0,w173,w1,w2,w3,w67,w68,w167],0x106189061890192d1c2e1b0618490494f0494f0670639062062061061a061a061062f0061f68061d5e0618490670062b0381c2d1b03192e1b049280670629064c1b),
([w0,w1,w2,w3,w67,w68,w167,w174],0x10065c063a065c0650192d1c2e1b065c065019d4f019d4f0621b06706390620620061065c061061062f065c061990381c2d1b03192e1b019d28067065c),
([w0,w1,w24,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f067063906205f2062b1b063c68063e5e00061061a061a061062f061062b0381c2d1b03192e1b049280670641b0629),
([w0,w1,w2,w3,w25,w67,w68,w167],0x103bb3a03bb50192d1c2e1b05d61b05d1c4d05d194b05f519905f4f05f4f005d205d205d2005f205d105d1a05d1a05d291b05d105d2a043bb2b0381c2d1b03192e1b05d3f2c05f2805d205d29),
([w0,w1,w101,w2,w3,w67,w68,w167],0x1063a04b1d04b2e06507e2d04b2e067063902606204b189604b3c68004b4f1b0061061a04b1d061062f04b1a6062b07e1c04b1903f3d2c1b06704b41b0629),
([w0,w1,w2,w3,w67,w102,w68,w167],0x103bb3a05e5605e1c4d05e1905e19005f1805f4f05e284905e1905d205d2002605d205d105d1a05e2a605e1905d105d2a02c402c3805e32c05e3e02c302c402c3),
([w0,w1,w175,w2,w3,w67,w68,w167],0x104d1f06504d2d06504d2d07e2e067039606206204d1896004d3e5e04d4f1b006104d1f061a061062f04d1a6062b04d1c07e1903f3d4a1b06704d18e1b0629),
([w0,w1,w2,w3,w67,w68,w74,w167],0x1068560681c003bb5068194b0681c05f1806828490681c05f4f05d390039605d3905d3905d10682a60681c05d1a05d105d2a04a406832c0683c04a304a304a404a3),
([w0,w1,w176,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b06501e3c5f1b01e3e5f1b06706390620620063c68063e5e061b0061061a061a061062a061061990381c2d1b03192e1b03f3d5f1b0670641b0629),
([w0,w1,w2,w3,w67,w68,w167,w177],0x10065d06189065d061890192d1c2e1b065d0619905f4f05f4f0067061fc061fc065d06291b061061a061a061062f065d062b0381c2d1b03192e1b05f280670629),
([w0,w1,w2,w104,w3,w67,w68,w167],0x1019d2b04b1d04b3e049180491e01e4904b519904b2d680005f205f204b190492804b25d04910491a04b1d049104b15c04929019d507e1c04b190492804b31b05f204929),
([w0,w1,w2,w3,w67,w105,w68,w167],0x101f3a19d7e05e2b605e1c4d05e2e05e1c1b001bc49519d01e3c491b001e49075f51b0391c5f7e05e2605e2e024f5f0149519d01a1f491b05e29605e2e01491bc02f2a495f02c402c3805e19a2c05e2e02c302c402c3),
([w0,w1,w2,w178,w3,w67,w68,w167],0x104d1f019d2b04d3c0491801e490491e04d3a199004d2e5e005f204d1c05f20492804d395d049104d1f0491a049104d5c18d04929019d504d1c07e190492804d381b05f204929),
([w0,w1,w2,w3,w67,w68,w76,w167],0x10682b60682d001d519d7e068194b068191b01bc49519d001e4901e3e491b075f51b068260682d02195f7e024f5f0149519d0682960682d01a1d491b011bc4902f2a495f04a40683f2c0682d04a304a304a404a3),
([w0,w1,w2,w179,w3,w67,w68,w167],0x106189061890192d1c2e1b019d180494f0494f0063c68063e5e006706390620620621b061061a061a061061062f062b0381c2d1b03192e1b049280641b0670629),
([w0,w1,w2,w3,w67,w68,w167,w180],0x1001991c4d019950199194b019950192d1c2e1b0019d18019d1bc019d1bc0199201997019939019920199201992960199294901a1f628901a1d6289019d180199201993f2c019950381c2d1b03192e1b019d180199702936289),
([w0,w1,w2,w3,w78,w67,w68,w167],0x104d1f04b1d07e1b04b189199000182b51b04d4f1b04b4f1b04b4f1b072b51b04d1c04b1904b1fc5d02281b012b51b04d1f04b1d04b1a5c01181b02f2a1b042c2b1b04d1c04b1904b4c1b03f3d2c1b0742c1b02932c1b),
([w0,w1,w2,w3,w67,w68,w181,w167],0x105e7e0682d005e2e007e1b0182b51b05e7e0683c05e3e072b51b05e7e0682d05e2e02281b012b51b05e7e0682d05e2e01181b02f2a1b02c405e7e0682d05e2e02c302c402c3),
([w0,w1,w2,w3,w182,w67,w68,w167],0x1063a01d4b04b2e004b3c68006507e2d04b2e04b1bc1b067063904b1904b1fc6062061061a04b1d04b16061062f062b07e1c04b1904b41b03f3d2c1b0670629),
([w0,w1,w2,w3,w67,w68,w167,w183],0x1005e1c4d01995001d4b05e1d05e28490199189019d4f05e1d05e260199701993905e1d0199205e296019918901a1f628905e1d019d180199205e32c02c402c3805e3e02c302c402c3),
([w0,w1,w2,w3,w67,w184,w68,w167],0x101f4d0006504d2d04d3e5e06504d2d04d1bc1b07e2e06704d1c04d1fc606206206104d1f04d18d6061a061062f062b04d1c04d18e1b07e1903f3d4a1b0670629),
([w0,w1,w2,w3,w67,w68,w167,w185],0x10001f4d068194b01993a0681f068284901991890681f019d4f06826019970681f019920199206829601991890681f01a1d6289019d180199206832c04a40683c04a304a304a404a3)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D9 : List StD := ([
([w0,w1,w2,w3,w67,w68,w186],0x104a1c02c1902c1906504a1c02c1906704a1c02c1906206104a1c02c19061062f02c402c3802c302c302c402c3),
([w0,w1,w5,w2,w3,w13,w67,w68,w167],0x101f3a01d502c1902b18963f803c4a03e2c0184903c4a03e2c0071db0391c0219021db022801db1892be02d4a02e2c04901db4901fc1db04951db01f4a01d2c029490184902f2949002c2b3f80382c032c002c07348c002c),
([w0,w1,w5,w2,w3,w78,w67,w68,w167],0x101f3a01d502c02b1896198000182b501e1c4a01e192c01e491ba0719c0391c0219019c1fc0228019c1891ff04a4d19c02c4b19c019c4b01bc19c18801fc19c019c2901f4a01d2c019c290182919c02f2919c004c2c0382c032c04c2c03f3d07378002c),
([w0,w1,w2,w3,w187,w67,w68,w167],0x104a1c02c1902c19062b04a1c02c1906504a1c02c19006704a1c02c1906206206104a1c02c190629061062a02c402c3802c305f02c302c402c3),
([w0,w1,w2,w9,w3,w78,w67,w68,w167],0x101f3a01d502c02b1896199000181dc01e1dc01e1dc01e5f1dc07851ff04a4d7802c4b780784b04f78188077801c4a0192c07870287780017801a1f01a1d01a78011802a7802f2a042c018e2c042c019a2c02fd3d002c02978),
([w0,w36,w2,w3,w67,w68,w167],0x104a1c02c1902c190491804a1c02c1905c704a1c02c1905c205c2904a1c02c1905c2905c2f02c2fd02c3802c302c302c2fd02c3),
([w0,w1,w38,w3,w67,w68,w167],0x104a1c02c1902c190491bc04a1c02c1905d204a1c02c1905d205d104a1c02c1905d105d2f02c402c18e02c402c402c402c3f),
([w0,w1,w2,w3,w116,w68,w167],0x104a1c05e1905e190491bc04a1c05e1905f204a1c05e190494f049104a1c05e1904910492902c402c4c05e2e02c302c402c3),
([w0,w1,w2,w3,w67,w188,w167],0x10681c02c190681c0491bc0681c02c1905f20681c02c190494f04910681c02c1904910492902c18e0682d02c19a02c3802c18e02c38),
([w0,w1,w2,w3,w67,w68,w189],0x104a1c02c1902c190491804a1c02c190198504a1c02c190494f049104a1c02c1904910492902c402c18e02c402c402c402c3f),
([w0,w1,w2,w3,w13,w190,w67,w68,w167],0x101f3a01d50192d1c2e01db1892be03c4a1ec03e2c1be02b1893f828903c1ba03e7d3bc00184903c282a903e287d00071db0391c021901fc1db021db0228011db018d1f011d0049011802f2a042b50381c2d03192e000490740293),
([w0,w1,w42,w2,w3,w13,w67,w68,w167],0x101f3a01d50192d1c2e02b189619903c1ba03e793ae0185f03c2828803e28790071db0391c021905f022801db19d01c1ec4a0191be2c00285f0011db01a1f01a1d0291db011802a1fc0291db042b50381c2d03192e005f07405f0293),
([w0,w1,w101,w2,w3,w13,w67,w68,w167],0x101f3a01d501be2e02b189619903c4b87e01be190185f03c284b801be2e0071db0391c02c021db022801be19d01be4a001be1ba1b01be5f1b0011db01a1f01a1d0291db011802f2a01a1db042c0382c032c002c074042c0293),
([w0,w1,w175,w2,w3,w13,w67,w68,w167],0x101f3a01d501ec2d02b189619901ec1c03e4b97e0185f01ec2d03e284b90071db04a0219021db022801ec19d001ec2c01ec1ba1b01ec5f1b0011db01a1f01a1d0291db011802f2a01a1db044a0384a034a004a074018e4a0293),
([w0,w1,w176,w2,w3,w13,w67,w68,w167],0x101f3a01d50192d1c2e02be503c1ea29e03e18b1fd0185f03c281ea03e2818b005f0391c0219021db0228002be4a02be2c02be1ba1b02be5f1b0011db01a1f01a1d0291db011802a1db011db04519d0381c2d03192e005f074042be3ac0293),
([w0,w1,w2,w3,w191,w13,w67,w68,w167],0x101f3a053e1be01be3e03bc2b18903c4ba7e02c051be3f803c1be4a000182b503c284ba03e1be002c072b50391c023e1be023ae1c9021be48c0228012b501a1f01a3e2c0293bc011be1db011802f2a042c0382c032c0032c02c0740293),
([w0,w1,w2,w3,w192,w13,w67,w68,w167],0x103a3c1ec01d501ec3c01ba2b18904a03e4bb7e03a1ec3f8003e1be2c00182b503c1ec03e284bb004a072b50393c1ec0219021ba0391ec48c0228012b501a3c4a01a1d0291ba018d1ec1db011802f2a044a0384a034a00384a04a0740293),
([w0,w1,w2,w3,w193,w13,w67,w68,w167],0x101f1892be01d1892be0192d1c2e019d03c1ba03e3bc001f1ec4a01d1be2c001819d03c281ae03e2859001819d071892be0391c02190263bb072be48c02280118919d01a1f01a1d0296289012be1db011802f2a0418919d0381c2d03192e0019d019d0740293),
([w0,w1,w2,w3,w13,w78,w67,w68,w167],0x101f3a01d502c01be19d0002b1891ff2ca01ec1c01be1901be1ba1b0182b501ec4a01be2c01be1ba1b0072b50391c021901be5f027819c0228012b501a1f01a1d01a1be1db0297819c011802f2a042c0382c032c01be2c1b002c0740293),
([w0,w1,w2,w3,w13,w182,w67,w68,w167],0x101f3a02c01be2e001be4a002be2b03c4bc7e01be1901be1ba1b01819d03c284bc01be2e01be19d1b0072b50391c021901be5f0263bb0228012b501a1f01a1d011be1db0296289011802f2a042c0382c032c042c002c0740293),
([w0,w1,w2,w3,w13,w67,w184,w68,w167],0x104a0001d501ec2d01ec2c02be2b01ec1c01ec1ba1b03e4bd7e01819d01ec2d01ec19d1b03e284bd0072b50391c01ec5f02190263bb0228012b501a1f018d1ec1db01a1d0296289011802f2a044a0384a018e4a034a004a0740293),
([w0,w194,w2,w3,w67,w68,w167],0x104a1c04b1d04b2e0289504a1c04b2e05c704a1c04b3e05c205c2904a1c04b1d05c2905c2f02c402c3804b1d02c302c402c3),
([w0,w1,w195,w3,w67,w68,w167],0x104a1c04b3e04b2e05f1804a1c04b2e05d204a1c04b1905d205d104a1c04b2e05d105d2f02c402c3804b1902c302c402c3),
([w0,w1,w2,w3,w118,w67,w68,w167],0x104a1c04b3e04b2e02b528e618804a1c04b2e02b528e1b04a1c04b2e0071c9538c04a1c04b3e021c96188021c91b016c528e04a1c04b2e016c5c3bc016c1b02f2a1c96c02c402c3804b32c02c302c302c402c3),
([w0,w1,w2,w118,w67,w68,w167],0x104a1c04b3e04b2e0182b51b04a1c04b2e072b51b04a1c04b3e02281b012b51b04a1c04b2e01181b02f2a1b02c402c3804b32c02c302c402c3),
([w0,w1,w2,w3,w67,w196,w167],0x10681c04b3e04b2e0182b51b0681c04b2e072b51b0681c04b3e02281b012b51b0681c04b2e01181b02f2a1b02c40682d04b32c02c302c402c3),
([w0,w1,w2,w3,w67,w68,w197],0x104a1c04b1d04b2e01982b04a1c04b2e0198504a1c04b3e019920198104a1c04b1d0198101982902c402c3804b1d02c302c402c3),
([w69,w0,w16,w1,w2,w3,w67,w68,w167],0x101f3a055801cd2e0186c01e3c01e3e02b52f5801c2f1fc01cd3e0286c06c2a01f1df02e2a0186c02f2a06c28e1b06c4a01cd5a06c281b00045a0385a035a03d6c045a035a06c5a1b01cd19801cd3ab1b001cd6c1b01cd5d01cd5c06c1cd1b0),
([w69,w0,w1,w2,w17,w3,w67,w68,w167],0x101f3a055802aa2e0181c901e3c01e3e0582b1b01c4a5802e2aa0281c907580391c025802280015801a1f01a2e0118002f2a041bd0381bd031bd03d1c9032c1c9074029302aa19802aa3891b002aa1c91b02aa5d02aa5d0585c2aa0),
([w69,w0,w20,w1,w2,w3,w67,w68,w167],0x101f3a05580691880186c03c284f03e6907580391c02580228015801a1f01a2e011802f580582b502d4a5802e69002580046903869036906930740293032c6905828e01882f91b006c1881b0581c90585c1880581881b0),
([w69,w0,w1,w2,w3,w21,w67,w68,w167],0x101f3a048507d1c2a906c528e01f2a903e7d0186c01e3c01e3e0072b50391c024802f582fa02182fa016c018d1f012e0011802f2a047d0387d037d07d303d6c074037d07d19807d2a91b007d5c07d6c1b07d5d07d5c0),
([w69,w0,w173,w1,w2,w3,w67,w68,w167],0x101f2b1890481e801e82e0186c01e3c01e3e07580391c02480228015801a1f01a2e011802f58001f4a5801e819b0186c075800419b03819b0319b03d6c07402930583dd19b01e819801e838d1b001e86c1b01e85d01e85c0581e81b0),
([w69,w0,w1,w2,w3,w67,w68,w167,w174],0x1001f4a5801f3a02e29a0485029a2e01828e01828e01e3c01e3e05821b07580391c0248022800158018d1f012e011802f2a0319f0419f03819f0319f03d28e07403119f029a5c029a198029a38a1b0029a28e1b029a5d0585c29a0),
([w69,w0,w1,w24,w2,w3,w67,w68,w167],0x101f3a04850791880186c01e3c01e3e07580391c024802280582b1b03c2880487900015801a1f01a2e011802f2a0158047903879037903d6c074047902930791990792881b00796c1b0795d079581b0795c0),
([w69,w0,w1,w2,w3,w25,w67,w68,w167],0x101f3a048501ed2e02fa581b01c4a7e01ed2e01c953af03c284f03e1ed002fa20391c024800228012fa01a1f01a2e02fa291b012fa02a2fa047b0387b037b019a2c2fa01c9280422fa029301ed19901ed2c81b001ed5d01ed1c91b01ed5d02fa5c1ed0),
([w69,w0,w1,w176,w2,w3,w67,w68,w167],0x101f3a048501fd2e01855801e3c01e3e07580391c02480228001ea1c0481fd05838c1b0015801a1f01a2e011802a5801580418b03818b0318b03d6e0740418b029301fd19801fd1ea1b001fd38c1b01fd5d01fd581b01fd5c0),
([w69,w0,w1,w2,w3,w67,w68,w167,w177],0x1001c4a5801f2b18904828f04828f028f2e0281c90181c901e3c01e3e0075801c4e04828f0281c9058291b015801a1f01a2e011802f2a041ab041ab0381ab031ab06e3d0740293028f5d028f198028f2c91b0028f1c91b028f5d0585c28f0),
([w69,w0,w1,w2,w179,w3,w67,w68,w167],0x101f1ae048590591880186c03c1ae03e59003c1ae04859007580391c0248022805821b015801a1f01a2e0118015802f2a045903859035906e59045907402930591980591ae1b00596c1b059581b0595f0592890),
([w69,w0,w1,w2,w3,w67,w68,w167,w180],0x1001f4a7e01f3a02992e048502992e00186c01e3c01e3e023af073af0391c0248023af01583af0156c01a1f01a2e011802f2a06e18c0418c03818c0318c06e3d07402930299198029919802992de1b0029928e1b02995f02928962990),
([w0,w16,w1,w2,w3,w67,w94,w68,w167],0x101f3a056a05a1fb1b01d505a1900181bf01e3c03d1bf01e1bf06a2b501c2f1fc05a60195a0281bf01ef2a01f1df02a1ef01d2a0181bf02f2a01ef6a1b01ef4a01ef5e01ef5e01ef1bf1b00045a04c5a0035a03f3d045a035a05a1ef1b),
([w0,w1,w2,w17,w3,w67,w94,w68,w167],0x101f3a056a01bd2df1b01d501bd1900182b501e3c03d1bd4901e191bd06a2b1b01c4a6a01bd60191bd0286a2da076a0391c026a021902280016a01a1f0296a01a1d0118002f2a041bd04c1bd0031bd03f3d031bd0740293),
([w0,w20,w1,w2,w3,w67,w94,w68,w167],0x101f3a056a0691cf1b01d50691900181bf03c284f0694906919076a0391c026a02190228011ef01a1f0291ef01a1d011802f6a01ef56a02d1ef4a01ef5e01ef5e0026a0046904c690036903f6907402930369),
([w0,w1,w2,w3,w21,w67,w94,w68,w167],0x101f3a057d607d2ab1b01d507d19001bf54a901f4a1bf07d4901d7d0181bf01e3c03d1bf01e1bf0072b50391c027d6021902f6a2da02182da011bf018d1f011bf011d0011802f2a047d04c7d0037d03f7d03f3d074037d),
([w0,w173,w1,w2,w3,w67,w94,w68,w167],0x101f2b189019b6019b28d1b01d19b019b1900181bf01e3c03d1bf01e1bf076a0391c026a02190228011ef01a1f0291ef01a1d011802f6a001f1ef4a01ef5e01d19b0181bf076a00419b04c19b00319b03f3d074029304c19b),
([w0,w1,w2,w3,w67,w94,w68,w167,w174],0x1001f4a6a01f3a019f6056a019f2d91b01d19f01d5019f1900186a4a901856a01e3c03d19f4901e1919f06a21b076a0391c026a021902280011ef018d1f016a011d011802f2a0319f0419f04c19f00319f03f3d0740319f),
([w0,w1,w24,w2,w3,w67,w94,w68,w167],0x101f3a056a0791cf1b01d50791900181bf01e3c03d1bf01e1bf076a0391c026a0219022806a2b1b03c4a6a07960791900016a01a1f0296a01a1d011802f2a016a047904c790037903f3d07404790293),
([w0,w1,w2,w3,w25,w67,w94,w68,w167],0x101f3a057b607b29b1b01d507b19002da6a1b01c4a7e07b2da1b0197b02852b39903c284f07b4907b19002da20391c022da021900228012da01a1f0292da01a1d02da291b012da02a2da047b04c7b0037b03f7b03f7b047b0293),
([w0,w1,w176,w2,w3,w67,w94,w68,w167],0x101f3a056a018b29e1b01d5018b19001856a01e3c03d18b5f01e1918b076a0391c026a02190228006a4a018b6018b1906a49b1b0016a01a1f0296a01a1d011802a6a016a0418b04c18b00318b03f3d0740418b0293),
([w0,w1,w2,w3,w67,w94,w68,w167,w177],0x1001c4a6a01f2b18901ab601ab601ab2ac1b0191ab01d1ab01ab1900286a2da0182b39901e3c03d1ab5f01e191ab0076a04e1c076a04e1902872da06a291b016a01a1f0296a01a1d011802f2a041ab041ab04c1ab0031ab03f3d0740293),
([w0,w1,w2,w179,w3,w67,w94,w68,w167],0x101f2b18905960591cf1b01d590591900181bf03c284f0594905919003c4a6a0596059190076a0391c026a0219022806a21b016a01a1f0296a01a1d0118016a02f2a045904c590035903f5904590740293),
([w0,w1,w2,w3,w67,w94,w68,w167,w180],0x1001f4a7e01f3a018c3991b05399018c2af1b01d18c01d5018c19000181bf01e3c03d18c4901e1918c02399073990391c02399021902399011ef4a90151bf01a1f02918c601a1d011802f2a03f18c0418c04c18c00318c03f3d0740293),
([w0,w1,w2,w3,w67,w198,w167],0x104d1f05e1905e190182b51b04d2d05e19072b51b04d1c05e1902281b012b51b04d1f05e1901181b02f2a1b02c404d1c05e7e02c302c402c3),
([w0,w199,w2,w3,w67,w68,w167],0x104d1f02c1904d2d0289504d2d02c1905c704d3c02c1905c205c2904d1f02c1905c2905c2f02c404d1f02c302c302c402c3),
([w0,w1,w200,w3,w67,w68,w167],0x104d3c02c1904d2d05f1804d2d02c1905d204d1c02c1905d205d104d2d02c1905d105d2f02c404d1c02c302c302c402c3),
([w0,w1,w2,w3,w201,w67,w68,w167],0x104d3c02c1904d2d02b529c61cf04d2d02c1902b529c1b04d2d02c190071d851ba04d3c02c19021d861cf021d81b016d529c04d2d02c19016d5c1ba016d1b02f2a6d1d802c404d382c02c302c302c302c402c3),
([w0,w1,w2,w201,w67,w68,w167],0x104d3c02c1904d2d0182b51b04d2d02c19072b51b04d3c02c1902281b012b51b04d2d02c1901181b02f2a1b02c404d382c02c302c302c402c3),
([w0,w1,w2,w3,w202,w68,w167],0x104d3c05e1905e190182b51b04d2d05e19072b51b04d3c05e1902281b012b51b04d2d05e1901181b02f2a1b02c404d382c05e2e02c302c402c3),
([w0,w1,w2,w3,w67,w68,w203],0x104d1f02c1904d2d01982b04d2d02c190198504d3c02c19019920198104d1f02c190198101982902c404d1f02c302c302c402c3),
([w70,w0,w16,w1,w2,w3,w67,w68,w167],0x103a5b01d501fb2d0186d01e3c01e3e02b52f5b01fb3c0195a0286d06d2a02d1df01d2a0186d02f2a06d29c1b01fb686d05a1906d281b00045a0385a035a03f3d045a035a05a6d1b01fb198001fb5a1b01fb6d1b01fb5d01fb5c01fb6d1b0),
([w70,w0,w1,w2,w17,w3,w67,w68,w167],0x103a5b01d502df2d0181d801e3c01e3e05b2b1b02d2df0191bd0281d8075b0395b021902280015b01a2d01a1d0118002f2a041bd0381bd031bd03f3d031bd074029302df198002df1bd1b02df1d81b02df5d02df5d02df5c0),
([w70,w0,w20,w1,w2,w3,w67,w68,w167],0x103a5b01d5069190186d03c1cf03e69075b0395b02190228015b01a2d01a1d011802f5b05b2b502d1cf02e690025b0046903869036903f69074029303690691980069191b0696d1b0695d0695c0695b1b0),
([w70,w0,w1,w2,w3,w21,w67,w68,w167],0x103b3a01d502ab2d06d529c03c2ab01d7d0186d01e3c01e3e0072b50393b021902f5b3cf02183cf016d018d2d011d0011802f2a047d0387d037d03f7d03f3d074037d02ab198002ab7d1b02ab5c02ab6d1b02ab5d02ab5c0),
([w70,w0,w173,w1,w2,w3,w67,w68,w167],0x103b28d01d19b028d2d0186d01e3c01e3e075b0393b02190228015b01a2d01a1d011802f5b0028d685b01d19b0186d075b00419b03819b0319b03f3d074029304c19b028d1980028d19b1b028d6d1b028d5d028d5c028d5b1b0),
([w70,w0,w1,w2,w3,w67,w68,w167,w174],0x1002d2d903b3a01d19f01d502d92d01829c01829c01e3c01e3e05b21b075b0393b021902280015b018d2d011d011802f2a0319f0419f03819f0319f03f3d0740319f02d95c02d9198002d919f1b02d929c1b02d95d02d95c0),
([w70,w0,w1,w24,w2,w3,w67,w68,w167],0x103b3a01d5079190186d01e3c01e3e075b0393b0219022805b2b1b03b2880487900015b01a2d01a1d011802f2a015b047903879037903f3d074047902930791990079191b0796d1b0795d0795b1b0795c0),
([w70,w0,w1,w2,w3,w25,w67,w68,w167],0x103b3a01d5029b2d03cf5b1b029b2d0197b01d853bd03c29b03e7b003cf20393b021900228013cf01a2d01a1d03cf291b013cf02a3cf047b0387b037b03f7b03f7b047b0293029b1990029b7b1b029b5d029b1d81b029b5d029b5c0),
([w70,w0,w1,w176,w2,w3,w67,w68,w167],0x103b3a01d5029e2d01855b01e3c01e3e075b0393b02190228003b29e04818b05b1ba1b0015b01a2d01a1d011802a5b015b0418b03818b0318b03f3d0740418b0293029e1980029e18b1b029e1ba1b029e5d029e5b1b029e5c0),
([w70,w0,w1,w2,w3,w67,w68,w167,w177],0x1003b2ac03b2ac0191ab01d1ab02ac2d0281d80181d801e3c01e3e0075b04e3b04e190281d805b291b015b01a2d01a1d011802f2a041ab041ab0381ab031ab03f3d074029302ac5d02ac198002ac1ab1b02ac1d81b02ac5d02ac5c0),
([w70,w0,w1,w2,w179,w3,w67,w68,w167],0x103b1ae01d59059190186d03c1ae03e59003b1ae048590075b0393b0219022805b21b015b01a2d01a1d0118015b02f2a045903859035903f59045907402930591980059191b0596d1b0595b1b0595f0592890),
([w70,w0,w1,w2,w3,w67,w68,w167,w180],0x1002af2d03b3a01d18c01d502af2d00186d01e3c01e3e023bd073bd0393b0219023bd015b3bd0156d01a2d01a1d011802f2a03f18c0418c03818c0318c03f3d074029302af19802af198002af18c1b02af29c1b02af5f02af2890),
([w0,w16,w1,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d503ab1cd1b03ab1c0181c803d1c801e1c801e3e06b2b503ab601c3ab0192f1fc0281c801eb2a01df1eb01f1df01d2a0181c802f2a01eb6b1b01eb6801eb6801eb2c01eb1c81b00018e1ca00385a019a1ca06e3d018e1ca0381ca0382c1eb1ca1b),
([w0,w1,w2,w17,w3,w67,w68,w168,w167],0x103a6b01f3a001d503892aa1b03891c0182b503d3894901e1c38901e3e06b2b1b0389601c3890192c6b0286b2ad076b0396b0391c021902280016b0296b01a1f01a1d0118002f2a018e3cc00381bd019a3cc06e3d0382c3cc0718e02938),
([w0,w20,w1,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d502f91881b02f91c0181c802f94902f91c03e284f076b0396b0391c02190228011eb0291eb01a1f01a1d011802f6b01eb56b01eb6801eb6802e1eb2c0026b0018e2a8003869019a2a806e2a80718e029380381eb2a8),
([w0,w1,w2,w3,w21,w67,w68,w168,w167],0x103a2a9601f3a001d502a92bf1b02a91c01c853da02a94901f2a901d2c1c80181c803d1c801e1c801e3e0072b50392a960391c021902f6b2ad02182ad011c8018d1c8018d1f011d0011802f2a018e2a900387d019a2a904c2a906e3d0718e0382a9),
([w0,w173,w1,w2,w3,w67,w68,w168,w167],0x1038d601f38d001d2b189038d1e81b038d1c0181c803d1c801e1c801e3e076b0396b0391c02190228011eb0291eb01a1f01a1d011802f6b001eb6801f38d01d1eb2c0181c8076b0018e2f8003819b019a2f806e3d0718e0293804c1eb2f8),
([w0,w1,w2,w3,w67,w68,w168,w167,w174],0x10038a603a6b01f38a01f3a001d2c6b01d5038a29a1b038a1c0186b3da01856b03d38a4901e1c38a01e3e06b21b076b0396b0391c021902280011eb018d6b018d1f011d011802f2a0383ba018e53ba003819f019a192e06e3d0718e03813da),
([w0,w1,w24,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d502881881b02881c0181c803d1c801e1c801e3e076b0396b0391c0219022806b2b1b0288602881c0482c6b00016b0296b01a1f01a1d011802f2a016b018e288003879019a28806e3d0718e018e28802938),
([w0,w1,w2,w3,w25,w67,w68,w168,w167],0x103a2c8601f3a001d502c81ed1b02c81c02ad6b1b02c82ad1b01c2c80192c7e02852b38b02c84902c81c03e284f002ad20392ad0391c021900228012ad0292ad01a1f01a1d02ad291b012ad02a2ad018e2b500387b019a192e06e2c2ad06e284f018e22ad02938),
([w0,w1,w176,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d501ea1fd1b01ea1c01856b03d1ea5f01e1c1ea01e3e076b0396b0391c02190228001ea601ea1c0482c6b06b3bf1b0016b0296b01a1f01a1d011802a6b016b018e1ea003818b019a1ea06e3d0718e018e1ea02938),
([w0,w1,w2,w3,w67,w68,w168,w167,w177],0x1002c9602c9601c2c901f2c900192c6b01d2b18902c928f1b02c91c0286b2ad0182b38b03d2c95f01e1c2c901e3e0076b076b04e1c04e1902872ad06b291b016b0296b01a1f01a1d011802f2a018e2c2ad018e2b18900381ab019a192e06e3d0718e02938),
([w0,w1,w2,w179,w3,w67,w68,w168,w167],0x101ae601f1ae001d2b18901ae1881b01ae1c0181c801ae4901ae1c03e284f001ae601ae1c0482c6b0076b0396b0391c0219022806b21b016b0296b01a1f01a1d0118016b02f2a018e1ae003859019a1ae06e1ae018e1ae0718e02938),
([w0,w1,w2,w3,w67,w68,w168,w167,w180],0x1002de38b1b03a38b01f2de01f3a001d2c7e01d502de2991b02de1c00181c803d2de4901e1c2de01e3e0238b0738b03938b0391c02190238b011eb3da0151c80292de601a1f01a1d011802f2a04c2c38b018e538b003818c019a192e06e3d0718e02938),
([w0,w1,w2,w3,w204,w68,w167],0x10681c04b1d04b2e0182b51b0681c04b2e072b51b0681c04b1902281b012b51b0681c04b1d01181b02f2a1b04a40687e04b1904a304a404a3),
([w0,w205,w2,w3,w67,w68,w167],0x104a1c02c1902c1906504a1c02c1906704a1c02c1906206104a1c02c19061062a02c402c3802c302c302c402c3),
([w0,w1,w2,w3,w206,w67,w68,w167],0x104a1c02c1902c1906504a1c02c1906504a1c02c19006704a1c02c1906206206104a1c02c19061061062f02c402c3802c3019d02c302c402c3),
([w0,w1,w2,w3,w78,w67,w68,w167,w170],0x1004a4d2ca01f4a02c4b2ca01d2c02c02ca4b02ca2b0001bc29f01829f01e29f01e29f01e19d29f0739b072b39b0391c021904e63bb02280292ca012ca01a1f01a1d01a2ca011802f2a002c018e2c042c04c2c02fd3d0740294c),
([w0,w1,w122,w2,w3,w67,w68,w167],0x1063a0650192d1ca1c1fa0650494f0494f067061fc061fc065d062b01c2d1ca4d1fa0192e5a4b1fa0492806706295061df062a062a062f0629062b01c2d1ca1b0192e5a1b0492806700629),
([w1,w122,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f067061fc061fc065d062b0381c2d1b03192e1b0492806706295061df062a062a062f0629),
([w0,w1,w2,w207,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f0622b06390620620610618d061061062f062b0381c2d1b03192e1b04928062f065c),
([w0,w1,w2,w3,w208,w68,w167],0x1063a05e1905e190650494f05e19064e064e05e19062061061a05e19061062f02c402c3805e2e02c302c402c3),
([w0,w1,w2,w3,w67,w209,w167],0x10681c0650681c0650681c0494f064e0681c064e06390618d0681c061a0618d062f04a40682d04a304a304a404a3),
([w0,w1,w2,w3,w67,w68,w210],0x1063a0650192d1c2e1b0650494f0494f0675064e064e065d0612b0618d061061062f062b0381c2d1b03192e1b04928067065c),
([w0,w16,w1,w2,w3,w78,w67,w68,w167],0x101f3a01d501cd1fb1b01cd198000186f01e6f01e6f01e6f07819c01c1fb0191cd01cd5d0286f0782a01f1df01d2a01cd5c0186f02f2a0782ca1b01fb687801cd5e7801cd781b0786f1b00042b50381c1fb03191cd04c1cd3db03f3d042f1fc032a19c0781fa1b),
([w0,w16,w1,w2,w3,w67,w68,w181,w167],0x1057a03b3a00485001cd1fb1b0181ee01e1ee01e3c01e3e07a2b503ab603b3ab0485a0281ee01fe2a02a1fe02d1df02e2a0181ee02f2a01fe7a1b01fe5e01fe6801fe5e01fe1ee1b00045a035a0385a035a03f3d045a035a05a1fe1b),
([w0,w1,w2,w211,w3,w67,w68],0x10192d1c2e1b05f4f05f4f063a0650650639062062067061a061a061061062f0381c2d1b03192e1b05f28062b0670629),
([w0,w1,w2,w17,w3,w78,w67,w68,w167],0x101f3a01d502aa2df1b02aa198000181dc01e1dc01e1dc01e1dc0781ff1b01c2df0192aa02aa5d0281dc07780391c021904e7802280017801a1f01a1d01a780118002f2a042b50381c2df03192aa04c1fa03f3d032c780740293),
([w0,w1,w2,w17,w3,w67,w68,w181,w167],0x1057a03b3a00485002aa2df1b0182b501e3894901e3c01e3e07a2b1b0389602d38902e1bd0287a2fb077a027a0393b024802280017a01a7a01a2d01a2e0118002f2a041bd031bd0381bd031bd03f3d031bd0740293),
([w0,w1,w48,w2,w3,w67,w68,w167],0x1063a0650192d2a81c3db0650494f0494f0670639062062062b02d2a84d1ba02e694b38c04928062061061a061a061062f0629062b038691c2a80369192e0492806700629),
([w0,w20,w1,w2,w3,w78,w67,w68,w167],0x101f3a01d502f9691b02ca2b000186f06f4f06f4f06f4f07780391c021904e780228017801a1f01a1d01a78011802f7807852ca078680785e0781881b002780042b50381c6903192a804c693ee03f284f0740293033db),
([w0,w20,w1,w2,w3,w67,w68,w181,w167],0x1057a03b3a00485002f9691b0181ee02f94903c2f903e69077a027a0393b02480228011fe01a1fe01a2d01a2e011802f7a01fe57a01fe5e02d2f902e690027a00469036903869036903f6907402930369),
([w0,w1,w2,w3,w21,w78,w67,w68,w167],0x101f3a01d502bf2ab1b02bf19800019c6f01f2ab01d2bf02bf5c0186f01e6f01e6f01e6f00719c0391c021904e19c02f19c0219c0119c018d1f011d02bf5c0011802f2a042b50381c2ab03192bf04c3ee03f2c19c03f3d07403119c),
([w0,w1,w2,w3,w21,w67,w68,w181,w167],0x1057d603b3a00485002bf2ab1b01ee54aa07d4903c2a903e7d0181ee01e1ee01e3c01e3e0072b5027d60393b024802f7a2fb02182fb011ee011ee018d2d012e0011802f2a047d037d0387d037d03f7d03f3d074037d),
([w0,w1,w138,w2,w3,w67,w68,w167],0x1063a04b1d04b2e0650494f04b2e067063904b19062062b07e1c04b1904928062061061a04b1d061062f02c02c4c02c4c04b1902c302c5d002c3),
([w0,w1,w2,w3,w67,w98,w68,w76,w167],0x102b5619803b3a001cc2b2cc01cc1cf1b01cc4d01d501cc1d01cc1d001bc49004901cc4901e49072b50265d0393b02f1cc2cc021d1cc024f014901a4901a2d0049011bc02f2a041cc03f1cc0381cc031cc031cc03f1cc074031a1cc),
([w0,w1,w212,w2,w3,w67,w68,w167],0x104d1f06504d2d06504d2d0494f06704d1c062062062b04d1c07e1904928063906104d1f061a061062f04a04a4c04d1c04a4c04a3804a5d004a38),
([w0,w1,w2,w3,w67,w105,w68,w172,w167],0x102eb2b2cb01f3a002ea602eb2ea1b02eb1f048502eb4b02eb1f001bc4902eb4901e490049072b502f2eb2cb0391f2eb022ea60248024f018d49004901a4901a2e018d1bc02f1df042ea032ea0382ea06e2ea032ea03f2ea074031a2ea),
([w0,w1,w213,w2,w3,w67,w68,w167],0x106189061890192d2f81c1b061980494f0494f0670639062062062b01c2d2f84d4be0192e19b4b4be04928067061061a061a061062f0629062b04c19b1c2f803dd19b192e0492806700629),
([w0,w173,w1,w2,w3,w78,w67,w68,w167],0x101f28d01d1e801e828d1b01e8198000186f01e6f01e6f01e6f07780391c021904e780228017801a1f01a1d01a78011802f78001f28d01d1e801e81ff1b0186f07780042b1890381c28d03191e804c1e81b03f3d074029304c1ff1b),
([w0,w173,w1,w2,w3,w67,w68,w181,w167],0x1038d603b38d004819b001e828d1b0181ee01e1ee01e3c01e3e077a027a0393b02480228011fe01a1fe01a2d01a2e011802f7a001fe5e01fe6801fe5e0181ee077a00419b0319b03819b0319b03f3d074029304c19b),
([w0,w1,w214,w3,w67,w68,w167],0x1063a0650192d1c2e1b065019d4f019d4f06706390620620610618d061061062f061980381c2d1b03192e1b019d28067065c),
([w0,w1,w2,w3,w78,w67,w68,w167,w174],0x1001f2d901f3a01d29a01d5029a2d91b029a5c029a1980001829f01829f01e29f01e29f01e29f019c21b0719c0391c021904e19c022800178018d1f011d029a5c011802f2a032c19c0452ca0381c2d9031929a04c29a1b03f3d07403119c),
([w0,w1,w2,w3,w67,w68,w181,w167,w174],0x10038a6057a02d38a03b3a002e19f04850029a2d91b0187a4aa01857a01e38a4901e3c01e3e07a21b077a027a0393b024802280011fe017a018d2d012e011802f2a0319f0419f0319f03819f0319f03f3d0740319f),
([w0,w1,w2,w56,w3,w67,w68,w167],0x1063a0650192d2881c1fa0650494f0494f062b03b2884d3ac048794b1fa049280670639062062067061061a061a0610629062f062b018e791c2880479192e0492800670629),
([w0,w1,w2,w3,w67,w68,w215],0x1063a0650192d1c2e1b0650494f0494f0670639062062061061a061a061062f062b0381c2d1b03192e1b049280670629),
([w0,w1,w24,w2,w3,w78,w67,w68,w167],0x101f3a01d50792881b039b2b000186f01e6f01e6f01e6f0719c0391c021904e19c0228019c2ca1b019c68019c5e019c1881b000119c01a1f01a1d01a19c011802f2a0119c042b50381c79031928804c1fa03f3d074041fa0293),
([w0,w1,w24,w2,w3,w67,w68,w181,w167],0x1057a03b3a0048500792881b0181ee01e1ee01e3c01e3e077a027a0393b0248022807a2b1b079603b2880487900017a01a7a01a2d01a2e011802f2a017a0479037903879037903f3d07404790293),
([w0,w62,w2,w3,w67,w68,w167],0x1063a0650192d1c2e1b0650494f0494f0622b0639062062061061a061a061062a062b0381c2d1b03192e1b04928062f0629),
([w0,w1,w2,w3,w216,w67,w68],0x10192d1c2e1b063a06505f4f05f4f06506390620622b062061a061a061061062a0381c2d1b03192e1b062b05f280670629),
([w0,w1,w2,w3,w25,w78,w67,w68,w167],0x101f3a01d501ed29b1b01ed199000781ff1b01c29b0191ed01ed5d01dc539b029b4f1dc01ed4f1dc01ed4f1dc007820391c021901ed5d00228017801a1f01a1d01a78078291b017802a78042b50381c29b03191ed04c1ed49e03f2c7803f284f042780293),
([w0,w1,w2,w3,w25,w67,w68,w181,w167],0x1052c8603b3a00485001ed29b1b02fb7a1b02c82fb7e02c84d2fb07b4b2fb02852b3ad02c84903c2c803e7b002fb2022fb0393b024800228012fb01a2fb01a2d01a2e02fb291b012fb02a2fb047b037b0387b037b03f7b03f7b047b0293),
([w0,w1,w2,w217,w3,w67,w68,w167],0x1063a04b1d04b2e06507e2d04b2e062b07e1c04b1904f491fa3c81b067063904b1906202c061061a04b1d0610629062f02c402c19a04b1902c4002c402c5c),
([w0,w1,w2,w3,w218,w67,w68,w167],0x1063a04b1d04b2e06507e2d05f06505f4f04b2e0067063904b19062062061061a04b1d061a061062f062b07e1c04b1903f7b1ba1b05f31b0670629),
([w0,w1,w2,w219,w3,w67,w68,w167],0x104d1f06504d2d06504d2d07e2e062b04d1c07e1904f491fa3c91b06704d1c06206204a06104d1f061a0610629062f04a18e04d1c04a19a04a18e004a18e04a5c),
([w0,w1,w2,w3,w220,w67,w68,w167],0x104d1f06504d2d06505f07e2e06504d2d05f4f006704d1c06206206206104d1f061a061a061062f062b04d1c07e1903f2c1cf1ba1b05f31b0670629),
([w0,w1,w2,w221,w3,w67,w68,w167],0x1063a0650192d1ea1c1fa06501e3c1ea3fe01e3e18b3fe062b03b1ea4d3ac04818b4b1fa03d3ac491b0670639062062067061061a061a0610629062f062b018e18b1c1ea0418b192e02fd3d18b3ac00670629),
([w0,w1,w2,w3,w222,w67,w68,w167],0x1063a0650192d1c2e1b05f01c2d1ba4d680192e38c4b5e06505f2d1b05f2e1b00670639062019d062061061a061a061061062a061990383bf1c2d0349b192e03f2c1ba4cf1b05f31b0670629),
([w0,w1,w2,w222,w67,w68,w167],0x1063a0650192d1c2e1b06501e1c2d1b01e192e1b0670639062062061061a061a061062a061990381c2d1b03192e1b03f3d1b0670629),
([w0,w1,w176,w2,w3,w67,w105,w68,w167],0x101f3a018b6018b1c29e0485018b1c38e001bc5f01e3c005f05f0391c022cb0248024f003b2eb2cb018b604818b02cb5f1b0012cb01a1f01a2cb01a2e011bc02a2cb012cb0418b03818b06e18b0318b03f18b0740418b0293),
([w0,w1,w176,w2,w3,w67,w68,w76,w167],0x101ea603b3a001d501ea191fd01ea1938e01bc5f005f01e3e05f022cc0393b0219024f001ea603b1ea0481cc2cc02cc5f1b0012cc01a2cc01a2d01a1d011bc02a2cc012cc041ea03f1ea0381ea031ea03f1ea074041ea0293),
([w0,w1,w176,w2,w3,w78,w67,w68,w167],0x101f3a01d501fd29e1b01fd1980001851ff01e1c38e01e1938e01e1fd1ba07780391c021904e19c02280029e681ff01fd5e1ff01fd1ff1b01ff1b00119c01a1f01a1d01a19c011802a19c0119c04539b0381c29e03191fd04c1fa03f3d074041fa0293),
([w0,w1,w176,w2,w3,w67,w68,w181,w167],0x1057a03b3a00485001fd29e1b01857a01e18b5f01e3c01e3e077a027a0393b024802280018b603b1ea04818b07a1b0017a01a7a01a2d01a2e011802a7a017a0418b0318b03818b0318b03f3d0740418b0293),
([w0,w223,w2,w3,w67,w68,w167],0x106189061890192d1c2e1b061980494f0494f067064e064e065d061061a061a061062f062b0381c2d1b03192e1b049280670629),
([w0,w1,w2,w3,w78,w67,w68,w167,w177],0x1001c2ac01f2ac01928f01d28f028f2ac1b028f5d028f198000281dc0181dc01e1dc01e1dc01e1dc0077804e1c04e1904e780281dc078291b017801a1f01a1d01a78011802f2a042c78042b1890381c2ac031928f04c1fa03f3d0740293),
([w0,w1,w2,w3,w67,w68,w181,w167,w177],0x1002c9602c9603b2c903b2c900481ab0481ab0028f2ac1b0287a2fb0182b3ad01e2c95f01e3c01e3e0077a04e7a04e3b04e4802872fb07a291b017a01a7a01a2d01a2e011802f2a041ab041ab031ab0381ab031ab03f3d0740293),
([w0,w1,w2,w3,w155,w67,w68,w167],0x1019d2b04b1d04b3e019d507e1c04b19049180491e04b3e02c05f205f204b1905f20492804910491a04b1d0492904910492902c402c1c7e04b19002c302c402c3),
([w0,w1,w2,w3,w67,w105,w68,w76,w167],0x102eb2b2cb03b3a001cc2b2cc07e02eb7e048502eb4b02eb1cc1b001bc4900490049075f025f0393b025f0248024f014901a4901a2d01a4901a2e011bc02f2a041cc03f1cc0381cc06e1cc031cc03f1cc0740293),
([w0,w1,w2,w3,w78,w105,w68,w167],0x107e1f05e1905e1904b480001bc6f529f07e4f1b004b2e071dc538e07e1c05e1904b48024f1dc016f529f07e1f05e1904b2e011bc6f02f2a6f1dc02c402c3805e4a04b4c2c02c302c402c3),
([w0,w1,w2,w3,w224,w67,w68,w167],0x104d1f019d2b04d3c019d504d1c07e190491804d3c0491e04a05f204d1c05f205f204928049104d1f0491a0492904910492904a18e04d1c04a197e004a3804a18e04a38),
([w0,w1,w2,w3,w78,w67,w76,w167],0x10681c07e1d0681c04d3b0001bc6f529f007e4f1b04d2d071dc538e0681c07e1904d3b024f1dc016f529f0681c07e1d04d2d011bc6f02f2a6f1dc04a40682c04a304d4c4a04a304a404a3),
([w0,w1,w2,w3,w225,w67,w68,w167],0x106189061890192d1ae1c1fa062b03b1ae4d3ac048594b1fa0618490494f0494f049280670639062067062061061a061a0629061062f062b018e591c1ae0459192e0049280670629),
([w0,w1,w3,w226,w67,w68,w167],0x106189061890192d1c2e1b06706390620618490494f0494f062061061a061a062f061062b0381c2d1b03192e1b067049280629),
([w0,w1,w2,w179,w3,w78,w67,w68,w167],0x101f1cf01d1880591ae1b01ff189000186f06f4f06f4f06f4f001ff6801ff5e01ff1881b0071dc0391c021904e1dc022801ff781b016f01a1f01a1d01a6f0118016f02f2a042b1890381c5903191ae04c591b03f284f041fa0740293),
([w0,w1,w2,w179,w3,w67,w68,w181,w167],0x1059603b1ae00485900591ae1b0181ee0594903c1ae03e590059603b1ae048590077a027a0393b0248022807a21b017a01a7a01a2d01a2e0118017a02f2a0459035903859035903f5904590740293),
([w0,w1,w2,w3,w78,w67,w68,w167,w180],0x1001f2af01f3a01d29901d502992af1b029919802991980000186f01e29f01e29f01e29f0239b0739b0391c021904e39b0239b012ca012ca01a1f01a1d01a2ca011802f2a03f2c2ca0452ca0381c2af031929904c2991b03f3d0740293),
([w0,w1,w2,w3,w67,w68,w181,w167,w180],0x1002de3ad7e053ad02de4d3ad03b3a0018c4b3ad0485002992af1b00181ee01e2de4901e3c01e3e023ad073ad023ad0393b0248023ad011fe4aa0151ee01a2de601a2d01a2e011802f2a03f18c0418c0318c03818c0318c03f3d0740293),
([w0,w1,w2,w3,w67,w227,w68,w167],0x104d1f02b51fa619802c04b1d04b2c04a0182b51b04d4a03d3ee491b04b2c071fa2b504d1c071fa65d04b19022849e012b51b04d1f0293db65c04b1d01183ee02f2a3db02c4c04d1c004b1902c281b02c19a02c4c),
([w0,w1,w2,w3,w67,w228,w68,w167],0x104d1f02b529f618804d2d04b1d04b2e04b2e01bc6f529f04d2d004b2e071dc51ba04d1c021dc618804b19024f1dc016f529f04d1f01a6f5c1ba04b1d011bc6f02f2a6f1dc041cc2b29f04d1c03f1cc1ba1b04b1903f1cc1ba1b0741cc1dc02931ba),
([w0,w1,w2,w3,w78,w181,w167],0x105e1904b3b00182b51b05e1904b2d072b51b05e1904b3b02281b012b51b05e1904b2d01181b02f2a1b02c405e7e04b4c2c02c302c402c3),
([w0,w1,w2,w3,w67,w229,w68,w167],0x1063a02c07e1c04b1d04b2e04b1906507e2d01bc491fa3ca1b04b2e067063906704b19062061061a062904b1d061062f02c402c4c004b1902c402c402c4c),
([w0,w1,w2,w3,w67,w230,w68,w167],0x1063a06507e2d04b1d04b2e019d065019d1bc004b2e067063906204b19062061061a06104b1d061062f062b07e1c03f18c1ba1b04b19019d31b0670629),
([w0,w1,w2,w3,w67,w68,w231,w167],0x104a04d1f04d1c06507e1904d2d06501bc491fa3cb1b04d2d07e2e06706704d1c062062061062904d1f061a061062f04a18e004d1c04a4c04a18e04a18e04a4c),
([w0,w1,w2,w3,w67,w68,w232,w167],0x106504d1f019d06507e2e04d2d065004d2d019d1bc06706204d1c06206206106104d1f061a061062f062b03f2c1cf1ba1b04d1c07e19019d31b0670629)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D8 : List StD := ([
([w0,w1,w2,w13,w218,w67,w68,w167],0x101f3a01d501be2e0182b50282d1c4a05f04f2b18919903c4f7e03e1be01be071db0391c021907b024f011db01a1f01a1d01a180291db02f2a047b0387b037b03f3d00740293),
([w0,w1,w2,w3,w233,w67,w68,w167],0x101f3a01d501be2e02b61981e901c4d683b903c80183c803c284f03e1be0071db0391c021907b0228011db01a1f01a1d0291db011802f2a047b0387b037b003f3d0740293),
([w0,w1,w2,w13,w220,w67,w68,w167],0x101f3a01d501ec2d0182b505f03b92e01e92b03c1ec03e3b901ec071e90391c02190228024f011e901a1f01a1d01a180291e902f2a042b50381c2d03192e03f3d00740293),
([w0,w1,w2,w3,w234,w67,w68,w167],0x101f3a01d501ec2d01e92b03c903b9190183c903c1ec03e3b90071e90391c0219021e90228011e901a1f01a1d0291e9011802f2a042b50381c2d03192e003f3d0740293),
([w0,w1,w2,w13,w222,w67,w68,w167],0x101f3a01d50192d1c2e05f0282d1c4a0282e192c02be503c2bc38803e28a2dc02be071e90391c0219019d021e9011e901a1f01a1d01180291e902a1e904519d0381c2d03192e03f3d00740293),
([w0,w1,w2,w3,w235,w67,w68,w167],0x101f3a01d50192d1c2e03fe01ba1c4d01ba4b190183fe03c282e903e281af0071e90391c0219021e90228011e901a1f01a1d0291e9011802f2a042b50381c2d03192e003f3d0740293),
([w1,w2,w3,w13,w67,w227,w68,w167],0x101f3a042b502c01d501be2c04a04c2b18904c1c1ec01be019a191be0182b501ec4a03f3d01be2c0072b50391c07402190219a0228012b501a1f029301a1d0294c011802f2a),
([w0,w1,w2,w13,w67,w228,w68,w167],0x101f3a0182b501cc01d501be2e01be2e01bc2b18901e3c01be01e3e072b50391c02280219024f012b501a1f01a1801a1d0291bc02f2a041cc0381cc03f3d031cc00740293),
([w0,w1,w2,w3,w67,w236,w68,w167],0x101f3a01ba2b601cc01d501be2e01be190182b501e3c001e3e072b50391c0265d02190228012b501a1f02965c01a1d011802f2a041cc0381cc0031cc03f3d0740293),
([w0,w1,w2,w13,w67,w230,w68,w167],0x101f3a018c03b92d01d501be2e019d01bc2b2be01e3c01be01e3e071e90391c02280219021e9011e901a1f011801a1d0291bc02f2a0418c03818c03f3d0318c00740293),
([w0,w1,w2,w3,w67,w237,w68,w167],0x101f3a018c03b91c01d501be2e03ca0183ca01e3c001e3e071e90391c021e902190228011e901a1f0291e901a1d011802f2a0418c03818c00318c03f3d0740293),
([w0,w1,w2,w13,w67,w68,w232,w167],0x10182b501f3a019d01d503b92e01ec2d01bc2b2be01ec01e3c01e3e071e902280391c0219021e9011e9011801a1f01a1d0291bc02f2a042b503f3d0381c2d03192e00740293),
([w0,w1,w2,w3,w67,w68,w238,w167],0x102be2b01f3a03cb01d503b91901ec2d0183cb001e3c01e3e071e9021e90391c02190228011e90291e901a1f01a1d011802f2a042b500381c2d03192e03f3d0740293),
([w0,w20,w1,w2,w118,w67,w68,w167],0x101f3a048506918801818803c2a806c071c90391c02480228016c01a1f01a2e011802f1c906c528e02d2a802e690021c90046903869036906c07402930369),
([w0,w1,w2,w118,w21,w67,w68,w167],0x101f3a048502bf2e06c528e01f2a903e2bf0182b501e3c06c02bf072b50391c024802f6c1c902185d016c018d1f012e0011802f2a047d0387d037d03f7d06c074037d),
([w0,w1,w24,w2,w118,w67,w68,w167],0x101f3a048507918801818801e3c06c071c90391c0248022806c28e1b03b2880487900016c01a1f01a2e011802f2a016c047903879037906c07404790293),
([w0,w1,w2,w118,w25,w67,w68,w167],0x101f3a048501ed2e01c938f1b01c4a7e01ed2e02852b19903c284f01c901ed01c920391c024800228012b501a1f01a2e01c96c1b01285c02a26c047b0387b037b03f7b01c9047b0293),
([w0,w1,w2,w179,w118,w67,w68,w167],0x101f1ae0485905918801818803c1ae06c003b1ae048590071c90391c02480228038f1c91b016c01a1f01a2e0118016c02f2a045903859035906c04590740293),
([w0,w1,w2,w118,w67,w68,w167,w180],0x1001f4a7e01f3a02992e048502992e0299018518801e3c028e021c97f0751c90391c024802185f016c28e0156c01a1f01a2e011802f2a03f18c0418c03818c0318c028e0740293),
([w0,w16,w1,w2,w118,w67,w68,w167],0x101f3a048501cd2e0182b501e3c06c07f2b501c1ca0481cd0282f2ec07f2b501f1df02e2a0182a7f02f2a07f2b1b01ca1c01cd5a07f3bc1b00045a0385a035a06c045a035a05a7f1b),
([w0,w1,w2,w17,w118,w67,w68,w167],0x101f3a048502aa2e0182b501e3c01c907f2b1b01c3cc02e2aa0287f2ec077f0391c024802280017f01a1f01a2e0118002f2a041bd0381bd031bd01c9031bd0740293),
([w0,w239,w1,w2,w118,w67,w68,w167],0x101f3a048506918801818803c2a806c077f0391c02480228017f01a1f01a2e011802f7f07f2b502d2a802e690027f0046903869036906c07402930369),
([w0,w1,w2,w118,w240,w67,w68,w167],0x101f3a048502bf2e02b538f28e01f2a903e2bf0182b501e3c01e3e0072b50391c024802f7f2ec02182ec012b5018d1f012e0011802f2a047d0387d037d06e7d06e3d074037d),
([w0,w173,w1,w2,w118,w67,w68,w167],0x101f2f80481e801e82e0182b3de01e3c06c077f0391c02480228017f01a1f01a2e011802f7f001f2f801e819b0183bc077f00419b03819b0319b06c074029303dd19b),
([w0,w1,w2,w118,w67,w68,w167,w174],0x1001f3ba01f3a02e29a0485029a2e0187f3de01857f01e3c028e07f21b077f0391c024802280017f018d1f012e011802f2a0319f0419f03819f0319f028e0740319f),
([w0,w1,w241,w2,w118,w67,w68,w167],0x101f3a048507918801818801e3c01e3e077f0391c0248022807f2b1b03b2880487900017f01a1f01a2e011802f2a017f047903879037906e3d07404790293),
([w0,w1,w2,w118,w242,w67,w68,w167],0x101f3a048501ed2e02ec38f1b01c4a7e01ed2e02852b3ff03c284f01c9002ec20391c024800228012ec01a1f01a2e02ec291b012ec02a2ec047b0387b037b06e7b01c9047b0293),
([w0,w1,w176,w2,w118,w67,w68,w167],0x101f3a048501fd2e018538f01e3c01e3e077f0391c02480228003b1ea0481fd038f38c1b0017f01a1f01a2e011802a7f017f0418b03818b0318b06e3d0740418b0293),
([w0,w1,w2,w118,w67,w68,w167,w177],0x1001c4a7f01f2b18904828f04828f028f2e0287f2ec0182b3de01e3c01c90077f04e1c04e4802872ec07f291b017f01a1f01a2e011802f2a041ab041ab0381ab031ab01c90740293),
([w0,w1,w2,w243,w118,w67,w68,w167],0x101f1ae0485905918801818803c1ae03e59003b1ae048590077f0391c02480228038f7f1b017f01a1f01a2e0118017f02f2a045903859035906e5904590740293),
([w0,w1,w2,w118,w67,w68,w167,w244],0x1001f4a7e01f3a02992e048502992e001818801e3c028e023ff073ff0391c0248023ff013de013de01a1f01a2e011802f2a06e18c0418c03818c0318c028e0740293),
([w0,w16,w1,w2,w3,w67,w196,w167],0x101f3a048501cd2e01828b01e3c01e3e01ac2b501c3ab0481cd02828b02ce2a01f1df02e2a01828b02f2a02ce1ac1b02ce6802ce2c02ce28b1b00045a0385a035a06e3d045a035a05a2ce1b),
([w0,w1,w2,w17,w3,w67,w196,w167],0x101f3a048502aa2e0182b501e3c01e3e01ac2b1b01c38902e2aa0281ac39c071ac0391c024802280011ac01a1f01a2e0118002f2a041bd0381bd031bd06e3d031bd0740293),
([w0,w20,w1,w2,w3,w67,w196,w167],0x101f3a048502f91c01828b03c2f903e69071ac0391c02480228012ce01a1f01a2e011802f1ac02ce51ac02d2f902e690021ac0046903869036906e6907402930369),
([w0,w1,w2,w3,w21,w67,w196,w167],0x101f3a048502bf2e028b549801f2a903e2bf01828b01e3c01e3e0072b50391c024802f1ac39c021839c0128b018d1f012e0011802f2a047d0387d037d04c7d06e3d074037d),
([w0,w173,w1,w2,w3,w67,w196,w167],0x101f38d0481e801e82e01828b01e3c01e3e071ac0391c02480228012ce01a1f01a2e011802f1ac001f38d02ce2c01828b071ac00419b03819b0319b06e3d074029304c19b),
([w0,w1,w2,w3,w67,w196,w167,w174],0x1001f38a01f3a02e29a0485029a2e0181ac49801851ac01e3c01e3e01ac21b071ac0391c024802280012ce018d1f012e011802f2a0319f0419f03819f0319f06e3d0740319f),
([w0,w1,w24,w2,w3,w67,w196,w167],0x101f3a048507918801828b01e3c01e3e071ac0391c0248022801ac2b1b03b2880487900011ac01a1f01a2e011802f2a011ac047903879037906e3d07404790293),
([w0,w1,w2,w3,w25,w67,w196,w167],0x101f3a048501ed2e039c1ac1b01c2c801ed2e02852b3eb03c2c803e1ed0039c20391c0248002280139c01a1f01a2e039c291b0139c02a39c047b0387b037b06e7b06e7b047b0293),
([w0,w1,w176,w2,w3,w67,w196,w167],0x101f3a048501fd2e01851ac01e3c01e3e071ac0391c02480228003b1ea0481fd01ac38c1b0011ac01a1f01a2e011802a1ac011ac0418b03818b0318b06e3d0740418b0293),
([w0,w1,w2,w3,w67,w196,w167,w177],0x1001c2c901f2c904828f04828f028f2e0281ac39c0182b3eb01e3c01e3e0071ac04e1c04e48028739c01ac291b011ac01a1f01a2e011802f2a041ab041ab0381ab031ab06e3d0740293),
([w0,w1,w2,w179,w3,w67,w196,w167],0x101f1ae0485905918801828b03c1ae03e59003b1ae048590071ac0391c0248022801ac21b011ac01a1f01a2e0118011ac02f2a045903859035906e5904590740293),
([w0,w1,w2,w3,w67,w196,w167,w180],0x1001f2de01f3a02992e048502992e001828b01e3c01e3e023eb073eb0391c0248023eb012ce49801528b01a1f01a2e011802f2a04c18c0418c03818c0318c06e3d0740293),
([w0,w1,w245,w2,w3,w67,w68,w167],0x101f3a048501cd2e0186c01e3c01e3e0582b501c1ca0481cd0286c0583af01ca1c05806c3ae1b01cd0582b501f1df02e2a0186c02f2a01cd045a0385a035a06e3d045a058035a),
([w69,w1,w122,w2,w3,w67,w68,w167],0x101f3a048505a1c1ca0186c01e3c01e3e075801c1ca0485a0286c042b50381c2d032e5a06e3d05a05829501f1df02e2a0186c02f2a05a05a19805a1ca1b005a6c1b05a5d005a5c),
([w69,w0,w1,w2,w207,w67,w68,w167],0x101f3a048502db2e0186c01e3c01e3e05822b0391c02480286c0158018d1f012e0186c02f2a041bb0381bb031bb06e3d0422f0313cd02db19802db4991b006c2db1b0582fa0585c3cd0),
([w69,w0,w1,w2,w3,w67,w68,w210],0x101f3a048502e82e0186c01e3c01e3e0587504e1c04e480286c05812b018d1f012e011802f2a041ce0381ce031ce06e3d0740313cd02e819802e849a1b006c2e81b0582fa0583cd0),
([w69,w0,w1,w2,w211,w3,w67,w68],0x102fc2e01e3c01e3e01f3a04850181c90391c02480228075801a1f01a2e0118015802f2a0381de031de06e3d042b5074029302fc3e81b002fc1c91b0582fc1b0582fa0583cd0),
([w0,w1,w246,w2,w3,w67,w68,w167],0x101f3a04850691880186c03c2a803e6907580391c02480228058502d2a80580690258015801a1f01a2e011802f58069046903869036903f690740580293),
([w0,w1,w247,w2,w3,w67,w68,w167],0x101f2f801d1e801e82e0186c01e3c01e3e07580391c0248022801e801f2f80580186c0758015801a1f01a1d011802f5801e80419b03819b0319b06e3d0740580293),
([w69,w0,w1,w214,w3,w67,w68,w167],0x101f3a048502cd2e01828e01e3c01e3e07580393b024802580158018d1f012e011802f2a041b90381b9031b906e3d0740313cd02cd19802cd3e91b002cd28e1b0582cd1b0583cd0),
([w0,w1,w2,w248,w3,w67,w68,w167],0x101f3a04850791880186c01e3c01e3e0583af03b28805807907580391c02480228079015801a1f01a2e0118015802f2a047903879037902fd3d0580740293),
([w69,w0,w1,w2,w3,w67,w68,w215],0x101f3a048501b81880186c01e3c01e3e07580391c02480228015801a1f01a2e011802f2a041b80381b8031b806e3d07402930583af01883d81b006c1881b0581c90583cd0),
([w69,w0,w62,w2,w3,w67,w68,w167],0x101f3a048502982e0186c03c284f03e29805822b0391c02480228015801a2d01a2e015802a580418f03818f0318f06e284f0422f0293029819802983a81b002986c1b02985d0582981b0),
([w69,w0,w1,w2,w3,w216,w67,w68],0x102ae2e03b3a048503c284f03e2ae05850391c024805822b022801a1f01a2e0158011802a580381aa031aa042b506e284f074029302ae3a91b002ae581b01c92ae1b0582fa0582894ad0),
([w0,w1,w2,w249,w3,w67,w68,w167],0x101f3a048501fd2e01855801e3c01e3e01fd03b1ea058038c281b07580391c0248022801fd015801a1f01a2e0118015802a580418b03818b0318b02fd3d0580740293),
([w69,w0,w1,w2,w222,w67,w68,w167],0x101f3a0485028a2e01855801e1c2d01e2e28a07580391c02480228015801a1f01a2e011802a58041af0381af031af06e3d0740293028a199028a3881b0028a38c1b028a5f028a5c0),
([w69,w0,w223,w2,w3,w67,w68,w167],0x101f2b1890482b802b82e0186c01e3c01e3e075804e1c04e480286c015801a1f01a58011802f2a041cb0381cb031cb06e3d0740293dd02b819802b83aa1b002b86c1b02b85d0582b81b0),
([w0,w1,w2,w3,w250,w67,w68,w167],0x101f1ae0485905918805903b1ae0580186c03c1ae03e5905907580391c02480581c90228015801a1f01a2e0158011802f2a045903859035905802fd590740293),
([w69,w0,w1,w3,w226,w67,w68,w167],0x101f2b1890487c07c18807580391c02480186c03c284f03e7c0228015801a1f01a2e02f580118047c0387c037c07406e284f029305828e01882b91b00582fa06c1881b0584ad0),
([w1,w122,w2,w3,w67,w94,w68,w167],0x101f3a056a05a1f81b01d505a1900181bf01e3c03d1bf01e1bf076a01c71fc076a0195a0281bf042b504c1c2d01ef033ae03f3d05a01ef2a01f1df0291ef01d2a0181bf02f2a05a),
([w0,w1,w2,w207,w67,w94,w68,w167],0x101f3a056a01bb2ed1b01d501bb1900181bf01e3c03d1bf01e1bf06a22b0391c026a02190281bf011ef018d1f011ef011d0181bf02f2a041bb04c1bb0031bb03f3d041bb031bb),
([w0,w1,w2,w3,w67,w94,w68,w210],0x101f3a056a01ce2fe1b01d501ce1900181bf01e3c03d1bf01e1bf06a7504e1c076a04e190281bf01ef1018d1f011ef011d011802f2a041ce04c1ce0031ce03f3d074031ce),
([w0,w16,w1,w2,w3,w67,w198,w167],0x101f1fb01d501fb2d0181d901e3c01e1d901a82b501c1fb0195a0281d902ba2a01f1fb01d2a0181d902f2a02ba1a81b02ba1fb1b02ba5e02ba1d91b00045a04c5a035a03f3d045a035a05a2ba1b),
([w0,w1,w2,w211,w3,w67,w94,w68],0x101de2ff1b01de19001e3c03d3c801e3c801f3a056a01d50183c80391c026a02190228076a01a1f0296a01a1d0118016a02f2a04c1de0031de03f3d041de0740293),
([w0,w1,w2,w17,w3,w67,w198,w167],0x101f2df01d502df2d0182b501e3c01e191bd01a82b1b01c2df0191bd0281a839d071a804e1c021902280011a801a1f01a1d0118002f2a041bd04c1bd031bd03f3d031bd0740293),
([w0,w20,w1,w2,w3,w67,w198,w167],0x101f1cf01d5069190181d903c1cf06919071a804e1c02190228012ba01a1f01a1d011802f1a802ba51a802d1cf02ba5e0021a80046904c69036903f6907402930369),
([w0,w1,w2,w3,w21,w67,w198,w167],0x101f2ab01d502ab2d01d953f901f2ab01d7d0181d901e3c01e1d90072b504e1c021902f1a839d021839d011d901f2ab011d0011802f2a047d04c7d037d03f7d03f3d074037d),
([w0,w173,w1,w2,w3,w67,w198,w167],0x101f28d01d19b028d2d0181d901e3c01e1d9071a804e1c02190228012ba01a1f01a1d011802f1a8001f28d01d19b0181d9071a800419b04c19b0319b03f3d074029304c19b),
([w0,w1,w214,w3,w67,w94,w68,w167],0x101f3a056a01b92ee1b01d501b91900183ca01e3c03d3ca01e3ca076a0393b026a026a026a016a018d1f016a011d011802f2a041b904c1b90031b903f3d074031b9),
([w0,w1,w2,w3,w67,w198,w167,w174],0x1001f2d901f2d901d19f01d502d92d0181a83f901851a801e3c01e1919f01a821b071a804e1c021902280012ba01f2d9011d011802f2a0319f0419f04c19f0319f03f3d0740319f),
([w0,w1,w2,w3,w67,w94,w68,w215],0x101f3a056a01b81cf1b01d501b81900181bf01e3c03d1bf01e1bf076a0391c026a02190228016a01a1f0296a01a1d011802f2a041b804c1b80031b803f3d0740293),
([w0,w1,w24,w2,w3,w67,w198,w167],0x101f1cf01d5079190181d901e3c01e1d9071a804e1c0219022801a82b1b03b1cf0791900011a801a1f01a1d011802f2a011a8047904c79037903f3d07404790293),
([w0,w62,w2,w3,w67,w94,w68,w167],0x101f3a056a018f2bb1b01d5018f1900181bf03c284f018f49018f1906a22b0391c026a02190228011ef01a2d0291ef01a1ef011ef02a1ef0418f04c18f00318f03f18f0418f0293),
([w0,w1,w2,w3,w251,w67,w68,w167],0x101f3a01d507b1905619801c4d6802da03c83d01e3c01e3c807b072da0391c021907b0228012da01a1f01a1d0292da012da02a2da047b04c7b037b02da03f3d0740293),
([w0,w1,w2,w3,w216,w67,w94,w68],0x101aa2cf1b01aa19003b3a056a056a03c284f01aa5f01aa1906a50391c026a021906a22b022801a1f0296a01a1d016a011802a6a04c1aa0031aa041aa03f1aa0740293),
([w0,w1,w2,w3,w25,w67,w198,w167],0x101f29b01d5029b2d039d1a81b01c29b0197b02852b3ec03c29b07b190039d201c29b0219002280139d01a1f01a1d039d291b0139d02a39d047b04c7b037b03f7b03f7b047b0293),
([w0,w1,w2,w222,w67,w94,w68,w167],0x101f3a056a02dc2bc1b01d502dc19001856a01e1c2d03d38c01e192dc076a0391c026a02190228016a01a1f0296a01a1d011802a6a041af04c1af0031af03f3d0740293),
([w0,w1,w176,w2,w3,w67,w198,w167],0x101f29e01d5029e2d01851a801e3c01e1918b071a804e1c02190228003b29e018b1901a849b1b0011a801a1f01a1d011802a1a8011a80418b04c18b0318b03f3d0740418b0293),
([w0,w223,w2,w3,w67,w94,w68,w167],0x101f2b18901cb601cb2dd1b01d1cb01cb1900181bf01e3c03d1bf01e1bf076a04e1c076a04e190281bf011ef01a1f0291ef01a1d011802f2a041cb04c1cb0031cb03f3d0740294c),
([w0,w1,w2,w3,w67,w198,w167,w177],0x1001c2ac01f2ac0191ab01d1ab02ac2d0281a839d0182b3ec01e3c01e191ab0071a804e1c04e19028739d01a8291b011a801a1f01a1d011802f2a041ab041ab04c1ab031ab03f3d0740293),
([w0,w1,w3,w226,w67,w94,w68,w167],0x101f2b18907c607c1cf1b01d7c07c190076a0391c026a02190181bf03c284f07c4907c190228016a01a1f0296a01a1d02f6a0118047c04c7c0037c07403f7c0293),
([w0,w1,w2,w179,w3,w67,w198,w167],0x101f1cf01d59059190181d903c1cf05919003b1cf059190071a804e1c0219022801a821b011a801a1f01a1d0118011a802f2a045904c59035903f5904590740293),
([w0,w1,w2,w3,w67,w198,w167,w180],0x1001f2af01f2af01d18c01d502af2d00181d901e3c01e1918c023ec073ec04e1c0219023ec012ba3f90151d901a1f01a1d011802f2a03f18c0418c04c18c0318c03f3d0740293),
([w0,w1,w2,w3,w67,w252,w68,w167],0x101f3a018c01f4d6801d5018c1904ae0183ca01e3c018c01e3ca073990391c023990219023990154ae01a1f0165c01a1d011802f2a0418c04c18c03990318c03f3d0740293),
([w0,w20,w1,w2,w201,w67,w68,w167],0x103b3a01d5069190181cf06d03e69071d80393b02190228016d01a2d01a1d011802f1d806d529c02d2a802e690021d80046903869036906d07402930369),
([w0,w1,w2,w201,w21,w67,w68,w167],0x103b3a01d502ab2d06d529c03c2ab01d7d0182b506d01e3e02ab072b50393b021902f6d1d802185d016d018d2d011d0011802f2a047d0387d037d03f7d06d074037d),
([w0,w1,w24,w2,w201,w67,w68,w167],0x103b3a01d5079190181cf06d01e3e071d80393b0219022806d29c1b03b2880487900016d01a2d01a1d011802f2a016d047903879037906d07404790293),
([w0,w1,w2,w201,w25,w67,w68,w167],0x103b3a01d5029b2d01d83981b029b2d0197b02852b19901d803e7b029b01d820393b021900228012b501a2d01a1d01d86d1b01285c02a26d047b0387b037b03f7b01d8047b0293),
([w0,w1,w2,w179,w201,w67,w68,w167],0x103b1ae01d59059190181cf06d03e59003b1ae048590071d80393b0219022803981d81b016d01a2d01a1d0118016d02f2a045903859035906d04590740293),
([w0,w1,w2,w201,w67,w68,w167,w180],0x1002af2d03b3a01d18c01d502af2d02af01851cf029c01e3e021d818a0751d80393b021902185f016d29c0156d01a2d01a1d011802f2a03f18c0418c03818c0318c029c0740293),
([w0,w16,w1,w2,w201,w67,w68,w167],0x103b3a01d501fb2d0182b506d01e3e018a2b503b1fb0195a0282f2ef018a2b502d1df01d2a0182a18a02f2a018a2b1b01fb1ca05a19018a1ba1b00045a0385a035a06d045a035a05a18a1b),
([w0,w1,w2,w17,w201,w67,w68,w167],0x103b3a01d502df2d0182b501d801e3e018a2b1b02d2df0191bd02818a2ef0718a0393b0219022800118a01a2d01a1d0118002f2a041bd0381bd031bd01d8031bd0740293),
([w0,w253,w1,w2,w201,w67,w68,w167],0x103b3a01d5069190181cf06d03e690718a0393b021902280118a01a2d01a1d011802f18a018a2b502d2a802e6900218a0046903869036906d07402930369),
([w0,w1,w2,w201,w254,w67,w68,w167],0x103b3a01d502ab2d02b539829c03c2ab01d7d0182b501e3c01e3e0072b50393b021902f18a2ef02182ef012b5018d2d011d0011802f2a047d0387d037d03f7d03f3d074037d),
([w0,w173,w1,w2,w201,w67,w68,w167],0x103b28d01d19b028d2d0182b3df06d01e3e0718a0393b021902280118a01a2d01a1d011802f18a0028d2f801d19b0181ba0718a00419b03819b0319b06d074029304c19b),
([w0,w1,w2,w201,w67,w68,w167,w174],0x1002d2d903b3a01d19f01d502d92d01818a3df018518a029c01e3e018a21b0718a0393b0219022800118a018d2d011d011802f2a0319f0419f03819f0319f029c0740319f),
([w0,w1,w255,w2,w201,w67,w68,w167],0x103b3a01d5079190181cf01e3c01e3e0718a0393b02190228018a2b1b03b28804879000118a01a2d01a1d011802f2a0118a047903879037903f3d07404790293),
([w0,w1,w2,w201,w256,w67,w68,w167],0x103b3a01d5029b2d02ef3981b029b2d0197b02852b48801d803e7b002ef20393b021900228012ef01a2d01a1d02ef291b012ef02a2ef047b0387b037b03f7b01d8047b0293),
([w0,w1,w176,w2,w201,w67,w68,w167],0x103b3a01d5029e2d018539801e3c01e3e0718a0393b02190228003b29e04818b03981ba1b00118a01a2d01a1d011802a18a0118a0418b03818b0318b03f3d0740418b0293),
([w0,w1,w2,w201,w67,w68,w167,w177],0x1003b2ac03b2ac0191ab01d1ab02ac2d02818a2ef0182b3df01d801e3e00718a04e3b04e1902872ef018a291b0118a01a2d01a1d011802f2a041ab041ab0381ab031ab01d80740293),
([w0,w1,w2,w257,w201,w67,w68,w167],0x103b1ae01d59059190181cf03c1ae03e59003b1ae0485900718a0393b02190228039818a1b0118a01a2d01a1d01180118a02f2a045903859035903f5904590740293),
([w0,w1,w2,w201,w67,w68,w167,w258],0x1002af2d03b3a01d18c01d502af2d00181cf029c01e3e02488074880393b021902488013df013df01a2d01a1d011802f2a03f18c0418c03818c0318c029c0740293),
([w0,w16,w1,w2,w3,w202,w68,w167],0x103b3a01d501fb2d01828c01e3c01e3e01ad2b503b1fb0195a02828c02d82a02d1df01d2a01828c02f2a02d81ad1b02d84a02d85e02d828c1b00045a0385a035a03f3d045a035a05a2d81b),
([w0,w1,w2,w17,w3,w202,w68,w167],0x103b3a01d502df2d0182b501e3c01e3e01ad2b1b02d2df0191bd0281ad39e071ad0393b021902280011ad01a2d01a1d0118002f2a041bd0381bd031bd03f3d031bd0740293),
([w0,w20,w1,w2,w3,w202,w68,w167],0x103b3a01d50691901828c03c2a803e69071ad0393b02190228012d801a2d01a1d011802f1ad02d851ad02d2a802e690021ad0046903869036903f6907402930369),
([w0,w1,w2,w3,w21,w202,w68,w167],0x103b3a01d502ab2d028c549c03c2ab01d7d01828c01e3c01e3e0072b50393b021902f1ad39e021839e0128c018d2d011d0011802f2a047d0387d037d03f7d03f3d074037d),
([w0,w173,w1,w2,w3,w202,w68,w167],0x103b28d01d19b028d2d01828c01e3c01e3e071ad0393b02190228012d801a2d01a1d011802f1ad002d84a01d19b01828c071ad00419b03819b0319b03f3d074029304c19b),
([w0,w1,w2,w3,w202,w68,w167,w174],0x1002d2d903b3a01d19f01d502d92d0181ad49c01851ad01e3c01e3e01ad21b071ad0393b021902280012d8018d2d011d011802f2a0319f0419f03819f0319f03f3d0740319f),
([w0,w1,w24,w2,w3,w202,w68,w167],0x103b3a01d50791901828c01e3c01e3e071ad0393b0219022801ad2b1b03b2880487900011ad01a2d01a1d011802f2a011ad047903879037903f3d07404790293),
([w0,w1,w2,w3,w25,w202,w68,w167],0x103b3a01d5029b2d039e1ad1b029b2d0197b02852b3ed03c29b03e7b0039e20393b0219002280139e01a2d01a1d039e291b0139e02a39e047b0387b037b03f7b03f7b047b0293),
([w0,w1,w176,w2,w3,w202,w68,w167],0x103b3a01d5029e2d01851ad01e3c01e3e071ad0393b02190228003b29e04818b01ad1ba1b0011ad01a2d01a1d011802a1ad011ad0418b03818b0318b03f3d0740418b0293),
([w0,w1,w2,w3,w202,w68,w167,w177],0x1003b2ac03b2ac0191ab01d1ab02ac2d0281ad39e0182b3ed01e3c01e3e0071ad04e3b04e19028739e01ad291b011ad01a2d01a1d011802f2a041ab041ab0381ab031ab03f3d0740293),
([w0,w1,w2,w179,w3,w202,w68,w167],0x103b1ae01d590591901828c03c1ae03e59003b1ae048590071ad0393b0219022801ad21b011ad01a2d01a1d0118011ad02f2a045903859035903f5904590740293),
([w0,w1,w2,w3,w202,w68,w167,w180],0x1002af2d03b3a01d18c01d502af2d001828c01e3c01e3e023ed073ed0393b0219023ed012d849c01528c01a2d01a1d011802f2a03f18c0418c03818c0318c03f3d0740293),
([w0,w1,w259,w2,w3,w67,w68,w167],0x103b3a01d501fb2d0186d01e3c01e3e05b2b503b1fb0195a0286d05b3bd05b05a1906d1ba1b01fb05b2b502d1df01d2a0186d02f2a01fb045a0385a035a03f3d045a05b035a),
([w70,w1,w122,w2,w3,w67,w68,w167],0x103b3a01d501f82d0186d01e3c01e3e075b03b1f80195a0286d042b50382d1ca03192e03f3d05a05b29502d1df01d2a0186d02f2a05a01f8198001f85a1b01f86d1b01f85d001f85c),
([w70,w0,w1,w2,w207,w67,w68,w167],0x103b3a01d502ed2d0186d01e3c01e3e05b22b0393b02190286d015b018d2d011d0186d02f2a041bb0381bb031bb03f3d041bb031bb02ed198002ed1bb1b02ed6d1b02ed5d02ed5c0),
([w70,w0,w1,w2,w3,w67,w68,w210],0x103b3a01d502fe2d0186d01e3c01e3e05b7504e3b04e190286d05b12b018d2d011d011802f2a041ce0381ce031ce03f3d074031ce02fe198002fe1ce1b02fe6d1b02fe5d02fe5c0),
([w70,w0,w1,w2,w211,w3,w67,w68],0x102ff2d01e3c01e3e03b3a01d50181d80393b02190228075b01a2d01a1d0118015b02f2a0381de031de03f3d041de0740293002ff1de1b02ff1d81b02ff5b1b02ff5d02ff5c0),
([w0,w1,w260,w2,w3,w67,w68,w167],0x103b3a01d5069190186d03c2a803e69075b0393b0219022805b505b02e69069025b015b01a2d01a1d011802f5b069046903869036903f6907405b0293),
([w0,w1,w261,w2,w3,w67,w68,w167],0x101f28d01d19b028d2d0186d01e3c01e3e075b0393b02190228028d05b01d19b0186d075b015b01a1f01a1d011802f5b028d0419b03819b0319b03f3d07405b0293),
([w70,w0,w1,w214,w3,w67,w68,w167],0x103b3a01d502ee2d01829c01e3c01e3e075b0393b0248025b015b018d2d011d011802f2a041b90381b9031b903f3d074031b902ee198002ee1b91b02ee29c1b02ee5b1b02ee5c0),
([w0,w1,w2,w262,w3,w67,w68,w167],0x103b3a01d5079190186d01e3c01e3e05b3bd05b04879079075b0393b02190228079015b01a2d01a1d0118015b02f2a047903879037903f3d05b0740293),
([w70,w0,w1,w2,w3,w67,w68,w215],0x103b3a01d501b8190186d01e3c01e3e075b0393b02190228015b01a2d01a1d011802f2a041b80381b8031b803f3d074029301b8198001b8191b01b86d1b01b85f01b85c0),
([w70,w0,w62,w2,w3,w67,w68,w167],0x103b3a01d502bb2d0186d03c2bb03e18f05b22b0393b02190228015b01a2d01a2e015b02a5b0418f03818f0318f03f18f0418f029302bb198002bb18f1b02bb6d1b02bb5d02bb5b1b0),
([w70,w0,w1,w2,w3,w216,w67,w68],0x102cf2d03b3a048503c2cf03e1aa05b50393b021905b22b022801a2d01a1d015b011802a5b0381aa031aa041aa03f1aa0740293002cf1aa1b02cf5b1b02cf1d81b02cf5d02cf2890),
([w0,w1,w2,w263,w3,w67,w68,w167],0x103b3a01d5029e2d01855b01e3c01e3e029e05b04818b01ba281b075b0393b02190228029e015b01a2d01a1d0118015b02a5b0418b03818b0318b03f3d05b0740293),
([w70,w0,w1,w2,w222,w67,w68,w167],0x103b3a01d502bc2d01855b01e2d2bc01e192e075b0393b02190228015b01a2d01a1d011802a5b041af0381af031af03f3d074029302bc199002bc2dc1b02bc1ba1b02bc5f02bc5c0),
([w70,w0,w223,w2,w3,w67,w68,w167],0x103b2dd01d1cb02dd2d0186d01e3c01e3e075b04e3b04e190286d015b01a5b01a1d011802f2a041cb0381cb031cb03f3d0740294c02dd198002dd1cb1b02dd6d1b02dd5d02dd5b1b0),
([w0,w1,w2,w3,w264,w67,w68,w167],0x103b1ae01d590591905905b048590186d03c1ae03e59059075b0393b021905b1d80228015b01a2d01a1d015b011802f2a045903859035905b03f590740293),
([w70,w0,w1,w3,w226,w67,w68,w167],0x103b1cf01d7c07c19075b0393b02190186d03c1cf03e7c0228015b01a2d01a1d02f5b0118047c0387c037c07403f7c029307c199007c191b07c5d07c6d1b07c2890),
([w1,w122,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d501ca1f91b01ca1c0181c803d1c801e1c801e3e076b076b01c1ca01971fc0281c8018e2b501eb0383bf019a192e06e3d01ca01eb2a0291eb01f1df01d2a0181c802f2a01ca),
([w0,w1,w2,w207,w67,w68,w168,w167],0x103a6b01f3a001d504992db1b04991c0181c803d1c801e1c801e3e06b22b0396b0391c02190281c8011eb018d1eb018d1f011d0181c802f2a018e2b500381bb019a192e06e3d018e22f03813da),
([w0,w1,w2,w3,w67,w68,w168,w210],0x103a6b01f3a001d5049a2e81b049a1c0181c803d1c801e1c801e3e06b75076b04e1c04e190281c801eb1018d1eb018d1f011d011802f2a018e2b500381ce019a192e06e3d0718e03813da),
([w0,w16,w1,w2,w3,w204,w68,w167],0x101f3a01d1cd01cd2e0181da01e1da01e3e01a92b501c3ab0191cd0281da02bd2a01f1df01d1cd0181da02f2a02bd1a91b02bd6802bd1cd1b02bd1da1b00041ca0381ca019a1ca06e3d041ca031ca01ca2bd1b),
([w0,w1,w2,w211,w3,w67,w68,w168],0x1003e82fc1b03e81c03d3c901e3c901e3e03a6b01f3a01d50183c90396b0391c02190228076b0296b01a1f01a1d0118016b02f2a00381de019a192e06e3d018e2b50718e02938),
([w0,w1,w2,w17,w3,w204,w68,w167],0x101f3a01d2aa02aa2e0182b501e1c38901e3e01a92b1b01c3890192aa0281a939a071a90391c04e1902280011a901a1f01a1d0118002f2a043cc0383cc019a3cc06e3d033cc0740293),
([w0,w20,w1,w2,w3,w204,w68,w167],0x101f3a01d18802f91c0181da02f91c03e188071a90391c04e190228012bd01a1f01a1d011802f1a902bd51a902bd6802e1880021a90042a80382a8019a2a806e2a80740293032a8),
([w0,w1,w2,w3,w21,w204,w68,w167],0x101f3a01d2bf02bf2e01da53d901f2a901d2bf0181da01e1da01e3e0072b50391c04e1902f1a939a021839a011da018d1f01d2bf0011802f2a042a90382a9019a2a904c2a906e3d074032a9),
([w0,w173,w1,w2,w3,w204,w68,w167],0x101f38d01d1e801e82e0181da01e1da01e3e071a90391c04e190228012bd01a1f01a1d011802f1a9001f38d01d1e80181da071a90042f80382f8019a2f806e3d074029304c2f8),
([w0,w1,w214,w3,w67,w68,w168,w167],0x103a6b01f3a001d503e92cd1b03e91c0183cb03d3cb01e3cb01e3e076b0396b0396b0248026b016b018d6b018d1f011d011802f2a018e538b00381b9019a192e06e3d0718e03813da),
([w0,w1,w2,w3,w204,w68,w167,w174],0x1001f38a01f3a01d29a01d29a029a2e0181a93d901851a901e1c38a01e3e01a921b071a90391c04e1902280012bd018d1f01d29a011802f2a033ba043ba0383ba019a3ba06e3d074033ba),
([w0,w1,w2,w3,w67,w68,w168,w215],0x103a6b01f3a001d503d81881b03d81c0181c803d1c801e1c801e3e076b0396b0391c02190228016b0296b01a1f01a1d011802f2a018e2b500381b8019a192e06e3d0718e02938),
([w0,w1,w24,w2,w3,w204,w68,w167],0x101f3a01d18802881c0181da01e1da01e3e071a90391c04e19022801a92b1b02881c04818800011a901a1f01a1d011802f2a011a904288038288019a28806e3d074042880293),
([w0,w62,w2,w3,w67,w68,w168,w167],0x103a6b01f3a001d503a82981b03a81c0181c803a84903a81c03e284f06b22b0396b0391c02190228011eb0291eb01a1eb01a2e011eb02a1eb018e2b5003818f019a192e06e284f018e22f02938),
([w0,w1,w2,w3,w265,w67,w68,w167],0x101f3a01d502c81c03a619802ad0194b5e03c93d01e3c901e3e02c8072ad0391c021902c80228012ad01a1f01a1d0292ad012ad02a2ad018e3ce0381c3ce019a192e02ad03f3d0718e02938),
([w0,w1,w2,w3,w216,w67,w68,w168],0x1003a92ae1b03a91c03a6b03a6b048503a95f03a91c03e284f06b50396b0391c021906b22b02280296b01a1f01a1d016b011802a6b00381aa019a192e018e2b506e284f0718e02938),
([w0,w1,w2,w3,w25,w204,w68,w167],0x101f3a01d1ed01ed2e039a1a91b01c2c80191ed02852b3be02c81c03e1ed0039a20391c0191ed002280139a01a1f01a1d039a291b0139a02a39a043ce0383ce019a3ce06e3ce06e3ce043ce0293),
([w0,w1,w2,w222,w67,w68,w168,w167],0x103a6b01f3a001d5038828a1b03881c01856b03d1ba01e1c38801e192e076b0396b0391c02190228016b0296b01a1f01a1d011802a6b018e2e900381af019a2e906e3d0718e02938),
([w0,w1,w176,w2,w3,w204,w68,w167],0x101f3a01d1fd01fd2e01851a901e1c1ea01e3e071a90391c04e190228001ea1c0481fd01a93bf1b0011a901a1f01a1d011802a1a9011a9041ea0381ea019a1ea06e3d074041ea0293),
([w0,w223,w2,w3,w67,w68,w168,w167],0x103aa601f3aa001d2b18903aa2b81b03aa1c0181c803d1c801e1c801e3e076b076b04e1c04e190281c8011eb0291eb01a1f01a1d011802f2a018e2b18900381cb019a192e06e3d0718e0294c),
([w0,w1,w2,w3,w204,w68,w167,w177],0x1001c2c901f2c901928f01d28f028f2e0281a939a0182b3be01e1c2c901e3e0071a904e1c04e19028739a01a9291b011a901a1f01a1d011802f2a042c39a042b1890381c1ab019a192e06e3d0740293),
([w0,w1,w3,w226,w67,w68,w168,w167],0x102b9601f2b9001d2b18902b91881b02b91c076b0396b0391c02190181c802b94902b91c03e284f0228016b0296b01a1f01a1d02f6b0118018e2b18900387c019a192e0718e06e284f02938),
([w0,w1,w2,w179,w3,w204,w68,w167],0x101f1ae01d18801ae1c0181da01ae1c03e188001ae1c0481880071a90391c04e19022801a921b011a901a1f01a1d0118011a902f2a041ae0381ae019a1ae06e1ae041ae0740293),
([w0,w1,w2,w3,w204,w68,w167,w180],0x1001f2de01f3a01d29901d29902992e00181da01e1c2de01e3e023be073be0391c04e19023be012bd3d90151da01a1f01a1d011802f2a04c2c3be0453be0381c18c019a192e06e3d0740293),
([w0,w1,w2,w3,w67,w68,w266,w167],0x102de01f3a04af01d501d4b5e02de1c0183cb02de01e3cb01e3e0738b03938b0391c02190238b0154af018d65c01a1f01a1d011802f2a018e49d038b0381c49d019a192e03f3d0718e02938),
([w1,w267,w122,w2,w3,w67,w68,w167],0x101f3a048501f92e0186c01e3c01e3e075801c71fc0481f90286c042b50381c2d033ae06e3d0471fc01f919801f91ca1b001f96c1b01f95d005829501f1df02e2a0186c02f2a03292a01f95c),
([w1,w122,w2,w3,w67,w268,w68,w167],0x101f3a056a05a1f81b01d505a1900181bf01e3c03d1bf01e1bf076a01c71fc05a60195a0281bf042b504c1c2d0033ae03f3d05a01ef2a01f1df02a1ef01d2a0181bf02f2a05a),
([w1,w269,w122,w2,w3,w67,w68,w167],0x103b3a01d501f82d0186d01e3c01e3e075b03b1f801971fc0286d042b50383bf03192e03f3d0471fc01f8198001f85a1b01f86d1b01f85d005b29502d1df01d2a0186d02f2a03292a01f85c),
([w1,w122,w2,w3,w67,w68,w270,w167],0x103a6b01f3a001d501ca1f91b01ca1c0181c803d1c801e1c801e3e076b01ca601c1ca01971fc0281c8018e2b500383bf019a192e06e3d01ca01eb2a01df1eb01f1df01d2a0181c802f2a01ca),
([w1,w122,w2,w3,w78,w67,w68,w167],0x101f3a01d501f91f81b01f9198000186f01e6f01e6f01e6f077801c1f80191f901f95d0286f042b50381c1f803191f904c1fa03f3d0471fc0782a01f1df01d2a01f95c0186f02f2a03292a),
([w1,w122,w2,w3,w67,w68,w181,w167],0x1057a03b3a00485003b81b0181ee01e1ee01e3c01e3e077a05a603b1ca0485a0281ee042b5035a3b80382d1ca032e5a03f3d05a01fe2a02a1fe02d1df02e2a0181ee02f2a05a),
([w0,w1,w2,w207,w78,w67,w68,w167],0x101f3a01d502db2ed1b02db198000186f01e6f01e6f01e6f07820391c021902db5d0286f0178018d1f011d02db5c0186f02f2a042b50381c2ed03192db04c3db03f3d0422f03119c),
([w0,w1,w2,w207,w67,w68,w181,w167],0x1057a03b3a00485002db2ed1b0181ee01e1ee01e3c01e3e07a22b027a0393b02480281ee011fe011fe018d2d012e0181ee02f2a041bb031bb0381bb031bb03f3d041bb031bb),
([w0,w1,w2,w3,w78,w67,w68,w210],0x101f3a01d502e82fe1b02e8198000186f01e6f01e6f01e6f07819c04e1c04e1904e780286f0781018d1f011d02e85c011802f2a042b50381c2fe03192e804c3db03f3d07403119c),
([w0,w1,w2,w3,w67,w68,w181,w210],0x1057a03b3a00485002e82fe1b0181ee01e1ee01e3c01e3e07a7504e7a04e3b04e480281ee01fe1011fe018d2d012e011802f2a041ce031ce0381ce031ce03f3d074031ce),
([w0,w1,w2,w3,w67,w271,w68,w167],0x101f3a02ca2b07801d501cd1fb1b0780186f01e6f01e6f01e6f04e7804e1c01cd04e190286f0782a01a1f01cd01a1d0186f02f2a042b50381c1fb04c1fa03191cd03f3d044e2f031a19c),
([w0,w16,w1,w2,w3,w78,w181,w167],0x101d503b1cd00181dd01e1dd01e3c019e2b50193ab03b1cd0281dd029d2a01d2a02d1cd0181dd02f2a029d19e1b029d5e029d1cd1b029d1dd1b00045a035a04c5a03f3d045a035a05a29d1b),
([w0,w1,w2,w211,w3,w78,w67,w68],0x102fc2ff1b0001e1dc01e1dc01e1dc01f3a01d502fc1891ff0181dc0391c021904e780228077801a1f01a1d01a780118017802f2a0381c2ff03192fc04c1fa03f3d042b50740293),
([w0,w1,w2,w211,w3,w67,w68,w181],0x10002fc2ff1b01e3e85f01e3c01e3e057a03b3a04850182b5027a0393b02480228077a01a7a01a2d01a2e0118017a02f2a031de0381de031de03f3d041de0740293),
([w0,w1,w2,w17,w3,w78,w181,w167],0x101d503b2aa00182b501e1938901e3c019e2b1b01938902d2aa02819e39f0719e021904e3b022800119e01a1d01a2d0118002f2a041bd031bd04c1bd03f3d031bd0740293),
([w0,w1,w2,w3,w67,w272,w68,w167],0x101f3a02ca2b07801d501882e0780186f01e6f06f4f01e6f07780391c027802190228017801a1f01a7801a1d011802f78042b50381c2d031ba03192e03f284f0740293),
([w0,w20,w1,w2,w3,w78,w181,w167],0x101d503b18800181dd02f91903c1880719e021904e3b02280129d01a1d01a2d011802f19e029d519e029d5e02d18800219e00469036904c6903f6907402930369),
([w0,w1,w2,w3,w21,w78,w181,w167],0x101d503b2bf001dd53fb01d7d03c2bf0181dd01e1dd01e3c0072b5021904e3b02f19e39f021839f011dd011d02d2bf0011802f2a047d037d04c7d03f7d03f3d074037d),
([w0,w1,w2,w3,w67,w273,w68,w167],0x101f3a01cf19801cc01d501cc1906f0186f01e3c01cc01e6f072b50391c0265d02190228016f01a1f01a6f01a1d011802f2a041cc0381cc031cc031cc03f1cc0740293),
([w0,w1,w2,w3,w67,w274,w68,w167],0x101f3a018819802ea01d502eb1c02eb0186f01e6f02eb01e3e072b50391c0265d02190228016f01a1f02ea01a1d011802f1df042ea0382ea032ea032ea03f2ea0740293),
([w0,w1,w213,w2,w3,w78,w67,w68,w167],0x101f01d019b02b1890001801e01e01e070390204e02019b01c4d0194b04b1b01bc070101a01a01a0102f02904c04c03dd04c03d070029),
([w0,w173,w1,w2,w3,w67,w227,w68,w167],0x101f02b6019b01d01919b02f801801e03d01e070390702020101a02901a0102f001f061b01d01807004c04c0019a03d0702904c),
([w0,w1,w2,w3,w67,w275,w68,w167],0x101f28d01e801ff01d1e801e828d1b01ff0186f01e6f0186f01e6f07780391c077802190228017801a1f01e801a1d011802f78042b1890381c28d04c2c1b03191e803f3d0740293),
([w0,w173,w1,w2,w3,w78,w181,w167],0x101d38d03b1e800181dd01e1dd01e3c0719e021904e3b02280129d01a1d01a2d011802f19e001d38d029d1e81b0181dd0719e00419b0319b04c19b03f3d074029304c19b),
([w0,w1,w214,w3,w78,w67,w68,w167],0x101f3a01d502cd2ee1b02cd1980001829f01e29f01e29f01e29f0719c03919c0219c04e19c0219c0119c018d1f011d02cd5c011802f2a0452ca0381c2ee03192cd04c2cd1b03f3d07403119c),
([w0,w1,w214,w3,w67,w68,w181,w167],0x1057a03b3a00485002cd2ee1b01857a01e3e919d01e3c01e3e077a027a0393b0248027a017a017a018d2d012e011802f2a041b9031b90381b9031b903f3d074031b9),
([w0,w1,w2,w3,w67,w227,w68,w167,w174],0x1001f01f065c05198019f01d01d01919f03ba01801801e03d01e021b07039070202001018d015c010102f04c04c04c0019a03d0704c),
([w0,w1,w2,w3,w78,w181,w167,w174],0x1001d38a01d502d29a03b29a001819e3fb018519e01e1938a01e3c019e21b0719e021904e3b022800129d011d02d29a011802f2a0319f0419f0319f04c19f03f3d0740319f),
([w0,w1,w2,w3,w78,w67,w68,w215],0x101f3a01d503d81b81b02ca2b000186f01e6f01e6f01e6f0719c0391c021904e19c02280119c01a1f01a1d01a19c011802f2a042b50381c1b8031918804c1fa03f3d0740293),
([w0,w1,w2,w3,w67,w68,w181,w215],0x1057a03b3a00485003d81b81b0181ee01e1ee01e3c01e3e077a027a0393b02480228017a01a7a01a2d01a2e011802f2a041b8031b80381b8031b803f3d0740293),
([w0,w1,w2,w3,w67,w276,w68,w167],0x101f3a039b2b019c01d5018848019c0186f01e3c01e6f01e3e0719c0391c04e19c021902280119c01a1f01a19c01a1d011802f2a042b50381c3b043ac03194803f3d0740293),
([w0,w1,w24,w2,w3,w78,w181,w167],0x101d503b18800181dd01e1dd01e3c0719e021904e3b0228019e2b1b0791903b188000119e01a1d01a2d011802f2a0119e0479037904c7903f3d07404790293),
([w0,w62,w2,w3,w78,w67,w68,w167],0x101f3a01d502982bb1b0298198000186f02bb4f6f02984f6f02984f6f07820391c021902985d0228017801a7801a7801a78017802a78042b50381c2bb031929804c3ee03f284f0422f0293),
([w0,w62,w2,w3,w67,w68,w181,w167],0x1057a03b3a00485002982bb1b0181ee03a84903c3a803e18f07a22b027a0393b02480228011fe01a1fe01a2d01a2e011fe02a1fe0418f0318f03818f0318f03f18f0418f0293),
([w0,w1,w2,w3,w216,w78,w67,w68],0x102ae2cf1b0003a1ff051ff02ae1891ff02cf4f1dc02ae4f1dc02ae4f1dc01ff50391c021904e7801ff2b022801a1f01a1d01a780178011802a780381c2cf03192ae04c49e042b503f284f0740293),
([w0,w1,w2,w3,w216,w67,w68,w181],0x10002ae2cf1b057a03b3a048503a95f03c3a903e1aa07a5027a0393b024807a22b022801a7a01a2d01a2e017a011802a7a031aa0381aa031aa041aa03f1aa0740293),
([w0,w1,w2,w3,w25,w78,w181,w167],0x101d503b1ed0039f19e1b0192c801ed2d02852b3ef02c81903c1ed0039f2021903b1ed002280139f01a1d01a2d039f291b0139f02a39f047b037b04c7b03f7b03f7b047b0293),
([w0,w1,w2,w222,w67,w105,w68,w167],0x101f3a02dc602dc1c2bc048502dc1c38e005f01e1c2d02cb01e38c072cb0391c022cb0248019d012cb01a1f01a2cb01a2e011bc02a2cb041af0381af06e1af031af03f1af0740293),
([w0,w1,w2,w222,w67,w68,w76,w167],0x10388603b3a001d503881928a03881938e05f02cc01e1ba01e192e072cc022cc0393b0219019d012cc01a2cc01a2d01a1d011bc02a2cc042e903f2e90382e9032e903f2e90740293),
([w0,w1,w2,w3,w222,w78,w67,w68,w167],0x101f01d01b051990001dc01c680195e04b1ba051ff01c38e01938e028a1ba0070390204e02020101a01a01a010102a040380304c03f03f07029),
([w0,w1,w2,w3,w222,w67,w68,w181,w167],0x10503b0048001b057a05e7e02d4d02e4b057a02dc5f03c03e007020390202020101a01a01a010102a04030380303f03f07029),
([w277,w0,w1,w2,w222,w67,w68,w167],0x101f3a01d501af1901bc548901e1c2d01e192e074890391c0219024f0148901a1f01a1d011bc02a248902fd1af04c1af019a1af03f3d072fd0293f01af5f01af3881b01af191b001af5f01af5c0),
([w0,w1,w2,w222,w235,w67,w68,w167],0x101f3a01d50192d1c2e02be501ba1c1b01ba1928a1b01852be0282d1c2e90282e191af0071e90391c0219021e90228011e901a1f01a1d0291e9011802a1e90454ce0381c2d03192e003f3d0740293),
([w0,w1,w2,w278,w222,w67,w68,w167],0x101f3a01d5028a2d3dc018549f01e1c2d01e38c0549f028a2d388000748a0391c021902280248a01549f01a1f01a1d01180128a5c02a248a04548a0381c2d031928a03f3d031fa0740293),
([w0,w1,w2,w222,w67,w279,w68,w167],0x101f3a02dc602dc1c2bc048502dc1c38e001bc52cb01e1c2d001e38c072cb0391c022cb0248024f012cb01a1f01a2cb01a2e011bc02a2cb041af0381af06e1af031af03f1af0740293),
([w0,w1,w2,w280,w222,w67,w68,w167],0x101f3a01d502bc2e3dc01854a801e1ba01e192e03a4a8002bc2e2dc00748b0391c0219022803948b0154a801a1f01a1d0118018d2bc5c02a248b04548b0381c2bc03192e03f3d0381fa0740293),
([w0,w1,w2,w222,w67,w68,w281,w167],0x10388603b3a001d503881928a03881938e01bc52cc001e1ba01e192e072cc022cc0393b0219024f012cc01a2cc01a2d01a1d011bc02a2cc042e903f2e90382e9032e903f2e90740293),
([w0,w1,w2,w222,w78,w67,w68,w167],0x101f3a01d503dc1b028a1990001851ff01e1c38e01e1938e01e28a1ba0719c0391c021904e19c02280119c01a1f01a1d01a19c011802a19c04539b0381c2bc031928a04c1fa03f3d0740293),
([w0,w1,w2,w222,w67,w68,w181,w167],0x1057a03b3a00485003dc1b01857a01e2dc3dc01e2d3dc01e2e3dc077a027a0393b02480228017a01a7a01a2d01a2e011802a7a041af031af0381af031af03f3d0740293),
([w0,w1,w2,w3,w67,w282,w68,w167],0x101f3a01fd01ff01d501fd4801ff018518901e3c01e491ba01e3e0719c0391c01fd021902280119c01a1f01a19c01a1d011802a1fc04539b0381c3b043ac03194803f3d0740293),
([w0,w1,w176,w2,w3,w78,w181,w167],0x101d503b1fd0018519e01e1918b01e3c0719e021904e3b02280018b1903b1fd019e1b00119e01a1d01a2d011802a19e0119e0418b0318b04c18b03f3d0740418b0293),
([w0,w223,w2,w3,w78,w67,w68,w167],0x101f2dd01d2b802b82dd1b02b8198000186f01e6f01e6f01e6f077804e1c04e1904e780286f017801a1f01a1d01a78011802f2a042b1890381c2dd03192b804c1fa03f3d0740294c),
([w0,w223,w2,w3,w67,w68,w181,w167],0x103aa603b3aa00481cb002b82dd1b0181ee01e1ee01e3c01e3e077a04e7a04e3b04e480281ee011fe01a1fe01a1fe01a1fe011802f2a041cb031cb0381cb031cb03f3d0740294c),
([w0,w1,w2,w3,w78,w181,w167,w177],0x100192c901d2c903b28f03b28f002819e39f0182b3ef01e192c901e3c00719e04e1904e3b028739f019e291b0119e01a1d01a2d011802f2a041ab041ab031ab04c1ab03f3d0740293),
([w0,w1,w2,w3,w78,w105,w76,w167],0x101f2eb01d1cc07e03b1880001bc6f0001e3c071dc021c021904e3b024f016f01a1f01a1d01a2d011bc02f2a041cc03f1cc06e1cc04c1cc03f1cc0740293),
([w0,w1,w3,w226,w78,w67,w68,w167],0x101f1cf01d18802b97c1b01ff1890007780391c021904e780186f06f4f06f4f06f4f0228017801a1f01a1d01a7802f780118042b1890381c7c031918804c7c1b07403f284f0293),
([w0,w1,w3,w226,w67,w68,w181,w167],0x102b9603b2b900487c002b97c1b077a027a0393b02480181ee02b94903c2b903e7c0228017a01a7a01a2d01a2e02f7a0118047c037c0387c037c07403f7c0293),
([w0,w1,w2,w179,w3,w67,w227,w68,w167],0x101f02b605901d0195901ae0180284f028490284f001c4a03ac0192c007039070202021b0101a02901a010102f04c04c0019a0284c01fa07029),
([w0,w1,w2,w3,w67,w283,w68,w167],0x101f1cf01ff18901ff01d18801884801ff0186f01e3c06f4f01e3e071dc0391c04e1dc02190228016f01a1f01a6f01a1d011802f2a042b1890381c3b043ac03194803f284f0740293),
([w0,w1,w2,w179,w3,w78,w181,w167],0x101d5903b18800181dd0591903c18800591903b18800719e021904e3b0228019e21b0119e01a1d01a2d01180119e02f2a0459035904c5903f5904590740293),
([w0,w1,w2,w3,w67,w227,w68,w167,w180],0x1001f01f01981b05198018c01d01d01918c049d001801e03d01e0207039070202010101a02901a0102f04c04c04c0019a03d07029),
([w0,w1,w2,w3,w78,w181,w167,w180],0x1001d2de01d502992d03b299000181dd01e192de01e3c023ef073ef021904e3b023ef0129d3fb0151dd01a1d01a2d011802f2a03f18c0418c0318c04c18c03f3d0740293)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
noncomputable def b14_D7 : List StD := ([
([w0,w1,w2,w118,w67,w68,w215],0x101f3a048501b818801818801e3c06c077f0391c02480228017f01a1f01a2e011802f2a041b80381b8031b806c0740293),
([w0,w62,w2,w118,w67,w68,w167],0x101f3a048502982e0182b503c284f06c07f22b0391c02480228017f01a2d01a2e017f02a7f0418f03818f0318f06c0418f0293),
([w0,w1,w2,w118,w216,w67,w68],0x102ae2e03b3a048503c284f01c9038f50391c0248038f2b022801a1f01a2e017f011802a7f0381aa031aa041aa01c90740293),
([w0,w1,w118,w226,w67,w68,w167],0x101f2b1890487c07c188077f0391c024801818803c284f06c0228017f01a1f01a2e02f7f0118047c0387c037c07406c0293),
([w1,w122,w2,w118,w67,w68,w167],0x101f3a048501f92e0182b501e3c06c077f01c1ca0481f902872ec042b50381c2d032e5a06c05a07f29501f1df02e2a018292a02f2a05a),
([w0,w1,w2,w284,w67,w68,w167],0x101f3a048502db2e0182b501e3c06c07f22b0391c024802822f017f018d1f012e01817f02f2a041bb0381bb031bb06c041bb031bb),
([w0,w1,w2,w118,w67,w68,w210],0x101f3a048502e82e0182b501e3c06c07f7504e1c04e4802872ec07f12b018d1f012e011802f2a041ce0381ce031ce06c074031ce),
([w0,w1,w2,w211,w118,w67,w68],0x102fc2e01e3c01c901f3a04850182b50391c02480228077f01a1f01a2e0118017f02f2a0381de031de01c9041de0740293),
([w0,w1,w214,w118,w67,w68,w167],0x101f3a048502cd2e01857f01e3c028e077f0393b0248027f017f018d1f012e011802f2a041b90381b9031b9028e074031b9),
([w0,w1,w2,w118,w67,w68,w285],0x101f3a048501b818801818801e3c028e077f0391c02480228017f01a1f01a2e011802f2a041b80381b8031b8028e0740293),
([w0,w286,w2,w118,w67,w68,w167],0x101f3a048502982e0182b503c284f06c07f22b0391c02480228017f01a2d01a2e017f02a7f0418f03818f0318f06c0418f0293),
([w0,w1,w2,w118,w287,w67,w68],0x102ae2e03b3a048503c284f01c9038f50391c0248038f2b022801a1f01a2e017f011802a7f0381aa031aa041aa01c90740293),
([w0,w1,w2,w288,w67,w68,w167],0x101f3a0485028a2e018538f01e1c2d01e2e28a077f0391c02480228017f01a1f01a2e011802a7f041af0381af031af06e3d0740293),
([w0,w223,w2,w118,w67,w68,w167],0x101f2b1890482b802b82e0182b3de01e3c06c077f04e1c04e4802872ec017f01a1f01a7f011802f2a041cb0381cb031cb06c0740293dd),
([w0,w1,w118,w289,w67,w68,w167],0x101f2b1890487c07c188077f0391c024801818803c284f01c90228017f01a1f01a2e02f7f0118047c0387c037c07401c90293),
([w1,w122,w2,w3,w67,w196,w167],0x101f3a048501f92e01828b01e3c01e3e071ac01c1ca0481f902828b042b50381c2d032e5a06e3d05a02ce2a01f1df02e2a01828b02f2a05a),
([w0,w1,w2,w207,w67,w196,w167],0x101f3a048502db2e01828b01e3c01e3e01ac22b0391c024802828b012ce018d1f012e01828b02f2a041bb0381bb031bb06e3d041bb031bb),
([w0,w1,w2,w3,w67,w196,w210],0x101f3a048502e82e01828b01e3c01e3e01ac7504e1c04e4802828b02ce1018d1f012e011802f2a041ce0381ce031ce06e3d074031ce),
([w0,w1,w2,w211,w3,w67,w196],0x102fc2e01e3c01e3e01f3a04850182b50391c02480228071ac01a1f01a2e0118011ac02f2a0381de031de06e3d041de0740293),
([w0,w1,w214,w3,w67,w196,w167],0x101f3a048502cd2e01851ac01e3c01e3e071ac0393b0248021ac011ac018d1f012e011802f2a041b90381b9031b906e3d074031b9),
([w0,w1,w2,w3,w67,w196,w215],0x101f3a048503d81c01828b01e3c01e3e071ac0391c02480228011ac01a1f01a2e011802f2a041b80381b8031b806e3d0740293),
([w0,w62,w2,w3,w67,w196,w167],0x101f3a048502982e01828b03c3a803e29801ac22b0391c02480228012ce01a2d01a2e012ce02a2ce0418f03818f0318f06e18f0418f0293),
([w0,w1,w2,w3,w216,w67,w196],0x102ae2e03b3a048503c3a903e2ae01ac50391c024801ac22b022801a1f01a2e011ac011802a1ac0381aa031aa041aa06e1aa0740293),
([w0,w1,w2,w222,w67,w196,w167],0x101f3a0485028a2e01851ac01e1c2d01e2e28a071ac0391c02480228011ac01a1f01a2e011802a1ac041af0381af031af06e3d0740293),
([w0,w223,w2,w3,w67,w196,w167],0x101f3aa0482b802b82e01828b01e3c01e3e071ac04e1c04e4802828b012ce01a1f01a2ce011802f2a041cb0381cb031cb06e3d0740294c),
([w0,w1,w3,w226,w67,w196,w167],0x101f2b90487c02b91c071ac0391c024801828b03c2b903e7c0228011ac01a1f01a2e02f1ac0118047c0387c037c07406e7c0293),
([w0,w1,w2,w290,w3,w67,w68],0x102fc2e01e3c01e3e01f3a0580182b50391c02480228075801a1f01a1d0118015802f2a0381de031de02fd3d0580740293),
([w0,w1,w291,w3,w67,w68,w167],0x101f3a048502cd2e01855801e3c01e3e0753af0393b058023ae0158018d1f012e011802f2a041b90381b9031b902fd3d058031b9),
([w0,w292,w2,w3,w67,w68,w167],0x101f3a048502982e0186c03c284f03e29805822b0391c02480228012b501a2d058013bc02a22f0418f03818f0318f03f18f0418f058),
([w0,w1,w2,w3,w293,w67,w68],0x102ae2e03b3a05803c284f03e2ae038c2850391c02480582b4bf022801a1f01a2e0158011802a580381aa031aa05802fd1aa0740293),
([w0,w294,w2,w3,w67,w68,w167],0x101f2b18901d2b802b82e0186c01e3c01e3e075804e1c04e480286c012b4c801a1f058011802f2a041cb0381cb031cb06e3d074058),
([w1,w122,w2,w3,w67,w198,w167],0x101f1f801d501f82d0181d901e3c01e1d9071a801c1f80195a0281d9042b504c1c2d03193b803f3d05a02ba2a01f1f801d2a0181d902f2a05a),
([w0,w1,w2,w207,w67,w198,w167],0x101f2ed01d502ed2d0181d901e3c01e1d901a822b01c2ed02190281d9012ba01f2ed011d0181d902f2a041bb04c1bb031bb03f3d041bb031bb),
([w0,w1,w2,w3,w67,w198,w210],0x101f2fe01d502fe2d0181d901e3c01e1d901a87504e1c04e190281d902ba101f2fe011d011802f2a041ce04c1ce031ce03f3d074031ce),
([w0,w1,w2,w3,w67,w295,w167],0x101f2b18901d503fa2d4c90181d901e3c01e1d904e1a801fb04e190281d902ba2a01fb01a1d0181d902f2a042b504c1c2d03193fa03f3d044e2f031a3f9),
([w0,w1,w2,w211,w3,w67,w198],0x102ff2d01e3c01e191de01f2ff01d50182b504e1c02190228071a801a1f01a1d0118011a802f2a04c1de031de03f3d041de0740293),
([w0,w1,w214,w3,w67,w198,w167],0x101f2ee01d502ee2d01851a801e3c01e191b9071a804e3b021a8021a8011a801f2ee011d011802f2a041b904c1b9031b903f3d074031b9),
([w0,w1,w2,w3,w67,w198,w215],0x101f1cf01d501b8190181d901e3c01e1d9071a804e1c02190228011a801a1f01a1d011802f2a041b804c1b8031b803f3d0740293),
([w0,w62,w2,w3,w67,w198,w167],0x101f2bb01d502bb2d0181d903c2bb018f1901a822b01c2bb02190228012ba01a2d01a2ba012ba02a2ba0418f04c18f0318f03f18f0418f0293),
([w0,w1,w2,w3,w216,w67,w198],0x102cf2d03b2cf051a803c2cf01aa1901a8504e1c021901a822b022801a1f01a1d011a8011802a1a804c1aa031aa041aa03f1aa0740293),
([w0,w1,w2,w222,w67,w198,w167],0x101f2bc01d502dc1901851a801e1c2d01e192dc071a804e1c02190228011a801a1f01a1d011802a1a8041af04c1af031af03f3d0740293),
([w0,w223,w2,w3,w67,w198,w167],0x101f2dd01d1cb02dd2d0181d901e3c01e1d9071a804e1c04e190281d9012ba01a1f01a1d011802f2a041cb04c1cb031cb03f3d0740294c),
([w0,w1,w3,w226,w67,w198,w167],0x101f1cf01d7c07c19071a804e1c02190181d903c1cf07c190228011a801a1f01a1d02f1a80118047c04c7c037c07403f7c0293),
([w0,w1,w2,w201,w67,w68,w215],0x103b3a01d501b8190181cf06d01e3e0718a0393b021902280118a01a2d01a1d011802f2a041b80381b8031b806d0740293),
([w0,w62,w2,w201,w67,w68,w167],0x103b3a01d502bb2d0182b506d03e18f018a22b0393b021902280118a01a2d01a2e0118a02a18a0418f03818f0318f06d0418f0293),
([w0,w1,w2,w201,w216,w67,w68],0x102cf2d03b3a048501d803e1aa039850393b021903982b022801a2d01a1d0118a011802a18a0381aa031aa041aa01d80740293),
([w0,w1,w201,w226,w67,w68,w167],0x103b1cf01d7c07c190718a0393b02190181cf06d03e7c02280118a01a2d01a1d02f18a0118047c0387c037c07406d0293),
([w1,w122,w2,w201,w67,w68,w167],0x103b3a01d501f82d0182b506d01e3e0718a03b1f80195a02872ef042b50382d1ca03192e06d05a018a29502d1df01d2a018292a02f2a05a),
([w0,w1,w2,w296,w67,w68,w167],0x103b3a01d502ed2d0182b506d01e3e018a22b0393b021902822f0118a018d2d011d018118a02f2a041bb0381bb031bb06d041bb031bb),
([w0,w1,w2,w201,w67,w68,w210],0x103b3a01d502fe2d0182b506d01e3e018a7504e3b04e1902872ef018a12b018d2d011d011802f2a041ce0381ce031ce06d074031ce),
([w0,w1,w2,w211,w201,w67,w68],0x102ff2d01d801e3e03b3a01d50182b50393b021902280718a01a2d01a1d01180118a02f2a0381de031de01d8041de0740293),
([w0,w1,w214,w201,w67,w68,w167],0x103b3a01d502ee2d018518a029c01e3e0718a0393b02480218a0118a018d2d011d011802f2a041b90381b9031b9029c074031b9),
([w0,w1,w2,w201,w67,w68,w297],0x103b3a01d501b8190181cf029c01e3e0718a0393b021902280118a01a2d01a1d011802f2a041b80381b8031b8029c0740293),
([w0,w298,w2,w201,w67,w68,w167],0x103b3a01d502bb2d0182b506d03e18f018a22b0393b021902280118a01a2d01a2e0118a02a18a0418f03818f0318f06d0418f0293),
([w0,w1,w2,w201,w299,w67,w68],0x102cf2d03b3a048501d803e1aa039850393b021903982b022801a2d01a1d0118a011802a18a0381aa031aa041aa01d80740293),
([w0,w1,w2,w300,w67,w68,w167],0x103b3a01d502bc2d018539801e2d2bc01e192e0718a0393b021902280118a01a2d01a1d011802a18a041af0381af031af03f3d0740293),
([w0,w223,w2,w201,w67,w68,w167],0x103b2dd01d1cb02dd2d0182b3df06d01e3e0718a04e3b04e1902872ef0118a01a18a01a1d011802f2a041cb0381cb031cb06d0740294c),
([w0,w1,w201,w301,w67,w68,w167],0x103b1cf01d7c07c190718a0393b02190181cf01d803e7c02280118a01a2d01a1d02f18a0118047c0387c037c07401d80293),
([w1,w122,w2,w3,w202,w68,w167],0x103b3a01d501f82d01828c01e3c01e3e071ad03b1f80195a02828c042b50382d1ca03192e03f3d05a02d82a02d1df01d2a01828c02f2a05a),
([w0,w1,w2,w207,w202,w68,w167],0x103b3a01d502ed2d01828c01e3c01e3e01ad22b0393b021902828c012d8018d2d011d01828c02f2a041bb0381bb031bb03f3d041bb031bb),
([w0,w1,w2,w3,w202,w68,w210],0x103b3a01d502fe2d01828c01e3c01e3e01ad7504e3b04e1902828c02d81018d2d011d011802f2a041ce0381ce031ce03f3d074031ce),
([w0,w1,w2,w211,w3,w202,w68],0x102ff2d01e3c01e3e03b3a01d50182b50393b02190228071ad01a2d01a1d0118011ad02f2a0381de031de03f3d041de0740293),
([w0,w1,w214,w3,w202,w68,w167],0x103b3a01d502ee2d01851ad01e3c01e3e071ad0393b0248021ad011ad018d2d011d011802f2a041b90381b9031b903f3d074031b9),
([w0,w1,w2,w3,w202,w68,w215],0x103b3a01d501b81901828c01e3c01e3e071ad0393b02190228011ad01a2d01a1d011802f2a041b80381b8031b803f3d0740293),
([w0,w62,w2,w3,w202,w68,w167],0x103b3a01d502bb2d01828c03c2bb03e18f01ad22b0393b02190228012d801a2d01a2e012d802a2d80418f03818f0318f03f18f0418f0293),
([w0,w1,w2,w3,w216,w202,w68],0x102cf2d03b3a048503c2cf03e1aa01ad50393b021901ad22b022801a2d01a1d011ad011802a1ad0381aa031aa041aa03f1aa0740293),
([w0,w1,w2,w222,w202,w68,w167],0x103b3a01d502dc1901851ad01e2d2bc01e192e071ad0393b02190228011ad01a2d01a1d011802a1ad041af0381af031af03f3d0740293),
([w0,w223,w2,w3,w202,w68,w167],0x103b2dd01d1cb02dd2d01828c01e3c01e3e071ad04e3b04e1902828c012d801a2d801a1d011802f2a041cb0381cb031cb03f3d0740294c),
([w0,w1,w3,w226,w202,w68,w167],0x103b1cf01d7c07c19071ad0393b021901828c03c1cf03e7c0228011ad01a2d01a1d02f1ad0118047c0387c037c07403f7c0293),
([w0,w1,w2,w302,w3,w67,w68],0x102ff2d01e3c01e3e05b01d50182b50393b02190228075b01a1f01a1d0118015b02f2a0381de031de03f3d05b0740293),
([w0,w1,w303,w3,w67,w68,w167],0x103b3a01d502ee2d01855b01e3c01e3e0753bd05b0248021ba015b018d2d011d011802f2a041b90381b9031b903f3d05b031b9),
([w0,w304,w2,w3,w67,w68,w167],0x103b3a01d502bb2d0186d03c2bb03e18f05b22b0393b02190228012b505b01a2e011ba02a22f0418f03818f0318f03f18f0418f05b),
([w0,w1,w2,w3,w305,w67,w68],0x102cf2d05b048503c2cf03e1aa01ba2850393b021905b2b4ca022801a2d01a1d015b011802a5b0381aa031aa05b03f1aa0740293),
([w0,w306,w2,w3,w67,w68,w167],0x101f2dd01d1cb02dd2d0186d01e3c01e3e075b04e3b04e190286d012b4cb05b01a1d011802f2a041cb0381cb031cb03f3d07405b),
([w1,w122,w2,w3,w204,w68,w167],0x101f3a01d1f901f92e0181da01e1da01e3e071a901c1ca0191f90281da042b50381c3b8019a192e06e3d01ca02bd2a01f1df01d1f90181da02f2a01ca),
([w0,w1,w2,w207,w204,w68,w167],0x101f3a01d2db02db2e0181da01e1da01e3e01a922b0391c0192db0281da012bd018d1f01d2db0181da02f2a042b50381c1bb019a192e06e3d0422f0313d9),
([w0,w1,w2,w3,w204,w68,w210],0x101f3a01d2e802e82e0181da01e1da01e3e01a97504e1c04e190281da02bd1018d1f01d2e8011802f2a042b50381c1ce019a192e06e3d0740313d9),
([w0,w1,w2,w3,w307,w68,w167],0x101f3a01d2b18903fa2e4cc0181da01e1da01e3e04e1a904e1c01cd0281da02bd2a01a1f01cd0181da02f2a042b50381c3fa019a192e06e3d044e2f031a3d9),
([w0,w1,w2,w211,w3,w204,w68],0x102fc2e01e1c3e801e3e01f3a01d2fc0182b50391c04e190228071a901a1f01a1d0118011a902f2a0381c1de019a192e06e3d042b50740293),
([w0,w1,w214,w3,w204,w68,w167],0x101f3a01d2cd02cd2e01851a901e1c3e901e3e071a90391a904e48021a9011a9018d1f01d2cd011802f2a0453be0381c1b9019a192e06e3d0740313d9),
([w0,w1,w2,w3,w204,w68,w215],0x101f3a01d18803d81c0181da01e1da01e3e071a90391c04e190228011a901a1f01a1d011802f2a042b50381c1b8019a192e06e3d0740293),
([w0,w62,w2,w3,w204,w68,w167],0x101f3a01d29802982e0181da03a81c03e29801a922b0391c0192980228012bd01a2bd01a2e012bd02a2bd042b50381c18f019a192e06e284f0422f0293),
([w0,w1,w2,w3,w216,w204,w68],0x102ae2e03a1a90482ae03a91c03e2ae01a950391c04e1901a922b022801a1f01a1d011a9011802a1a90381c1aa019a192e042b506e284f0740293),
([w0,w1,w2,w222,w204,w68,w167],0x101f3a01d28a028a2e01851a901e1c38801e192e071a90391c04e190228011a901a1f01a1d011802a1a9042e90382e9019a2e906e3d0740293),
([w0,w223,w2,w3,w204,w68,w167],0x101f3aa01d2b802b82e0181da01e1da01e3e071a904e1c04e190281da012bd01a1f01a1d011802f2a042b1890381c1cb019a192e06e3d0740294c),
([w0,w1,w3,w226,w204,w68,w167],0x101f2b901d18802b91c071a90391c04e190181da02b91c03e1880228011a901a1f01a1d02f1a90118042b1890381c7c019a192e07406e284f0293),
([w1,w122,w2,w308,w67,w68,w167],0x101f3a048501f92e0182b501e3c06c077f01c3b80481f902872ec042b50381c2d033ae06c0471fc07f29501f1df02e2a018292a02f2a03292a),
([w1,w122,w2,w3,w67,w309,w167],0x101f3a048501f92e01828b01e3c01e3e071ac01c1ca0481f902828b042b50381c2d033ae06e3d01ca02ce2a01f1df02e2a01828b02f2a01ca),
([w1,w122,w2,w3,w67,w310,w167],0x101f1f801d501f82d0181d901e3c01e1d9071a801c1f80195a0281d9042b504c1c2d03193b803f3d05a02ba2a01f1f801d2a0181d902f2a05a),
([w1,w122,w2,w311,w67,w68,w167],0x103b3a01d501f82d0182b506d01e3e0718a03b1f80193b802872ef042b50383bf03192e06d0471fc018a29502d1df01d2a018292a02f2a03292a),
([w1,w122,w2,w3,w312,w68,w167],0x103b3a01d501f82d01828c01e3c01e3e071ad03b1f80195a02828c042b50383bf03192e03f3d05a02d82a02d1df01d2a01828c02f2a05a),
([w1,w122,w2,w3,w313,w68,w167],0x101f3a01d1f901f92e0181da01e1da01e3e071a901c1ca0191f90281da042b50381c3b8019a192e06e3d01ca02bd2a01f1df01d1f90181da02f2a01ca),
([w1,w122,w2,w3,w78,w181,w167],0x101d503b1f900181dd01e1dd01e3c0719e0195a03b1f90281dd042b503193b804c1fa03f3d05a029d2a01d2a02d1f90181dd02f2a05a),
([w0,w1,w2,w207,w78,w181,w167],0x101d503b2db00181dd01e1dd01e3c019e22b021903b2db0281dd0129d011d02d2db0181dd02f2a041bb031bb04c1bb03f3d041bb031bb),
([w0,w1,w2,w3,w78,w181,w210],0x101d503b2e800181dd01e1dd01e3c019e7504e1904e3b0281dd029d1011d02d2e8011802f2a041ce031ce04c1ce03f3d074031ce),
([w0,w1,w2,w3,w271,w181,w167],0x101d503b2b189029d0181dd01e1dd01e3c04e19e04e1901cd0281dd029d2a01a1d01cd0181dd02f2a0448d0348d04c2d48d03f3d044e2f031a3fb),
([w0,w1,w2,w211,w3,w78,w181],0x1001e193e801e3c01d503b2fc0182b5021904e3b02280719e01a1d01a2d01180119e02f2a031de04c1de03f3d041de0740293),
([w0,w1,w2,w3,w67,w314,w68,w167],0x101f02b603ea01d0193ea0194b01801e0284901e070390702020101a02901a0102f04c04c0019a03d07029),
([w0,w1,w2,w3,w275,w181,w167],0x101d3ea01e8029d0181dd01e1dd0183c0719e0219073b02280129d01a1d01e8011802f19e043ea033ea04c3ea03f3d0740293),
([w0,w1,w214,w3,w67,w227,w68,w167],0x101f0519801b901d0191b90192cd01801e03d01e0703907020201018d015c010102f04c04c0019a03d0704c),
([w0,w1,w214,w3,w78,w181,w167],0x101d503b2cd0018519e01e193e901e3c0719e0219e04e3b0219e0119e011d02d2cd011802f2a041b9031b904c1b903f3d074031b9),
([w0,w1,w2,w3,w78,w181,w215],0x101d503b18800181dd01e1dd01e3c0719e021904e3b02280119e01a1d01a2d011802f2a041b8031b804c1b803f3d0740293),
([w0,w62,w2,w3,w78,w181,w167],0x101d503b29800181dd03a81903c298019e22b021903b29802280129d01a29d01a2d0129d02a29d0418f0318f04c18f03f18f0418f0293),
([w0,w1,w2,w3,w216,w78,w181],0x100519e03b2ae03a91903c2ae019e5021904e3b019e22b022801a1d01a2d0119e011802a19e031aa04c1aa041aa03f1aa0740293),
([w0,w1,w2,w3,w222,w78,w181,w167],0x101d03b00519e0195e02d4b0519e0192dc03c0070204e02020101a01a010102a040304c03f03f07029),
([w0,w1,w2,w222,w315,w68,w167],0x101f3a01d502dc1901bc53fc01e1c2d01e192e073fc0391c0219024f013fc01a1f01a1d011bc02a23fc041af04c1af019a1af03f3d0740293),
([w0,w1,w2,w222,w67,w316,w167],0x101f3a01d503881c01bc53fd01e1c2d01e192e073fd0391c0219024f013fd01a1f01a1d011bc02a23fd018e1af04c1af019a1af03f3d0718e02938),
([w0,w1,w2,w222,w317,w68,w167],0x101f3a01d5028a2e01854ab01e1c2d028a2e0748e0391c021902280154ab01a1f011d011802a248e04548e0381c2d03192e03f3d0740293),
([w0,w1,w2,w222,w318,w67,w167],0x101d501f3a02bc2d01854ac01e192e02bc2d0748f02190391c02280154ac01a1d018d1f011802a248f04548f03192e0381c2d03f3d0740293),
([w0,w1,w2,w222,w78,w181,w167],0x101d503b28a0018519e01e192dc01e2d28a0719e021904e3b02280119e01a1d01a2d011802a19e041af031af04c1af03f3d0740293),
([w0,w223,w2,w3,w78,w181,w167],0x101d3aa03b2b800181dd01e1dd01e3c0719e04e1904e3b0281dd0129d01a1d01a29d011802f2a041cb031cb04c1cb03f3d0740294c),
([w0,w1,w3,w226,w67,w227,w68,w167],0x101f02b607c01d0197c0192b90703907020180284f028490284f020101a02901a02f0104c04c0019a070284c029),
([w0,w1,w3,w226,w78,w181,w167],0x101d2b903b18800719e021904e3b0181dd02b91903c18802280119e01a1d01a2d02f19e0118047c037c04c7c07403f7c0293),
([w0,w1,w2,w3,w67,w319,w68,w167],0x101f054901f01d0194cd01d01801e03d01e070390702020101a0295c01a0102f02fd04c04c019a03f07029)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D6 : List StD := []
theorem b14_I6 : LevelN false b14_T 6 b14_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x0 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x1 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x2 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x3 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x4 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x5 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x6 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x7 : levelOK false b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN false b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 16 b14_D7 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  · exact b14_C7x1
  · exact b14_C7x2
  · exact b14_C7x3
  · exact b14_C7x4
  · exact b14_C7x5
  · exact b14_C7x6
  · exact b14_C7x7
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x0 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x1 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x2 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x3 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x4 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x5 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x6 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x7 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x8 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x9 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x10 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x11 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x12 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x13 : levelOK false b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN false b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 16 b14_D8 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  · exact b14_C8x1
  · exact b14_C8x2
  · exact b14_C8x3
  · exact b14_C8x4
  · exact b14_C8x5
  · exact b14_C8x6
  · exact b14_C8x7
  · exact b14_C8x8
  · exact b14_C8x9
  · exact b14_C8x10
  · exact b14_C8x11
  · exact b14_C8x12
  · exact b14_C8x13
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x0 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x1 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x2 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x3 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x4 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x5 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x6 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x7 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x8 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x9 : levelOK false b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I9 : LevelN false b14_T 9 b14_D9 := levelStep b14_B b14_W b14_I8 (chunks 16 b14_D9 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C9x0
  · exact b14_C9x1
  · exact b14_C9x2
  · exact b14_C9x3
  · exact b14_C9x4
  · exact b14_C9x5
  · exact b14_C9x6
  · exact b14_C9x7
  · exact b14_C9x8
  · exact b14_C9x9
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x0 : levelOK false b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x1 : levelOK false b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x2 : levelOK false b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I10 : LevelN false b14_T 10 b14_D10 := levelStep b14_B b14_W b14_I9 (chunks 16 b14_D10 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C10x0
  · exact b14_C10x1
  · exact b14_C10x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C11x0 : levelOK false b14_T b14_t 10 (b14_D10.map Prod.fst) ((b14_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I11 : LevelN false b14_T 11 b14_D11 := levelStep b14_B b14_W b14_I10 (chunks 16 b14_D11 1 (by omega) (by decide +kernel) (by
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
def ffun (x : Fin 7 → Bool) : Bool := (26307954334062477350931654098883903 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b14_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b12_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96354__k13

theorem PEqualNP.Outside.V_meta_96354__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307954334062477350931654098883903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307954334062477350931654098883903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96354__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96354__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96354__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96354__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
