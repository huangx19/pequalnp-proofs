import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102512__k12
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
  bif Nat.blt i 162 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 165 then (match t.seps[i-162]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 181 then (match t.kws[i-165]? with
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
  | i::l,c => bif Nat.blt i 162 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 165 then (match t.seps[i-162]? with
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
    cases h1 : Nat.blt i 162
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 165
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-162]? with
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
      cases h1 : Nat.blt i 162
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 165
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 181
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-165]? with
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
          cases hg : t.seps[i-162]? with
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
    (fun i _ ih c => bi (Nat.blt i 162)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 165)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 162))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 162)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 165)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 162))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 162 = i - 162 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-162]? <;> rfl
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
  bi (Nat.blt i 181) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 181
  · have g : ¬ i < 181 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 162 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 165 = false := by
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
def c0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def b0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def a0:=0xffff0000ffff0000ffff0000ffff0000
def c8:=0xffffffff00000000ffffffff00000000
def c7:=0xffffffffffffffff0000000000000000
def p3:=oA c0 c6
def j1:=oO c0 c6
def q6:=oD c0 c6
def q9:=oD c6 c0
def p4:=oA c5 c6
def j6:=oO c5 c6
def q7:=oD c5 c6
def r0:=oD c6 c5
def g8:=oA c5 c0
def k7:=oO c5 c0
def v3:=oD c5 c0
def v2:=oD c0 c5
def s7:=oA b0 c6
def e8:=oO b0 c6
def r5:=oD b0 c6
def l6:=oD c6 b0
def o0:=oA b0 c0
def e3:=oO b0 c0
def r6:=oD b0 c0
def p5:=oD c0 b0
def p6:=oA b0 c5
def d4:=oO b0 c5
def r7:=oD b0 c5
def p7:=oD c5 b0
def n9:=oA a0 c6
def n0:=oO a0 c6
def v1:=oD a0 c6
def A5:=oD c6 a0
def h8:=oA a0 c0
def l7:=oO a0 c0
def s6:=oD a0 c0
def v4:=oD c0 a0
def e5:=oA a0 c5
def g0:=oO a0 c5
def A6:=oD a0 c5
def v5:=oD c5 a0
def l8:=oA a0 b0
def j3:=oO a0 b0
def k1:=oD a0 b0
def o5:=oD b0 a0
def S1:=oA c8 c6
def f6:=oO c8 c6
def S2:=oD c6 c8
def q4:=oA c8 c0
def k2:=oO c8 c0
def S5:=oD c8 c0
def u2:=oA c8 c5
def d1:=oO c8 c5
def D1:=oD c8 c5
def g9:=oA c8 b0
def d5:=oO c8 b0
def n4:=oD c8 b0
def l0:=oA c8 a0
def i7:=oO c8 a0
def o6:=oD a0 c8
def S3:=oA c7 c6
def f7:=oO c7 c6
def S4:=oD c6 c7
def i8:=oA c7 c0
def i0:=oO c7 c0
def S6:=oD c7 c0
def i9:=oA c7 c5
def d2:=oO c7 c5
def k9:=oD c7 c5
def f4:=oA c7 b0
def d3:=oO c7 b0
def h7:=oD c7 b0
def d6:=oA c7 a0
def j0:=oO c7 a0
def r8:=oD a0 c7
def e6:=oA c7 c8
def c9:=oO c7 c8
def k4:=oD c7 c8
def p8:=oD c8 c7
def v6:=oO p3 c5
def L2:=oD c5 p3
def s8:=oA j1 a0
def L3:=oD j1 a0
def F5:=oA j1 c8
def a0q:=oA j1 c7
def C5:=oD j1 p3
def P3:=oO q6 c5
def A2:=oD c5 q6
def P1:=oO q9 c5
def P2:=oD c5 q9
def S7:=oO q9 c7
def S8:=oD c7 q9
def v7:=oO p4 c0
def L4:=oD c0 p4
def L9:=oO p4 p3
def Q3:=oO p4 q9
def v8:=oA j6 b0
def a0B:=oO j6 b0
def L5:=oD j6 b0
def a0r:=oA j6 a0
def a0s:=oA j6 c8
def H4:=oO j6 c8
def a0t:=oA j6 c7
def H5:=oO j6 c7
def l9:=oA j6 j1
def Q4:=oD j6 q6
def C6:=oD j6 p4
def P6:=oO q7 c0
def A3:=oD c0 q7
def Q2:=oD j1 q7
def M0:=oO q7 q6
def P4:=oO r0 c0
def P5:=oD c0 r0
def S9:=oO r0 c8
def T0:=oO r0 c7
def T1:=oD c7 r0
def Q5:=oO r0 p3
def L8:=oO r0 q9
def g4:=oO g8 b0
def F6:=oO g8 c8
def F7:=oO g8 c7
def A8:=oA k7 b0
def F8:=oO k7 b0
def M1:=oD k7 b0
def A9:=oA k7 a0
def M2:=oD k7 a0
def a0l:=oA k7 c8
def F9:=oO k7 c8
def x8:=oO k7 c7
def P7:=oO s7 c0
def P8:=oD c0 s7
def P9:=oO s7 c5
def Q0:=oD c5 s7
def s9:=oO s7 a0
def L6:=oD a0 s7
def Q9:=oO s7 p3
def M4:=oO s7 q9
def B7:=oO s7 p4
def A4:=oA e8 c0
def Q1:=oD e8 c0
def q8:=oA e8 c5
def v9:=oD e8 c5
def a0I:=oO e8 c8
def a0L:=oO e8 c7
def t7:=oA e8 j1
def B1:=oD e8 q6
def w1:=oA e8 j6
def a1K:=oO e8 g8
def O0:=oD e8 s7
def R4:=oO r5 c0
def M3:=oD j1 r5
def R0:=oO r5 q6
def B8:=oO r5 q7
def T2:=oO l6 c5
def O4:=oA l6 a0
def C7:=oD a0 l6
def T3:=oO l6 c8
def D2:=oO l6 c7
def T4:=oD c7 l6
def M6:=oO l6 p3
def C8:=oO l6 q9
def w2:=oO l6 r0
def Q6:=oO o0 c5
def Q7:=oD c5 o0
def Q8:=oO o0 a0
def G0:=oO o0 c8
def G1:=oO o0 c7
def R2:=oO o0 g8
def O6:=oO o0 v2
def R1:=oA e3 c5
def C9:=oD e3 c5
def G2:=oA e3 a0
def G3:=oA e3 c8
def G4:=oO e3 c8
def m5:=oA e3 c7
def x9:=oO e3 c7
def D3:=oD e3 c7
def w3:=oA e3 k7
def O2:=oD e3 o0
def M7:=oO r6 a0
def M8:=oD a0 r6
def R3:=oO r6 v3
def M5:=oO p5 c5
def B0:=oD c5 p5
def B6:=oO p5 v2
def w4:=oO p6 a0
def N2:=oD a0 p6
def u4:=oO p6 c8
def a0A:=oO p6 c7
def H1:=oA d4 a0
def H2:=oA d4 c8
def j8:=oO d4 c8
def t9:=oD d4 c8
def e9:=oA d4 c7
def l4:=oO d4 c7
def D4:=oD d4 c7
def D5:=oD c7 d4
def a18:=oA d4 j1
def R7:=oO r7 a0
def R8:=oD r7 a0
def t0:=oO n9 b0
def L7:=oD b0 n9
def T5:=oO n9 c8
def T6:=oO n9 c7
def T7:=oD c7 n9
def N1:=oO n9 p3
def O5:=oO n9 q9
def B9:=oO n9 r0
def C2:=oO n9 s7
def P0:=oO n9 l6
def w0:=oA n0 c0
def A7:=oD n0 c0
def a0u:=oA n0 c8
def a0v:=oA n0 c7
def B2:=oA n0 j1
def m8:=oA n0 j6
def N6:=oD n0 q7
def C0:=oA n0 e8
def O1:=oD n0 n9
def R5:=oO v1 c5
def B5:=oO v1 q6
def N3:=oD j6 v1
def C3:=oO v1 r5
def M9:=oO A5 q9
def N7:=oO A5 p4
def C1:=oO A5 l6
def B3:=oO h8 c5
def B4:=oD c5 h8
def m0:=oO h8 b0
def N0:=oD b0 h8
def x5:=oO h8 c8
def G5:=oO h8 c7
def N5:=oO h8 v2
def w5:=oO h8 o0
def s2:=oA l7 c5
def L1:=oD l7 b0
def G6:=oA l7 c8
def G7:=oA l7 c7
def q5:=oA l7 k7
def D0:=oA l7 e3
def R6:=oO s6 c5
def N4:=oD k7 s6
def v0:=oO s6 r6
def O7:=oO v4 v2
def O8:=oO v4 p5
def f8:=oO e5 b0
def f9:=oO e5 c8
def e0:=oO e5 c7
def a2D:=oO e5 e8
def w6:=oO e5 p6
def R9:=oA g0 b0
def a0C:=oA g0 c8
def H3:=oA g0 c7
def w7:=oA g0 d4
def S0:=oD g0 r7
def O3:=oD g0 e5
def N8:=oO A6 b0
def N9:=oD b0 A6
def C4:=oO A6 r7
def O9:=oO v5 p7
def y3:=oO l8 c8
def H7:=oO l8 c7
def F4:=oA j3 c8
def a0K:=oO j3 c8
def y4:=oA j3 c7
def I2:=oO j3 c7
def V7:=oO k1 c8
def V8:=oD k1 c8
def D7:=oA k1 c7
def V9:=oO k1 c7
def W0:=oD k1 c7
def D8:=oD c7 k1
def T8:=oO S1 c5
def T9:=oD a0 S1
def U0:=oO S1 c7
def U1:=oD c7 S1
def a0w:=oA f6 a0
def a0x:=oA f6 c7
def y8:=oO f6 c7
def u6:=oA f6 j1
def a1q:=oA f6 d4
def a2F:=oO f6 e5
def a1r:=oA f6 g0
def a1t:=oA f6 j3
def E0:=oO S2 s7
def u3:=oO q4 c5
def s3:=oO q4 b0
def y0:=oO q4 a0
def k6:=oO q4 c7
def f2:=oO q4 g8
def a0p:=oO q4 h8
def x6:=oA k2 a0
def t8:=oA k2 c7
def u7:=oO k2 c7
def U8:=oD k2 c7
def a0m:=oA k2 k7
def a0G:=oA k2 e3
def a2h:=oA k2 d4
def a0M:=oA k2 l7
def U9:=oO S5 c7
def V0:=oD c7 S5
def r9:=oO S5 v3
def s1:=oD l7 S5
def a0D:=oO u2 b0
def a0E:=oO u2 c7
def a0o:=oO u2 p6
def x7:=oA d1 b0
def m6:=oD d1 b0
def y1:=oA d1 a0
def j2:=oA d1 c7
def j7:=oO d1 c7
def w8:=oD d1 c7
def V1:=oD c7 d1
def a19:=oA d1 j1
def a1U:=oA d1 e3
def s5:=oA d1 d4
def E1:=oD d1 r7
def y6:=oA d1 g0
def a2T:=oO d1 l8
def V2:=oO D1 c7
def V3:=oD c7 D1
def a0n:=oO g9 a0
def a0H:=oO g9 c7
def a1O:=oO g9 g8
def a29:=oO g9 h8
def a2K:=oO g9 e5
def a0J:=oA d5 a0
def H8:=oA d5 c7
def k5:=oO d5 c7
def D9:=oD c7 d5
def I4:=oO d5 g8
def a24:=oO d5 h8
def z3:=oO d5 e5
def u5:=oA d5 j3
def W2:=oD a0 n4
def w9:=oO n4 c7
def x2:=oD c7 n4
def q0:=oD j3 n4
def a0N:=oA l0 c7
def s0:=oO l0 c7
def W7:=oD c7 l0
def a2B:=oO l0 d4
def a0O:=oA i7 c7
def z0:=oO i7 c7
def W8:=oA o6 c7
def x3:=oO o6 c7
def W9:=oD o6 c7
def q1:=oD c7 o6
def U2:=oO S3 c5
def U3:=oD a0 S3
def U4:=oO S3 c8
def j4:=oO S3 s7
def f3:=oO S3 S1
def i3:=oA f7 b0
def a0y:=oA f7 a0
def a0z:=oA f7 c8
def n7:=oA f7 j6
def g6:=oA f7 e8
def a1B:=oA f7 d4
def a0P:=oA f7 n0
def a2H:=oO f7 e5
def a1C:=oA f7 g0
def a1E:=oA f7 j3
def f5:=oA f7 f6
def a1D:=oA f7 d1
def a1F:=oA f7 i7
def U5:=oO S4 c5
def U6:=oD a0 S4
def U7:=oO S4 c8
def X3:=oO S4 S2
def s4:=oO i8 b0
def G8:=oO i8 c8
def I0:=oO i8 o0
def d8:=oO i8 q4
def a2q:=oO i8 g9
def a2p:=oO i8 d5
def G9:=oA i0 a0
def H0:=oA i0 c8
def g7:=oA i0 e3
def a2r:=oA i0 d4
def i4:=oA i0 l7
def a0R:=oA i0 k2
def a2s:=oA i0 d1
def o8:=oO S6 S5
def a0F:=oO i9 b0
def g5:=oO i9 c8
def I1:=oO i9 p6
def j5:=oO i9 e5
def a2X:=oO i9 f6
def y9:=oO i9 u2
def a2Z:=oO i9 g9
def J6:=oO i9 d5
def H6:=oA d2 b0
def V4:=oD d2 b0
def d0:=oA d2 a0
def y2:=oA d2 c8
def V5:=oD d2 c8
def a1a:=oA d2 j1
def a1V:=oA d2 e3
def e4:=oA d2 d4
def W5:=oD d2 r7
def o9:=oA d2 g0
def a31:=oO d2 l8
def a1s:=oA d2 f6
def a2i:=oA d2 k2
def d9:=oA d2 d1
def X8:=oD d2 D1
def a32:=oO d2 g9
def a2A:=oO d2 d5
def a33:=oO d2 l0
def V6:=oO k9 b0
def D6:=oO k9 c8
def W3:=oO k9 r7
def X6:=oD d1 k9
def X5:=oO k9 D1
def H9:=oO f4 a0
def e7:=oO f4 c8
def a1P:=oO f4 g8
def a2a:=oO f4 h8
def a2L:=oO f4 e5
def a3l:=oO f4 g0
def z5:=oO f4 d1
def d7:=oO f4 g9
def a3m:=oO f4 i7
def E2:=oD d3 c6
def p9:=oA d3 a0
def y5:=oA d3 c8
def W4:=oD d3 c8
def a1b:=oA d3 j1
def a1j:=oA d3 j6
def I6:=oO d3 g8
def a1l:=oA d3 n0
def a26:=oO d3 h8
def a2c:=oA d3 l7
def z4:=oO d3 e5
def a2N:=oA d3 g0
def h9:=oA d3 j3
def a1u:=oA d3 f6
def z2:=oO d3 q4
def a2j:=oA d3 k2
def a2S:=oO d3 u2
def E6:=oA d3 d1
def I3:=oA d3 d5
def X9:=oD d3 n4
def a3n:=oO d3 l0
def a3o:=oA d3 i7
def a00:=oD d3 o6
def W6:=oD a0 h7
def E3:=oO h7 c8
def X1:=oD j3 h7
def Y8:=oA h7 d1
def k0:=oO h7 n4
def a02:=oD h7 o6
def j9:=oO d6 c8
def X0:=oD c8 d6
def a2C:=oO d6 d4
def a2W:=oO d6 d1
def a3d:=oO d6 g9
def a3g:=oO d6 d5
def Z9:=oO d6 n4
def k8:=oO d6 l0
def X7:=oO d6 o6
def a0Q:=oA j0 c8
def a1y:=oA j0 f6
def y7:=oA j0 i7
def X2:=oO r8 c8
def Y0:=oO r8 l0
def X4:=oO r8 o6
def a1Q:=oO e6 g8
def J1:=oO e6 d4
def a2b:=oO e6 h8
def a2M:=oO e6 e5
def a3z:=oO e6 g0
def q2:=oD c9 c6
def a1c:=oA c9 j1
def a1k:=oA c9 j6
def a1N:=oO c9 g8
def a1T:=oO c9 o0
def I8:=oA c9 e3
def a2w:=oO c9 p6
def E5:=oA c9 d4
def a0f:=oD c9 d4
def a1p:=oA c9 n0
def a28:=oO c9 h8
def a2g:=oA c9 l7
def u9:=oO c9 e5
def a2R:=oA c9 g0
def a37:=oO c9 l8
def a3a:=oA c9 j3
def a0g:=oA c9 k1
def a0d:=oD c9 d6
def F0:=oD c9 e6
def Z0:=oD d1 p8
def a0e:=oO p8 d6
def a0S:=oO s8 c5
def a0T:=oO s8 b0
def a0U:=oO s8 c8
def a0V:=oO s8 c7
def a0W:=oO F5 c5
def a0X:=oO F5 c7
def a0Y:=oO a0q c5
def a0Z:=oO a0q b0
def a17:=oO a0q c8
def Y1:=oD S7 b0
def J7:=oO v8 f4
def a1d:=oA a0B j3
def l5:=oA a0B f7
def a1h:=oA a0B d3
def a1e:=oO a0r c8
def a1f:=oO a0r c7
def J4:=oO a0r l0
def a30:=oO a0r d6
def a1g:=oO a0s c7
def J5:=oA H4 c7
def Y6:=oD H4 r5
def a1v:=oA H4 g0
def q3:=oA H4 f7
def a1z:=oA H4 d2
def a1i:=oA H4 c9
def a34:=oA H5 n0
def a1G:=oA H5 g0
def a1J:=oA H5 d1
def a3G:=oA l9 d3
def a3H:=oA l9 c9
def a1L:=oA g4 c8
def I5:=oA g4 c7
def a4c:=oO g4 e5
def a3C:=oA g4 f7
def a3J:=oA g4 c9
def a1M:=oA F6 c7
def a1R:=oA F8 c7
def a1W:=oA F8 g0
def a1Z:=oA F8 d1
def a22:=oA F8 d2
def I7:=oO A9 d6
def a1S:=oA F9 c7
def a2k:=oA F9 g0
def a2n:=oA F9 d2
def i6:=oA x8 l7
def a2t:=oA x8 g0
def u8:=oA x8 d1
def J0:=oO B7 S3
def a1w:=oA a0I j3
def a1A:=oA a0I d3
def a1H:=oA a0L j3
def a3I:=oA a1K f7
def I9:=oO R2 q4
def a3j:=oA R2 d2
def a3h:=oA R1 i0
def a1X:=oO G2 c8
def a1Y:=oO G2 c7
def a3i:=oA G2 i0
def a20:=oO G3 c7
def z1:=oO G3 e6
def a21:=oA G4 c7
def a2l:=oA G4 j3
def a2o:=oA G4 d3
def a23:=oA G4 c9
def a35:=oA m5 l7
def a25:=oA m5 j3
def K6:=oO m5 q4
def a3b:=oA m5 k2
def a2u:=oA x9 j3
def a2x:=oO H1 c8
def a2y:=oO H1 c7
def a3k:=oA H1 d2
def n5:=oO H1 d6
def a2z:=oO H2 c7
def a2E:=oA H2 j3
def E4:=oA j8 c7
def a3e:=oA j8 g0
def a2U:=oA j8 j3
def z8:=oA j8 d2
def E7:=oA j8 d3
def i5:=oA j8 c9
def Y4:=oD c7 t9
def Y5:=oD c6 e9
def x4:=oD c8 e9
def A1:=oO e9 e5
def a36:=oA e9 g0
def J2:=oA e9 j3
def a3c:=oA e9 d1
def a0i:=oD d2 e9
def a48:=oO e9 d6
def a3p:=oA l4 g0
def n6:=oA l4 j3
def a3r:=oA l4 d1
def Z4:=oO D5 n4
def a1I:=oO T5 d6
def a1x:=oO T6 l0
def a03:=oD C2 n4
def E8:=oA C2 d3
def a1m:=oO a0u c7
def a1n:=oO a0v b0
def a1o:=oO a0v c8
def a3N:=oA m8 d3
def a3O:=oA m8 c9
def a04:=oD C3 n4
def a0b:=oA C3 d3
def a27:=oA x5 c7
def a2v:=oO x5 d6
def a2m:=oO G5 l0
def a2d:=oO G6 c7
def a2e:=oO G7 b0
def a2f:=oO G7 c8
def a3s:=oA G7 k2
def a3E:=oA f8 f7
def a3R:=oA f8 c9
def a2G:=oA f9 b0
def J3:=oA f9 c7
def a3S:=oO f9 f4
def m7:=oO f9 d6
def a4b:=oO f9 e9
def a2I:=oA e0 b0
def a2J:=oA e0 c8
def K9:=oA e0 d1
def a2V:=oO e0 l0
def a3P:=oA a2D f7
def K0:=oO w6 i9
def a2O:=oO a0C c7
def a2P:=oO H3 b0
def a2Q:=oO H3 c8
def a3t:=oA H3 d1
def a3q:=oO y3 d6
def a3f:=oO H7 l0
def a38:=oO F4 c7
def a3w:=oA a0K d3
def a39:=oA a0K c9
def J8:=oO y4 c0
def a05:=oD y4 n4
def Z5:=oA V7 c7
def Z6:=oD c7 V8
def a0a:=oD d3 V8
def a01:=oO D7 e5
def a0c:=oO D7 n4
def Y2:=oD U0 b0
def K2:=oA y8 c0
def K3:=oA y8 b0
def a3L:=oA u6 d3
def a3T:=oA a2F f7
def a44:=oA a1t f7
def Y7:=oD E0 p7
def p0:=oO f2 i8
def a3y:=oA f2 d2
def a40:=oO f2 f4
def z9:=oO a0p i8
def K4:=oA u7 b0
def a3u:=oA a0M i0
def Y3:=oD U9 b0
def m9:=oO x7 f4
def a2Y:=oA x7 c9
def Y9:=oD c7 m6
def Z3:=oD d3 m6
def Z2:=oO m6 h7
def a0k:=oD c7 y1
def E9:=oA y1 d2
def k3:=oO y1 d6
def Z1:=oD c6 j2
def Z7:=oD j2 r7
def z6:=oA j7 c6
def a3A:=oA j7 g0
def a41:=oA a1U i0
def K1:=oA y6 d2
def a43:=oA a2T c9
def a3K:=oO a1O f4
def a3Z:=oO a2K f4
def J9:=oA k5 c6
def n8:=oA k5 c0
def F1:=oA k5 j3
def a0h:=oD j3 D9
def K5:=oA I4 c9
def K7:=oA z3 c9
def a3v:=oA u5 d3
def Z8:=oD c7 W2
def a06:=oA q0 d3
def a07:=oD q0 h7
def F2:=oO a0N f8
def A0:=oA z0 c5
def a3B:=oA z0 b0
def a08:=oO q1 c6
def a09:=oD c6 q1
def a3x:=oA f3 i7
def a3D:=oO i3 g8
def a3F:=oO i3 e5
def a4a:=oO i3 f2
def a3U:=oA a2H b0
def a3V:=oA a2H e8
def a3Y:=oA a2H f6
def a3M:=oA d8 j8
def a0j:=oD i4 c5
def a42:=oA i4 d1
def L0:=oA z5 c0
def a47:=oA z5 i7
def a49:=oA J1 e3
def K8:=oA u9 b0
def a3X:=oA u9 d5
def a46:=oA a34 a0B
def F3:=oA i6 d1
def a45:=oO a3j c6
def a3Q:=oO J2 c0
def a3W:=oO a2I c0
def b0_T : Nat := 0xfffffec0fffffec0fffffec0fffffec0
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x13f0000013f0000013f0000013f00000000000000000000000000000000000000013e0000013e0000013e0000013e0000000000000000000000000000000000000012c0000012c0000012c0000012c000000000000000000000000000000000000004c0000004c0000004c0000004c00000000000000000000000000000000000000240000002400000024000000240))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D4 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := []
noncomputable def b1_D3 : List StD := ([
([c6,c0,c5,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
def b2_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [181]
def b2_P : List Nat := []
noncomputable def b2_D4 : List StD := ([
([c6,c0,c5,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D3 : List StD := ([
([l6,c0,c5,b0],0x1000000),
([q6,c0,c5,b0],0x1000000),
([q7,c0,c5,b0],0x1000000),
([p3,c0,c5,b0],0x1000000),
([p4,c0,c5,b0],0x1000000),
([c0,c5,b0,e8],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D2 : List StD := ([
([A2,c0,b0],0x1000),
([A3,c5,b0],0x1000),
([c0,q8,b0],0x1000),
([A4,c5,b0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xfffafefafff8cc00fffafefafff8cc00
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,16,20),(3,2,10),(4,3,19),(5,1,33)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xaaaaaaaaaaaaaaaa,5,[2, 1, 3, 4, 5]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x1111111111111111,4,[3, 5, 2, 4]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x33003300330033,4,[0, 4, 2, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S3 : SliceN true b3_R b3_T (0xf0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[2, 1, 3, 4, 5]),(0x1111111111111111,4,[3, 5, 2, 4]),(0x33003300330033,4,[0, 4, 2, 5]),(0xf0f0f0f,5,[0, 1, 4, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,b3_S3,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x232fa00000000000232fa00000000000000000000000000000000000000000100000233f800000100000233f8000000000000000000000000000000000000050004000730cc00050004000730cc00000000000000000000000000000000000050105000700c000050105000700c0000000000000000000000000000000000001004100018cc00001004100018cc0000000000000000000000000000000000000a020a00084400000a020a00084400))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,3,181]
def b3_P : List Nat := []
noncomputable def b3_D7 : List StD := ([
([c6,c0,c5,b0,a0,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([k1,c6,c0,c5,b0,a0,c8],0x1000000000000000000000),
([s6,c6,c0,c5,b0,a0,c8],0x1000000000000000000000),
([c6,c0,c5,b0,a0,l7,c8],0x1000000000000000000000),
([c6,c0,c5,b0,a0,j3,c8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([L1,c6,c0,c5,a0,c8],0x1000000000000000),
([v0,c6,c5,b0,a0,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D4 : List StD := []
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := by intro s h; cases h
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_C7x0:lv true b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  ))
theorem b3_L : LowN true b3_R b3_T 8 := lowSearch b3_B b3_I7 (by decide +kernel)
def b4_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(14,0),(8,0)],0x1000fc001000fc001000fc00100000000000000000000000000000000000000200073b0200073b0200073b020000000000000000000000000000000000000004ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [181]
def b4_P : List Nat := []
noncomputable def b4_D6 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([A5,c6,c0,c5,b0,a0],0x1000000000000000),
([v4,c6,c0,c5,b0,a0],0x1000000000000000),
([v5,c6,c0,c5,b0,a0],0x1000000000000000),
([o5,c6,c0,c5,b0,a0],0x1000000000000000),
([l6,c6,c0,c5,b0,a0],0x1000000000000000),
([p5,c6,c0,c5,b0,a0],0x1000000000000000),
([p7,c6,c0,c5,b0,a0],0x1000000000000000),
([k1,c6,c0,c5,b0,a0],0x1000000000000000),
([r0,c6,c0,c5,b0,a0],0x1000000000000000),
([v2,c6,c0,c5,b0,a0],0x1000000000000000),
([r7,c6,c0,c5,b0,a0],0x1000000000000000),
([A6,c6,c0,c5,b0,a0],0x1000000000000000),
([q9,c6,c0,c5,b0,a0],0x1000000000000000),
([v3,c6,c0,c5,b0,a0],0x1000000000000000),
([r6,c6,c0,c5,b0,a0],0x1000000000000000),
([s6,c6,c0,c5,b0,a0],0x1000000000000000),
([q6,c6,c0,c5,b0,a0],0x1000000000000000),
([q7,c6,c0,c5,b0,a0],0x1000000000000000),
([r5,c6,c0,c5,b0,a0],0x1000000000000000),
([v1,c6,c0,c5,b0,a0],0x1000000000000000),
([p3,c6,c0,c5,b0,a0],0x1000000000000000),
([p4,c6,c0,c5,b0,a0],0x1000000000000000),
([s7,c6,c0,c5,b0,a0],0x1000000000000000),
([n9,c6,c0,c5,b0,a0],0x1000000000000000),
([c6,g8,c0,c5,b0,a0],0x1000000000000000),
([c6,o0,c0,c5,b0,a0],0x1000000000000000),
([c6,h8,c0,c5,b0,a0],0x1000000000000000),
([c6,c0,j1,c5,b0,a0],0x1000000000000000),
([c6,c0,p6,c5,b0,a0],0x1000000000000000),
([c6,c0,e5,c5,b0,a0],0x1000000000000000),
([c6,c0,c5,j6,b0,a0],0x1000000000000000),
([c6,c0,c5,k7,b0,a0],0x1000000000000000),
([c6,c0,c5,l8,b0,a0],0x1000000000000000),
([c6,c0,c5,b0,e8,a0],0x1000000000000000),
([c6,c0,c5,b0,e3,a0],0x1000000000000000),
([c6,c0,c5,b0,d4,a0],0x1000000000000000),
([c6,c0,c5,b0,a0,n0],0x1000000000000000),
([c6,c0,c5,b0,a0,l7],0x1000000000000000),
([c6,c0,c5,b0,a0,g0],0x1000000000000000),
([c6,c0,c5,b0,a0,j3],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([o5,k1,c6,c0,c5],0x10000000000),
([v5,A6,c6,c0,b0],0x10000000000),
([p7,r7,c6,c0,a0],0x10000000000),
([v4,s6,c6,c5,b0],0x10000000000),
([p5,r6,c6,c5,a0],0x10000000000),
([A5,v1,c0,c5,b0],0x10000000000),
([v2,v3,c6,b0,a0],0x10000000000),
([l6,r5,c0,c5,a0],0x10000000000),
([L3,c6,c0,c5,b0],0x10000000000),
([M2,c6,c0,c5,b0],0x10000000000),
([N2,c6,c0,c5,b0],0x10000000000),
([L5,c6,c0,c5,a0],0x10000000000),
([M1,c6,c0,c5,a0],0x10000000000),
([L6,c6,c0,c5,b0],0x10000000000),
([N0,c6,c0,c5,a0],0x10000000000),
([L7,c6,c0,c5,a0],0x10000000000),
([r0,q7,c0,b0,a0],0x10000000000),
([c6,c0,M8,c5,b0],0x10000000000),
([v9,c6,c0,b0,a0],0x10000000000),
([C4,c6,c0,b0,a0],0x10000000000),
([B4,c6,c0,b0,a0],0x10000000000),
([q9,q6,c5,b0,a0],0x10000000000),
([L2,c6,c0,b0,a0],0x10000000000),
([c6,c0,s8,c5,b0],0x10000000000),
([c6,c0,N9,c5,a0],0x10000000000),
([B6,c6,c5,b0,a0],0x10000000000),
([A7,c6,c5,b0,a0],0x10000000000),
([v0,c6,c5,b0,a0],0x10000000000),
([L4,c6,c5,b0,a0],0x10000000000),
([C1,c0,c5,b0,a0],0x10000000000),
([w2,c0,c5,b0,a0],0x10000000000),
([M9,c0,c5,b0,a0],0x10000000000),
([c6,c0,c5,v8,a0],0x10000000000),
([c6,c0,c5,A9,b0],0x10000000000),
([L8,c0,c5,b0,a0],0x10000000000),
([M0,c0,c5,b0,a0],0x10000000000),
([B8,c0,c5,b0,a0],0x10000000000),
([B5,c0,c5,b0,a0],0x10000000000),
([C3,c0,c5,b0,a0],0x10000000000),
([c6,c0,c5,A8,a0],0x10000000000),
([M6,c0,c5,b0,a0],0x10000000000),
([N7,c0,c5,b0,a0],0x10000000000),
([c6,c0,B0,b0,a0],0x10000000000),
([c6,c0,q8,b0,a0],0x10000000000),
([L9,c0,c5,b0,a0],0x10000000000),
([M4,c0,c5,b0,a0],0x10000000000),
([B7,c0,c5,b0,a0],0x10000000000),
([c6,N5,c5,b0,a0],0x10000000000),
([c6,w0,c5,b0,a0],0x10000000000),
([B9,c0,c5,b0,a0],0x10000000000),
([N1,c0,c5,b0,a0],0x10000000000),
([c6,c0,w6,b0,a0],0x10000000000),
([c6,w5,c5,b0,a0],0x10000000000),
([C2,c0,c5,b0,a0],0x10000000000),
([N3,c0,c5,b0,a0],0x10000000000),
([c6,N4,c5,b0,a0],0x10000000000),
([c6,c0,c5,b0,M7],0x10000000000),
([n9,c0,c5,b0,n0],0x10000000000),
([c6,c0,c5,b0,s9],0x10000000000),
([c6,c0,e5,b0,g0],0x10000000000),
([M3,c0,c5,b0,a0],0x10000000000),
([c6,c0,c5,b0,w4],0x10000000000),
([c6,c0,M5,b0,a0],0x10000000000),
([c6,c0,c5,N8,a0],0x10000000000),
([N6,c0,c5,b0,a0],0x10000000000),
([B1,c0,c5,b0,a0],0x10000000000),
([s7,c0,c5,e8,a0],0x10000000000),
([c6,c0,c5,t0,a0],0x10000000000),
([c6,o0,c5,e3,a0],0x10000000000),
([c6,c0,c5,m0,a0],0x10000000000),
([p3,j1,c5,b0,a0],0x10000000000),
([c6,c0,v6,b0,a0],0x10000000000),
([p4,c0,j6,b0,a0],0x10000000000),
([c6,v7,c5,b0,a0],0x10000000000),
([c6,c0,B3,b0,a0],0x10000000000),
([c0,l9,c5,b0,a0],0x10000000000),
([c0,B2,c5,b0,a0],0x10000000000),
([c6,c5,w3,b0,a0],0x10000000000),
([c0,c5,w1,b0,a0],0x10000000000),
([c0,c5,b0,C0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D3 : List StD := ([
([O3,c6,c0,b0],0x1000000),
([O2,c6,c5,a0],0x1000000),
([O1,c0,c5,b0],0x1000000),
([O0,c0,c5,a0],0x1000000),
([n9,w0,c5,b0],0x1000000),
([s7,c0,q8,a0],0x1000000),
([p3,s8,c5,b0],0x1000000),
([C6,c0,b0,a0],0x1000000),
([p4,c0,v8,a0],0x1000000),
([C5,c5,b0,a0],0x1000000),
([c0,c5,e8,s9],0x1000000),
([c0,c5,t0,n0],0x1000000),
([j1,v6,b0,a0],0x1000000),
([v7,j6,b0,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D2 : List StD := ([
([w0,c5,t0],0x1000),
([c0,q8,s9],0x1000),
([s8,v6,b0],0x1000),
([v7,v8,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D1 : List StD := []
theorem b4_I1 : LevelN true b4_T 1 b4_D1 := by intro s h; cases h
theorem b4_C2x0:lv true b4_T b4_t 1 b4_D1 b4_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := levelStep b4_B b4_W b4_I1 (chunks 24 b4_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C2x0
  ))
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
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 24 b4_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  · exact b4_C5x1
  ))
theorem b4_C6x0:lv true b4_T b4_t 5 b4_D5 b4_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 24 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfff8fcf8ffc00000fff8fcf8ffc00000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,34,35),(1,20,22),(2,18,22),(3,16,24),(4,6,22),(5,3,35)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x38fcf8000000000038fcf8000000000000000000000000000000000000000003000038ffc0000003000038ffc0000000000000000000000000000000000000070004003fc00000070004003fc00000000000000000000000000000000000000070307003c000000070307003c000000000000000000000000000000000000000180c1800c0000000180c1800c000000000000000000000000000000000000000080408004000000008040800400000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D7 : List StD := ([
([c6,c0,c5,b0,a0,c8],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
def b6_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D4 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
def b7_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x53f0000053f0000053f0000053f00000000000000000000000000000000000000053a0000053a0000053a0000053a0000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a40))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := []
noncomputable def b7_D4 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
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
def b8_T : Nat := 0xffecf000ffecf000ffecf000ffecf000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x33333333,5,[0, 2, 4, 3]) := mkSlice (w:=0) b8_B b2_B b2_L (by decide +kernel)
def b8_Z : List SliceD := [(0x33333333,5,[0, 2, 4, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfec00000fec00000fec00000fec000000000000000000000000000000000000130cf000130cf000130cf000130cf000000000000000000000000000000000000120f0000120f0000120f0000120f00000000000000000000000000000000000004c3000004c3000004c3000004c30000000000000000000000000000000000000241000002410000024100000241000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D5 : List StD := ([
([c6,c0,c5,b0,a0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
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
def b9_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
def b9_Z : List SliceD := []
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  intro s h; cases h
def b9_C : List (Nat × List (Nat × Nat × Nat)) := []
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := []
noncomputable def b9_D4 : List StD := ([
([c6,c0,c5,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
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
def b10_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0xcccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) b10_B b1_B b1_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xf0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) b10_B b1_B b1_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccc,4,[0, 2, 3, 4]),(0xf0f0f0f0,4,[0, 1, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0)],0x4000ff004000ff004000ff00400000000000000000000000000000000000003fa800003fa800003fa800003fa80000000000000000000000000000000000005728c0005728c0005728c0005728c000000000000000000000000000000000000520c0000520c0000520c0000520c000000000000000000000000000000000000108c0000108c0000108c0000108c0000000000000000000000000000000000000a8400000a8400000a8400000a84000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,181]
def b10_P : List Nat := []
noncomputable def b10_D6 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([l6,c0,c5,b0,a0],0x10000000000),
([n9,c0,c5,b0,a0],0x10000000000),
([v4,c6,c0,c5,b0,a0],0x1000000000000000),
([v5,c6,c0,c5,b0,a0],0x1000000000000000),
([o5,c6,c0,c5,b0,a0],0x1000000000000000),
([p5,c6,c0,c5,b0,a0],0x1000000000000000),
([p7,c6,c0,c5,b0,a0],0x1000000000000000),
([k1,c6,c0,c5,b0,a0],0x1000000000000000),
([c6,g8,c0,c5,b0,a0],0x1000000000000000),
([c6,o0,c0,c5,b0,a0],0x1000000000000000),
([c6,h8,c0,c5,b0,a0],0x1000000000000000),
([c6,c0,p6,c5,b0,a0],0x1000000000000000),
([c6,c0,e5,c5,b0,a0],0x1000000000000000),
([c6,c0,c5,l8,b0,a0],0x1000000000000000),
([c6,c0,c5,b0,a0,j3],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D4 : List StD := ([
([o5,k1,c6,c0,c5],0x10000000000),
([o5,n9,c0,c5,b0],0x10000000000),
([O9,c6,c0,b0,a0],0x10000000000),
([B4,c6,c0,b0,a0],0x10000000000),
([O8,c6,c5,b0,a0],0x10000000000),
([O7,c6,c5,b0,a0],0x10000000000),
([O4,c0,c5,b0,a0],0x10000000000),
([C1,c0,c5,b0,a0],0x10000000000),
([w2,c0,c5,b0,a0],0x10000000000),
([C8,c0,c5,b0,a0],0x10000000000),
([n9,c0,c5,l8,b0],0x10000000000),
([c6,c0,B0,b0,a0],0x10000000000),
([c6,O6,c5,b0,a0],0x10000000000),
([P0,c0,c5,b0,a0],0x10000000000),
([B9,c0,c5,b0,a0],0x10000000000),
([O5,c0,c5,b0,a0],0x10000000000),
([c6,c0,w6,b0,a0],0x10000000000),
([c6,w5,c5,b0,a0],0x10000000000),
([C2,c0,c5,b0,a0],0x10000000000),
([c0,c5,b0,C7,a0],0x10000000000),
([c0,c5,b0,t0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
theorem b10_C4x0:lv true b10_T b10_t 3 b10_D3 b10_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 24 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) b11_B b2_B b2_L (by decide +kernel)
def b11_Z : List SliceD := [(0xffff,5,[0, 1, 2, 3])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000037c0000037c0000037c0000037c0000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c800000000000000000000000000000000000000480000004800000048000000480))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0]
noncomputable def b11_D5 : List StD := ([
([c6,c0,c5,b0,a0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D4 : List StD := []
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := by intro s h; cases h
theorem b11_C5x0:lv true b11_T b11_t 4 b11_D4 b11_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 24 b11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  ))
theorem b11_L : LowN true b11_R b11_T 6 := lowSearch b11_B b11_I5 (by decide +kernel)
def b12_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) b12_B b9_B b9_L (by decide +kernel)
def b12_Z : List SliceD := [(0xffff,5,[0, 1, 2, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,7),(0,6)],0x5e8000005e8000005e8000005e80000000000000000000000000000000000000be800000be800000be800000be8000000000000000000000000000000000017f0000017f0000017f0000017f00000000000000000000000000000000000000017e0000017e0000017e0000017e00000000000000000000000000000000000000168000001680000016800000168000000000000000000000000000000000000004800000048000000480000004800000000000000000000000000000000000000280000002800000028000000280))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,181]
def b12_P : List Nat := []
noncomputable def b12_D6 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D5 : List StD := ([
([l6,c6,c0,c5,b0,a0],0x1000000000000000),
([p5,c6,c0,c5,b0,a0],0x1000000000000000),
([p7,c6,c0,c5,b0,a0],0x1000000000000000),
([r0,c6,c0,c5,b0,a0],0x1000000000000000),
([v2,c6,c0,c5,b0,a0],0x1000000000000000),
([r7,c6,c0,c5,b0,a0],0x1000000000000000),
([q9,c6,c0,c5,b0,a0],0x1000000000000000),
([v3,c6,c0,c5,b0,a0],0x1000000000000000),
([r6,c6,c0,c5,b0,a0],0x1000000000000000),
([q6,c6,c0,c5,b0,a0],0x1000000000000000),
([q7,c6,c0,c5,b0,a0],0x1000000000000000),
([r5,c6,c0,c5,b0,a0],0x1000000000000000),
([p3,c6,c0,c5,b0,a0],0x1000000000000000),
([p4,c6,c0,c5,b0,a0],0x1000000000000000),
([s7,c6,c0,c5,b0,a0],0x1000000000000000),
([c6,g8,c0,c5,b0,a0],0x1000000000000000),
([c6,o0,c0,c5,b0,a0],0x1000000000000000),
([c6,c0,j1,c5,b0,a0],0x1000000000000000),
([c6,c0,p6,c5,b0,a0],0x1000000000000000),
([c6,c0,c5,j6,b0,a0],0x1000000000000000),
([c6,c0,c5,k7,b0,a0],0x1000000000000000),
([c6,c0,c5,b0,e8,a0],0x1000000000000000),
([c6,c0,c5,b0,e3,a0],0x1000000000000000),
([c6,c0,c5,b0,d4,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D4 : List StD := ([
([p7,r7,c6,c0,a0],0x10000000000),
([p5,r6,c6,c5,a0],0x10000000000),
([l6,r5,c0,c5,a0],0x10000000000),
([r0,q7,c0,b0,a0],0x10000000000),
([v9,c6,c0,b0,a0],0x10000000000),
([C9,c6,c0,b0,a0],0x10000000000),
([Q7,c6,c0,b0,a0],0x10000000000),
([q9,q6,c5,b0,a0],0x10000000000),
([Q0,c6,c0,b0,a0],0x10000000000),
([c6,A2,c0,b0,a0],0x10000000000),
([c6,c0,P2,b0,a0],0x10000000000),
([B6,c6,c5,b0,a0],0x10000000000),
([Q1,c6,c5,b0,a0],0x10000000000),
([R3,c6,c5,b0,a0],0x10000000000),
([P8,c6,c5,b0,a0],0x10000000000),
([w2,c0,c5,b0,a0],0x10000000000),
([C8,c0,c5,b0,a0],0x10000000000),
([A3,c6,c5,b0,a0],0x10000000000),
([R0,c0,c5,b0,a0],0x10000000000),
([B8,c0,c5,b0,a0],0x10000000000),
([Q5,c0,c5,b0,a0],0x10000000000),
([c6,P5,c5,b0,a0],0x10000000000),
([Q3,c0,c5,b0,a0],0x10000000000),
([c6,c0,q8,b0,a0],0x10000000000),
([c6,c0,R1,b0,a0],0x10000000000),
([c6,A4,c5,b0,a0],0x10000000000),
([c6,R2,c5,b0,a0],0x10000000000),
([Q9,c0,c5,b0,a0],0x10000000000),
([B7,c0,c5,b0,a0],0x10000000000),
([c6,c0,c5,b0,s9],0x10000000000),
([c6,c0,c5,b0,Q8],0x10000000000),
([c6,c0,c5,b0,w4],0x10000000000),
([Q2,c0,c5,b0,a0],0x10000000000),
([c6,P4,c5,b0,a0],0x10000000000),
([Q4,c0,c5,b0,a0],0x10000000000),
([c6,c0,P1,b0,a0],0x10000000000),
([c6,c0,P3,b0,a0],0x10000000000),
([c6,P6,c5,b0,a0],0x10000000000),
([p3,j1,c5,b0,a0],0x10000000000),
([c6,g8,k7,b0,a0],0x10000000000),
([p4,c0,j6,b0,a0],0x10000000000),
([c6,c0,P9,b0,a0],0x10000000000),
([c6,P7,c5,b0,a0],0x10000000000),
([c6,c0,Q6,b0,a0],0x10000000000),
([c0,t7,c5,b0,a0],0x10000000000),
([c6,c5,w3,b0,a0],0x10000000000),
([c0,c5,w1,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D3 : List StD := ([
([C6,c0,b0,a0],0x1000000),
([C5,c5,b0,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D2 : List StD := []
theorem b12_I2 : LevelN true b12_T 2 b12_D2 := by intro s h; cases h
theorem b12_C3x0:lv true b12_T b12_t 2 b12_D2 b12_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I3 : LevelN true b12_T 3 b12_D3 := levelStep b12_B b12_W b12_I2 (chunks 24 b12_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C3x0
  ))
theorem b12_C4x0:lv true b12_T b12_t 3 b12_D3 b12_D4 0:=lF (by decide +kernel)
theorem b12_C4x1:lv true b12_T b12_t 3 b12_D3 b12_D4 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := levelStep b12_B b12_W b12_I3 (chunks 24 b12_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C4x0
  · exact b12_C4x1
  ))
theorem b12_C5x0:lv true b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_C6x0:lv true b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_L : LowN true b12_R b12_T 7 := lowSearch b12_B b12_I6 (by decide +kernel)
def b13_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) b13_B b1_B b1_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0x33333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) b13_B b1_B b1_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xf0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) b13_B b9_B b9_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,4,[1, 2, 3, 4]),(0x33333333,4,[0, 2, 3, 4]),(0xf0f0f0f,5,[0, 1, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0)],0x1000ff001000ff001000ff001000000000000000000000000000000000000007ee000007ee000007ee000007ee0000000000000000000000000000000000001106f8001106f8001106f8001106f800000000000000000000000000000000000100780001007800010078000100780000000000000000000000000000000000004418000044180000441800004418000000000000000000000000000000000000220800002208000022080000220800))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,2,181]
def b13_P : List Nat := []
noncomputable def b13_D6 : List StD := ([
([c6,c0,c5,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D5 : List StD := ([
([r7,c6,c0,b0,a0],0x10000000000),
([c6,c0,b0,a0,g0],0x10000000000),
([o5,c6,c0,c5,b0,a0],0x1000000000000000),
([k1,c6,c0,c5,b0,a0],0x1000000000000000),
([r6,c6,c0,c5,b0,a0],0x1000000000000000),
([s6,c6,c0,c5,b0,a0],0x1000000000000000),
([r5,c6,c0,c5,b0,a0],0x1000000000000000),
([v1,c6,c0,c5,b0,a0],0x1000000000000000),
([c6,c0,j1,c5,b0,a0],0x1000000000000000),
([c6,c0,c5,l8,b0,a0],0x1000000000000000),
([c6,c0,c5,b0,e8,a0],0x1000000000000000),
([c6,c0,c5,b0,e3,a0],0x1000000000000000),
([c6,c0,c5,b0,a0,n0],0x1000000000000000),
([c6,c0,c5,b0,a0,l7],0x1000000000000000),
([c6,c0,c5,b0,a0,j3],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D4 : List StD := ([
([o5,k1,c6,c0,c5],0x10000000000),
([R8,c6,c0,b0,a0],0x10000000000),
([k1,c6,c0,b0,g0],0x10000000000),
([v9,c6,c0,b0,a0],0x10000000000),
([C9,c6,c0,b0,a0],0x10000000000),
([C4,c6,c0,b0,a0],0x10000000000),
([A7,c6,c5,b0,a0],0x10000000000),
([v0,c6,c5,b0,a0],0x10000000000),
([B5,c0,c5,b0,a0],0x10000000000),
([C3,c0,c5,b0,a0],0x10000000000),
([c6,c0,S0,b0,a0],0x10000000000),
([B1,c0,c5,b0,a0],0x10000000000),
([c6,c0,R6,b0,a0],0x10000000000),
([c6,c0,R5,b0,a0],0x10000000000),
([c6,R4,c5,b0,a0],0x10000000000),
([c6,c0,R9,b0,a0],0x10000000000),
([c6,c0,b0,w7,a0],0x10000000000),
([c6,c0,b0,a0,R7],0x10000000000),
([c6,c0,b0,g0,j3],0x10000000000),
([c6,c5,b0,D0,a0],0x10000000000),
([c0,c5,b0,C0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
theorem b13_C6x0:lv true b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_L : LowN true b13_R b13_T 7 := lowSearch b13_B b13_I6 (by decide +kernel)
def b14_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b14_B b2_B b2_L (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa00000000000000000000000000000000000005f20c0005f20c0005f20c0005f20c0000000000000000000000000000000000005a0c00005a0c00005a0c00005a0c000000000000000000000000000000000000120c0000120c0000120c0000120c0000000000000000000000000000000000000a0400000a0400000a0400000a04000))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([c6,c0,c5,b0,a0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D4 : List StD := []
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := by intro s h; cases h
theorem b14_C5x0:lv true b14_T b14_t 4 b14_D4 b14_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 24 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_L : LowN true b14_R b14_T 6 := lowSearch b14_B b14_I5 (by decide +kernel)
def b15_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b15_B b1_B b1_L (by decide +kernel)
def b15_Z : List SliceD := [(0x33333333,4,[0, 3, 2, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fe000002fe000002fe000002fe0000000000000000000000000000000000000002fc000002fc000002fc000002fc000000000000000000000000000000000010103c0010103c0010103c0010103c000000000000000000000000000000000004040c0004040c0004040c0004040c000000000000000000000000000000000002020400020204000202040002020400))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D4 : List StD := ([
([c6,c0,c5,b0,a0],0x100000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := by intro s h; cases h
theorem b15_C4x0:lv true b15_T b15_t 3 b15_D3 b15_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 24 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_L : LowN true b15_R b15_T 5 := lowSearch b15_B b15_I4 (by decide +kernel)
def b16_T : Nat := 0xffffffccfffaffc0fefceeccf0f00000
def b16_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b16_E : List (Nat × Nat × Nat) := [(0,40,41),(1,32,34),(2,16,20),(3,33,41),(4,4,20),(5,2,34),(6,6,70)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]) := mkSlice (w:=1) b16_B b3_B b3_L (by decide +kernel)
theorem b16_S1 : SliceN true b16_R b16_T (0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 6, 2, 5, 1, 4]) := mkSlice (w:=0) b16_B b5_B b5_L (by decide +kernel)
theorem b16_S2 : SliceN true b16_R b16_T (0x11111111111111111111111111111111,5,[5, 2, 3, 6, 4]) := mkSlice (w:=0) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S3 : SliceN true b16_R b16_T (0x44444444444444444444444444444444,5,[3, 4, 2, 6, 5]) := mkSlice (w:=2) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S4 : SliceN true b16_R b16_T (0x5050505050505050505050505050505,5,[4, 1, 3, 6, 5]) := mkSlice (w:=0) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S5 : SliceN true b16_R b16_T (0x50505050505050505050505050505050,5,[3, 5, 1, 6, 4]) := mkSlice (w:=4) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S6 : SliceN true b16_R b16_T (0x550055005500550055005500550055,7,[6, 1, 4, 2, 5]) := mkSlice (w:=0) b16_B b4_B b4_L (by decide +kernel)
theorem b16_S7 : SliceN true b16_R b16_T (0x5555000055550000555500005555,5,[2, 3, 5, 1, 6]) := mkSlice (w:=0) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S8 : SliceN true b16_R b16_T (0x55550000555500005555000055550000,5,[1, 3, 6, 5, 2]) := mkSlice (w:=16) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S9 : SliceN true b16_R b16_T (0x555555550000000055555555,5,[1, 3, 4, 2, 6]) := mkSlice (w:=0) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S10 : SliceN true b16_R b16_T (0x55555555000000005555555500000000,5,[2, 3, 6, 4, 1]) := mkSlice (w:=32) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S11 : SliceN true b16_R b16_T (0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]) := mkSlice (w:=1) b16_B b8_B b8_L (by decide +kernel)
theorem b16_S12 : SliceN true b16_R b16_T (0x3030303030303030303030303030303,7,[4, 0, 5, 3, 6]) := mkSlice (w:=0) b16_B b10_B b10_L (by decide +kernel)
theorem b16_S13 : SliceN true b16_R b16_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 6, 2, 5]) := mkSlice (w:=2) b16_B b11_B b11_L (by decide +kernel)
theorem b16_S14 : SliceN true b16_R b16_T (0x33330000333300003333000033330000,7,[0, 3, 5, 6, 2]) := mkSlice (w:=16) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S15 : SliceN true b16_R b16_T (0xcccccccc00000000cccccccc,6,[0, 3, 4, 2, 6]) := mkSlice (w:=2) b16_B b8_B b8_L (by decide +kernel)
theorem b16_S16 : SliceN true b16_R b16_T (0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 6, 3, 5]) := mkSlice (w:=0) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S17 : SliceN true b16_R b16_T (0xf0f00000f0f00000f0f00000f0f0000,7,[0, 3, 1, 5, 6]) := mkSlice (w:=16) b16_B b13_B b13_L (by decide +kernel)
theorem b16_S18 : SliceN true b16_R b16_T (0xf0f0f0f000000000f0f0f0f00000000,5,[0, 4, 6, 3, 1]) := mkSlice (w:=32) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S19 : SliceN true b16_R b16_T (0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 5, 4, 3]) := mkSlice (w:=64) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S20 : SliceN true b16_R b16_T (0xff000000ff000000ff000000ff0000,5,[0, 1, 5, 6, 2]) := mkSlice (w:=16) b16_B b7_B b7_L (by decide +kernel)
theorem b16_S21 : SliceN true b16_R b16_T (0xff00ff0000000000ff00ff,6,[0, 1, 6, 2, 4]) := mkSlice (w:=0) b16_B b14_B b14_L (by decide +kernel)
theorem b16_S22 : SliceN true b16_R b16_T (0xff00ff00ff00ff0000000000000000,5,[0, 2, 5, 1, 4]) := mkSlice (w:=64) b16_B b15_B b15_L (by decide +kernel)
theorem b16_S23 : SliceN true b16_R b16_T (0xffffffff0000000000000000,5,[0, 1, 2, 4, 3]) := mkSlice (w:=64) b16_B b7_B b7_L (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 6, 2, 5, 1, 4]),(0x11111111111111111111111111111111,5,[5, 2, 3, 6, 4]),(0x44444444444444444444444444444444,5,[3, 4, 2, 6, 5]),(0x5050505050505050505050505050505,5,[4, 1, 3, 6, 5]),(0x50505050505050505050505050505050,5,[3, 5, 1, 6, 4]),(0x550055005500550055005500550055,7,[6, 1, 4, 2, 5]),(0x5555000055550000555500005555,5,[2, 3, 5, 1, 6]),(0x55550000555500005555000055550000,5,[1, 3, 6, 5, 2]),(0x555555550000000055555555,5,[1, 3, 4, 2, 6]),(0x55555555000000005555555500000000,5,[2, 3, 6, 4, 1]),(0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]),(0x3030303030303030303030303030303,7,[4, 0, 5, 3, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 6, 2, 5]),(0x33330000333300003333000033330000,7,[0, 3, 5, 6, 2]),(0xcccccccc00000000cccccccc,6,[0, 3, 4, 2, 6]),(0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 6, 3, 5]),(0xf0f00000f0f00000f0f00000f0f0000,7,[0, 3, 1, 5, 6]),(0xf0f0f0f000000000f0f0f0f00000000,5,[0, 4, 6, 3, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 5, 4, 3]),(0xff000000ff000000ff000000ff0000,5,[0, 1, 5, 6, 2]),(0xff00ff0000000000ff00ff,6,[0, 1, 6, 2, 4]),(0xff00ff00ff00ff0000000000000000,5,[0, 2, 5, 1, 4]),(0xffffffff0000000000000000,5,[0, 1, 2, 4, 3])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,b16_S5,b16_S6,b16_S7,b16_S8,b16_S9,b16_S10,b16_S11,b16_S12,b16_S13,b16_S14,b16_S15,b16_S16,b16_S17,b16_S18,b16_S19,b16_S20,b16_S21,b16_S22,b16_S23,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(11,[]),(7,[]),(10,[]),(12,[]),(19,[]),(15,[]),(21,[]),(13,[]),(14,[]),(0,[]),(1,[]),(17,[]),(2,[]),(4,[]),(8,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(1,1,4)]),(22,[]),(23,[]),(0,[(3,1,4)]),(1,[(2,1,2)]),(20,[]),(0,[(3,2,3)]),(12,[(1,2,3)]),(17,[(1,1,3)]),(17,[(3,1,3)]),(0,[(1,2,4)]),(12,[(1,3,4)]),(17,[(1,1,4)]),(0,[(3,2,4)]),(12,[(3,3,4)]),(14,[(3,1,3)]),(17,[(3,1,4)]),(0,[(0,3,4)]),(1,[(0,1,5)]),(0,[(2,3,4)]),(17,[(0,3,4)]),(12,[(1,2,4)]),(17,[(1,3,4)]),(17,[(2,3,4)]),(12,[(3,2,4)]),(17,[(3,3,4)]),(0,[(2,0,4)]),(9,[]),(0,[(0,1,4)]),(0,[(3,1,2)]),(0,[(0,2,3)]),(0,[(0,2,4)]),(0,[(3,3,4)]),(15,[(3,1,4)]),(12,[(0,3,4)]),(14,[(0,1,3)]),(14,[(2,1,3)]),(12,[(3,2,3)]),(17,[(2,1,3)]),(1,[(0,1,2)]),(17,[(0,1,4)]),(17,[(2,1,4)]),(17,[(3,2,3)]),(11,[(3,0,2)]),(12,[(2,2,3)]),(12,[(2,2,4)]),(12,[(0,2,4)]),(12,[(0,0,4)]),(0,[(1,1,4),(0,3,6)]),(13,[(3,0,2)]),(12,[(1,3,4),(3,1,5)]),(14,[(1,1,3),(3,0,5)]),(11,[(1,0,3)]),(14,[(3,1,2)]),(11,[(1,1,3)]),(14,[(2,2,3)]),(14,[(0,2,3)]),(16,[]),(17,[(1,2,4)]),(0,[(0,3,4),(1,0,6)]),(14,[(1,1,3)]),(0,[(0,3,4),(1,2,6)]),(14,[(1,2,3)]),(15,[(0,0,4)]),(15,[(3,0,4)]),(12,[(1,2,4),(3,1,5)]),(14,[(1,2,3),(3,0,5)]),(11,[(3,0,4)]),(17,[(1,3,4),(3,2,5)]),(13,[(1,2,4)]),(12,[(1,2,4),(0,3,5)]),(11,[(3,1,4)]),(12,[(1,2,4),(3,3,5)]),(14,[(1,2,3),(3,1,5)]),(17,[(1,3,4),(3,1,5)]),(14,[(2,2,3),(3,2,3)]),(17,[(2,3,4),(3,3,4)]),(18,[]),(1,[(0,1,2),(1,0,6)]),(1,[(0,1,2),(1,3,6)]),(12,[(0,3,4),(1,2,5)]),(17,[(0,1,4),(1,3,5)]),(22,[(1,1,2)]),(12,[(0,2,4),(1,1,5)]),(0,[(0,3,4),(1,5,6)]),(12,[(0,3,4),(0,0,4)])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,56),(62,0),(20,0)],0x230005000e00030100000000000000000000000000000000000000000000000033000400000000000000000000000000000000000000000000000000003f010300330a0fc0fe0000000000000000000000000000000000000000000000010311000f0affc00000000000000000000000000000000000000000000000000005000c010211000e0ceecc000000000000000000000000000000000000000000330004003a010010300e0cf0f00000000000000000000000000000000000000000330005003f000210220c00f000000000000000000000000000000000000000000300005003c010300200f0f0000000000000000000000000000000000000000000cc001000c0040c44cc303000000000000000000000000000000000000000000044000a00400204224410100000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,181]
def b16_P : List Nat := [23,13,24,36,69,12,15,16,68,27,14,40,46,37,29,34,55,35,39,49,84,42,43,33,17,47,94,95,44,56,22,41,64,66,31,25,93,32,62,70,21,30,26,99,79,53,54,77,78,102,65,80,74,81,97,51,52,59,67,45,28,89,105,101,106,87,92,50,61,82,38,86,107,100,103,104,48,57,58,60,63,71,72,73,75,76,83,85,88,90,91,96,98,18,19,20]
noncomputable def b16_D10 : List StD := ([
([c6,c0,c5,b0,a0,c8,c7],0x10000606060002060000600000600)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D9 : List StD := ([
([S4,c6,c0,c5,b0,a0,c8,c7],0x100180000000001b390018000000000000000),
([r8,c6,c0,c5,b0,a0,c8,c7],0x1030001013000200200000048048001480200030010200),
([p8,c6,c0,c5,b0,a0,c8,c7],0x1007c00000007c0000000000000000000),
([S2,c6,c0,c5,b0,a0,c8,c7],0x10018000007007001b001b001b0000000000000),
([o6,c6,c0,c5,b0,a0,c8,c7],0x10000000200020000000000000000200),
([k4,c6,c0,c5,b0,a0,c8,c7],0x1003a3003003a01d3001d3a01d01d001d01d01d00000000030303030),
([l6,c6,c0,c5,b0,a0,c8,c7],0x10018000007007001b001b001b0000000000000),
([k1,c6,c0,c5,b0,a0,c8,c7],0x10000600020202060000007d07d0002001a01a000200),
([n4,c6,c0,c5,b0,a0,c8,c7],0x1004b30006004b3004b0000000000000000000),
([h7,c6,c0,c5,b0,a0,c8,c7],0x10101e101e06060604104041e18f06040404060402a02a02a0602a02a001011e06041014012a),
([r0,c6,c0,c5,b0,a0,c8,c7],0x1002000000000000000000000020000),
([D1,c6,c0,c5,b0,a0,c8,c7],0x10020200000000000000000000020000),
([k9,c6,c0,c5,b0,a0,c8,c7],0x10020205b05b02000200000004c04c04c04c0000020000),
([q9,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([S5,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([S6,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000391c8000000000000),
([n9,c6,c0,c5,b0,a0,c8,c7],0x1000000070000000000000000000200),
([S1,c6,c0,c5,b0,a0,c8,c7],0x100180000070070000000000000000000),
([S3,c6,c0,c5,b0,a0,c8,c7],0x10018000007007001b3900180070000000000000),
([c6,c0,c5,b0,e3,a0,c8,c7],0x100000000000000000000001be000000),
([c6,c0,c5,b0,d4,a0,c8,c7],0x1002020002060020000200000000059059020000),
([c6,c0,c5,b0,l0,a0,c8,c7],0x1000000000002000200000000000000),
([c6,c0,c5,b0,d6,a0,c8,c7],0x100000001c01c001c020202020200000002b02b0002b020),
([c6,c0,c5,b0,a0,e6,c8,c7],0x100002e300000002e30002e00000000000000),
([c6,c0,c5,b0,a0,c8,k2,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d1,c7],0x1000020202000020000200000000000000),
([c6,c0,c5,b0,a0,c8,d5,c7],0x100005a000006001f0001f5a001f0001f001f0000000),
([c6,c0,c5,b0,a0,c8,c7,i0],0x100000000000000000000000391bf00000),
([c6,c0,c5,b0,a0,c8,c7,d2],0x10030302020201010130200000000000003f03f03f03f00),
([c6,c0,c5,b0,a0,c8,c7,d3],0x100303028028028060600600002806038038038038003804e04e04e04e004e04e),
([c6,c0,c5,b0,a0,c8,c7,c9],0x100003d03d006101003d00003d002f02f002f02f02f0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D8 : List StD := ([
([p8,k4,c6,c0,c5,b0,a0],0x1006f1bd000000000300300000000),
([k0,c6,c0,c5,a0,c8,c7],0x1003c00003c1bc03b29003c03b04d004d04d04d01003c10103b2904d),
([r9,c6,c5,b0,a0,c8,c7],0x100490000000006b004900000000),
([o8,c6,c5,b0,a0,c8,c7],0x1002d00000002d1ba007e007e007e000000),
([X3,c0,c5,b0,a0,c8,c7],0x10018000007007000000000000),
([E0,c0,c5,b0,a0,c8,c7],0x10018000007007000000000000),
([c6,c0,c5,b0,d0,c8,c7],0x10302030101301050500505050505005805800158005),
([j4,c0,c5,b0,a0,c8,c7],0x102c018018000000001b3902c01800000000),
([f3,c0,c5,b0,a0,c8,c7],0x100180000000001b39001800000000),
([c6,s1,c5,b0,a0,c8,c7],0x10000000490000000006d0000490),
([c6,c0,b0,a0,c8,d9,c7],0x10190002e302e0000000000000000),
([c6,c5,b0,a0,i4,c8,c7],0x1000000000006c000006e0000056c),
([p8,k4,c6,c0,c5,b0,a0,c7],0x106f0000000000000000000000000003),
([r8,k1,c6,c0,c5,b0,c8,c7],0x1000000000000000010000000002000),
([l6,h7,c6,c0,c5,a0,c8,c7],0x1000000000002a00000000002a00000002a),
([n4,h7,c6,c0,c5,a0,c8,c7],0x10100000000000000001000000000001),
([r8,c6,c0,c5,b0,d6,c8,c7],0x100000010000000000000000000000),
([W9,c6,c0,c5,b0,a0,c8,c7],0x100000000000000000000000001000),
([W0,c6,c0,c5,b0,a0,c8,c7],0x100000000000000000000000001000),
([D3,c6,c0,c5,b0,a0,c8,c7],0x10019f00000000000000000000000000),
([D4,c6,c0,c5,b0,a0,c8,c7],0x1001a9001000000000000000000000000),
([U8,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([w8,c6,c0,c5,b0,a0,c8,c7],0x100000000000000000000000001000),
([V8,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([D9,c6,c0,c5,b0,a0,c8,c7],0x1000000000000002900000000000000),
([V1,c6,c0,c5,b0,a0,c8,c7],0x100000001d001d0000000000000000000),
([t9,c6,c0,c5,b0,a0,c8,c7],0x100000007a007a1a8000007a00000000000000),
([W8,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([X4,c6,c0,c5,b0,a0,c8,c7],0x1006900000000000000000000000000),
([k4,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([V5,c6,c0,c5,b0,a0,c8,c7],0x100000000000000000000000003000),
([W4,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([o6,c6,s1,c5,b0,a0,c8,c7],0x1000000000000000000000000004900),
([p8,c6,c0,c5,b0,a0,d1,c7],0x10000000007c0007b00000000000020000),
([k4,c6,c0,c5,b0,a0,c7,c9],0x100000000000000000000000001000),
([W7,c6,c0,c5,b0,a0,c8,c7],0x100000003a000000000000000000000),
([D5,c6,c0,c5,b0,a0,c8,c7],0x10000000400400000400000000000000),
([D7,c6,c0,c5,b0,a0,c8,c7],0x1001e00000001e00000000000001a0001c000),
([m6,c6,c0,c5,b0,a0,c8,c7],0x100000004a004b0000000000000000000),
([V4,c6,c0,c5,b0,a0,c8,c7],0x1000003000000000400000000000000),
([k0,c6,c0,c5,b0,a0,c8,c7],0x100001003c00000000293b000004d000000000),
([n4,c6,c0,c5,b0,a0,c7,c9],0x10000101000000100000100000010100000),
([W3,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([X5,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([D1,c6,c0,c5,b0,a0,c7,c9],0x100200000000000000000000000000),
([h7,c6,c0,c5,e3,a0,c8,c7],0x100000000000400000000004002900404040),
([h7,c6,c0,c5,a0,c8,c7,d3],0x10000000000000000000000000000),
([k0,c6,c0,c5,a0,c8,c7,c9],0x100003c00000003b2902900000000000010000),
([U3,c6,c0,c5,b0,a0,c8,c7],0x1001800000000000000480480000480000000),
([T9,c6,c0,c5,b0,a0,c8,c7],0x1000000000000000000000018000000),
([U1,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([T7,c6,c0,c5,b0,a0,c8,c7],0x100000000000000005f05f00005f00000005f),
([c6,c0,V0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,S8,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([k9,c6,c0,b0,a0,c8,c7,d2],0x1000020200000000000000000000000),
([c6,c0,c5,U5,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,X6,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,V3,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,X8,b0,a0,c8,c7],0x100000000005c01d0001d00000000000000),
([c6,c0,c5,T2,b0,a0,c8,c7],0x100000007000000000000000780780000078),
([c6,c0,c5,E1,b0,a0,c8,c7],0x1000000000004a004a000000000000000),
([c6,c0,c5,W5,b0,a0,c8,c7],0x1000000000040404004000004000000000),
([c6,c0,c5,T1,b0,a0,c8,c7],0x10000000000000000000000018c0000018c),
([r9,c6,c5,b0,a0,c8,d1,c7],0x1000004900000000000000000000000),
([o8,c6,c5,b0,a0,c8,c7,c9],0x100002d0001000000000000000000000),
([c6,c0,c5,T8,b0,a0,c8,c7],0x1000000070000700000000000000000),
([c6,c0,c5,U2,b0,a0,c8,c7],0x1000000000007007000000001b003f000003f),
([E2,c0,c5,b0,a0,c8,c7,d3],0x1003001ac00010000000001aa1ab000000000000),
([q2,c0,c5,b0,a0,c8,c7,c9],0x100001b9000100000000019818a019800000000000),
([c6,c0,c5,W6,b0,a0,c8,c7],0x1001e00001e00001e000000000000000000),
([c6,c0,c5,W2,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,X1,a0,c8,c7],0x1000000003000000018f000001e00000000),
([c6,c0,c5,b0,q0,a0,c8,c7],0x10000000000000004b000000000001ae00),
([c6,c0,c5,b0,x2,a0,c8,c7],0x101030001000000300000000000000000),
([c6,c0,c5,b0,X9,a0,c8,c7],0x10100000030000000000000000003000),
([c6,c0,c5,b0,D8,a0,c8,c7],0x100100001a01a00004f004f0000000000001a000),
([c6,c0,c5,b0,V6,a0,c8,c7],0x1000000000000028000000000000000),
([c6,c0,c5,b0,C7,a0,c8,c7],0x1000018000000000000000000790790000079),
([c6,c0,c5,b0,T4,a0,c8,c7],0x100000000000000000000005e05e005e0005e),
([c6,c0,c5,b0,m5,a0,c8,c7],0x10019e0000000003e0000010001000000000),
([c6,c0,c5,b0,e9,a0,c8,c7],0x1004f0000018d00001003e4f03e18d0000003e00000000),
([c6,c0,c5,b0,Y0,a0,c8,c7],0x1003a00000003a0000000000000000000),
([c6,c0,c5,b0,X7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,U6,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,p9,a0,c8,c7],0x10000000001c01c000000000000000000),
([c6,c0,c5,b0,k8,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,h9,c8,c7],0x1000010001c01c00000028028000000000001c1af00),
([c6,c0,c5,b0,a0,c8,U7,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,X2,c7],0x1000000003000003a000000000000000),
([c6,c0,c5,b0,a0,c8,q1,c7],0x1000000000002e00000000000000000),
([c6,c0,c5,b0,a0,c8,T3,c7],0x102c000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,V7,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,E3,c7],0x1000000000000000000002900000000),
([c6,c0,c5,b0,a0,c8,S9,c7],0x102c000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,D6,c7],0x1000000000000003d00000000000000),
([c6,c0,c5,b0,a0,c8,T5,c7],0x102c000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,U4,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,t8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,j2,c7],0x100019000000003019002e00000000000000),
([c6,c0,c5,b0,a0,c8,d9,c7],0x100000000000190001900000000000000),
([c6,c0,c5,b0,a0,c8,j8,c7],0x1000000000001f0001f0000001f00000000),
([c6,c0,c5,b0,a0,c8,j9,c7],0x100000000000003d000000000000000),
([c6,c0,c5,b0,a0,c8,c7,x3],0x100000001000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,D2],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,V9],0x1000000001a00000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,w9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,T0],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,V2],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,S7],0x1000000000000000000000000019d000),
([c6,c0,c5,b0,a0,c8,c7,U9],0x100000000000000000002f000000000),
([c6,c0,c5,b0,a0,c8,c7,T6],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,U0],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,c7,d2],0x100300202001000005000050005000000000),
([j4,c0,c5,b0,a0,c8,c7,d3],0x1002c00180000000000001b39000000000000),
([c6,c0,c5,b0,a0,c8,c7,l4],0x100000001000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,s0],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,c8,c7,c9],0x100001a00000000000018b01bb00000000000),
([c6,d8,c5,b0,a0,c8,c7,c9],0x100002d00010010000000000000000000),
([f3,c0,c5,b0,a0,c8,c7,c9],0x1000018000100100000001b3901b800000000000),
([c6,c0,c5,b0,a0,c8,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,j7],0x100000001000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,k5],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,d1,c7,c9],0x10000200000000003d00000000000000),
([c6,c0,c5,b0,a0,d5,c7,c9],0x10000000000000000000000000000),
([c6,c0,b0,d4,a0,c8,c7,d2],0x100002020001000000200000000000000),
([c6,c0,b0,a0,c8,d1,c7,d2],0x100030000202002000000000000000000),
([c6,c5,b0,d6,a0,i4,c8,c7],0x10000000000000000000055d00000000),
([k4,k1,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000000000001a),
([D9,h7,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000000030000),
([o6,h7,c6,c0,c5,b0,a0,c8,c7],0x100000000000000000000000000000000004001),
([k4,h7,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000000030000),
([D5,h7,c6,c0,c5,b0,a0,c8,c7],0x100005b000000000000000000000040000000000),
([D7,h7,c6,c0,c5,b0,a0,c8,c7],0x100001c000000000000000000001e000001a00000400),
([k4,k9,c6,c0,c5,b0,a0,c8,c7],0x100000001d00000000000000000000000000000),
([n4,k9,c6,c0,c5,b0,a0,c8,c7],0x1000005b004a00000000000000000000000000004c0),
([h7,k9,c6,c0,c5,b0,a0,c8,c7],0x10000000400000000000000000000000000000),
([o6,c6,c0,c5,b0,q0,a0,c8,c7],0x1000000000000000000000000000000000001ad0),
([D4,c6,c0,c5,b0,d4,a0,c8,c7],0x1000000000000000000000000000000000000),
([t9,c6,c0,c5,b0,d4,a0,c8,c7],0x100000000000000000000000000000000000059),
([k4,c6,c0,c5,b0,d4,a0,c8,c7],0x10000000000000000000000000000000030000),
([p8,c6,c0,c5,b0,d6,a0,c8,c7],0x100000000000000000007b00000000000000000),
([k4,c6,c0,c5,b0,d6,a0,c8,c7],0x1003a000000000000000001d00000000000000000),
([X0,c6,c0,c5,b0,d6,a0,c8,c7],0x10068000000000000000006800000000000000000),
([n4,c6,c0,c5,b0,d6,a0,c8,c7],0x1004b0000001c000000000004a000000000000000002b),
([h7,c6,c0,c5,b0,d6,a0,c8,c7],0x1001e000001c000000000000400000000000000000),
([o6,c6,c0,c5,b0,a0,c8,q1,c7],0x10000006900000000000000000000000000000690),
([w8,c6,c0,c5,b0,a0,c8,d1,c7],0x1000000000000000007b0000000000000000000),
([r8,c6,c0,c5,b0,a0,c8,d5,c7],0x100005a000001000000000000000000000000000),
([o6,c6,c0,c5,b0,a0,c8,c7,x3],0x10000006800000000000000000000000000000680),
([o6,c6,c0,c5,b0,a0,c8,c7,d3],0x100000000000000000000000000000000000380),
([k1,c6,c0,c5,b0,a0,c8,c7,c9],0x100000000000000000000007d00000001a0000000),
([m6,c6,c0,c5,b0,a0,c8,d1,c7],0x1000000000000000004a0000000000000000000),
([h7,c6,c0,c5,b0,a0,c8,d1,c7],0x100000000000000000400000000000001000000),
([k9,c6,c0,c5,b0,a0,e6,c8,c7],0x1000000000001900000000000004c000000000000),
([k9,c6,c0,c5,b0,a0,c8,d5,c7],0x10000000005b001f0000000000000000000000000),
([c6,c0,c5,b0,e9,d4,a0,c8,c7],0x10000000000000000000003e00000000000059000),
([c6,c0,c5,b0,d4,a0,c8,c7,c9],0x100000000000000000000000000000590000000),
([c6,c0,c5,b0,d6,a0,h9,c8,c7],0x1000018e0000001000000000000000018e000002b00000),
([c6,c0,c5,b0,d6,a0,e6,c8,c7],0x10000690000000000000050000000019000002b00000),
([c6,c0,c5,b0,d6,a0,c8,d5,c7],0x100005a0000000001c00000000000001f0000000000),
([c6,c0,c5,b0,d6,a0,c8,j9,c7],0x100002d00000000000000000000002d00002b000000),
([c6,c0,c5,b0,d6,a0,c8,c7,d3],0x100000001a0000000000000000000380002b0000000),
([c6,c0,c5,b0,d6,a0,c8,c7,c9],0x1000000000001c0000000000000002f0002b0000000),
([c6,c0,c5,b0,p9,a0,c8,c7,d3],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,k8,a0,c8,c7,c9],0x100000000000000000000002d00000000000000),
([c6,c0,c5,b0,a0,c8,j2,d1,c7],0x10000000000000000000190000190000000000000),
([c6,c0,c5,b0,a0,c8,d1,c7,d3],0x100000000000000000000000038000000000000),
([c6,c0,c5,b0,a0,c8,d5,c7,d2],0x100000005a000000010001f0000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D7 : List StD := ([
([k4,F0,c6,c0,c5,b0,a0],0x1000000000000000000000),
([D3,h7,c6,c0,c5,a0,c8],0x1000000000000000000000),
([k0,o8,c6,c5,a0,c8,c7],0x1000000000000000000000),
([r8,c6,c0,c5,b0,D8,c8],0x10000000000001a000001a0000),
([k0,q2,c0,c5,a0,c8,c7],0x1000000000000000000000),
([F0,c6,c0,c5,b0,a0,c7],0x10000000000000000000003),
([h7,E0,c0,c5,a0,c8,c7],0x1000000000000000000000),
([h7,j4,c0,c5,a0,c8,c7],0x1000000000000000000000),
([Y1,c6,c0,c5,a0,c8,c7],0x1000000000000000000000),
([Y3,c6,c0,c5,a0,c8,c7],0x1000000000000000000000),
([Y2,c6,c0,c5,a0,c8,c7],0x1000000000000000000000),
([k0,c6,d8,c5,a0,c8,c7],0x100000003b00000000000000),
([k0,f3,c0,c5,a0,c8,c7],0x1000000000000000000000),
([k0,c6,c0,c5,a0,c8,c7],0x1000000000000000000000),
([Z2,c6,c0,c5,a0,c8,c7],0x1000000000000000000000),
([h7,c6,c0,c5,a0,c8,D2],0x1000000000000000000000),
([h7,c6,c0,c5,a0,c8,w9],0x1000000000000000000000),
([n4,c6,c0,c5,a0,E3,c7],0x1000000000000000000000),
([k9,c6,c0,b0,d0,c8,c7],0x100200000005000000000000),
([o8,q2,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,a01,b0,c8,c7],0x100000005d05d05d000000000000),
([o8,f3,c5,b0,a0,c8,c7],0x1000000000000000000000),
([q2,c0,c5,d7,a0,c8,c7],0x10000010000000000000000),
([q2,d8,c5,b0,a0,c8,c7],0x10000000000018a0000000000),
([c6,c0,c5,b0,n5,c8,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,c8,c7],0x100000100000018b0000000000),
([c6,c0,c5,b0,k3,c8,c7],0x1000000000000000000000),
([f3,d8,c5,b0,a0,c8,c7],0x10000010000001b0000000000),
([c6,c0,c5,a07,a0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,b0,a0,i5,c7],0x100000006a19c006a19b000001886a0000000),
([c6,c0,b0,d4,d0,c8,c7],0x100200100000100005005000000),
([c6,c0,b0,e9,a0,c8,d2],0x1004f00000000000003e000000),
([c6,c0,b0,d0,c8,d1,c7],0x10300020030000000050000000),
([c6,c0,b0,a0,c8,j2,d2],0x105c0019000000000000000000),
([c6,c0,b0,a0,d9,c7,c9],0x1000000000000000000000),
([c6,c5,b0,d0,i6,c8,c7],0x100000050000050505005000000),
([p8,k4,c6,c0,c5,b0,d6,a0],0x1000000006f00000000000000000000),
([a0f,k0,c6,c0,c5,a0,c8,c7],0x10000000000000000000000000000),
([a0g,k0,c6,c0,c5,a0,c8,c7],0x10000000000000000003c0000000000),
([k1,k0,c6,c0,c5,a0,c8,c7],0x10000000000000000000000000000),
([m6,h7,c6,c0,c5,a0,c8,c7],0x10000000000000000000000000000),
([w8,r9,c6,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([m6,r9,c6,c5,b0,a0,c8,c7],0x10000000000000000000000000006b0),
([k9,c6,c0,c5,b0,x2,a0,c8],0x10000000000000000000000000000),
([x4,c6,c0,c5,b0,e9,a0,c7],0x10000000000000000002c0000000000),
([h7,c6,c0,c5,b0,e9,a0,c8],0x10000000000000000000000000000),
([m6,Y7,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([a0d,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([a02,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([Z4,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([Y8,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([a0c,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([h7,c6,c0,c5,q0,a0,c8,c7],0x10000000000000000000000000000),
([n4,c6,c0,c5,b0,a0,D6,c7],0x10000000000000000000000000000),
([n4,c6,c0,c5,b0,a0,j9,c7],0x10000000000000000000000000000189),
([m6,c6,c0,c5,b0,a0,c7,c9],0x10000000000000000000000000000),
([Z8,c6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([m6,Y6,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([k0,c6,c0,c5,d4,a0,c8,c7],0x10000000000000000000000000000),
([k0,c6,c0,c5,d6,a0,c8,c7],0x1000000000000003b2900000000000000),
([k0,c6,c0,c5,k8,a0,c8,c7],0x10000000000000000000000000000),
([h7,c6,c0,c5,a0,h9,c8,c7],0x10000000000000000000000000000),
([t9,c6,c0,b0,a0,c8,c7,d2],0x10000000000000000000000000000),
([m6,c6,c0,b0,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,Z7,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,E1,b0,a0,c7,c9],0x10000000000000000000000000000),
([o8,c6,c5,b0,d6,a0,c8,c7],0x100000000000000000000000002f000),
([o8,c6,c5,b0,k8,a0,c8,c7],0x10000000000000000000000000000),
([r9,c6,c5,b0,a0,c8,j2,c7],0x1000000000000000006b00000000000),
([Y5,c0,c5,b0,e9,a0,c8,c7],0x1000002c00000000000000000000000),
([a09,c0,c5,b0,a0,c8,q1,c7],0x10000000000000000000000000000),
([Z1,c0,c5,b0,a0,c8,j2,c7],0x10000000000000000000000000000),
([a04,c0,c5,b0,q0,a0,c8,c7],0x10000000000000000000000000000),
([E2,c0,c5,b0,p9,a0,c8,c7],0x10000000000000000000000000000),
([q2,c0,c5,b0,k8,a0,c8,c7],0x10000000000000000000000000000),
([a0b,c0,c5,b0,a0,h9,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,x2,d6,a0,c8],0x10000000000000000000000000000),
([a03,c0,c5,b0,q0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,Y9,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,Z3,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a05,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a06,a0,c8,c7],0x10000000000000000000000000000),
([c6,s1,c5,b0,q0,a0,c8,c7],0x100000000000000000000000006d000),
([c6,c0,c5,b0,e9,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,E5,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,e9,a0,i5,c7],0x1000000000000005c18800000000000000),
([c6,c0,c5,b0,d4,a0,i5,c7],0x10000000000000005c0000000000000),
([c6,c0,c5,b0,d6,a0,c8,w9],0x10000000000000000000000000000),
([c6,c0,c5,d7,k8,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a0e,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,Z9,c8,c7],0x10000000000000000000000000000),
([E8,c0,c5,b0,a0,h9,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a0h,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,n6,c8,c7],0x100002800000000000000000000580000),
([c6,c0,c5,b0,a0,F1,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,q1,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a00,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,Y4,c7],0x10000000000000000000000000000),
([c6,s1,c5,b0,a0,c8,q1,c7],0x1000000000000000000000006d00000),
([c6,c0,c5,b0,a0,c8,Z5,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,j2,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,E6,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,d5,c7],0x100000000010000000000000000000),
([c6,c0,c5,b0,a0,c8,Z6,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a0a,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,E4,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,E7,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,j9,c7],0x10000000000000000000000001890000),
([c6,c0,c5,b0,d0,c8,m7,c7],0x1000000000000000000000005800000),
([c6,s1,c5,b0,a0,c8,c7,x3],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,Z0,d1,c7],0x10000000000000000000000000000),
([c6,c0,c5,a0,h9,c8,d5,c7],0x10000000000000000000000000000),
([c6,c0,b0,E9,a0,c8,d9,c7],0x10000000190019000000000001900000000),
([c6,c0,b0,d6,a0,c8,d9,c7],0x100002e00000000000000001900000000),
([c6,c0,b0,a0,c8,j2,d9,c7],0x1000000190000000000000000000000),
([c6,c5,b0,a0,i4,h9,c8,c7],0x10000000000000000000000006e0000),
([c6,c5,b0,a0,i4,c8,j9,c7],0x100000002d00000000000000006e00000),
([c6,c5,b0,d0,i6,c8,c7,d2],0x100000006c000000000000000000000),
([c0,c5,b0,e9,l5,a0,c8,c7],0x10000000000000000000019a00000000),
([c0,c5,b0,a0,c8,q1,a08,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,j2,q3,c7],0x10000007f0000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D6 : List StD := ([
([c6,c0,b0,e9,d0,c8],0x100000100000119900000),
([a0i,c6,c0,b0,e9,a0,c8],0x1000000000000000000000),
([x4,c6,c0,b0,e9,a0,d2],0x1000000000000000000000),
([t9,c6,c0,b0,d0,c8,c7],0x1000000000000000000000),
([a0k,c6,c0,b0,a0,c8,d9],0x1000000000000000000000),
([m6,c6,c0,b0,d0,c8,c7],0x1000000000000000000000),
([a0j,c6,b0,d0,i6,c8,c7],0x1000000000000000000000),
([k9,c6,b0,d0,i6,c8,c7],0x1000000000000000000000),
([c6,c0,b0,e9,a0,i5,d2],0x1000000000000000000000),
([c6,c0,b0,a0,d9,j9,c7],0x1000000000000000000000),
([c6,c0,b0,d0,d1,m7,c7],0x1000000000000000000000),
([c6,c0,d4,d0,n6,c8,c7],0x100002800000000000000000),
([c6,c0,a0,F2,c8,d9,c7],0x1000000000000000000000),
([c6,c5,b0,i6,c8,m7,c7],0x1000000000000000000000),
([c0,c5,b0,l5,a0,i5,c7],0x1000000000000000000000),
([c6,b0,d4,d0,i6,c8,c7],0x1000000000000000000000),
([c6,b0,d0,i6,c8,d1,c7],0x1000000000000000000000),
([c0,b0,e9,l5,a0,c8,d2],0x1000000000000000000000),
([c0,b0,a0,c8,j2,q3,d2],0x10000007f000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D5 : List StD := ([
([x4,c6,c0,b0,e9,d0],0x1000000000000000),
([c6,c0,b0,e9,d0,i5],0x1000000000000000),
([c6,c0,e9,d0,n6,c8],0x1000000000000000),
([c6,b0,d0,F3,c8,c7],0x1000000000000000),
([c6,b0,i6,d1,m7,c7],0x1000000000000000),
([c0,b0,e9,l5,d0,c8],0x1000000000000000),
([c0,b0,l5,a0,i5,d2],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D4 : List StD := ([
([c0,b0,l5,d0,i5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D3 : List StD := []
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := by intro s h; cases h
theorem b16_C4x0:lv true b16_T b16_t 3 b16_D3 b16_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 24 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
theorem b16_C5x0:lv true b16_T b16_t 4 b16_D4 b16_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 24 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_C6x0:lv true b16_T b16_t 5 b16_D5 b16_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN true b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 24 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
theorem b16_C7x0:lv true b16_T b16_t 6 b16_D6 b16_D7 0:=lF (by decide +kernel)
theorem b16_C7x1:lv true b16_T b16_t 6 b16_D6 b16_D7 1:=lF (by decide +kernel)
theorem b16_C7x2:lv true b16_T b16_t 6 b16_D6 b16_D7 2:=lF (by decide +kernel)
theorem b16_C7x3:lv true b16_T b16_t 6 b16_D6 b16_D7 3:=lF (by decide +kernel)
theorem b16_C7x4:lv true b16_T b16_t 6 b16_D6 b16_D7 4:=lF (by decide +kernel)
theorem b16_C7x5:lv true b16_T b16_t 6 b16_D6 b16_D7 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN true b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 24 b16_D7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  · exact b16_C7x1
  · exact b16_C7x2
  · exact b16_C7x3
  · exact b16_C7x4
  · exact b16_C7x5
  ))
theorem b16_C8x0:lv true b16_T b16_t 7 b16_D7 b16_D8 0:=lF (by decide +kernel)
theorem b16_C8x1:lv true b16_T b16_t 7 b16_D7 b16_D8 1:=lF (by decide +kernel)
theorem b16_C8x2:lv true b16_T b16_t 7 b16_D7 b16_D8 2:=lF (by decide +kernel)
theorem b16_C8x3:lv true b16_T b16_t 7 b16_D7 b16_D8 3:=lF (by decide +kernel)
theorem b16_C8x4:lv true b16_T b16_t 7 b16_D7 b16_D8 4:=lF (by decide +kernel)
theorem b16_C8x5:lv true b16_T b16_t 7 b16_D7 b16_D8 5:=lF (by decide +kernel)
theorem b16_C8x6:lv true b16_T b16_t 7 b16_D7 b16_D8 6:=lF (by decide +kernel)
theorem b16_C8x7:lv true b16_T b16_t 7 b16_D7 b16_D8 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN true b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 24 b16_D8 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  · exact b16_C8x1
  · exact b16_C8x2
  · exact b16_C8x3
  · exact b16_C8x4
  · exact b16_C8x5
  · exact b16_C8x6
  · exact b16_C8x7
  ))
theorem b16_C9x0:lv true b16_T b16_t 8 b16_D8 b16_D9 0:=lF (by decide +kernel)
theorem b16_C9x1:lv true b16_T b16_t 8 b16_D8 b16_D9 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I9 : LevelN true b16_T 9 b16_D9 := levelStep b16_B b16_W b16_I8 (chunks 24 b16_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C9x0
  · exact b16_C9x1
  ))
theorem b16_C10x0:lv true b16_T b16_t 9 b16_D9 b16_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I10 : LevelN true b16_T 10 b16_D10 := levelStep b16_B b16_W b16_I9 (chunks 24 b16_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C10x0
  ))
theorem b16_L : LowN true b16_R b16_T 11 := lowSearch b16_B b16_I10 (by decide +kernel)
def b17_T : Nat := 0xfefefeaafcccf000fefefeaafcccf000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5]
def b17_E : List (Nat × Nat × Nat) := [(0,32,33),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,1,33)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN false b17_R b17_T (0x5555555555555555,7,[5, 1, 2, 3, 4]) := mkSlice (w:=0) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S1 : SliceN false b17_R b17_T (0xcccccccccccccccc,5,[0, 2, 3, 5, 4]) := mkSlice (w:=2) b17_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b17_S2 : SliceN false b17_R b17_T (0x3333000033330000,4,[0, 3, 2, 5]) := mkSlice (w:=16) b17_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b17_S3 : SliceN false b17_R b17_T (0xcccc0000cccc,4,[0, 2, 3, 5]) := mkSlice (w:=2) b17_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b17_S4 : SliceN false b17_R b17_T (0xf000f000f000f00,4,[0, 4, 1, 5]) := mkSlice (w:=8) b17_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b17_S5 : SliceN false b17_R b17_T (0xf000f000f000f0,4,[0, 1, 4, 5]) := mkSlice (w:=4) b17_B b1_B (lower_down b1_L) (by decide +kernel)
def b17_Z : List SliceD := [(0x5555555555555555,7,[5, 1, 2, 3, 4]),(0xcccccccccccccccc,5,[0, 2, 3, 5, 4]),(0x3333000033330000,4,[0, 3, 2, 5]),(0xcccc0000cccc,4,[0, 2, 3, 5]),(0xf000f000f000f00,4,[0, 4, 1, 5]),(0xf000f000f000f0,4,[0, 1, 4, 5])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(5,[]),(3,[]),(1,[]),(0,[]),(0,[(0,1,4)]),(0,[(0,2,3)]),(0,[(0,1,4),(1,0,5)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(1,3,4)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,0,5)]),(0,[(0,1,4),(1,3,5)]),(0,[(0,0,1),(1,2,5)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(1,3,4),(0,1,5)]),(0,[(1,3,4),(0,0,5)]),(0,[(0,0,3),(1,4,5)]),(0,[(1,0,3),(0,2,5)])]
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[],[(42,21,56,18,38,12),(52,11,56,12,38,18)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(38,0),(44,0),(26,0),(20,0),(0,5),(14,0),(13,0),(9,0)],0x1010151012001fd0101015101200000000000000000000000000000000000000101011102000fdf0101011102000000000000000000000000000000000000000100011100000fbf01000111000000000000000000000000000000000000000020202aa06440f00020202aa06440f000000000000000000000000000000000000001004500030fef0001004500000000000000000000000000000000000000000101014003330bfa0101014000000000000000000000000000000000000000000100014503220fcc0100000000000000000000000000000000000000000000000100001503330abf01000000000000000000000000000000000000000000000002320eaa0000000002320eaa0000000000000000000000000000000000000000005402220ccc0000005402220ccc00000000000000000000000000000000000000005402300cf00000005402300cf00000000000000000000000000000000000101014003000f000101014003000f00000000000000000000000000000000000040404000ccc3000040404000ccc300000000000000000000000000000000000020202aa04441000020202aa04441000))
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := [0,1,2,3,4,5,165,6,7,8,9,10,181]
def b17_P : List Nat := [12,14,17,19,20,166,21,22,23,24,25,26,27,28,11,13,15,16,18]
noncomputable def b17_D8 : List StD := ([
([c6,c0,c5,b0,a0,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D7 : List StD := ([
([c6,g8,c0,c5,b0,a0,c8],0x1000000000000000000000),
([c6,o0,c0,c5,b0,a0,c8],0x100000000000000001000001),
([c6,h8,c0,c5,b0,a0,c8],0x1000000000000000000000),
([c6,q4,c0,c5,b0,a0,c8],0x100000000000000002000002),
([c6,c0,p6,c5,b0,a0,c8],0x1000000000000000000000),
([c6,c0,e5,c5,b0,a0,c8],0x1000000000000000000000),
([c6,c0,u2,c5,b0,a0,c8],0x1000000000000000000000),
([c6,c0,c5,k7,b0,a0,c8],0x100000000000000001f00000),
([c6,c0,c5,l8,b0,a0,c8],0x1000000000000000000000),
([c6,c0,c5,g9,b0,a0,c8],0x100000000000000003000300),
([c6,c0,c5,b0,e3,a0,c8],0x100000000000000002800000),
([c6,c0,c5,b0,d4,a0,c8],0x1000000000000000000000),
([c6,c0,c5,b0,l0,a0,c8],0x1000000000000000000000),
([c6,c0,c5,b0,a0,l7,c8],0x1000000000000000000000),
([c6,c0,c5,b0,a0,g0,c8],0x1000000000000000000000),
([c6,c0,c5,b0,a0,j3,c8],0x100000000000000002a00000),
([c6,c0,c5,b0,a0,c8,k2],0x100000000000000000290000),
([c6,c0,c5,b0,a0,c8,d1],0x1000000000000000000000),
([c6,c0,c5,b0,a0,c8,d5],0x1000000000000000002b0000),
([c6,c0,c5,b0,a0,c8,i7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D6 : List StD := ([
([c6,c0,c5,A9,b0,c8],0x1000000000000000),
([c6,c0,c5,A8,a0,c8],0x10000000000040000),
([c6,c0,w6,b0,a0,c8],0x1000000000000000),
([c6,w5,c5,b0,a0,c8],0x1000000000001b0000),
([c6,c0,c5,b0,x6,c8],0x100000000000190000),
([c6,c0,c5,x7,a0,c8],0x1000000000000000),
([c6,c0,a0o,b0,a0,c8],0x1000000000001e0000),
([c6,a0p,c5,b0,a0,c8],0x1000000000000000),
([c6,c0,c5,b0,a0,x5],0x1000000000000000),
([c6,c0,c5,b0,a0,u4],0x1000000000000000),
([c6,c0,c5,b0,w4,c8],0x1000000000000000),
([c6,c0,c5,b0,a0n,c8],0x1000000000001d0000),
([c6,c0,c5,m0,a0,c8],0x10000000000070000),
([c6,c0,c5,a0,u5,c8],0x1000000000000000),
([c6,c0,B3,b0,a0,c8],0x1000000000000000),
([c6,c0,u3,b0,a0,c8],0x100000000000180000),
([c0,t7,c5,b0,a0,c8],0x10000000600000000),
([c0,B2,c5,b0,a0,c8],0x1000000000000000),
([c6,c5,w3,b0,a0,c8],0x1000000000001a0000),
([c6,c5,a0m,b0,a0,c8],0x1000000000000000),
([c0,c5,w1,b0,a0,c8],0x1000000000000000),
([c0,c5,m8,b0,a0,c8],0x1000000000000000),
([c6,c0,c5,a0l,b0,a0,c8],0x10000000000000000500000),
([c6,c0,c5,b0,a0,F4,c8],0x100000000000000001c00000),
([c6,c0,c5,b0,a0,c8,x5],0x1000000000000000000000),
([c6,c0,c5,b0,a0,c8,u4],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D5 : List StD := []
theorem b17_I5 : LevelN false b17_T 5 b17_D5 := by intro s h; cases h
theorem b17_C6x0:lv false b17_T b17_t 5 b17_D5 b17_D6 0:=lF (by decide +kernel)
theorem b17_C6x1:lv false b17_T b17_t 5 b17_D5 b17_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN false b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 24 b17_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  · exact b17_C6x1
  ))
theorem b17_C7x0:lv false b17_T b17_t 6 b17_D6 b17_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I7 : LevelN false b17_T 7 b17_D7 := levelStep b17_B b17_W b17_I6 (chunks 24 b17_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C7x0
  ))
theorem b17_C8x0:lv false b17_T b17_t 7 b17_D7 b17_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN false b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 24 b17_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  ))
theorem b17_L : LowN false b17_R b17_T 9 := lowSearch b17_B b17_I8 (by decide +kernel)
def b18_T : Nat := 0xfff0faf0ffc00000fff0faf0ffc00000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5]
def b18_E : List (Nat × Nat × Nat) := [(0,40,41),(1,20,22),(2,18,22),(3,16,24),(4,6,22),(5,4,36)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0x5555555555555555,5,[1, 3, 5, 2, 4]) := mkSlice (w:=0) b18_B b6_B b6_L (by decide +kernel)
theorem b18_S1 : SliceN true b18_R b18_T (0x4444444444444444,4,[3, 5, 2, 4]) := mkSlice (w:=2) b18_B b1_B b1_L (by decide +kernel)
theorem b18_S2 : SliceN true b18_R b18_T (0x2222222222222222,4,[2, 4, 3, 5]) := mkSlice (w:=1) b18_B b1_B b1_L (by decide +kernel)
def b18_Z : List SliceD := [(0x5555555555555555,5,[1, 3, 5, 2, 4]),(0x4444444444444444,4,[3, 5, 2, 4]),(0x2222222222222222,4,[2, 4, 3, 5])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x30faf0000000000030faf0000000000000000000000000000000000000000005000030ffc0000005000030ffc00000000000000000000000000000000000000f000a003fc000000f000a003fc000000000000000000000000000000000000000f050f003c0000000f050f003c00000000000000000000000000000000000000030103000c000000030103000c000000000000000000000000000000000000000100a100040000000100a1000400000))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := [1,0,2]
noncomputable def b18_D6 : List StD := ([
([c6,c0,c5,b0,a0,c8],0x10000000310310310130210210210210)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D5 : List StD := []
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := by intro s h; cases h
theorem b18_C6x0:lv true b18_T b18_t 5 b18_D5 b18_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN true b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 24 b18_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  ))
theorem b18_L : LowN true b18_R b18_T 7 := lowSearch b18_B b18_I6 (by decide +kernel)
def b19_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b19_R : List Nat := [0, 1, 2, 3]
def b19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
def b19_Z : List SliceD := []
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  intro s h; cases h
def b19_C : List (Nat × List (Nat × Nat × Nat)) := []
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [181]
def b19_P : List Nat := []
noncomputable def b19_D4 : List StD := ([
([c6,c0,c5,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D3 : List StD := ([
([p7,c6,c0,b0],0x1000000),
([p5,c6,c5,b0],0x1000000),
([l6,c0,c5,b0],0x1000000),
([c6,c0,b0,d4],0x1000000),
([c6,c5,b0,e3],0x1000000),
([c0,c5,b0,e8],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D2 : List StD := ([
([c6,e3,d4],0x1000),
([c0,e8,d4],0x1000),
([c5,e8,e3],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D1 : List StD := []
theorem b19_I1 : LevelN true b19_T 1 b19_D1 := by intro s h; cases h
theorem b19_C2x0:lv true b19_T b19_t 1 b19_D1 b19_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I2 : LevelN true b19_T 2 b19_D2 := levelStep b19_B b19_W b19_I1 (chunks 24 b19_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C2x0
  ))
theorem b19_C3x0:lv true b19_T b19_t 2 b19_D2 b19_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I3 : LevelN true b19_T 3 b19_D3 := levelStep b19_B b19_W b19_I2 (chunks 24 b19_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C3x0
  ))
theorem b19_C4x0:lv true b19_T b19_t 3 b19_D3 b19_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I4 : LevelN true b19_T 4 b19_D4 := levelStep b19_B b19_W b19_I3 (chunks 24 b19_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C4x0
  ))
theorem b19_L : LowN true b19_R b19_T 5 := lowSearch b19_B b19_I4 (by decide +kernel)
def b20_T : Nat := 0xfffffec0fffffec0fffffec0fffffec0
def b20_R : List Nat := [0, 1, 2, 3, 4]
def b20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b20_B b19_B b19_L (by decide +kernel)
def b20_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x13f0000013f0000013f0000013f00000000000000000000000000000000000000013e0000013e0000013e0000013e0000000000000000000000000000000000000012c0000012c0000012c0000012c000000000000000000000000000000000000004c0000004c0000004c0000004c00000000000000000000000000000000000000240000002400000024000000240))
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := []
def b20_P : List Nat := [0]
noncomputable def b20_D5 : List StD := ([
([c6,c0,c5,b0,a0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
def b20_D4 : List StD := []
theorem b20_I4 : LevelN true b20_T 4 b20_D4 := by intro s h; cases h
theorem b20_C5x0:lv true b20_T b20_t 4 b20_D4 b20_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I5 : LevelN true b20_T 5 b20_D5 := levelStep b20_B b20_W b20_I4 (chunks 24 b20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C5x0
  ))
theorem b20_L : LowN true b20_R b20_T 6 := lowSearch b20_B b20_I5 (by decide +kernel)
def b21_T : Nat := 0xffffffccfffaffc0fefceeccf0f00000
def b21_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b21_E : List (Nat × Nat × Nat) := [(0,40,41),(1,32,34),(2,16,20),(3,33,41),(4,4,20),(5,2,34),(6,6,70)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN false b21_R b21_T (0x55555555555555555555555555555555,9,[3, 1, 4, 2, 5, 6]) := mkSlice (w:=0) b21_B b17_B b17_L (by decide +kernel)
theorem b21_S1 : SliceN false b21_R b21_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]) := mkSlice (w:=1) b21_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b21_S2 : SliceN false b21_R b21_T (0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 6, 2, 5, 1, 4]) := mkSlice (w:=0) b21_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b21_S3 : SliceN false b21_R b21_T (0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]) := mkSlice (w:=0) b21_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b21_S4 : SliceN false b21_R b21_T (0x11111111111111111111111111111111,5,[5, 2, 3, 6, 4]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S5 : SliceN false b21_R b21_T (0x88888888888888888888888888888888,6,[3, 2, 4, 6, 5]) := mkSlice (w:=3) b21_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b21_S6 : SliceN false b21_R b21_T (0x5050505050505050505050505050505,5,[4, 1, 3, 6, 5]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S7 : SliceN false b21_R b21_T (0x50505050505050505050505050505050,5,[3, 5, 1, 6, 4]) := mkSlice (w:=4) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S8 : SliceN false b21_R b21_T (0x550055005500550055005500550055,7,[6, 1, 4, 2, 5]) := mkSlice (w:=0) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S9 : SliceN false b21_R b21_T (0x5555000055550000555500005555,5,[2, 3, 5, 1, 6]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S10 : SliceN false b21_R b21_T (0x55550000555500005555000055550000,5,[1, 3, 6, 5, 2]) := mkSlice (w:=16) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S11 : SliceN false b21_R b21_T (0x55555555000000005555555500000000,5,[2, 3, 6, 4, 1]) := mkSlice (w:=32) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S12 : SliceN false b21_R b21_T (0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]) := mkSlice (w:=1) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S13 : SliceN false b21_R b21_T (0x3030303030303030303030303030303,7,[4, 0, 5, 3, 6]) := mkSlice (w:=0) b21_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b21_S14 : SliceN false b21_R b21_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 6, 2, 5]) := mkSlice (w:=2) b21_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b21_S15 : SliceN false b21_R b21_T (0x33330000333300003333000033330000,7,[0, 3, 5, 6, 2]) := mkSlice (w:=16) b21_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b21_S16 : SliceN false b21_R b21_T (0x333333330000000033333333,5,[0, 2, 3, 6, 4]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S17 : SliceN false b21_R b21_T (0xcccccccc00000000cccccccc,6,[0, 3, 4, 2, 6]) := mkSlice (w:=2) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S18 : SliceN false b21_R b21_T (0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 6, 3, 5]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S19 : SliceN false b21_R b21_T (0xf0f00000f0f00000f0f00000f0f0000,7,[0, 3, 1, 5, 6]) := mkSlice (w:=16) b21_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b21_S20 : SliceN false b21_R b21_T (0xf0f0f0f000000000f0f0f0f00000000,5,[0, 4, 6, 3, 1]) := mkSlice (w:=32) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S21 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 5, 4, 3]) := mkSlice (w:=64) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S22 : SliceN false b21_R b21_T (0xff000000ff000000ff000000ff0000,5,[0, 1, 5, 6, 2]) := mkSlice (w:=16) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S23 : SliceN false b21_R b21_T (0xff00ff0000000000ff00ff,6,[0, 1, 6, 2, 4]) := mkSlice (w:=0) b21_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b21_S24 : SliceN false b21_R b21_T (0xff00ff00ff00ff0000000000000000,5,[0, 2, 5, 1, 4]) := mkSlice (w:=64) b21_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b21_S25 : SliceN false b21_R b21_T (0xffffffff0000000000000000,5,[0, 1, 2, 4, 3]) := mkSlice (w:=64) b21_B b7_B (lower_down b7_L) (by decide +kernel)
def b21_Z : List SliceD := [(0x55555555555555555555555555555555,9,[3, 1, 4, 2, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 6, 2, 5, 1, 4]),(0xffff0000ffff0000ffff0000ffff,7,[0, 2, 1, 3, 6, 5]),(0x11111111111111111111111111111111,5,[5, 2, 3, 6, 4]),(0x88888888888888888888888888888888,6,[3, 2, 4, 6, 5]),(0x5050505050505050505050505050505,5,[4, 1, 3, 6, 5]),(0x50505050505050505050505050505050,5,[3, 5, 1, 6, 4]),(0x550055005500550055005500550055,7,[6, 1, 4, 2, 5]),(0x5555000055550000555500005555,5,[2, 3, 5, 1, 6]),(0x55550000555500005555000055550000,5,[1, 3, 6, 5, 2]),(0x55555555000000005555555500000000,5,[2, 3, 6, 4, 1]),(0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]),(0x3030303030303030303030303030303,7,[4, 0, 5, 3, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 4, 6, 2, 5]),(0x33330000333300003333000033330000,7,[0, 3, 5, 6, 2]),(0x333333330000000033333333,5,[0, 2, 3, 6, 4]),(0xcccccccc00000000cccccccc,6,[0, 3, 4, 2, 6]),(0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 6, 3, 5]),(0xf0f00000f0f00000f0f00000f0f0000,7,[0, 3, 1, 5, 6]),(0xf0f0f0f000000000f0f0f0f00000000,5,[0, 4, 6, 3, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 5, 4, 3]),(0xff000000ff000000ff000000ff0000,5,[0, 1, 5, 6, 2]),(0xff00ff0000000000ff00ff,6,[0, 1, 6, 2, 4]),(0xff00ff00ff00ff0000000000000000,5,[0, 2, 5, 1, 4]),(0xffffffff0000000000000000,5,[0, 1, 2, 4, 3])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN false b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,b21_S12,b21_S13,b21_S14,b21_S15,b21_S16,b21_S17,b21_S18,b21_S19,b21_S20,b21_S21,b21_S22,b21_S23,b21_S24,b21_S25,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(13,[]),(12,[]),(5,[]),(7,[]),(11,[]),(15,[]),(23,[]),(3,[]),(17,[]),(0,[]),(1,[]),(2,[]),(8,[]),(19,[]),(0,[(0,1,3)]),(14,[]),(0,[(1,1,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(0,1,5)]),(0,[(1,1,5)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(0,3,5)]),(0,[(1,3,5)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(0,2,5)]),(0,[(1,2,5)]),(0,[(0,4,5)]),(0,[(1,4,5)]),(13,[(0,1,2)]),(15,[(0,0,2)]),(1,[(1,1,2)]),(15,[(1,1,4)]),(15,[(1,2,4)]),(15,[(1,3,4)]),(20,[]),(13,[(0,0,4)]),(21,[]),(13,[(0,0,1)]),(19,[(0,0,3)]),(6,[]),(19,[(0,0,4)]),(5,[(1,0,4)]),(5,[(1,3,4)]),(8,[(0,1,3)]),(13,[(1,1,3)]),(15,[(1,0,1)]),(1,[(0,1,3)]),(8,[(0,2,3)]),(1,[(1,1,3)]),(8,[(1,2,3)]),(8,[(1,3,4)]),(19,[(1,0,1)]),(1,[(0,1,4)]),(8,[(0,0,3)]),(8,[(1,0,3)]),(19,[(1,1,3)]),(19,[(1,3,4)]),(15,[(1,0,2)]),(13,[(1,1,2)]),(5,[(1,0,1)]),(19,[(1,0,3)]),(15,[(1,0,3)]),(13,[(1,1,4)]),(19,[(1,0,4)]),(0,[(0,1,3),(1,0,6)]),(16,[]),(22,[]),(13,[(0,2,3)]),(13,[(0,3,4)]),(13,[(1,3,4)]),(13,[(1,2,3)]),(13,[(1,2,4)]),(17,[(1,1,3)]),(15,[(1,1,2)]),(15,[(0,1,3)]),(15,[(0,1,2)]),(8,[(0,0,1)]),(0,[(1,1,2),(0,3,6)]),(0,[(0,1,4),(1,3,6)]),(0,[(0,1,4),(1,0,6)]),(0,[(0,1,4),(1,2,6)]),(0,[(0,1,4),(1,5,6)]),(15,[(1,1,3)]),(15,[(1,2,3)]),(0,[(1,1,5),(1,4,5)]),(13,[(0,2,4)]),(15,[(0,2,3)]),(19,[(0,1,3)]),(19,[(0,1,4)]),(19,[(1,1,4)]),(0,[(0,2,3),(1,1,6)]),(0,[(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,4,6)]),(24,[]),(25,[]),(0,[(0,2,3),(1,5,6)]),(0,[(0,2,3),(1,3,4)]),(9,[]),(0,[(1,2,3),(0,5,6)]),(0,[(1,3,4),(0,1,6)]),(19,[(0,3,4)]),(0,[(1,3,4),(0,5,6)]),(0,[(0,3,5),(1,4,6)]),(0,[(1,3,5),(0,2,6)]),(19,[(1,2,4)]),(0,[(0,2,5),(1,1,6)]),(0,[(1,2,5),(0,3,6)]),(0,[(0,4,5),(1,3,6)]),(0,[(1,4,5),(0,1,6)]),(0,[(0,1,4),(1,3,4)]),(13,[(0,1,3)]),(1,[(1,1,4),(0,3,6)]),(5,[(1,0,2)]),(1,[(0,1,3),(1,2,6)]),(8,[(0,2,3),(1,0,5)]),(12,[(0,0,2)]),(8,[(1,3,4),(0,1,5)]),(1,[(0,1,4),(1,5,6)]),(8,[(0,0,3),(1,4,5)]),(18,[]),(0,[(0,2,4),(1,0,6)]),(1,[(1,1,4)]),(13,[(1,1,4),(0,3,5)]),(19,[(1,0,4),(0,1,5)]),(0,[(0,1,3),(1,0,6),(0,5,7)]),(15,[(0,1,3),(1,4,5)]),(15,[(0,1,3),(1,2,5)]),(13,[(1,2,4),(0,3,5)]),(0,[(1,1,2),(0,4,6)]),(0,[(1,1,5),(0,4,6)]),(13,[(0,3,4),(1,2,5)]),(19,[(0,1,4),(1,3,5)]),(19,[(1,3,4),(0,1,5)]),(0,[(0,2,3),(1,5,6),(1,3,4)]),(1,[(0,1,3),(1,4,6)]),(3,[(1,1,5)]),(0,[(1,3,4),(0,2,6)]),(13,[(1,1,2),(0,0,5)]),(19,[(0,2,3)]),(23,[(0,1,3)]),(13,[(0,3,4),(1,1,5)]),(19,[(0,1,4),(1,0,5)]),(19,[(0,1,4),(1,2,5)]),(19,[(0,3,4),(1,0,5)]),(13,[(1,2,4),(0,1,5)]),(13,[(1,2,4),(0,0,5)]),(4,[]),(10,[]),(15,[(1,2,3),(0,0,5)]),(15,[(1,2,3),(0,1,5)]),(3,[(1,0,4),(0,3,6)]),(15,[(0,2,3),(1,4,5)]),(3,[(1,1,5),(0,2,6)]),(13,[(0,2,4),(1,1,5)]),(12,[(0,0,2),(1,1,5)])]
def b21_t : Tabs := (b21_C.map (mkCut false b21_Z),[(70,101),(34,44),(20,56)],[(20,67,82,70,15,81),(41,82,44,81,15,34),(70,49,67,20,101,34),(41,82,44,81,49,72),(70,44,101,34,15,72),(70,49,101,34,15,81),(112,15,101,20,82,34),(72,49,67,41,44,81),(41,67,49,72,15,34),(72,49,67,41,15,112),(81,15,67,20,27,70),(81,44,82,41,67,20),(70,27,67,20,15,72),(81,44,82,41,49,72),(20,67,82,70,101,81),(81,44,82,41,101,20)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(62,0),(33,0),(0,28),(60,0),(29,0),(0,19),(81,0),(0,54),(12,0),(0,55),(20,0),(0,57),(0,5),(7,0),(48,0),(67,0)],0x23000000000000000000000000000000000000000000000000000000000000003000040030000000000000000000000000000000000000000000000000000000330005003f0003003008000000000000000000000000000000000000000000064000a007c020602640e0f00000000000000000000000000000000000007e020600661a1fc0fe0000000000000000000000000000000000000000000000000000230005000e0003010000000000000000000000000000000000000000001f808188998287c0fe8000000000000000000000000000000000000000000000000000330004002f0000010300000000000000000000000000000000000000000fc040c44cc2c3c0fec00000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000198000801f808008898684cf0f00000000000000000000000000000000000000000003000050019000200000000000000000000000000000000000000000000000000200005000000000000000000000000000000000000000000000000000030005000f010310030f0eeccf00000000000000000000000000000000000000000000001000100190100000000000000000000000000000000000000000000000000003300040000000000000000000000000000000000000000000000000000010311000f0affc00000000000000000000000000000000000000000000000000005000c010211000e0ceecc000000000000000000000000000000000000000000330004003a010010300e0cf0f00000000000000000000000000000000000000000330005003f000210220c00f000000000000000000000000000000000000000000300005003c010300200f0f0000000000000000000000000000000000000000000cc001000c0040c44cc303000000000000000000000000000000000000000000044000a00400204224410100000))
theorem b21_W : TabsP false b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_d : List Nat := [0,165,1,166,2,3,4,5,6,7,167,8,181]
def b21_P : List Nat := [168,169,13,12,9,78,11,41,77,176,10,43,15,171,170,74,134,66,42,175,54,39,51,122,37,63,121,142,101,65,172,53,62,129,123,60,50,75,69,90,120,59,92,137,173,98,55,38,124,71,102,100,141,27,56,34,110,40,80,33,125,106,64,70,162,26,23,67,76,28,24,72,46,52,94,14,68,115,151,109,130,107,114,79,35,58,99,159,73,57,89,178,95,31,147,160,88,174,19,104,177,30,21,32,82,118,163,81,179,139,112,113,153,29,17,22,131,146,156,108,133,86,140,16,20,96,144,152,132,155,128,84,85,87,48,49,97,150,18,103,25,111,161,157,158,116,119,126,127,83,61,145,148,149,154,180,117,135,136,138,143,164,36,44,45,47,91,93,105]
noncomputable def b21_D11 : List StD := ([
([c6,c0,c5,b0,a0,c8,c7],0x1000000000000000050505050505)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D10 : List StD := ([
([c6,g8,c0,c5,b0,a0,c8,c7],0x1000000000000000000000019c019c0019c0001b),
([c6,o0,c0,c5,b0,a0,c8,c7],0x10000700000000007000000004040070001b),
([c6,h8,c0,c5,b0,a0,c8,c7],0x100000000000000000000001eb01eb001eb0001b),
([c6,q4,c0,c5,b0,a0,c8,c7],0x100000000000018900000000001cb0000001b),
([c6,i8,c0,c5,b0,a0,c8,c7],0x100000000000000000000001cf01cf001cf0001b),
([c6,c0,j1,c5,b0,a0,c8,c7],0x100004004000001b01b01b01b701b0000000501b0501b01b00),
([c6,c0,p6,c5,b0,a0,c8,c7],0x1003030700700000000000000004040407001b0),
([c6,c0,e5,c5,b0,a0,c8,c7],0x10000003000000000000000018b018b0018b001b0),
([c6,c0,u2,c5,b0,a0,c8,c7],0x1003030003000000000000000029d0030001b0),
([c6,c0,i9,c5,b0,a0,c8,c7],0x100303000300000000000000006e06e0306e001b0),
([c6,c0,c5,j6,b0,a0,c8,c7],0x10030304004301b01b01b01b7000300000001b001b0501b050001b),
([c6,c0,c5,k7,b0,a0,c8,c7],0x100001d001d000000000000300001fc001fc01d01b00),
([c6,c0,c5,l8,b0,a0,c8,c7],0x100007000707000300070701d01d0070701d0404007040404),
([c6,c0,c5,g9,b0,a0,c8,c7],0x1000070070700700000707000000040040040404),
([c6,c0,c5,f4,b0,a0,c8,c7],0x1000070707007070000070701d01d01d070701d04040407040404),
([c6,c0,c5,b0,e8,a0,c8,c7],0x100001b401b404040404000001b0400001b07001b05050050501b),
([c6,c0,c5,b0,e3,a0,c8,c7],0x100000007007000000000007004004051b0700),
([c6,c0,c5,b0,d4,a0,c8,c7],0x10030300030707037000030000030000404043041b0400),
([c6,c0,c5,b0,l0,a0,c8,c7],0x10000000000703000000000001ea00051b0030),
([c6,c0,c5,b0,d6,a0,c8,c7],0x1000000000070303000300000001be01be0051b01be030),
([c6,c0,c5,b0,a0,n0,c8,c7],0x100000004007003030003000000050000501b0),
([c6,c0,c5,b0,a0,l7,c8,c7],0x100000001d0070030300030000003029b005001d00),
([c6,c0,c5,b0,a0,g0,c8,c7],0x10000000007003030003000000018f018f050018f030),
([c6,c0,c5,b0,a0,j3,c8,c7],0x1000000070700030300303000000040405004030),
([c6,c0,c5,b0,a0,e6,c8,c7],0x1000000000700000000000007c0051b07c007c07c),
([c6,c0,c5,b0,a0,c8,f6,c7],0x101b00001b00401b7004001b0004001b0004001b00505050501b),
([c6,c0,c5,b0,a0,c8,k2,c7],0x100000001d071d001d0000000018900001fd051b001fd01d00),
([c6,c0,c5,b0,a0,c8,d1,c7],0x10000303030070030000300000300018a018a1b018a018a3018a00),
([c6,c0,c5,b0,a0,c8,d5,c7],0x100000000000000000000004051b004040404),
([c6,c0,c5,b0,a0,c8,i7,c7],0x1000000007000300300300000001ce0501ce001ce030),
([c6,c0,c5,b0,a0,c8,c7,f7],0x1001b001b0001b70400401b0000401b00004000501b0501b01b0),
([c6,c0,c5,b0,a0,c8,c7,i0],0x1000000071d01d001d00000000000051b01ec001ec01d00),
([c6,c0,c5,b0,a0,c8,c7,d2],0x10000303030700030000300000300018e1b018e018e018e3018e00),
([c6,c0,c5,b0,a0,c8,c7,d3],0x100000000707070000070000070051b4040404040404),
([c6,c0,c5,b0,a0,c8,c7,j0],0x100000007000003030030000000501d801d8001d8030),
([c6,c0,c5,b0,a0,c8,c7,c9],0x1000000070000000000000005781b078078078078078078)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D9 : List StD := ([
([c6,c0,s2,b0,a0,c8,c7],0x100001d00000000000028c0001d00),
([c6,f2,c5,b0,a0,c8,c7],0x100000000000000007e07e007e00),
([c6,c0,c5,i3,a0,c8,c7],0x100007007000070000700401b0401b01b0),
([c6,c0,c5,b0,d0,c8,c7],0x100000002b02b002b02b02b002b02b0790790079079079),
([c6,c0,j5,b0,a0,c8,c7],0x100000000000000001e801e8001e800),
([c6,c0,c5,d7,a0,c8,c7],0x10000707070000701d01d01d0701d040404070404),
([c6,d8,c5,b0,a0,c8,c7],0x1000000000000000019e019e0019e00),
([c6,c0,c5,b0,a0,c8,k6],0x100000000000000001c900000),
([c6,c0,c5,b0,a0,c8,e0],0x1007a07a000300000000006b06b07a06b00),
([c6,c0,c5,b0,a0,f9,c7],0x1002e02e0002e00000000001af01af02e01af00),
([c6,c0,c5,b0,a0,g5,c7],0x100303000300000000001a801a80301a800),
([c6,c0,c5,b0,a0,e7,c7],0x10000707070000701d01d01d0701d040404070404),
([c6,c0,c5,b0,y0,c8,c7],0x1000000000000000028e00000),
([c6,c0,c5,b0,H9,c8,c7],0x100007000303007000000404007040),
([c6,c0,c5,g4,a0,c8,c7],0x100000000000000006a06a006a00),
([c6,c0,c5,s3,a0,c8,c7],0x100000000000000001fa00000),
([c6,c0,c5,f8,a0,c8,c7],0x100680680006800000000005e05e06805e00),
([c6,c0,u3,b0,a0,c8,c7],0x1000000000000000028d00000),
([c0,l9,c5,b0,a0,c8,c7],0x1000000000001b0001b0000000),
([c0,t7,c5,b0,a0,c8,c7],0x10000700000001b00000000700),
([c0,u6,c5,b0,a0,c8,c7],0x1000000000001b0000000000),
([c6,c0,b0,e4,a0,c8,c7],0x1000000070070701d01d01d01d07040404040704),
([c6,c0,b0,a0,c8,d9,c7],0x100000000000000001ab01ab001ab001ab),
([c6,c5,q5,b0,a0,c8,c7],0x100001d0000000000002990001d00),
([c0,c5,m8,b0,a0,c8,c7],0x100303000301b0001b00000000000),
([c0,c5,n7,b0,a0,c8,c7],0x100303000301b001b01b00000000000),
([c6,c5,b0,g7,a0,c8,c7],0x1000000070070000007040040004),
([c6,c5,b0,a0,i4,c8,c7],0x100000001d001d0029e0029e001d01df00001d029e),
([c0,c5,b0,g6,a0,c8,c7],0x100001b001b0700701b00001b07000000),
([c0,c5,b0,a0,c8,f5,c7],0x101b00001b00000001b000000000),
([c6,c0,s8,c5,b0,a0,c8,c7],0x100000000100000000000000000000),
([c6,c0,F5,c5,b0,a0,c8,c7],0x100000001ad001ad2cb00000000000001cb01b01cb0000),
([c6,c0,a0q,c5,b0,a0,c8,c7],0x1000000001000000000000000000050),
([c6,c0,e5,c5,b0,d6,c8,c7],0x101c00002002b02b000000000000001c1cc0200202b002b),
([c6,c0,c5,a0r,b0,a0,c8,c7],0x100000030000030303030502cc00000301b018b01b018b0001b),
([c6,c0,c5,a0s,b0,a0,c8,c7],0x1000000000001ad001ad2cd0050000000000000),
([c6,c0,c5,a0t,b0,a0,c8,c7],0x1000000000006e01ca01992ce01e06e00000019901b06e006e01b001b),
([c6,c0,c5,b0,g4,a0,c8,c7],0x101a00002c0002c000000000000001e02c006a1e04d6a00),
([c6,c0,c5,b0,G2,a0,c8,c7],0x100000000000010000000000000000),
([c6,c0,c5,b0,D0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,m0,a0,c8,c7],0x100000000000000000000000005000),
([c6,c0,c5,b0,G3,a0,c8,c7],0x1001d920000000002800281d9000000000000000),
([c6,c0,c5,b0,a0G,a0,c8,c7],0x100000007000000000000000000000),
([c6,q4,c5,b0,e3,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,s3,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,m5,a0,c8,c7],0x10001dc000000000100000007000002ae05000),
([c6,c0,c5,f4,e3,a0,c8,c7],0x10001dc000007070002c000701d000070000404070404),
([c6,c0,c5,b0,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,s4,a0,c8,c7],0x1000070000000000000000000005000),
([c6,c0,c5,b0,H1,a0,c8,c7],0x1010000000203000300700068000002d1f020002d0301f),
([c6,c0,e5,b0,d4,a0,c8,c7],0x101bc006800200020300000000000002d1f02030202d00),
([c6,c0,c5,b0,w7,a0,c8,c7],0x1010068000000680000000000000404040507004),
([c6,c0,c5,b0,f8,a0,c8,c7],0x101a0068002000206800000000000005e1f0206805e202d5e00),
([c6,c0,c5,b0,H2,a0,c8,c7],0x100000000000280019b0700000000000000),
([c6,c0,c5,b0,s5,a0,c8,c7],0x101a0019b00000000000000000000005000),
([c6,c0,c5,b0,a0D,a0,c8,c7],0x100000000030000000000000000000),
([c6,c0,c5,b0,e9,a0,c8,c7],0x101a001bd001a0001a00001a0070004e000001e04c04c1bd051b1e04c01e01e),
([c6,c0,c5,b0,e4,a0,c8,c7],0x101a001bd00000000000070000001d04040405070404),
([c6,c0,c5,b0,a0F,a0,c8,c7],0x101a003070200020300000000000004c1f020304c204c00),
([c6,c0,c5,b0,F8,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0N,a0,c8,c7],0x100000000000000000000000001b000),
([c6,c0,c5,b0,a0w,a0,c8,c7],0x100000500000018c202000207f000007f01b01ea0001ea001b),
([c6,c0,c5,b0,x6,a0,c8,c7],0x100000000000010000000000000000),
([c6,c0,c5,b0,y1,a0,c8,c7],0x1000000000300030030002e00000000000),
([c6,c0,c5,b0,a0J,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0y,a0,c8,c7],0x1000050000000010000000000000000),
([c6,c0,c5,b0,G9,a0,c8,c7],0x100000000000010000000000000000),
([c6,c0,c5,b0,d0,a0,c8,c7],0x101030300000203000303030002b0300005d02030020305d),
([c6,c0,c5,b0,p9,a0,c8,c7],0x100007000000001000001bb00000000000),
([c6,c0,c5,b0,k8,a0,c8,c7],0x10000000000001000005800000000000),
([c6,c0,c5,b0,a0,a0u,c8,c7],0x1000000000003003000000000000000),
([c6,c0,c5,b0,a0,a0v,c8,c7],0x10000000000003030000000000050000),
([c6,c0,c5,b0,a0,G6,c8,c7],0x1000000000003003000000000000000),
([c6,c0,c5,b0,a0,a0M,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,G7,c8,c7],0x100000001d000003030000000000050000),
([c6,c0,c5,b0,a0,i4,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a0C,c8,c7],0x100000000000003000000000000000),
([c6,c0,c5,b0,a0,y6,c8,c7],0x10100002e000000000000000000050000),
([c6,c0,c5,b0,a0,H3,c8,c7],0x101001000002bc00003030000000001e05d2d901e5001e030),
([c6,c0,c5,b0,a0,o9,c8,c7],0x10100007a00020000000002b000001e020507a02001e),
([c6,c0,e5,b0,a0,c8,d1,c7],0x10101003030301f202020300000000000029c1f029c1801829c030200),
([c6,c0,c5,b0,a0,F4,c8,c7],0x1000000000003003000000000000000),
([c6,c0,c5,b0,a0,u5,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,y4,c8,c7],0x1000000000003030303000000000050000),
([c6,c0,c5,b0,a0,h9,c8,c7],0x100700000000002000001bb000000050000),
([c6,c0,c5,b0,a0,a0z,c8,c7],0x10050000000003f0002000000007c001b07c000),
([c6,c0,c5,b0,a0,H0,c8,c7],0x10000100000005b0005b2d800000000001b0000),
([c6,c0,c5,b0,a0,y2,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,y5,c8,c7],0x10070000000001a000200000000000000),
([c6,c0,c5,b0,a0,a0Q,c8,c7],0x100000000000003000000000000000),
([c6,c0,c5,b0,a0,c8,a0x,c7],0x10005000000005d020202020000005d01b01b07c007c001b),
([c6,c0,c5,b0,a0,c8,F6,c7],0x101980000001f20198000000000000001f05000200),
([c6,c0,c5,b0,a0,c8,G0,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,x5,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,t8,c7],0x1000000000000010000018900000500000),
([c6,c0,c5,b0,a0,c8,a0R,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,G8,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,u4,c7],0x100000030000000000000000000000),
([c6,f2,c5,b0,a0,c8,d1,c7],0x101010010102e101f20202010000000000001f07e002e0200),
([c6,c0,c5,b0,a0,c8,f9,c7],0x10000002e00000000000000000501af0000),
([c6,c0,c5,b0,a0,c8,j2,c7],0x1001010001aa0001a00001000005b00005d051b3f03f01f81aa03f1f803f03f),
([c6,c0,c5,b0,a0,c8,d9,c7],0x100100001aa00000000000000000500001ab0),
([c6,c0,c5,b0,a0,c8,g5,c7],0x10101003030301a01a01a030000000000001ca0501a80303f00),
([c6,c0,c5,b0,a0,c8,F9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,y3,c7],0x100000000000490007b00000007b0000000),
([c6,c0,c5,b0,a0,c8,H8,c7],0x10007000000000000000000001b00000),
([c6,c0,c5,b0,a0,c8,I3,c7],0x107000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,e7,c7],0x100000000700018000200001d0001800040000),
([c6,c0,c5,b0,a0,c8,G4,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,j8,c7],0x101a00049202002000490190001900192c01900194902c01901f05004901ba001f),
([c6,c0,c5,b0,a0,c8,a0O,c7],0x10000000000003030000000000500000),
([c6,c0,c5,b0,a0,c8,j9,c7],0x100000000000100058020105805805801cd0100500000),
([c6,c0,c5,b0,a0,c8,c7,F7],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,G1],0x10000000700000000000007005000000),
([c6,c0,c5,b0,a0,c8,c7,G5],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,k6],0x10000000000000000000000501c900000),
([c6,c0,c5,b0,a0,c8,c7,a0A],0x10000030070000000000000005000000),
([c6,c0,c5,b0,d0,c8,c7,d2],0x1000000100000000002b00000079000000),
([c6,c0,c5,b0,a0,c8,c7,e0],0x1001c01c007a07a0006c1dd030000000000006b1c01c6b05d3d07a05d6c00),
([c6,c0,c5,b0,a0,c8,c7,a0E],0x1000003000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,x8],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,H7],0x10000000700000010000000005000000),
([j4,c0,c5,b0,a0,c8,c7,d3],0x1000000000000020000000000000040),
([c6,c0,c5,b0,a0,c8,c7,a0H],0x10000000700001c01c01a01c1e070000001c04000000),
([c6,c0,c5,b0,a0,c8,c7,x9],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,l4],0x10000001fe00000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,s0],0x1000000000000010000000005000000),
([c6,c0,c5,d7,a0,c8,c7,c9],0x1000000000001801800101a01d000001804000000),
([c6,d8,c5,b0,a0,c8,c7,c9],0x1000000000006060065801a000058006019e000000),
([f3,c0,c5,b0,a0,c8,c7,c9],0x10000000400001801800101a000000180000000),
([c6,c0,c5,b0,a0,c8,c7,u7],0x1000000070000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,j7],0x1000000070000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,k5],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,i0,c9],0x100001000000580600065802c00000000002cf002980),
([c6,c0,c5,b0,a0,d1,c7,c9],0x1000102e1010101a01a01a010601c003a01a06061c06063a01a06001c003a03f03f03f),
([c6,c0,c5,b0,a0,d5,c7,c9],0x100700000000018018001bc01a000000180000000),
([c6,c0,c5,e3,d4,a0,c8,c7],0x101a0068002c0001ac06800000000000002a402a402a402a402a00),
([c6,c0,c5,e3,a0,c8,d5,c7],0x100007b1cd07b0000001902c00197b0000000000040028f0),
([c6,j1,c5,b0,e3,a0,c8,c7],0x1000000040000000040000500040040000),
([c6,c0,k7,b0,a0,c8,d1,c7],0x10100010102e00002e000000000000000000),
([c6,c0,b0,d4,a0,c8,c7,d2],0x100000303070000000300000000000000),
([c6,c0,b0,a0,e6,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,b0,a0,c8,d1,c7,d2],0x100010000103101030000030000000000000),
([c6,c5,b0,e3,a0,c8,c7,i0],0x1000000070000701d0000000000000000),
([c6,c5,b0,d6,a0,i4,c8,c7],0x1000100000000000000100000000000),
([c6,c5,b0,a0,l7,c8,c7,i0],0x10000000000000000000000000000),
([c0,c5,b0,a0,e6,c8,f5,c7],0x10000000000000000000000000000),
([c6,g8,c0,c5,g9,b0,a0,c8,c7],0x100004d0001c00000028000000000198001b904d19800000000000198),
([c6,g8,c0,c5,f4,b0,a0,c8,c7],0x1000004d000180000000004e0000001f0000000004d0000),
([c6,h8,c0,c5,g9,b0,a0,c8,c7],0x100000000000000000000000000028000000000),
([c6,h8,c0,c5,f4,b0,a0,c8,c7],0x1000000000000000000000000000000000000),
([c6,i8,c0,c5,g9,b0,a0,c8,c7],0x10000000000000000000000001d900028000000000),
([c6,i8,c0,c5,f4,b0,a0,c8,c7],0x1000000000000000000000000000000000000),
([c6,g8,c0,c5,b0,e8,a0,c8,c7],0x100004d004d00000002f00002f000002f02019a004d2f000019c00019c000),
([c6,h8,c0,c5,b0,e8,a0,c8,c7],0x10000000000000000000000000002f000000000),
([c6,i8,c0,c5,b0,e8,a0,c8,c7],0x100000019a00000000000000000019a0002f000000000),
([c6,g8,c0,c5,b0,a0,e6,c8,c7],0x1000000000000000000000000000000000000),
([c6,g8,c0,c5,b0,a0,c8,f6,c7],0x105d00007f0000000007f00007f00007f0007f0182c000000019c000),
([c6,g8,c0,c5,b0,a0,c8,d5,c7],0x10018000000000049004900018018000049049004902c000019c00000049),
([c6,g8,c0,c5,b0,a0,c8,c7,f7],0x100000004d000000019d000019d0000019d01f019d01e000019c0019c0000),
([c6,g8,c0,c5,b0,a0,c8,c7,d3],0x100000000000000000018d00000020000019c0000000),
([c6,g8,c0,c5,b0,a0,c8,c7,c9],0x100000004d18001800003a03a0018001800003a03a03a03a01a00019c1800000003a),
([c6,o0,c0,c5,b0,a0,c8,c7,c9],0x1000000000000060000000000000060040000000),
([c6,h8,c0,c5,b0,a0,e6,c8,c7],0x1000000000000000000000000000000000000),
([c6,h8,c0,c5,b0,a0,c8,f6,c7],0x10000000000000000000000000003e000000000),
([c6,h8,c0,c5,b0,a0,c8,d5,c7],0x10000000000001900000000000000019000000000),
([c6,h8,c0,c5,b0,a0,c8,c7,f7],0x10000000000000000000000000004f000000000),
([c6,h8,c0,c5,b0,a0,c8,c7,d3],0x1000000000000000000000000000001eb0000000),
([c6,h8,c0,c5,b0,a0,c8,c7,c9],0x100000000000006000000000000006001eb0000000),
([c6,i8,c0,c5,b0,a0,e6,c8,c7],0x1000000000000000000000000000000000000),
([c6,i8,c0,c5,b0,a0,c8,f6,c7],0x1000007f000000000000000000007f003e000000000),
([c6,i8,c0,c5,b0,a0,c8,d5,c7],0x10000000000001900000000000007b0019000000000),
([c6,q4,c0,c5,b0,a0,c8,c7,d3],0x100001bb0000000000000018900018d00000018d001cb0000000),
([c6,q4,c0,c5,b0,a0,c8,c7,c9],0x100005800000000060000018900060000006001cb0000000),
([c6,i8,c0,c5,b0,a0,c8,c7,f7],0x1000000000000000000000000019d004f000001cf0000),
([c6,i8,c0,c5,b0,a0,c8,c7,d3],0x1000000000000000000000000000001cf0000000),
([c6,I0,c0,c5,b0,a0,c8,c7,d3],0x1000000000000000000000000000000000000),
([c6,i8,c0,c5,b0,a0,c8,c7,c9],0x10000000000000600000000000058006001cf0000000),
([c6,d8,c0,c5,b0,a0,c8,c7,c9],0x100000000000006000000006000058006000000000),
([c6,c0,e5,c5,g9,b0,a0,c8,c7],0x1002002d002d01c002d002802002d02d0286c028002d2802d28000000028028000002d00280),
([c6,c0,e5,c5,f4,b0,a0,c8,c7],0x1000002d0001800001f00000000000000001d00002d048000),
([c6,c0,i9,c5,g9,b0,a0,c8,c7],0x100004c0001c00300002800001a01d904c04c280000000028000004c00280),
([c6,c0,i9,c5,f4,b0,a0,c8,c7],0x1000004c0001803000000001a0000000000000004c05a000),
([c6,c0,e5,c5,b0,e8,a0,c8,c7],0x1002002d0482d00002d002f02004802d05d02f004802f2d00000002f02f048018b00018b002f02f),
([c6,c0,i9,c5,b0,e8,a0,c8,c7],0x100004c05a4c04c00000002f05a0003f019a05a04c000000002f05a06e0006e002f02f),
([c6,c0,j1,c5,b0,d4,a0,c8,c7],0x100001e01f01f00068000000039003903920000000400040390403904000),
([c6,c0,j1,c5,b0,d6,a0,c8,c7],0x100000000000002b01e00000000000000000050000),
([c6,c0,j1,c5,b0,a0,c8,d1,c7],0x103f03f00002e001f00000000101f001000000000018a00018a0000),
([c6,c0,j1,c5,b0,a0,c8,d5,c7],0x10000000000001f00000000018000000000000000),
([c6,c0,j1,c5,b0,a0,c8,c7,d2],0x100005d07a000000000000000000000000500018e0000),
([c6,c0,j1,c5,b0,a0,c8,c7,d3],0x10000000000000000000000000000050000000),
([c6,c0,j1,c5,b0,a0,c8,c7,c9],0x1000000040000003f00000000180000000050000000),
([c6,c0,p6,c5,b0,a0,c8,c7,c9],0x100000000000006000000000000000040000000),
([c6,c0,e5,c5,b0,a0,e6,c8,c7],0x1000000000000100000000000000000004800000),
([c6,c0,e5,c5,b0,a0,c8,f6,c7],0x1020002048000480018c03e04801800205d04803e00200000003e03e0480018b0018b0048048),
([c6,c0,e5,c5,b0,a0,c8,d5,c7],0x10018002000000490190180180020191dd019019002000000190190190018b4800000190),
([c6,c0,e5,c5,b0,a0,c8,c7,f7],0x1002004801c00482d00018804804f01f001f04801c04f001f0048000004f04f0018b048018b0480480480),
([c6,c0,e5,c5,b0,a0,c8,c7,d3],0x1002000000000002000000000000000018b0000000),
([c6,c0,e5,c5,b0,a0,c8,c7,c9],0x100001801c002d18001803a0606018001bc0601c060061a006060000606018b1800000060),
([c6,c0,i9,c5,b0,a0,e6,c8,c7],0x1000000000000000001000000000000005a00000),
([c6,c0,i9,c5,b0,a0,c8,f6,c7],0x105d000018c0005a00005a003e0005a03e07f02000000003e05a006e006e005a05a),
([c6,c0,i9,c5,b0,a0,c8,d5,c7],0x1001800000000001900190001901907b02000000190019006e5a00000190),
([c6,c0,u2,c5,b0,a0,c8,c7,d3],0x10000000000000000000000000000029d0000000),
([c6,c0,u2,c5,b0,a0,c8,c7,c9],0x100000000000006000000000000000029d0000000),
([c6,c0,i9,c5,b0,a0,c8,c7,f7],0x1003f005a0005a4c00000004f00001ca019d01f005a0000004f006e05a06e05a05a05a0),
([c6,c0,i9,c5,b0,a0,c8,c7,d3],0x1001a00000000000000001a000000000006e0000000),
([c6,c0,I1,c5,b0,a0,c8,c7,d3],0x100200000000000000002000000000001990000000),
([c6,c0,i9,c5,b0,a0,c8,c7,c9],0x1000030004c18001800006060000605801a0060600000606e1800000060),
([c6,c0,y9,c5,b0,a0,c8,c7,c9],0x100003000181e0018000060600060605801a006060000060199180000000),
([c6,c0,c5,j6,b0,d4,a0,c8,c7],0x100001e0030003001e00305000000000000000390039050000),
([c6,c0,c5,j6,b0,d6,a0,c8,c7],0x10000000000000000002b000000000000000000),
([c6,c0,c5,j6,b0,a0,c8,d1,c7],0x103f03f00003000001ca0500300000000000000005000000),
([c6,c0,c5,j6,b0,a0,c8,d5,c7],0x10000000000000000000000000028f00005000000),
([c6,c0,c5,j6,b0,a0,c8,c7,d2],0x1000030300000050003000000000000000501c0030000),
([c6,c0,c5,j6,b0,a0,c8,c7,d3],0x10000000000000000000000000000050000000),
([c6,c0,c5,j6,b0,a0,c8,c7,c9],0x100000004000000000003f0000029800000050000000),
([c6,c0,c5,k7,b0,d6,a0,c8,c7],0x100000100000002b0000010000000000000000000),
([c6,c0,c5,k7,b0,a0,c8,d5,c7],0x100000000000000190000000000000000000000),
([c6,c0,c5,k7,b0,a0,c8,c7,d3],0x1000000000000000000000000000001fc0000000),
([c6,c0,c5,k7,b0,a0,c8,c7,c9],0x100000001d0000000600006000000000001fc0000000),
([c6,c0,c5,g9,b0,d6,a0,c8,c7],0x100000000000000000020200000000000000000),
([c6,c0,c5,f4,b0,d6,a0,c8,c7],0x100000000000000000000000001d00000000000),
([c6,c0,c5,g9,b0,a0,g0,c8,c7],0x1001e01d900006f006f001e006f000000000002800000000005f00),
([c6,c0,c5,f4,b0,a0,g0,c8,c7],0x1000000006f000020000000000000000000006f05f00),
([c6,c0,c5,l8,b0,a0,c8,d1,c7],0x100100002e00002e01000000003000010000000000000),
([c6,c0,c5,l8,b0,a0,c8,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,l8,b0,a0,c8,c7,c9],0x1000000000000000000100010000000040000000),
([c6,c0,c5,g9,b0,a0,c8,d1,c7],0x101a01a0001d9019b000001a0002e000002000020000000000000),
([c6,c0,c5,x7,b0,a0,c8,d1,c7],0x1001a000019b0000020002e00000200002820000000000000),
([c6,c0,c5,f4,b0,a0,c8,d1,c7],0x1001a00001bd000000003000001f00004e1f0002c0000000000),
([c6,c0,c5,g9,b0,a0,c8,i7,c7],0x10000000000000000019b019b00019b0000000004000000),
([c6,c0,c5,g9,b0,a0,c8,c7,d2],0x100002019b0000000007a0000000000000000000000),
([c6,c0,c5,g9,b0,a0,c8,c7,j0],0x1000000000000000028019b0000000000000000000),
([c6,c0,c5,g9,b0,a0,c8,c7,c9],0x1000000000000000028001a0001a0000000040000000),
([c6,c0,c5,f4,b0,a0,c8,i7,c7],0x10000000000000000001bd0001bd000001dc00004000000),
([c6,c0,c5,f4,b0,a0,c8,c7,d2],0x10000000000000030000000000000000000000),
([c6,c0,c5,H6,b0,a0,c8,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,f4,b0,a0,c8,c7,j0],0x1000000000000000000000000000000000000),
([c6,c0,c5,f4,b0,a0,c8,c7,c9],0x10000000000000000001a0001a0000000040000000),
([c6,c0,c5,d7,b0,a0,c8,c7,c9],0x100000000000000001e001a001a01a0000000040000000),
([c6,c0,c5,b0,G2,e3,a0,c8,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,m5,e3,a0,c8,c7],0x10000000000000007000000000000000000000),
([c6,c0,c5,b0,e3,d4,a0,c8,c7],0x1000002c00000002c00000000000000000000004004),
([c6,c0,c5,b0,e8,d6,a0,c8,c7],0x100000000000000000020200000000000000000),
([c6,c0,c5,b0,e8,a0,g0,c8,c7],0x1001e019a00006f05f6f0419a000019a000000000002f000005f018f000018f0019a),
([c6,c0,c5,b0,e8,a0,c8,d1,c7],0x103f03f00019a01ae01ba01ba001ba001ba0000000200002f2000000018a000000),
([c6,c0,c5,b0,e8,a0,c8,i7,c7],0x10000000040000000001ae01ae0000000000005000000),
([c6,c0,c5,b0,e8,a0,c8,c7,d2],0x10000201ae0040002af00000000000000000000000000),
([c6,c0,c5,b0,e8,a0,c8,c7,j0],0x1000000040000000002f01ae0000000000000000000),
([c6,c0,c5,b0,e8,a0,c8,c7,c9],0x10000000400007000002f003f0000000000050000000),
([c6,c0,c5,b0,H1,d4,a0,c8,c7],0x1000002000200000300000000000000000002039000),
([c6,c0,c5,b0,H2,d4,a0,c8,c7],0x100001e00201e0068000019b000002000000028001ac00000039000),
([c6,c0,c5,b0,e9,d4,a0,c8,c7],0x1000001a0001a00000000000070000000000001e039000),
([c6,c0,c5,b0,e3,d6,a0,c8,c7],0x1000001cd000200001cd0000000000000000000040000),
([c6,c0,c5,b0,e3,a0,c8,d1,c7],0x1001a00002e0102c00102c02c000000000000000000000000),
([c6,c0,c5,b0,e3,a0,c8,d5,c7],0x1000000000000007b0002c0001902c000000000000000),
([c6,c0,c5,b0,e3,a0,c8,c7,d2],0x10000000000070000000000000000000000000),
([c6,c0,c5,b0,e3,a0,c8,c7,d3],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,e3,a0,c8,c7,c9],0x100000000000700000001a00601a0000000040000000),
([c6,c0,c5,b0,d4,a0B,a0,c8,c7],0x100001e00201e00200001ae000002000000002f02a00390000400039),
([c6,c0,c5,b0,d4,F8,a0,c8,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d4,l0,a0,c8,c7],0x100000000000000000000000000000000390000),
([c6,c0,c5,b0,d4,d6,a0,c8,c7],0x10000020002000000000000000000000000390000),
([c6,c0,c5,b0,d4,a0,e6,c8,c7],0x100000000000000000000000000000003900000),
([c6,c0,c5,b0,d4,a0,c8,f6,c7],0x1020000200000200390018c00000200000003e02a00390000400039),
([c6,c0,c5,b0,d4,a0,c8,k2,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d4,a0,c8,d1,c7],0x1001a0000301a07003000030000000000000000000000),
([c6,c0,c5,b0,d4,a0,c8,d5,c7],0x1001a000001a000200004900000200000001902c00039000000),
([c6,c0,c5,b0,d4,a0,c8,j8,c7],0x1001a000001a000200004900000200000001902c000000000),
([c6,c0,c5,b0,d4,a0,c8,c7,f7],0x10000390001f01e01f01f04000188000001f0003900004f02a0004039040390390390),
([c6,c0,c5,b0,d4,a0,c8,c7,i0],0x10002c0000002c00000000000000000000390000000),
([c6,c0,c5,b0,d4,a0,c8,c7,d2],0x10000000700000000000000000000000000000),
([c6,c0,c5,b0,d4,a0,c8,c7,d3],0x100000000020000000000000000000040000000),
([c6,c0,c5,b0,d4,a0,c8,c7,l4],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,d4,a0,c8,c7,c9],0x10000680001a01a01a01071a001a03a00001a01bc0001a02c000601a0041a0000000),
([c6,c0,c5,b0,d6,a0,a0P,c8,c7],0x10000000000000000000020000000000000000),
([c6,c0,c5,b0,d6,a0,i4,c8,c7],0x100010000010000000000000000000000000000),
([c6,c0,c5,b0,l0,a0,y6,c8,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d6,a0,o9,c8,c7],0x1000000001000000000100000000000000002000),
([c6,c0,c5,b0,d6,a0,h9,c8,c7],0x100000000000000000000000000000001be00000),
([c6,c0,c5,b0,d6,a0,e6,c8,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d6,a0,c8,f6,c7],0x100000000000000000002020000000000000000),
([c6,c0,c5,b0,x6,a0,c8,k2,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d6,a0,c8,k2,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,l0,a0,c8,d1,c7],0x100100002e010000000000003000010000000000000),
([c6,c0,c5,b0,y1,a0,c8,d1,c7],0x1001001002e0100300020030201000303000100000100000000),
([c6,c0,c5,b0,d6,a0,c8,d1,c7],0x1001000102e0010100020002010003010001000100100000000),
([c6,c0,c5,b0,l0,a0,c8,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,l0,a0,c8,c7,d3],0x1000000000000000000000000000001ea0000000),
([c6,c0,c5,b0,l0,a0,c8,c7,s0],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,l0,a0,c8,c7,c9],0x100000000000000000010010000000001ea0000000),
([c6,c0,c5,b0,d6,a0,c8,d5,c7],0x10000000000000000020020200000001cd000000000),
([c6,c0,c5,b0,d6,a0,c8,j9,c7],0x10000000000000000001001000000100001be000000),
([c6,c0,c5,b0,d6,a0,c8,c7,f7],0x100000000000000000001c01e00000000000005000),
([c6,c0,c5,b0,d6,a0,c8,c7,i0],0x10010100000010000000000000000000000001ec000),
([c6,c0,c5,b0,G9,a0,c8,c7,i0],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,d6,a0,c8,c7,d2],0x100000000010000000001000000000000000000),
([c6,c0,c5,b0,d0,a0,c8,c7,d2],0x100003030300010000000001000000000001cc0000000),
([c6,c0,c5,b0,d6,a0,c8,c7,d3],0x1000000000000000000000000000001be0000000),
([c6,c0,c5,b0,d6,a0,c8,c7,c9],0x1000000000000000000101c0100010000001be0000000),
([c6,c0,c5,b0,p9,a0,c8,c7,d3],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,k8,a0,c8,c7,c9],0x100000000000000000010180100010000000000000),
([c6,c0,c5,b0,a0,n0,c8,d5,c7],0x10000000000000000049001800000000000000000),
([c6,c0,c5,b0,a0,n0,c8,c7,d3],0x100000000000000003000000000000050000000),
([c6,c0,c5,b0,a0,n0,c8,c7,c9],0x1000000000004000003003a018000000000050000000),
([c6,c0,c5,b0,a0,l7,c8,d5,c7],0x10000000000000000049001900000000000000000),
([c6,c0,c5,b0,a0,l7,c8,c7,d3],0x10000000000000000000000000000029b0000000),
([c6,c0,c5,b0,a0,l7,c8,c7,c9],0x1000000000001d00000003a06000000000029b0000000),
([c6,c0,c5,b0,a0,g0,e6,c8,c7],0x100000000000000000000000000000005f00000),
([c6,c0,c5,b0,a0,g0,c8,f6,c7],0x1020005d07f00000005f007f000000000003e00005f0018f00018f005f),
([c6,c0,c5,b0,a0,g0,c8,d5,c7],0x1001bc002bc00000000007b0000000000019007b0005f000000),
([c6,c0,c5,b0,a0,g0,c8,c7,f7],0x1002005f01e019d000005f6f00019d000000005f0004f0000018f05f018f018f05f05f0),
([c6,c0,c5,b0,a0,g0,c8,c7,d3],0x100200000000000000000000000000018f0000000),
([c6,c0,c5,b0,a0,g0,c8,c7,c9],0x100001010000006f1001bc05800003a000058058006000018f10000000),
([c6,c0,c5,b0,a0,j3,e6,c8,c7],0x1000000000000000000000000000000007c0000),
([c6,c0,c5,b0,a0,j3,c8,f6,c7],0x1000000000000000000018c018c018c0000000000050000),
([c6,c0,c5,b0,a0,j3,c8,d5,c7],0x1000000000000000004900490490490000007b0000040000),
([c6,c0,c5,b0,a0,j3,c8,c7,f7],0x100000000000700000000188018801880000000000050000),
([c6,c0,c5,b0,a0,j3,c8,c7,d3],0x100000000000000000000000000000400040000),
([c6,c0,c5,b0,a0,j3,c8,c7,c9],0x100000000000700000003a03a03a03a00580000004000780000),
([c6,c0,c5,b0,a0,e6,c8,d9,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c8,d1,c7],0x100100000001aa02e0000000000100010000000000000),
([c6,c0,c5,b0,a0,e6,c8,y7,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c8,i7,c7],0x10000000000000000001aa01aa000000000007c000000),
([c6,c0,c5,b0,a0,e6,c8,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,y2,c8,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c8,c7,d3],0x1000000000000000000000000000007c0000000),
([c6,c0,c5,b0,a0,e6,c8,c7,j0],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c8,c7,c9],0x100000000000000000010100000000007c0000000),
([c6,c0,c5,b0,a0,y5,c8,c7,d3],0x10000000000000000200000000000000000000),
([c6,c0,c5,b0,a0,c8,t8,k2,c7],0x1000000000000000000000000018900000000000),
([c6,c0,c5,b0,a0,c8,f6,d1,c7],0x103f020000000200000000000180003e00000005000000),
([c6,c0,c5,b0,a0,c8,k2,d1,c7],0x100100000001000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,f6,d5,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,f6,i7,c7],0x10005000000000000003e00000000000005001ce0000),
([c6,c0,c5,b0,a0,c8,f6,c7,d2],0x100000002018c02000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,f6,c7,d3],0x100000000000000003e000000000000050000000),
([c6,c0,c5,b0,a0,c8,f6,c7,j0],0x100000000000000003e018c0000000000000000000),
([c6,c0,c5,b0,a0,c8,f6,c7,c9],0x10050000000004000003e000000000000050000000),
([c6,c0,c5,b0,a0,c8,j2,d1,c7],0x100001001000101aa001a0200010010010001000001003f0100000),
([c6,c0,c5,b0,a0,c8,k2,d5,c7],0x100000000000000000019000000000000000000),
([c6,c0,c5,b0,a0,c8,k2,c7,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,k2,c7,d3],0x1000000000000000000000000018900001fd0000000),
([c6,c0,c5,b0,a0,c8,k2,c7,c9],0x1000000000001d00000006000000018900001fd0000000),
([c6,c0,c5,b0,a0,c8,d1,H4,c7],0x1003f00000020000000000001800003e000000018a00000),
([c6,c0,c5,b0,a0,c8,d1,F9,c7],0x101000000010000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d1,d5,c7],0x1001a00000000000000000018000019000000000000),
([c6,c0,c5,b0,a0,c8,d1,j8,c7],0x101a01a00000010200000000000180000190002c000000000),
([c6,c0,c5,b0,a0,c8,d1,c7,f7],0x100205d001c0010019d01880001f00000001f00004f1f00000018a00018a000),
([c6,c0,c5,b0,a0,c8,d1,c7,i0],0x10010001c0010002e0002c00000000000000000000000),
([c6,c0,c5,b0,a0,c8,d1,c7,d2],0x1000001c0030300300000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d1,c7,d3],0x10020001c0010001fe000200000002000018d20000018a20000000),
([c6,c0,c5,b0,a0,c8,d1,c7,c9],0x10001001001000100001a0000060180000606000018a0000000),
([c6,c0,c5,b0,a0,c8,d1,c7,j7],0x100000001000000000000018000060000018a0000000),
([c6,c0,c5,b0,a0,c8,d5,a0I,c7],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,G4,c7],0x100000000000000000190000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,j8,c7],0x101a0000000000000000000180001900002c000000000),
([c6,c0,c5,b0,a0,c8,d5,i7,c7],0x1000000000000000001900000000000004000000),
([c6,c0,c5,b0,a0,c8,d5,a0K,c7],0x1000000000000000001900000000007b0004000000),
([c6,c0,c5,b0,a0,c8,d5,c7,f7],0x1000000000000000049001f000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,c7,i0],0x1000000000000000019002c000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,c7,d2],0x1000000020490000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,c7,d3],0x10000000000000000190020000000000040000000),
([c6,c0,c5,b0,a0,c8,d5,c7,j0],0x10000000000000000190490490000000007b000000000),
([c6,c0,c5,b0,a0,c8,d5,c7,c9],0x1000000000000000019000000000000040000000),
([c6,c0,c5,b0,a0,c8,d5,c7,k5],0x1000000000000000019000000000000040000000),
([c6,c0,c5,b0,a0,c8,i7,c7,f7],0x100000000000000003001880188000000000000500000),
([c6,c0,c5,b0,a0,c8,i7,c7,d3],0x100000000000000001fe0001fe00000000001ce00400000),
([c6,c0,c5,b0,a0,c8,i7,c7,c9],0x100000000000000003006000000000001ce007800000),
([c6,c0,c5,b0,a0,c8,c7,f7,d2],0x100000005d00188000000000000000000005000018e001c0),
([c6,c0,c5,b0,a0,c8,c7,i0,d2],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,f7,d3],0x10500000000000700004f000000000000050000000),
([c6,c0,c5,b0,a0,c8,c7,f7,j0],0x1050000000000000004f00188000000000005001d800000),
([c6,c0,c5,b0,a0,c8,c7,f7,c9],0x10500000000004000004f03a001c00000000005007800000),
([c6,c0,c5,b0,a0,c8,c7,i0,d3],0x1000000000000000000000000000001ec0000000),
([c6,c0,c5,b0,a0,c8,c7,i0,c9],0x10000000001001d00000060601c00000000001ec0000000),
([c6,c0,c5,b0,a0,c8,c7,d2,H5],0x100000000000000000000000000000018e000000),
([c6,c0,c5,b0,a0,c8,c7,d2,x8],0x1000000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,d2,d3],0x10000000000000000000000000000018e0000000),
([c6,c0,c5,b0,a0,c8,c7,d2,l4],0x10000000000000000000000000000018e0000000),
([c6,c0,c5,b0,a0,c8,c7,d2,c9],0x100000007a0103a00000000001c000000000018e0000000),
([c6,c0,c5,b0,a0,c8,c7,d2,j7],0x10000000000000000000000000000018e0000000),
([c6,c0,c5,b0,a0,c8,c7,d3,a0L],0x10000000000000000000000000000004000000),
([c6,c0,c5,b0,a0,c8,c7,d3,x9],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,a0,c8,c7,d3,l4],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,a0,c8,c7,d3,j0],0x107000000000000000000000000000001d8000000),
([c6,c0,c5,b0,a0,c8,c7,d3,I2],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,a0,c8,c7,d3,c9],0x107000000000070000006001c00000000004078000000),
([c6,c0,c5,b0,a0,c8,c7,d3,k5],0x10000000000000000000000000000040000000),
([c6,c0,c5,b0,a0,c8,c7,j0,c9],0x100000000000000000603a03a0000058000001d80000000),
([c6,c0,c5,b0,a0,c8,c7,c9,y8],0x1000000000000000060000000000000078000000),
([c6,c0,c5,b0,a0,c8,c7,c9,u7],0x10000000000001d000060000000000000780000000),
([c6,c0,c5,b0,a0,c8,c7,c9,j7],0x100000000000000000000000000000780000000),
([c6,c0,c5,b0,a0,c8,c7,c9,k5],0x1000000000000000060000000000000780000000),
([c6,c0,c5,b0,a0,c8,c7,c9,z0],0x1000000000000000060300000005800000780000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D8 : List StD := ([
([c6,c0,c5,b0,d0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,b0,I7,c8,c7],0x1000000000000000000000),
([c6,c0,c5,b0,a0,z1,c7],0x1000000000000000000000),
([c6,c0,c5,b0,n5,c8,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,c8,c7],0x100000002900291ef01a0001ef0029000000),
([c6,c0,c5,b0,k3,c8,c7],0x1000000000000000000000),
([f3,d8,c5,b0,a0,c8,c7],0x1000000019f0019f28a01a00028a001e9000000),
([c6,c0,c5,b0,d0,c8,e0],0x101c00002002b02b00002b00001cc1c0200202b02b),
([c6,c0,c5,b0,a0,i5,c7],0x1000007d00000005c00001e002c807d01e01e),
([c6,c0,c5,e3,a0,e7,c7],0x10001f9000002c0001d0000000400404),
([c6,c0,c5,a0,a3v,c8,c7],0x1000000000000000000000),
([c6,c0,b0,d4,d0,c8,c7],0x10002000000000000000000),
([c6,c0,b0,d4,a0,c8,e0],0x106c00300200020300000003b6c02030203b0),
([c6,c0,b0,a0,K1,c8,c7],0x1000000000000000000000),
([c6,c0,b0,a0,c8,d9,c7],0x1000000000000000000000),
([c6,c0,b0,a0,c8,u8,c7],0x1010001010000000000000000),
([c6,c0,b0,d0,c8,d1,c7],0x1010003c3d03c0100002002b000000000),
([c6,c0,b0,a0,c8,d1,e0],0x10103d003030303d1f020183d030000001fb3d01fb1801fb1803020),
([c6,c0,b0,a0,c8,z8,c7],0x1000000000000000000000),
([c6,c0,e3,e4,a0,c8,c7],0x1000289002c0000001d0000000404004),
([c6,c5,b0,e3,a0,c8,k6],0x1000000000000000000000),
([c6,c5,b0,a0,a3u,c8,c7],0x1000000000000000000000),
([c6,c5,b0,a0,i4,c8,c7],0x1000000000000000000000),
([c6,c5,b0,d0,i6,c8,c7],0x100000000000010000000002),
([c6,c5,b0,a0,i6,c8,c7],0x1000000000000000000000),
([c6,c5,b0,a0,J8,c8,c7],0x1000000000000000000000),
([c6,q5,b0,a0,c8,d1,c7],0x10100030302e0018002e00000001800300),
([u6,c5,b0,e3,a0,c8,c7],0x1000000000000000000000),
([c0,b0,a0,c8,f5,d9,c7],0x1000000000000000000000),
([c6,g8,c0,c5,i3,a0,c8,c7],0x10000000001c0003800001c01f01b904d1c0004d004d0000),
([c6,g8,c0,c5,d7,a0,c8,c7],0x1000004d00001800018000018001b904d00000000018),
([c6,g8,c0,c5,b0,a0,e7,c7],0x1000004d0000000180000000000000000),
([c6,h8,c0,c5,i3,a0,c8,c7],0x1000000000000000000004a00000000),
([c6,h8,c0,c5,d7,a0,c8,c7],0x1000000000000000000002900000000),
([c6,h8,c0,c5,b0,a0,e7,c7],0x10000000000000000000000000000),
([c6,i8,c0,c5,i3,a0,c8,c7],0x10000000000000000001b9004a00002ae0000),
([c6,i8,c0,c5,d7,a0,c8,c7],0x10000000000000000001b9002900000000),
([j4,I0,c0,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,d8,c0,c5,d7,a0,c8,c7],0x100000000290000000290001de002900000000),
([f3,d8,c0,c5,b0,a0,c8,c7],0x10000000019f00000001e90002bb001e900000000),
([c6,i8,c0,c5,b0,a0,e7,c7],0x10000000000000000000000000000),
([c6,c0,a18,c5,b0,a0,c8,c7],0x10000000002bd00000000001db0004d03904d0390390390),
([c6,c0,a19,c5,b0,a0,c8,c7],0x10000000001ad00000200000007e07e007e0000),
([c6,c0,j1,c5,b0,d0,c8,c7],0x1002b000000000000000000000079002b00),
([c6,c0,a1a,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,a1b,c5,b0,a0,c8,c7],0x100000000000000000000000000050),
([c6,c0,a1c,c5,b0,a0,c8,c7],0x1000000003f000000000000000000050),
([c6,c0,F5,c5,b0,a0,d1,c7],0x103f000000001ad001c002e00001ad000002aa002aa0000),
([c6,c0,e5,c5,i3,a0,c8,c7],0x1001c00002d04a01f002d01c04a002d4a000002d04a04a02d04802d0480480480),
([c6,c0,e5,c5,d7,a0,c8,c7],0x1001c0002d02d029018002d01c029002d29000000290291d000000290),
([c6,c0,e5,c5,b0,a0,e7,c7],0x1000002d0001800000000000001d0000000),
([c6,c0,i9,c5,i3,a0,c8,c7],0x10000000004a0001ca01a904c000004c004a04c05a04c05a05a05a0),
([c6,c0,i9,c5,d7,a0,c8,c7],0x1000004c0000290002901de04c000000029000000290),
([j4,c0,I1,c5,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,y9,c5,d7,a0,c8,c7],0x1000001800002902ca02902901ef01e0000000290000000),
([f3,c0,y9,c5,b0,a0,c8,c7],0x100000000019900199019902bb0200000001e90000000),
([c6,c0,i9,c5,b0,a0,e7,c7],0x1000004c00000000000000000000000),
([c6,c0,e5,c5,b0,h9,c8,c7],0x10000020002000000000000000002000),
([c6,g8,c0,b0,e4,a0,c8,c7],0x10000000000004e00000200000000000),
([c6,g8,c0,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,a3j,c0,b0,e4,a0,c8,c7],0x10000000000004e00000200000000000),
([c6,h8,c0,b0,e4,a0,c8,c7],0x10000000000000000000000000000),
([c6,i8,c0,b0,e4,a0,c8,c7],0x10000000000000000000000000000),
([c6,h8,c0,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,a3y,c0,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,i8,c0,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,c5,j6,b0,d0,c8,c7],0x1002b0000000002b000000020002b01da001da0007902b),
([c6,c0,c5,a1j,b0,a0,c8,c7],0x100000000000000000000000000500),
([c6,c0,c5,a1k,b0,a0,c8,c7],0x100000000000000000000000000500),
([c6,c0,c5,a0S,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,a0W,b0,a0,c8,c7],0x100000000000001ad000000000000000),
([c6,c0,c5,a0Y,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,f4,b0,a0,H3,c8],0x100001b90000000000000000000001b9000),
([c6,f2,c5,g9,b0,a0,c8,c7],0x100004b0001e00000028000000280280000004b0038),
([c6,c0,c5,g9,b0,d0,c8,c7],0x1006c000000020000000000000000000),
([c6,c0,j5,g9,b0,a0,c8,c7],0x10000000000028028000280000000000000),
([c6,d8,c5,g9,b0,a0,c8,c7],0x1000000000000280000000000000000),
([c6,c0,c5,g9,b0,a0,c8,e0],0x1006c003b003b01c0019b002803d003b03b000000000003b00),
([c6,f2,c5,x7,b0,a0,c8,c7],0x100004b0002004b00002800000028028028000004b0028),
([c6,f2,c5,f4,b0,a0,c8,c7],0x1000004b0004b04b00004e004b00004e04b4e04e00004b04b004e),
([c6,c0,c5,f4,b0,d0,c8,c7],0x100000000030000000000000000000),
([c6,c0,j5,f4,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,d8,c5,f4,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,H6,b0,d0,c8,c7],0x10000000000000000000000000000),
([c6,d8,c5,d7,b0,a0,c8,c7],0x10000000000001a001a00000000000000),
([c6,c0,c5,f4,b0,a0,c8,e0],0x1000003b0001807a0001f00000000000003b03b00),
([c6,c0,c5,a2I,b0,a0,c8,e0],0x1000003b0001807a0001f00000000000003b06d00),
([c6,c0,c5,g9,b0,a0,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,g9,b0,a0,g5,c7],0x100007d0001c0030000280000280000000006900),
([c6,c0,c5,a2G,b0,a0,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,a2Y,b0,a0,g5,c7],0x100007d0001c0030000280000280000000006900),
([c6,c0,c5,f4,b0,a0,f9,c7],0x10000000002e0000000000000000000),
([c6,c0,c5,f4,b0,a0,g5,c7],0x1000007d00003000000004e000000007d06900),
([c6,g8,c5,b0,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,f2,c5,b0,e8,a0,c8,c7],0x10000384b0019a00000002f0000003802f03803807e0007e002f),
([c6,c0,c5,b0,e8,d0,c8,c7],0x1002000000020000000000000000000),
([c6,c0,j5,b0,e8,a0,c8,c7],0x1000000000002f02f0000000000000000),
([c6,d8,c5,b0,e8,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,e8,a0,c8,e0],0x1002003b03b1800003b002f02002f03b00000006c06b0006b002f),
([c6,c0,c5,b0,e8,a0,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,e8,a0,g5,c7],0x100007d07d01ae00000002f0690002f000006901a80001a8002f),
([c6,c0,c5,g9,g4,a0,c8,c7],0x100001e0001c000000280000280000000004d00),
([c6,c0,c5,b0,a1O,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,I5,a0,c8,c7],0x1000000001e0000000004e0000000001ed00),
([c6,c0,c5,f4,g4,a0,c8,c7],0x100000000180000000004e0000000002a00),
([c6,c0,c5,b0,a1P,a0,c8,c7],0x1000000004d0000000004e0000000004d00),
([c6,c0,c5,b0,m5,d6,a0,c8],0x100000000000000001dc000000000000),
([c6,c0,c5,b0,a35,a0,c8,c7],0x10000000000000000000000000000),
([c6,h8,c5,b0,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a29,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a25,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,f4,m0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a2a,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a3b,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a2q,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a1U,a0,c8,c7],0x100000001e00028000280000002801db00000000),
([c6,q4,c5,b0,m5,a0,c8,c7],0x1001dc00018900000000000000000000000),
([c6,c0,c5,b0,m5,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,f4,s4,a0,c8,c7],0x10000000000000000000000000000),
([c6,i8,c5,b0,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,e3,d0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a1V,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,I8,a0,c8,c7],0x10000000000001a0001a0000000000000),
([c6,c0,c5,b0,m5,a0,c8,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,G3,a0,d1,c7],0x100001c002e00000002800002800000000000),
([c6,c0,c5,b0,e9,d6,a0,c8],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0T,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0Z,a0,c8,c7],0x100000000000000000000000005000),
([g8,c0,c5,b0,g6,a0,c8,c7],0x100000000000000000380000001f00000),
([c6,c0,e5,b0,s5,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,e5,b0,d4,d6,c8,c7],0x100000200000000000000000000000),
([c6,c0,e5,b0,e9,a0,c8,c7],0x1000001800000000000000000000000),
([c6,c0,e5,b0,e4,a0,c8,c7],0x1000001800000000000000001d0000000),
([c6,c0,c5,b0,a36,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,g9,f8,a0,c8,c7],0x100000001c0068000000000000000002d00),
([c6,c0,c5,b0,a2K,a0,c8,c7],0x100001c028002d00028000000000000000000),
([c6,c0,c5,b0,J2,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,f4,f8,a0,c8,c7],0x10000000018068000000000000000005900),
([c6,c0,c5,b0,a2L,a0,c8,c7],0x1000000002d00001f000000000000002d00),
([c6,c0,c5,b0,a1q,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a2h,a0,c8,c7],0x10000000000000000018900000000000),
([c6,c0,c5,b0,a3c,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a2Z,a0,c8,c7],0x100000280000000028000000000000000),
([c6,c0,c5,b0,e9,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a1B,a0,c8,c7],0x10000000001a90390001f00000002a004c03904c0390390390),
([c6,c0,c5,b0,a2r,a0,c8,c7],0x1000000000000000000001db00000000),
([c6,c0,c5,b0,d4,d0,c8,c7],0x10000000000000000000000000000),
([c6,c0,i9,b0,e4,a0,c8,c7],0x10000000000001a0000000000000000),
([c6,c0,c5,b0,d4,n5,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,E5,a0,c8,c7],0x1000001e00001de01e0001bc00000001e00000000),
([c6,c0,c5,b0,e9,a0,c8,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,e9,a0,i5,c7],0x1000000001e0000000001a000000001e000),
([c6,c0,c5,b0,d4,a0,i5,c7],0x1000001e0001e0000000001a000000001e000),
([c6,c0,c5,e8,g4,a0,c8,c7],0x100000004d02a4d04d06a0002f002a002f000002a06a006a0002a),
([c6,c0,c5,b0,a1d,a0,c8,c7],0x10000000000000001ae000002ab0000005e00),
([c6,c0,c5,b0,a1h,a0,c8,c7],0x100000000000000000000000005000),
([c6,c0,c5,b0,a1W,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a1Z,a0,c8,c7],0x1000000000000028000000000000000),
([c6,c0,c5,b0,a1R,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a22,a0,c8,c7],0x10000000000000000000000000000),
([c6,f2,c5,b0,y1,a0,c8,c7],0x1010100102e00002e0201002e02e00002e02e02e02e0000380002e),
([c6,c0,c5,i3,d6,a0,c8,c7],0x100000000000001c01e000000000004000),
([c6,c0,c5,d7,d6,a0,c8,c7],0x100000000000001c01000001d000000000),
([j4,c0,c5,b0,p9,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,d7,k8,a0,c8,c7],0x10000000000000180100000000000000),
([c6,d8,c5,b0,k8,a0,c8,c7],0x10000000000000000000000000000),
([f3,c0,c5,b0,k8,a0,c8,c7],0x100000000000001cc000000000000000),
([c6,c0,c5,b0,d6,a0,e7,c7],0x100000000000000000001d000000000),
([c6,c0,c5,b0,d0,a34,c8,c7],0x10000000000000000000000000001da0),
([c6,c0,c5,b0,a0,a1l,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,a1p,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,a1L,g4,a0,c8,c7],0x100001e0001c000000280000280000000006a2a00),
([c6,c0,c5,I5,g4,a0,c8,c7],0x1000001e000180000000004e000000001ed02a00),
([c6,c0,c5,b0,a0,a3s,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,i6,c8,c7],0x100000000000002b000000000000000),
([c6,c0,c5,b0,a0,a2c,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2g,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,G6,c7,c9],0x100000000000003a0000000002be000000),
([c6,c0,c5,b0,a0,a1r,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a3t,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,K1,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a1v,c8,c7],0x1002ac000000000000000000005f0000005f),
([c6,c0,c5,b0,a0,a2k,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a3e,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a1C,c8,c7],0x10000000000000000000000000005f0),
([c6,c0,c5,b0,d0,o9,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,i3,a0,g0,c8,c7],0x1001e01a90000006f0000000004a006f006f05f06f06f05f05f0),
([c6,c0,c5,b0,a0,a1G,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2t,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2N,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a3p,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2R,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,g0,c8,c7],0x10010000006f06f000000000290000000000),
([c6,c0,c5,b0,a0,a3A,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,g0,e7,c7],0x1000000006f00000000000000000000),
([c6,c0,e5,b0,a0,c8,j2,c7],0x10000000000000000000000000000),
([c6,c0,e5,b0,d6,c8,d1,c7],0x1001c00003c00200203c003c03c03c002b003c002b0000002b0),
([c6,c0,e5,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,e5,b0,a0,c8,j8,c7],0x10018002000000490191dd00190019001900019019000000190),
([c6,c0,e5,b0,a0,d1,c7,c9],0x1006001801c0018001803a0601c000606060600060180000060),
([c6,c0,s2,b0,a0,c8,d5,c7],0x10000000000001900019000000000000190),
([c6,c0,s2,b0,a0,c8,c7,d3],0x1000000000000000000000028c000000),
([c6,c0,s2,b0,a0,c8,c7,c9],0x100000001d0000006006000000028c0000060),
([E8,c0,c5,b0,a0,h9,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a1t,c8,c7],0x10000000000000018c00000000000000),
([c6,c0,c5,b0,a0,a1w,c8,c7],0x10000000000000002000002ab0000002ad00),
([c6,c0,c5,b0,a0,a2l,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2U,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a3d,c8,c7],0x1000000000000002000000000050000),
([c6,c0,c5,b0,a0,a1E,c8,c7],0x10000000000000018801880000000000000),
([c6,c0,c5,f4,a0,h9,c8,c7],0x100000000000000000000000040000),
([c6,c0,c5,b0,d0,n6,c8,c7],0x1000000002000020000000000007900200),
([c6,c0,c5,b0,a0,h9,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,a1H,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2u,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,n6,c8,c7],0x10000000020000000000000000500200),
([c6,c0,c5,b0,a0,a3a,c8,c7],0x1000000000000003a03a00000000050000),
([c6,c0,c5,b0,a0,F1,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,y4,c8,c9],0x10000000000003a003a00000000000000),
([c6,c0,c5,b0,a0,a1n,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,a2e,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,a2B,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,a2P,c8,c7],0x100000000000000000000000050000),
([c6,c0,c5,b0,a0,a2C,c8,c7],0x100000000000000000000000050000),
([c6,f2,c5,b0,a0,e6,c8,c7],0x101000000001ee000005b00005b005b000038000038),
([c6,c0,c5,b0,d0,e6,c8,c7],0x10000000000000000000000000000),
([c6,c0,j5,b0,a0,e6,c8,c7],0x10000000000000000000000000000),
([c6,d8,c5,b0,a0,e6,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,y2,c8,c7],0x10000000000000000000000000000),
([j4,c0,c5,b0,a0,y5,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,c8,e0],0x10000000000003d0000000000006d0000),
([c6,c0,c5,b0,a0,a2J,c8,e0],0x10000000000003d0000000000006d0000),
([c6,f2,c5,b0,a0,c8,f6,c7],0x10200007f0004b0000003e0000003e03803800000038),
([c6,c0,c5,b0,a0,c8,a1s,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,f6,c7],0x1000020020000000000000000000000),
([c6,c0,c5,b0,a0,c8,a1u,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a1y,c7],0x10000000000000000000000000000),
([c6,c0,j5,b0,a0,c8,f6,c7],0x1000000000003e003e000000000000000),
([c6,d8,c5,b0,a0,c8,f6,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,f6,e0],0x10200020000180018c03e03e01800200000003d006b006b003e),
([c6,c0,c5,b0,a0,c8,a1M,c7],0x10000000000000000001890000000000),
([c6,c0,c5,b0,a0,c8,a1Q,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a27,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2b,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,t8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2i,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,k2,c7],0x10000000000000000001890000000000),
([c6,c0,c5,b0,a0,c8,a2j,c7],0x10000000000000000001890000000000),
([c6,c0,c5,b0,a0,c8,a0U,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a17,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,J4,c8,d1,c7],0x103f00000000000003c0001ff0000002c900000),
([c6,f2,c5,b0,a0,c8,j2,c7],0x100105b001000200001005b0005b0005b05b00381000005b),
([c6,c0,c5,b0,a0,c8,J3,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2M,c7],0x100000000000001000000000000000),
([c6,c0,c5,b0,a0,c8,j2,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e6,g5,c7],0x1000000000000000005b0000000690000),
([c6,c0,c5,b0,a0,c8,a1D,c7],0x1000000000000002000000001f80001f8000),
([c6,c0,c5,b0,a0,c8,a2s,c7],0x1001c00000020000005b0005b000000100000),
([c6,c0,i9,b0,a0,c8,d9,c7],0x100000000000001000000000000000),
([c6,c0,c5,b0,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a1J,c7],0x10000000000000000000000000000),
([c6,c0,c5,i3,a0,c8,d1,c7],0x105d01c0001a901a9000000001f0004a1f000001ba0001ba000),
([c6,c0,c5,b0,a0,c8,u8,c7],0x1001c0000000005b0005b00000000000000),
([c6,c0,c5,b0,d0,c8,d1,c7],0x1001c002b001000002b0003c0002b001002b0000000),
([c6,c0,c5,b0,a0,c8,E6,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a3r,c7],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,c8,d1,c7],0x1010000000000000180002900000000000),
([c6,c0,c5,b0,k3,c8,d1,c7],0x1000000000000003c00028800000000000),
([c6,c0,c5,m9,a0,c8,d1,c7],0x100000000000000180002900000000000),
([c6,f2,c5,b0,a0,c8,H4,c7],0x10000020004b0000003e0000003e003800000038),
([c6,c0,c5,b0,a0,c8,a1e,c7],0x1000000000000000000018c000001af0000),
([c6,c0,c5,b0,a0,c8,a1z,c7],0x1000000000005d00000000005d028b00000028b),
([c6,c0,c5,b0,a0,c8,a1i,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a1S,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2n,c7],0x10000000000000000000000000000),
([c6,f2,c5,b0,a0,c8,d5,c7],0x101ee00007b0000000001900000019019000000019),
([c6,I9,c5,b0,a0,c8,d5,c7],0x101ee00007b00000000019000000190000000019),
([c6,c0,c5,b0,d0,c8,d5,c7],0x10000200200002000000000000000000),
([c6,c0,j5,b0,a0,c8,d5,c7],0x1000000000001901901900000001900000000),
([c6,d8,c5,b0,a0,c8,d5,c7],0x10000000000000000000000000000),
([c6,n8,c5,b0,a0,c8,d5,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d5,e0],0x100180020000004901901801800200000190006b6d00000),
([c6,c0,c5,b0,a0,c8,a1A,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,I4,c7],0x100000000000000190000001900000000),
([c6,c0,c5,b0,a0,c8,a1X,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a24,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a21,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2o,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a23,c7],0x10000000000000000001890000000000),
([c6,c0,c5,b0,a0,c8,a2p,c7],0x10000000000000000000000000000),
([c6,f2,c5,b0,a0,c8,j8,c7],0x101a0000100000000019000000190000000019),
([c6,c0,c5,b0,a0,c8,a2x,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2T,c7],0x1000000000000003c00000000000000),
([c6,I9,c5,b0,a0,c8,j8,c7],0x101a0000100000000019000000190000000019),
([c6,c0,c5,b0,a0,c8,z3,c7],0x1000000000000000000001900000000),
([c6,c0,c5,b0,a0,c8,E4,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,z8,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,E7,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,J1,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,i5,c7],0x10000000007d000001800005c001a00000000),
([c6,c0,c5,b0,a0,c8,z5,c7],0x100000000000000180000002c00000000),
([c6,c0,c5,b0,a0,c8,J6,c7],0x100000000000000190000001900000000),
([c6,c0,c5,b0,a0,c8,j8,c7],0x100000000000000190000001900000000),
([c6,f2,c5,b0,a0,c8,c7,f7],0x1000019d000384b00000004f003800004f038007e03807e038038038),
([c6,f2,c5,b0,a0,c8,c7,d3],0x100001bb000000000018d0018d000018d018d027e00000018d),
([c6,f2,c5,b0,a0,c8,c7,c9],0x10001058005804b00000006000600060607e0000006),
([c6,f2,c5,b0,a0,c8,c7,j7],0x1000010004b000000060000006007e0000006),
([a3x,c0,c5,b0,a0,c8,j9,c7],0x1000000000000000001e900000000000),
([c6,c0,c5,b0,a0,c8,a1F,c7],0x10000000000000000000000000000),
([c6,c0,c5,i3,a0,c8,i7,c7],0x10000000000001a901a90000000000400000),
([c6,c0,c5,b0,d0,c8,m7,c7],0x101c0000000020000100200000000791020000),
([c6,c0,c5,b0,a0,c8,a3o,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,j9,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a1I,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,a2v,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,m7,c7],0x100000000000000000000000500000),
([c6,c0,c5,d7,a0,c8,i7,c7],0x10000000000002900000000000400000),
([c6,c0,c5,b0,a0,c8,a3q,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a1o,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a2f,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a2Q,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a2W,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a3w,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a39,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,a0,c8,a3g,c7],0x100000000000000000000000500000),
([c6,c0,c5,b0,d0,c8,c7,f7],0x1000001c0000000000000000000079001da0),
([c6,c0,j5,b0,a0,c8,c7,f7],0x10000000000004f04f000000000000000),
([c6,d8,c5,b0,a0,c8,c7,f7],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,c7,i0],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a0V],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a0X],0x100000000000001c000000000501c900000),
([c6,c0,c5,i3,a0,c8,c7,d2],0x100005d01a90000000000000000040002af0028b0),
([c6,c0,c5,b0,d0,c8,c7,e0],0x1001c01c000000002b003d00000000001cc1c00000),
([c6,c0,c5,b0,d0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,a30,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,I7,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,J7,a0,c8,c7,d2],0x100000000000000000000004000000),
([c6,c0,c5,b0,n5,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,c8,c7,d2],0x10000101de00000000000000000000000),
([c6,c0,c5,b0,k3,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,m9,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,H0,c7,c9],0x100000000000001c0000000002bf000000),
([c6,c0,c5,b0,d0,c8,c7,H5],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a1f],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a1g],0x100000000000000000000005000000),
([c6,c0,c5,b0,d0,c8,c7,x8],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,c7,d3],0x1000000000000000000000079000000),
([c6,c0,c5,i3,a0,c8,c7,j0],0x1000000000004a01a900000000004000000),
([c6,c0,c5,i3,a0,c8,c7,c9],0x1000000000004a001c0000000004000000),
([c6,c0,c5,b0,a0,z1,c7,d3],0x10000000000000000000000000000),
([c6,c0,c5,b0,n5,c8,c7,d3],0x10000000000000000000000000000),
([c6,c0,j5,b0,a0,c8,c7,d3],0x100000000000000000000001e8000000),
([c6,c0,K0,b0,a0,c8,c7,d3],0x10000000000000000000000000000),
([c6,d8,c5,b0,a0,c8,c7,d3],0x1000000000000000000000019e000000),
([c6,n8,c5,b0,a0,c8,c7,d3],0x10000000000000000000000000000),
([c6,c0,c5,b0,d0,c8,c7,l4],0x1000000000000000000000079000000),
([c6,c0,c5,b0,d0,c8,c7,c9],0x100001c01c000000001c0002b00000079000000),
([c6,c0,c5,b0,d0,c8,c7,j7],0x100000000000000002b00000079000000),
([c6,c0,c5,b0,a0,c8,c7,I6],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a1Y],0x10000000000000000000000000000),
([j4,c0,c5,b0,a0,c8,c7,x9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a26],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a20],0x100000000000001c0000000005000000),
([c6,c0,c5,b0,a0,c8,c7,z2],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a2y],0x10000000000000000000000000000),
([c6,c0,c5,b0,n5,c8,c7,l4],0x10000000000000000000000000000),
([j4,c0,c5,b0,a0,c8,c7,l4],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a31],0x10000000000000000000000000000),
([J0,c0,c5,b0,a0,c8,c7,l4],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,z4],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a2z],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a32],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a2S],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,l4],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,s0],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a1x],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a2m],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a2V],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,c8,c7,j0],0x1000000000002901de0000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a3f],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a1m],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a2d],0x10000000000000000000000000000),
([j4,c0,c5,b0,a0,c8,c7,I2],0x10000000000000000000000000000),
([j4,c0,c5,b0,a0,c8,c7,k5],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a2O],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a33],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a38],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a3n],0x100000000000000000000005000000),
([c6,c0,j5,b0,a0,c8,c7,c9],0x100000000000060600006000001e8000000),
([c6,d8,c5,d7,a0,c8,c7,c9],0x1000000000002900000000000000000),
([f3,c0,c5,d7,a0,c8,c7,c9],0x1000000000001800000000000000000),
([c6,c0,c5,d7,a0,c8,c7,c9],0x10000000000029000000000004000000),
([c6,c0,c5,K3,a0,c8,c7,c9],0x100000000000000000000004000000),
([c6,c0,c5,K4,a0,c8,c7,c9],0x100000000000000000000004000000),
([c6,c0,c5,b0,k3,c8,c7,c9],0x10000000000000000000000000000),
([f3,d8,c5,b0,a0,c8,c7,c9],0x10000000000019f00000000000000000),
([c6,d8,c5,b0,a0,c8,c7,c9],0x1000000000000000000000019e000000),
([c6,c0,c5,m9,a0,c8,c7,c9],0x100000000000000000000004000000),
([c6,K2,c5,b0,a0,c8,c7,c9],0x1000000000000000000000019e000000),
([c6,p0,c5,b0,a0,c8,c7,c9],0x10000000000000000000000000000),
([c6,n8,c5,b0,a0,c8,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,a3B,a0,c8,c7,c9],0x1000000000003000000000004000000),
([c6,c0,A0,b0,a0,c8,c7,c9],0x100000000000000000600000000000),
([c6,z9,c5,b0,a0,c8,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,c9],0x100000000000000000000005000000),
([c6,c0,c5,d7,a0,c8,c7,y8],0x1000000000002900000000000000000),
([c6,d8,c5,b0,a0,c8,c7,y8],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a1N],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,c7,a1T],0x100000000000000000000005000000),
([c6,d8,c5,b0,a0,c8,c7,u7],0x1000000000000000000000019e000000),
([f3,c0,c5,b0,a0,c8,c7,u7],0x100000004000019900000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a28],0x100000000000000000000005000000),
([c6,c0,c5,d7,a0,c8,c7,j7],0x100000000000000000000004000000),
([c6,c0,c5,b0,a0,c8,c7,a2w],0x100000000000000000000005000000),
([c6,c0,c5,b0,k3,c8,c7,j7],0x10000000000000000000000000000),
([c6,d8,c5,b0,a0,c8,c7,j7],0x1000000000000000000000019e000000),
([c6,c0,c5,m9,a0,c8,c7,j7],0x100000000000000000000004000000),
([f3,c0,c5,b0,a0,c8,c7,j7],0x100000004000000000000000000000),
([c6,p0,c5,b0,a0,c8,c7,j7],0x10000000000000000000000000000),
([z6,c0,c5,b0,a0,c8,c7,j7],0x100000004000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,u9],0x1000000000000000006000005000000),
([c6,c0,c5,b0,a0,c8,c7,j7],0x100000000000000000000005000000),
([c6,c0,c5,d7,a0,c8,c7,k5],0x10000000000029000000000004000000),
([c6,c0,c5,d7,a0,c8,c7,z0],0x10000000000029000000000004000000),
([c6,d8,c5,b0,a0,c8,c7,k5],0x1000000000000000000000019e000000),
([f3,c0,c5,b0,a0,c8,c7,k5],0x10000000000019900000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a37],0x100000000000000000000005000000),
([c6,n8,c5,b0,a0,c8,c7,k5],0x10000000000000000000000000000),
([J9,c0,c5,b0,a0,c8,c7,k5],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,c7,k5],0x100000000000000000000005000000),
([f3,c0,c5,b0,a0,c8,c7,z0],0x100000004000019900000000000000000),
([c6,c0,c5,b0,a0,c8,c7,a2A],0x100000000000000000000005000000),
([c6,c0,c5,b0,a0,c8,f7,e0],0x106b003d01c07a0006c0018804f003d006c004f000006b003d06b06c04f0),
([c6,c0,c5,b0,a0,c8,F7,c9],0x100000000000006000000000000000),
([c6,c0,c5,b0,d0,c8,e0,d2],0x100000000000003d0000000001cc000000),
([c6,c0,c5,b0,a0,c8,k6,d3],0x100000000000000000000001c9000000),
([c6,c0,c5,b0,a0,c8,G1,c9],0x100000000000006000000000000000),
([c6,c0,c5,b0,a0,c8,k6,z2],0x100000000000000000000001c9000000),
([c6,c0,c5,b0,a0,c8,G5,c9],0x100000000000006000000000000000),
([c6,d8,c5,b0,a0,c8,k6,c9],0x10000000000000600000058000000000),
([c6,c0,c5,b0,a0,c8,k6,c9],0x1000000000000060000000001c9000000),
([c6,c0,c5,d7,a0,c8,i0,c9],0x100000000000001c000000000000000),
([c6,d8,c5,b0,a0,c8,i0,c9],0x10000000000000600000058000000000),
([f3,c0,c5,b0,a0,c8,i0,c9],0x100000000000001c000000000000000),
([c6,c0,c5,b0,a0,c8,e0,a2H],0x1003d006d01c006c00018806d04f03d006c06d00000006b06d06b06d06d0),
([c6,c0,c5,b0,a0,c8,d2,H7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,e0,d3],0x1003d000000000003d0000000006b000000),
([c6,c0,c5,b0,a0,c8,e0,z4],0x1003d000000000003d0000000006b000000),
([c6,c0,c5,b0,a0,c8,d2,s0],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,e0,c9],0x1060007a01c006c001803a006018006c060000006b18000000),
([c6,c0,c5,b0,a0,c8,e0,u9],0x100001801c006c001803a0606018006c0606000006b18000000),
([c6,c0,c5,b0,a0,f6,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,f6,g5,c7],0x1005d000018c000000003e000000006900000069),
([c6,c0,c5,b0,a0,f6,j9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,F6,c7,c9],0x100000000000000600000000000000),
([c6,c0,c5,b0,a0,J3,f9,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,j2,g5,c7],0x1000000000000000005b00000003f0000),
([c6,c0,c5,b0,a0,G8,d5,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,G0,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,f9,a2F,c7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,g5,a2X,c7],0x105d00002ac0000000003e000000006900000069),
([c6,c0,c5,b0,a0,d1,y3,c7],0x1000000000000003c00000000000000),
([c6,c0,c5,b0,a0,f9,d5,c7],0x1000000000000000000001900000000),
([c6,c0,c5,b0,a0,d1,e7,c7],0x1000000000000001800005c002c00000000),
([c6,c0,c5,b0,a0,g5,d5,c7],0x100000000000000190000001900000000),
([c6,c0,c5,b0,a0,u4,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,f9,z3,c7],0x1000000000000000000001900000000),
([c6,c0,c5,b0,a0,g5,J6,c7],0x100000000000000190000001900000000),
([c6,f2,c5,b0,a0,d1,c7,c9],0x1000100010000001006000600060600000006),
([c6,c0,c5,b0,a0,d1,j9,c7],0x10000000000010003c000000010000000),
([c6,c0,c5,b0,a0,f9,c7,f7],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,f9,c7,d3],0x100000000000000000000001af000000),
([c6,c0,c5,b0,a0,f9,c7,c9],0x1000000000000000006000001af000000),
([c6,c0,c5,b0,a0,f9,c7,u9],0x1000000000000000006000001af000000),
([c6,c0,c5,b0,a0,g5,c7,f7],0x1003f0069000697d00000004f0069004f000001a806901a80690690),
([c6,c0,c5,b0,a0,g5,c7,d3],0x1001a000000000000000018d00001a8000000),
([c6,c0,c5,b0,a0,g5,c7,c9],0x100000001e00000006000600000000000),
([c6,c0,c5,d7,a0,d1,c7,c9],0x10000000000000018002901c00000000000),
([c6,d8,c5,b0,a0,d1,c7,c9],0x100000001a00000006000600000000000),
([f3,c0,c5,b0,a0,d1,c7,c9],0x100000000000000180019f01c00000000000),
([c6,c0,c5,b0,a0,d1,i0,c9],0x10606000001c002c00000600600600001c000000),
([c6,c0,c5,b0,a0,e7,z5,c7],0x100000000000000180005c0002c00000000),
([c6,c0,c5,b0,a0,d5,j9,c7],0x1000000000000000000001cd00000000),
([c6,c0,c5,b0,a0,e7,i7,c7],0x1000000000000000000001f9000400000),
([c6,c0,c5,b0,a0,y3,c7,c9],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e7,a3m,c7],0x1000000000000000000001f9000400000),
([c6,c0,c5,b0,a0,e7,c7,d2],0x10000000000000000000000000000),
([c6,c0,c5,b0,a0,e7,c7,j0],0x10000000000000000000000000000),
([c6,c0,c5,d7,a0,e7,c7,c9],0x10000000000018000000000004000000),
([c6,c0,c5,b0,a0,e7,c7,c9],0x100000000000000000000004000000),
([c6,c0,c5,d7,a0,d5,c7,c9],0x10000000000000000000000000000),
([c6,d8,c5,b0,a0,d5,c7,c9],0x10000000000000000000000000000),
([f3,c0,c5,b0,a0,d5,c7,c9],0x100400000000000000000000000000),
([c6,c0,c5,b0,a0,d5,i0,c9],0x100000000000002c000000000000000),
([c6,c0,c5,b0,a0,j8,c7,c9],0x100000000000000180002c0001a00000000),
([c6,c0,c5,b0,y0,c8,c7,d3],0x1000000000000000000000028e000000),
([c6,c0,c5,b0,y0,c8,c7,c9],0x10000000000000600000000028e000000),
([c6,c0,c5,b0,H9,c8,c7,c9],0x100000000000003a0000000004000000),
([c6,c0,c5,e8,m0,a0,c8,c7],0x10000000000000000000000000000),
([h8,c0,c5,b0,g6,a0,c8,c7],0x10000000000000000000000000000),
([i8,c0,c5,b0,g6,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,e8,f8,a0,c8,c7],0x100000002d0592d005e000005900000005905e005e0002f),
([c6,c0,c5,g4,a1K,a0,c8,c7],0x100001e02a198019a00000002f02a0002f000002a06a0006a002a),
([c6,c0,c5,e3,e9,a0,c8,c7],0x1000001a00000000070004e000000000001e),
([c6,c0,c5,e3,e4,a0,c8,c7],0x1000002c00000002c000000000000000404),
([c6,c0,c5,e8,a0,h9,c8,c7],0x100000000000000200000000000000),
([c6,c0,c5,a2E,f8,a0,c8,c7],0x100000001c0068000000000000000005e5900),
([c6,c0,c5,J2,f8,a0,c8,c7],0x10000000018068000000000000000005900),
([c6,c0,c5,g4,a0,e6,c8,c7],0x1000000000000000005b00000002a0000),
([c6,c0,c5,g4,a0,c8,f6,c7],0x105d00007f0002a00002a003e0002a03e00002a006a006a002a),
([c6,c0,c5,g4,a0,c8,d5,c7],0x1001800000019000019001900019019000006a2a00000),
([c6,c0,c5,g4,a0,c8,I4,c7],0x1001800000000001900190001901900190006a2a00000),
([c6,c0,c5,g4,a0,c8,c7,f7],0x100198000001e00000004f002a004f000006a02a06a02a02a0),
([c6,c0,c5,g4,a0,c8,c7,d3],0x100198000000000000000018d00006a000000),
([c6,c0,c5,g4,a0,c8,c7,I6],0x100198000000000000000018d00006a000000),
([c6,c0,c5,g4,a0,c8,c7,c9],0x10000000181e00180000606006060600006a18000000),
([c6,c0,c5,m0,a0,c8,d5,c7],0x1000000000000190000000000000000),
([c6,c0,c5,e3,a0,c8,H8,c7],0x100070000000000000000000000000),
([c6,c0,c5,s4,a0,c8,d5,c7],0x1000000000000190000000000000000),
([c6,c0,c5,e3,a0,c8,e7,c7],0x10000001f90000002c02c000000000000000),
([c6,c0,c5,e3,a0,c8,j8,c7],0x1001a0000001901ac0000019001ac019000000000001ac),
([c6,c0,c5,s3,a0,c8,c7,d3],0x100001bb0000000000000000001fa000000),
([c6,c0,c5,s3,a0,c8,c7,z2],0x100001bb0000000000000000001fa000000),
([c6,c0,c5,s3,a0,c8,c7,c9],0x100005800000000060000000001fa000000),
([c6,c0,c5,e3,a0,d5,c7,c9],0x1007000000000001a000000000000000),
([g8,c0,c5,b0,a0,c8,f5,c7],0x10000000000000000000000000000),
([c6,c0,c5,f8,a2D,a0,c8,c7],0x100001e059100000000059000000005905e0005e0059),
([c6,c0,c5,d4,a0,u5,c8,c7],0x10000000000000000000000000000),
([c6,c0,c5,d4,a0,h9,c8,c7],0x100000000200000000000000000000),
([c6,c0,c5,f8,a0,e6,c8,c7],0x1000000000000000000000000590000),
([c6,c0,c5,f8,a0,c8,f6,c7],0x102000000059000059000000000059005e005e0059),
([c6,c0,c5,f8,a0,c8,d5,c7],0x1001800000019000019000000000005e5900000),
([c6,c0,c5,f8,a0,c8,z3,c7],0x1001800000000001900000000190005e5900000),
([c6,c0,c5,f8,a0,c8,c7,f7],0x100200590001f0000000005900000005e05905e0590590),
([c6,c0,c5,f8,a0,c8,c7,d3],0x1002000000000000000000005e000000),
([c6,c0,c5,f8,a0,c8,c7,z4],0x1002000000000000000000005e000000),
([c6,c0,c5,f8,a0,c8,c7,c9],0x10000680002001800006000606000005e18000000),
([c6,c0,c5,a0,j3,c8,I3,c7],0x10000000000000000000000000000),
([c6,c0,c5,a0,h9,c8,d5,c7],0x1000000000000200020000000000000),
([c6,c0,c5,a0,u5,c8,c7,d3],0x100000000000000000000002ad000000),
([h8,c0,c5,b0,a0,c8,f5,c7],0x10000000000000000000000000000),
([i8,c0,c5,b0,a0,c8,f5,c7],0x10000000000000000000000000000),
([c0,l9,c5,f4,b0,a0,c8,c7],0x10000000000000000000000000000),
([c6,c0,j6,b0,a0,o9,c8,c7],0x10000000000000000000000000000),
([c6,a3h,c5,b0,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,e5,c5,b0,g7,a0,c8,c7],0x100000000000010000000000000000),
([c6,i9,c5,b0,g7,a0,c8,c7],0x100000000000000000100000000000),
([c6,c0,u3,b0,a0,c8,c7,d3],0x100001bb0000000000000000018d028d000000),
([c6,c0,u3,b0,a0,c8,c7,c9],0x10000580000000006000000006028d000000),
([c6,c0,k7,b0,a0,d1,c7,c9],0x100002e000000000606000060000000000),
([c0,e5,c5,b0,g6,a0,c8,c7],0x1000000000048001f0000000000000000),
([c0,i9,c5,b0,g6,a0,c8,c7],0x100000000005a00000001ca00000000000),
([c6,j1,c5,e3,d4,a0,c8,c7],0x100001e01ac000000000002a0001db0700402a0402a02a00),
([c0,l9,c5,b0,a0,c8,d5,c7],0x1000000000000190000000000000000),
([c0,l9,c5,b0,a0,c8,c7,d3],0x10000000000000000000000000000),
([c0,l9,c5,b0,a0,c8,c7,c9],0x100000000000006000000000000000),
([c0,t7,c5,b0,a0,c8,c7,c9],0x1000000000000060004000000000000),
([c0,u6,c5,b0,a0,c8,c7,d3],0x10000000000000000000000000000),
([c0,u6,c5,b0,a0,c8,c7,c9],0x1000000000000060001cb000000000000),
([c0,e5,c5,b0,a0,c8,f5,c7],0x10000048000000001000000000000000),
([c0,i9,c5,b0,a0,c8,f5,c7],0x100000000000000000010000000000),
([c6,c0,b0,a3k,e4,a0,c8,c7],0x10000020000000000000001d00000000),
([c6,c0,b0,e9,e4,a0,c8,c7],0x1000000001a00000000000000000000),
([c6,c0,b0,e9,d4,a0,c8,d2],0x10000000000000000000000000000),
([c6,c0,b0,e4,d6,a0,c8,c7],0x100000000000000000001d000000000),
([c6,c0,b0,d4,d0,a0,c8,c7],0x10003000002000003000000000000000),
([c0,c5,m8,f4,b0,a0,c8,c7],0x100000000030000000000000000000),
([c0,c5,n7,f4,b0,a0,c8,c7],0x100000000030000000000000000000),
([c6,c0,b0,d4,a0,o9,c8,c7],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,g0,c8,c7],0x10000000000000000000000000000),
([c6,c0,b0,w7,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,a3l,c8,c7],0x10000000000000000000000000000),
([c6,c0,b0,d4,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,c8,d1,c7],0x1001a00001bd00003c00000004e00002c0000000),
([c6,c0,b0,s5,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,c8,z5,c7],0x1001a000020000200000004e00002c0000000),
([c6,c0,b0,e4,a0,c8,i7,c7],0x1000000000200000000000028900400000),
([c6,c0,b0,d4,d0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,d4,a0,c8,c7,e0],0x10006c0000001dd0000030000000003b6c00000),
([c6,c0,b0,e4,a0,c8,c7,j0],0x10000000000000000000000000000),
([c6,c0,b0,e4,a0,c8,c7,c9],0x10000000001a00000000000004000000),
([c6,c0,b0,E9,a0,c8,d9,c7],0x100010000000000000000000000000),
([c6,c0,b0,d6,a0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,b0,d0,a0,c8,d1,c7],0x1001003c303c0303c03c03c000200300010003c00000000),
([c6,c0,b0,a0,g0,c8,d9,c7],0x10000000000000000000000000000),
([c6,c0,b0,a0,o9,c8,d1,c7],0x10010000000303c000000000000000000),
([c6,c0,b0,a0,y6,c8,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,a0,j3,c8,d9,c7],0x100000000000000000000000001ab000),
([c6,c0,b0,a0,c8,j2,d9,c7],0x100000010000000000000000000000),
([c6,c0,b0,a0,c8,d9,d1,c7],0x100001000003c01aa000000000000000000),
([c6,c0,b0,a0,c8,d9,J1,c7],0x10000000000000000000000000000),
([c6,f2,b0,a0,c8,d1,c7,d2],0x100000100102b80102b8000000000000000000),
([c6,c0,b0,a0,c8,d9,y7,c7],0x10000000000000000000000000000),
([c6,c0,b0,a0,c8,d9,i7,c7],0x10000001aa000000000000000001ab00000),
([c6,c0,b0,a0,c8,d9,a3z,c7],0x10000000000000000000000000000),
([c6,c0,b0,a0,c8,d9,c7,d2],0x10000000000000000000000000000),
([c6,c0,b0,d0,c8,d1,c7,d2],0x1000000003d001000000000000000000),
([c6,c0,b0,a0,c8,d1,c7,e0],0x10010101c03d0033d03003003d1f01dd003000000003d1fb00000),
([c6,c0,b0,a0,c8,d9,c7,d3],0x100000000000000000000001ab000000),
([c6,c0,b0,a0,c8,d9,c7,j0],0x10000000000000000000000000000),
([c6,c0,b0,a0,c8,d9,c7,c9],0x1000000100000000000000001ab000000),
([c6,c0,b0,a0,c8,j8,c7,d2],0x10000000204900000000000000000000),
([c6,c0,b0,a0,d1,c7,d2,c9],0x10000010030103a00000000001000000000),
([c6,c0,e3,d4,a0,c8,c7,d2],0x100000007000000000000000000000),
([c6,c5,q5,b0,a0,c8,d5,c7],0x1000000000000000001900000000000),
([c6,c5,q5,b0,a0,c8,c7,d3],0x10000000000000000000000299000000),
([c6,c5,q5,b0,a0,c8,c7,c9],0x100000001d0000000000060000299000000),
([c0,c5,m8,b0,a0,c8,d5,c7],0x1000000000000000001900000000028f00),
([c0,c5,m8,b0,a0,c8,c7,d3],0x10000000000000000000000000000),
([c0,c5,m8,b0,a0,c8,c7,c9],0x100000000000000000060000029800000),
([c0,c5,n7,b0,a0,c8,d5,c7],0x1000000000000000001900000000000),
([c0,c5,n7,b0,a0,c8,c7,d3],0x1000000000006e00000000000000000),
([c0,c5,n7,b0,a0,c8,c7,c9],0x1000000000006e000000060000000000),
([c6,c5,b0,a3i,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c5,b0,m5,g7,a0,c8,c7],0x10000000000000000000000000000),
([c6,c5,b0,g7,d6,a0,c8,c7],0x10000000000000000000000000000),
([c6,c5,b0,g7,a0,g0,c8,c7],0x10000000000000000000000000000),
([c6,c5,b0,g7,a0,c8,d1,c7],0x100100002ba001000000000001000000000),
([c6,c5,b0,g7,a0,c8,i7,c7],0x10000000000000000002ba00000400000),
([c6,c5,b0,e3,a0,c8,c7,k6],0x10000000000000000000000000000),
([c6,c5,b0,g7,a0,c8,c7,d2],0x10000000000000000000000000000),
([c6,c5,b0,g7,a0,c8,c7,j0],0x10000000000000000000000000000),
([c6,c5,b0,g7,a0,c8,c7,c9],0x1000000000000000000100004000000),
([c6,c5,b0,d4,a0,i4,c8,c7],0x100000000200000000000000000000),
([c6,c5,b0,a0,G7,i4,c8,c7],0x10000000000000000000000000000),
([c6,c5,b0,a0,i4,o9,c8,c7],0x100000000000000000100000000000),
([c6,c5,b0,a0,i4,h9,c8,c7],0x10000000000000000000000001df0000),
([c6,c5,b0,a0,i4,c8,d1,c7],0x1001000100002e0002000000003c00000000),
([c6,c5,b0,a0,i4,c8,d5,c7],0x100000000000000000200000000000),
([c6,c5,b0,a0,i4,c8,j9,c7],0x100000010000000000001000001df00000),
([c6,c5,b0,a0,i4,c8,c7,d2],0x10000000000000000000000000000),
([c6,c5,b0,d0,i6,c8,c7,d2],0x10000000000000000000000000000),
([c6,c5,b0,a0,i6,c8,c7,d2],0x10000000000000000000000000000),
([c6,c5,b0,a0,i4,c8,c7,d3],0x100000000000000000000001df000000),
([c6,c5,b0,a0,i4,c8,c7,c9],0x1000000000001d0000000100001df000000),
([c6,c5,b0,a0,y4,J8,c8,c7],0x10000000000000000000000000000),
([c6,c5,e3,d4,a0,c8,c7,i0],0x10001ac00001db001ac00000000000002a000000),
([c0,c5,b0,g6,d6,a0,c8,c7],0x10000000000000000000000000000),
([c0,c5,b0,g6,a0,g0,c8,c7],0x10000000000000005f0000000000000),
([c0,c5,b0,g6,a0,c8,d1,c7],0x1001a00002b900000000000001f00001f1bf00000),
([c0,c5,b0,g6,a0,c8,i7,c7],0x100000000400000000002b90000000000),
([c0,c5,b0,g6,a0,c8,c7,d2],0x10000000000000000000000000000),
([c0,c5,b0,g6,a0,c8,c7,j0],0x10000000000000000000000000000),
([c0,c5,b0,g6,a0,c8,c7,c9],0x100000004000000000001a0000000000),
([c0,c5,b0,e9,l5,a0,c8,c7],0x1000000001a0000001e00000000000000),
([c0,c5,b0,d4,l5,a0,c8,c7],0x1000000001f003900003900000000000000),
([c0,c5,b0,d4,a0,c8,f5,c7],0x10000000000000000000000000000),
([c0,c5,b0,d6,a0,c8,f5,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,g0,c8,f5,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,j3,c8,f5,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,f5,d9,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,f5,d1,c7],0x10000100000029a00000000001000100000),
([c0,c5,b0,a0,c8,f5,y7,c7],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,f5,i7,c7],0x10007c000000000000000029a000000000),
([c0,c5,b0,a0,c8,f5,c7,d2],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,f5,c7,d3],0x1007c00000000000000000000000000),
([c0,c5,b0,a0,c8,f5,c7,j0],0x10000000000000000000000000000),
([c0,c5,b0,a0,c8,f5,c7,c9],0x1007c000000000000000001000000000),
([c0,c5,b0,a0,c8,j2,q3,c7],0x100000010000000000000000000000),
([c0,c5,b0,a0,c8,d1,q3,c7],0x10000100000029a000200000001000010000),
([c6,c0,c5,b0,e9,a0,c8,f6,c7],0x10200000000000000000000000000000000000),
([c6,c0,c5,b0,a0,c8,d1,J5,c7],0x1000000000000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D7 : List StD := ([
([c6,c0,c5,b0,m5,d0,c8],0x1000000000000000000000),
([c6,c0,e5,b0,e9,d6,c8],0x1000000000000000000000),
([c6,c0,c5,b0,e9,d0,c8],0x1000000000000000000000),
([c6,c0,e5,b0,a0,i5,c7],0x1000001800000005c000000000),
([c6,f2,c5,b0,J4,c8,c7],0x10000000001ff000001ff00380000038),
([c6,f2,c5,i3,a0,c8,c7],0x10000000004a000004b4a03804b03804b04b038038),
([c6,f2,c5,d7,a0,c8,c7],0x100000000029000002902900000029),
([c6,f2,c5,b0,k3,c8,c7],0x10000000001b8000002880000000288),
([c6,f2,c5,m9,a0,c8,c7],0x1000000000290000029000000029),
([c6,c0,c5,i3,d0,c8,c7],0x1001c00000000000000002a8001da0),
([c6,c0,j5,i3,a0,c8,c7],0x100000004a04a0000000000000),
([c6,d8,c5,i3,a0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,J7,d0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,d7,d0,c8,c7],0x1001c0000000000000000000),
([c6,c0,c5,m9,d0,c8,c7],0x1000000000000000000000),
([j4,c0,c5,b0,a0,z1,c7],0x1000000000000000000000),
([j4,c0,c5,b0,n5,c8,c7],0x1000000000000000000000),
([J0,c0,c5,b0,n5,c8,c7],0x1000000000000000000000),
([j4,c0,K0,b0,a0,c8,c7],0x1000000000000000000000),
([j4,n8,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c6,c0,j5,d7,a0,c8,c7],0x10000000290290000000000000),
([c6,c0,c5,d7,k3,c8,c7],0x1000000000000000000000),
([f3,d8,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,K2,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,p0,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,n8,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,c0,A0,d7,a0,c8,c7],0x1000000000000000000000),
([c6,z9,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c6,d8,c5,K3,a0,c8,c7],0x1000000000000000000000),
([c6,d8,c5,K4,a0,c8,c7],0x1000000000000000000000),
([c6,d8,c5,b0,k3,c8,c7],0x1000000000000000000000),
([c6,c0,c5,m9,k3,c8,c7],0x1000000000000000000000),
([f3,c0,c5,b0,k3,c8,c7],0x1000000000000000000000),
([c6,p0,c5,b0,k3,c8,c7],0x1000000000000000000000),
([z6,c0,c5,b0,k3,c8,c7],0x1000000000000000000000),
([c6,d8,c5,m9,a0,c8,c7],0x1000000000000000000000),
([c6,p0,c5,m9,a0,c8,c7],0x1000000000000000000000),
([f3,p0,c5,b0,a0,c8,c7],0x1000000000000000000000),
([f3,n8,c5,b0,a0,c8,c7],0x1000000000000000000000),
([f3,c0,A0,b0,a0,c8,c7],0x1000000000000000000000),
([f3,z9,c5,b0,a0,c8,c7],0x1000000000000000000000),
([z6,p0,c5,b0,a0,c8,c7],0x1000000000000000000000),
([J9,n8,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,c8,k6],0x10000000029000001ef00000000),
([f3,d8,c5,b0,a0,c8,k6],0x10000000019f0000028a00000000),
([f3,c0,c5,b0,a0,c8,k6],0x10000000019f0000000000000),
([c6,c0,c5,i3,a0,c8,e0],0x1001c00003b04a03d003b00003b003b06d03b06d06d0),
([c6,c0,c5,a3U,a0,c8,e0],0x1001c00003b04a03d003b00003b003b06d02a806d06d0),
([c6,c0,c5,d7,a0,c8,e0],0x1001c0003b03b029018003b00000000000),
([c6,c0,c5,K8,a0,c8,e0],0x1001c0003b03b029018003b00000000000),
([c6,c0,c5,i3,a0,f9,c7],0x1000000000000000000000),
([c6,c0,c5,d7,a0,f9,c7],0x1000000000000000000000),
([c6,c0,c5,K8,a0,f9,c7],0x1000000000000000000000),
([c6,c0,c5,i3,a0,g5,c7],0x10000000004a0004a007d007d06907d0690690),
([c6,c0,c5,d7,a0,g5,c7],0x100000000029000000000000),
([f3,c0,c5,b0,a0,g5,c7],0x1000000000199000000000000),
([c6,d8,c5,d7,a0,d1,c7],0x10000000002900290000000000),
([f3,d8,c5,b0,a0,d1,c7],0x100000000019f0019f0000000000),
([c6,f2,c5,b0,a0,e7,c7],0x10000000005c000005c05c0000005c),
([c6,L0,c5,b0,a0,e7,c7],0x10000000005c000005c05c0000005c),
([c6,c0,c5,b0,d0,e7,c7],0x1000000000000000000000),
([c6,c0,j5,b0,a0,e7,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,e7,c7],0x1000000000000000000000),
([c6,d8,c5,b0,a0,e7,c7],0x1000000000000000000000),
([c6,d8,c5,d7,a0,d5,c7],0x1000000000000000000000),
([f3,d8,c5,b0,a0,d5,c7],0x1000000000000000000000),
([c6,c0,c5,b0,a0,e7,e0],0x1000003b000180000000000000),
([c6,c0,c5,b0,a0,a3X,e0],0x1000003b000180000000000000),
([c6,c0,c5,b0,a0,K5,c7],0x1000000000000000000000),
([c6,a3M,c5,b0,a0,i5,c7],0x10000000005c005c005c05c05c0000005c),
([c6,c0,c5,b0,a0,a43,c7],0x1000000000000000000000),
([c6,c0,c5,b0,a0,K7,c7],0x1000000000000000000000),
([c6,c0,c5,b0,a0,a3S,c7],0x1000000000000000000000),
([c6,c0,c5,d7,a0,i5,c7],0x100000000018000000000000),
([c6,c0,c5,b0,a0,i5,c7],0x1000000000000000000000),
([c6,c0,c5,b0,n6,c8,e0],0x1000002000200000000000200),
([c6,c0,c5,a3C,a0,c8,c7],0x10000000004a0004a002a001ed02a01ed02a02a0),
([c6,c0,c5,a3D,a0,c8,c7],0x10000000004a0004a002a004d02a04d02a02a0),
([c6,c0,c5,a3J,a0,c8,c7],0x1000001800002900029000000000),
([c6,c0,c5,a3K,a0,c8,c7],0x100000000000029000000000),
([c6,c0,c5,g4,a0,e7,c7],0x10000000000005c000000000),
([c6,c0,c5,g4,a0,K5,c7],0x1000001800000005c000000000),
([c6,c0,c5,m0,a0,e7,c7],0x1000000000000000000000),
([c6,c0,c5,s4,a0,e7,c7],0x1000000000000000000000),
([c6,c0,c5,I8,a0,d5,c7],0x1000000001a0000000000000),
([c6,c0,c5,e3,a0,i5,c7],0x1000001a00000005c0000000001e),
([c6,c0,c5,a3E,a0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,a3F,a0,c8,c7],0x1000000001f0000001f002d05902d0590590),
([c6,c0,c5,a3R,a0,c8,c7],0x1000000000000000000000),
([c6,c0,c5,a3Z,a0,c8,c7],0x100000180000000000000000),
([c6,c0,c5,f8,a0,e7,c7],0x1000000000000000000000),
([c6,c0,c5,f8,a0,K7,c7],0x1000000000000000000000),
([c6,c0,e5,d4,h9,c8,c7],0x10000020000000000000000),
([c6,c0,c5,a0,h9,e7,c7],0x1000000000000000000000),
([c0,a3G,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c0,l9,c5,d7,a0,c8,c7],0x1000000000000000000000),
([c0,a3H,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c0,l9,c5,b0,a0,e7,c7],0x1000000000000000000000),
([c0,a3L,c5,b0,a0,c8,c7],0x1000000000000000000000),
([c6,c0,b0,e9,d4,d0,c8],0x1000000000000000000000),
([c6,c0,b0,e4,a0,a48,c8],0x1000000000000000000000),
([c6,c0,b0,s5,d0,c8,c7],0x1000000000000000000000),
([c6,c0,b0,s5,a0,c8,e0],0x1000000000000000000000),
([c6,f2,b0,e4,a0,c8,c7],0x10000001b80000000004e0000004e),
([c6,L0,b0,e4,a0,c8,c7],0x10000002890000000004e0000004e),
([c6,c0,b0,e4,d0,c8,c7],0x1000000000000000000000),
([c6,c0,b0,d4,d0,c8,c7],0x1000000000000000000000),
([c6,c0,b0,A1,a0,c8,c7],0x1000000000000000000000),
([c6,d8,b0,e4,a0,c8,c7],0x1000000000000000000000),
([c6,c0,b0,d4,d0,c8,e0],0x10000020000000000000000),
([c6,c0,b0,A1,a0,c8,e0],0x100000180000000000000000),
([c6,c0,b0,e4,a0,c8,e0],0x100000180000000000000000),
([c6,c0,b0,e4,a0,f9,c7],0x1000000000000000000000),
([c6,c0,b0,e4,a0,g5,c7],0x10000000000004e000000000),
([c6,c0,b0,e4,a0,a47,c7],0x1000000000000000000000),
([c6,c0,b0,e4,a0,i5,c7],0x1000000007d00001a000000000),
([c6,f2,b0,a0,c8,d9,c7],0x10010001b800000000005b00000038),
([c6,f2,b0,a0,c8,u8,c7],0x10010002a90000000002a905b00000038),
([c6,f2,b0,d0,c8,d1,c7],0x1001002b01b80100000000102b0000002b),
([c6,c0,b0,d0,c8,d9,c7],0x1000000000000000000000),
([c6,c0,b0,a0,c8,K9,c7],0x1000000000000000000000),
([c6,d8,b0,a0,c8,d9,c7],0x1000000000000000000000),
([c6,c0,b0,d0,c8,d1,c7],0x100003c003c000000000000000),
([c6,c0,b0,a0,c8,K9,e0],0x1000000000000000000000),
([c6,c0,b0,a0,c8,d9,e0],0x1000000000000000000000),
([c6,c0,b0,d0,c8,d1,e0],0x1001c00003c002002002b003c0000000),
([c6,c0,b0,d0,c8,j8,c7],0x1000020020000200000000000),
([c6,c0,b0,a0,c8,j8,e0],0x1001800200000049001900019000000),
([c6,c0,b0,a0,f9,d9,c7],0x1000000000000000000000),
([c6,c0,b0,a0,d9,g5,c7],0x10000000000005b000000000),
([c6,c0,b0,d0,d1,m7,c7],0x101c003c03c0000020000103c00010000),
([c6,c0,b0,d0,d1,c7,c9],0x1002b001c01c00000000100000000),
([c6,c0,b0,a0,u8,c7,c9],0x10000000000000100000000),
([c6,c0,b0,a0,d1,e0,c9],0x106000301c0018001803a060060001800000),
([c6,c0,b0,a0,d1,e0,u9],0x1006001801c0018001803a0606060001800000),
([c6,c0,g4,e4,a0,c8,c7],0x10000000000004e000000000),
([c6,c0,m0,e4,a0,c8,c7],0x1000000000000000000000),
([c6,c0,e3,d4,d0,c8,c7],0x1000000000000000000000),
([c6,c0,s4,e4,a0,c8,c7],0x1000000000000000000000),
([c6,c0,f8,e4,a0,c8,c7],0x1000000000000000000000),
([c6,c0,g4,a0,c8,d9,c7],0x100000000000005b00000000),
([c6,c0,a49,a0,c8,d9,c7],0x100000000000005b00000000),
([c6,c0,e3,a0,c8,z8,c7],0x1000000000000000000000),
([c6,c0,d4,d0,n6,c8,c7],0x10000000020000000000000),
([c6,c0,e4,a0,h9,c8,c7],0x1000000000000000000000),
([c6,c0,f8,a0,c8,d9,c7],0x1000000000000000000000),
([c6,c0,a0,F2,c8,d9,c7],0x1000000000000000000000),
([c0,c5,a3N,b0,a0,c8,c7],0x1000000000000000000000),
([c0,c5,m8,d7,a0,c8,c7],0x1000000000000000000000),
([c0,c5,a3O,b0,a0,c8,c7],0x1000000000000000000000),
([c0,c5,m8,b0,a0,e7,c7],0x1000000000000000000000),
([c0,c5,n7,d7,a0,c8,c7],0x1000000000000000000000),
([c0,c5,n7,b0,a0,e7,c7],0x1000000000000000000000),
([c6,c5,b0,a41,a0,c8,c7],0x1000000000010001000000100),
([c6,c5,b0,a40,a0,c8,c7],0x1000000004b004e0004e01ee000001f04b0),
([c6,c5,b0,g7,d0,c8,c7],0x1000000000000000000000),
([c6,j5,b0,g7,a0,c8,c7],0x1000000000000000000000),
([c6,c5,b0,K6,a0,c8,c7],0x1000000000000000000000),
([c6,c5,b0,K6,a0,c8,k6],0x1000000000000000000000),
([c6,c5,b0,g7,a0,c8,e0],0x10000000000001000000000),
([c6,c5,b0,a3W,a0,c8,e0],0x10000000000001000000000),
([c6,c5,b0,g7,a0,f9,c7],0x1000000000000000000000),
([c6,c5,b0,g7,a0,g5,c7],0x10000010000000000000000),
([c6,s2,b0,d0,i6,c8,c7],0x1000000000000000000000),
([c6,c5,b0,a0,a42,c8,c7],0x101000000001000001b800001000),
([c6,c5,b0,i6,c8,m7,c7],0x100000000000001000010000),
([c6,c5,g4,g7,a0,c8,c7],0x1000001980000000000000000),
([c6,c5,g7,f8,a0,c8,c7],0x1000000000000000000000),
([c6,c5,f8,a3Q,a0,c8,c7],0x1000000000000000000000),
([c0,l9,b0,e4,a0,c8,c7],0x1000000000000000000000),
([f2,c5,b0,g6,a0,c8,c7],0x100000000004b0001bf0000003801bf038),
([c0,c5,b0,g6,d0,c8,c7],0x1000000000000000000000),
([c0,j5,b0,g6,a0,c8,c7],0x1000000000000000000000),
([d8,c5,b0,g6,a0,c8,c7],0x1000000000000000000000),
([c0,c5,b0,g6,a0,c8,e0],0x100000000006d001f000000000),
([c0,c5,b0,a3V,a0,c8,e0],0x100000000006d001f000000000),
([c0,c5,b0,g6,a0,f9,c7],0x1000000000000000000000),
([c0,c5,b0,g6,a0,g5,c7],0x100000000006900000001bf0000),
([c0,a45,b0,e4,a0,c8,c7],0x1000000000000000000000),
([c0,c5,g6,g4,a0,c8,c7],0x1000000000000000001bf0000),
([c0,c5,b0,l5,a0,i5,c7],0x1000000001e001e00000001a0000),
([c0,c5,b0,a0,a44,c8,c7],0x1000000000000000000000),
([f2,c5,b0,a0,c8,f5,c7],0x10010000000000001c8000380001c80),
([c0,c5,b0,d0,c8,f5,c7],0x1000000000000000000000),
([c0,j5,b0,a0,c8,f5,c7],0x1000000000000000000000),
([d8,c5,b0,a0,c8,f5,c7],0x1000000000000000000000),
([c0,c5,b0,a0,c8,f5,e0],0x100000000000003d00000000),
([c0,c5,b0,a0,c8,a3Y,e0],0x100000000000003d00000000),
([f2,c5,b0,a0,c8,q3,c7],0x10010000000000001c8000380001c8038),
([c0,c5,b0,a0,f5,f9,c7],0x1000000000000000000000),
([c0,c5,b0,a0,f5,g5,c7],0x1000000000000000001c80000),
([c0,c5,b0,a0,f9,a3T,c7],0x1000000000000000000000),
([c0,c5,b0,a0,g5,q3,c7],0x10000000000000000001c8000),
([c0,c5,g6,m0,a0,c8,c7],0x1000000000000000000000),
([c6,q5,b0,a0,d1,c7,c9],0x100002e000000000600000000),
([c0,c5,g6,f8,a0,c8,c7],0x1000000000000000000000),
([c0,c5,g4,a3I,a0,c8,c7],0x100000000002a00000001bf0000),
([c0,c5,g6,a0,h9,c8,c7],0x10000000004000000000000),
([c0,c5,g4,a0,c8,f5,c7],0x1000000000000000000198000),
([c0,c5,f8,a3P,a0,c8,c7],0x1000000000000000000000),
([c0,c5,f8,a0,c8,f5,c7],0x1000000000000000000000),
([c6,b0,d4,d0,i6,c8,c7],0x1000000000000000000000),
([c6,b0,d0,i6,c8,d1,c7],0x1000001003c003c000000000000),
([c0,m8,b0,e4,a0,c8,c7],0x1000000000000000000000),
([c0,n7,b0,e4,a0,c8,c7],0x1000000000000000000000),
([c0,b0,e4,a46,a0,c8,c7],0x1000000000000000000000),
([c0,b0,e4,l5,a0,c8,c7],0x1000000000000000000000),
([c6,f2,c5,b0,a0,c8,J5,c7],0x1000000000000000000000003800000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D6 : List StD := ([
([c6,c0,b0,A1,d0,c8],0x1000000000000000),
([c6,c0,b0,a0,a4b,e0],0x100000180005c0000000),
([c6,c0,d4,n6,c8,e0],0x10000020000000000),
([c6,c5,a4a,a0,c8,c7],0x10000000004a004b029f04b029f04a),
([c6,b0,d0,F3,c8,c7],0x100001b801b8000010000100),
([c6,b0,i6,d1,m7,c7],0x10000000000001000),
([c6,a4c,d0,i6,c8,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
def b21_D5 : List StD := []
theorem b21_I5 : LevelN false b21_T 5 b21_D5 := by intro s h; cases h
theorem b21_C6x0:lv false b21_T b21_t 5 b21_D5 b21_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I6 : LevelN false b21_T 6 b21_D6 := levelStep b21_B b21_W b21_I5 (chunks 24 b21_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C6x0
  ))
theorem b21_C7x0:lv false b21_T b21_t 6 b21_D6 b21_D7 0:=lF (by decide +kernel)
theorem b21_C7x1:lv false b21_T b21_t 6 b21_D6 b21_D7 1:=lF (by decide +kernel)
theorem b21_C7x2:lv false b21_T b21_t 6 b21_D6 b21_D7 2:=lF (by decide +kernel)
theorem b21_C7x3:lv false b21_T b21_t 6 b21_D6 b21_D7 3:=lF (by decide +kernel)
theorem b21_C7x4:lv false b21_T b21_t 6 b21_D6 b21_D7 4:=lF (by decide +kernel)
theorem b21_C7x5:lv false b21_T b21_t 6 b21_D6 b21_D7 5:=lF (by decide +kernel)
theorem b21_C7x6:lv false b21_T b21_t 6 b21_D6 b21_D7 6:=lF (by decide +kernel)
theorem b21_C7x7:lv false b21_T b21_t 6 b21_D6 b21_D7 7:=lF (by decide +kernel)
theorem b21_C7x8:lv false b21_T b21_t 6 b21_D6 b21_D7 8:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I7 : LevelN false b21_T 7 b21_D7 := levelStep b21_B b21_W b21_I6 (chunks 24 b21_D7 9 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C7x0
  · exact b21_C7x1
  · exact b21_C7x2
  · exact b21_C7x3
  · exact b21_C7x4
  · exact b21_C7x5
  · exact b21_C7x6
  · exact b21_C7x7
  · exact b21_C7x8
  ))
theorem b21_C8x0:lv false b21_T b21_t 7 b21_D7 b21_D8 0:=lF (by decide +kernel)
theorem b21_C8x1:lv false b21_T b21_t 7 b21_D7 b21_D8 1:=lF (by decide +kernel)
theorem b21_C8x2:lv false b21_T b21_t 7 b21_D7 b21_D8 2:=lF (by decide +kernel)
theorem b21_C8x3:lv false b21_T b21_t 7 b21_D7 b21_D8 3:=lF (by decide +kernel)
theorem b21_C8x4:lv false b21_T b21_t 7 b21_D7 b21_D8 4:=lF (by decide +kernel)
theorem b21_C8x5:lv false b21_T b21_t 7 b21_D7 b21_D8 5:=lF (by decide +kernel)
theorem b21_C8x6:lv false b21_T b21_t 7 b21_D7 b21_D8 6:=lF (by decide +kernel)
theorem b21_C8x7:lv false b21_T b21_t 7 b21_D7 b21_D8 7:=lF (by decide +kernel)
theorem b21_C8x8:lv false b21_T b21_t 7 b21_D7 b21_D8 8:=lF (by decide +kernel)
theorem b21_C8x9:lv false b21_T b21_t 7 b21_D7 b21_D8 9:=lF (by decide +kernel)
theorem b21_C8x10:lv false b21_T b21_t 7 b21_D7 b21_D8 10:=lF (by decide +kernel)
theorem b21_C8x11:lv false b21_T b21_t 7 b21_D7 b21_D8 11:=lF (by decide +kernel)
theorem b21_C8x12:lv false b21_T b21_t 7 b21_D7 b21_D8 12:=lF (by decide +kernel)
theorem b21_C8x13:lv false b21_T b21_t 7 b21_D7 b21_D8 13:=lF (by decide +kernel)
theorem b21_C8x14:lv false b21_T b21_t 7 b21_D7 b21_D8 14:=lF (by decide +kernel)
theorem b21_C8x15:lv false b21_T b21_t 7 b21_D7 b21_D8 15:=lF (by decide +kernel)
theorem b21_C8x16:lv false b21_T b21_t 7 b21_D7 b21_D8 16:=lF (by decide +kernel)
theorem b21_C8x17:lv false b21_T b21_t 7 b21_D7 b21_D8 17:=lF (by decide +kernel)
theorem b21_C8x18:lv false b21_T b21_t 7 b21_D7 b21_D8 18:=lF (by decide +kernel)
theorem b21_C8x19:lv false b21_T b21_t 7 b21_D7 b21_D8 19:=lF (by decide +kernel)
theorem b21_C8x20:lv false b21_T b21_t 7 b21_D7 b21_D8 20:=lF (by decide +kernel)
theorem b21_C8x21:lv false b21_T b21_t 7 b21_D7 b21_D8 21:=lF (by decide +kernel)
theorem b21_C8x22:lv false b21_T b21_t 7 b21_D7 b21_D8 22:=lF (by decide +kernel)
theorem b21_C8x23:lv false b21_T b21_t 7 b21_D7 b21_D8 23:=lF (by decide +kernel)
theorem b21_C8x24:lv false b21_T b21_t 7 b21_D7 b21_D8 24:=lF (by decide +kernel)
theorem b21_C8x25:lv false b21_T b21_t 7 b21_D7 b21_D8 25:=lF (by decide +kernel)
theorem b21_C8x26:lv false b21_T b21_t 7 b21_D7 b21_D8 26:=lF (by decide +kernel)
theorem b21_C8x27:lv false b21_T b21_t 7 b21_D7 b21_D8 27:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I8 : LevelN false b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 24 b21_D8 28 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C8x0
  · exact b21_C8x1
  · exact b21_C8x2
  · exact b21_C8x3
  · exact b21_C8x4
  · exact b21_C8x5
  · exact b21_C8x6
  · exact b21_C8x7
  · exact b21_C8x8
  · exact b21_C8x9
  · exact b21_C8x10
  · exact b21_C8x11
  · exact b21_C8x12
  · exact b21_C8x13
  · exact b21_C8x14
  · exact b21_C8x15
  · exact b21_C8x16
  · exact b21_C8x17
  · exact b21_C8x18
  · exact b21_C8x19
  · exact b21_C8x20
  · exact b21_C8x21
  · exact b21_C8x22
  · exact b21_C8x23
  · exact b21_C8x24
  · exact b21_C8x25
  · exact b21_C8x26
  · exact b21_C8x27
  ))
theorem b21_C9x0:lv false b21_T b21_t 8 b21_D8 b21_D9 0:=lF (by decide +kernel)
theorem b21_C9x1:lv false b21_T b21_t 8 b21_D8 b21_D9 1:=lF (by decide +kernel)
theorem b21_C9x2:lv false b21_T b21_t 8 b21_D8 b21_D9 2:=lF (by decide +kernel)
theorem b21_C9x3:lv false b21_T b21_t 8 b21_D8 b21_D9 3:=lF (by decide +kernel)
theorem b21_C9x4:lv false b21_T b21_t 8 b21_D8 b21_D9 4:=lF (by decide +kernel)
theorem b21_C9x5:lv false b21_T b21_t 8 b21_D8 b21_D9 5:=lF (by decide +kernel)
theorem b21_C9x6:lv false b21_T b21_t 8 b21_D8 b21_D9 6:=lF (by decide +kernel)
theorem b21_C9x7:lv false b21_T b21_t 8 b21_D8 b21_D9 7:=lF (by decide +kernel)
theorem b21_C9x8:lv false b21_T b21_t 8 b21_D8 b21_D9 8:=lF (by decide +kernel)
theorem b21_C9x9:lv false b21_T b21_t 8 b21_D8 b21_D9 9:=lF (by decide +kernel)
theorem b21_C9x10:lv false b21_T b21_t 8 b21_D8 b21_D9 10:=lF (by decide +kernel)
theorem b21_C9x11:lv false b21_T b21_t 8 b21_D8 b21_D9 11:=lF (by decide +kernel)
theorem b21_C9x12:lv false b21_T b21_t 8 b21_D8 b21_D9 12:=lF (by decide +kernel)
theorem b21_C9x13:lv false b21_T b21_t 8 b21_D8 b21_D9 13:=lF (by decide +kernel)
theorem b21_C9x14:lv false b21_T b21_t 8 b21_D8 b21_D9 14:=lF (by decide +kernel)
theorem b21_C9x15:lv false b21_T b21_t 8 b21_D8 b21_D9 15:=lF (by decide +kernel)
theorem b21_C9x16:lv false b21_T b21_t 8 b21_D8 b21_D9 16:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I9 : LevelN false b21_T 9 b21_D9 := levelStep b21_B b21_W b21_I8 (chunks 24 b21_D9 17 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C9x0
  · exact b21_C9x1
  · exact b21_C9x2
  · exact b21_C9x3
  · exact b21_C9x4
  · exact b21_C9x5
  · exact b21_C9x6
  · exact b21_C9x7
  · exact b21_C9x8
  · exact b21_C9x9
  · exact b21_C9x10
  · exact b21_C9x11
  · exact b21_C9x12
  · exact b21_C9x13
  · exact b21_C9x14
  · exact b21_C9x15
  · exact b21_C9x16
  ))
theorem b21_C10x0:lv false b21_T b21_t 9 b21_D9 b21_D10 0:=lF (by decide +kernel)
theorem b21_C10x1:lv false b21_T b21_t 9 b21_D9 b21_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I10 : LevelN false b21_T 10 b21_D10 := levelStep b21_B b21_W b21_I9 (chunks 24 b21_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C10x0
  · exact b21_C10x1
  ))
theorem b21_C11x0:lv false b21_T b21_t 10 b21_D10 b21_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I11 : LevelN false b21_T 11 b21_D11 := levelStep b21_B b21_W b21_I10 (chunks 24 b21_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C11x0
  ))
theorem b21_L : LowN false b21_R b21_T 12 := lowSearch b21_B b21_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b21_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b21_T
theorem graph_proper : proper graph := (baseOK_ok b21_B).prop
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
  have b := baseOK_ok b21_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b21_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b21_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282362880296129444577519441489690624 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [14, 17]⟩]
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
  exact excludes b21_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b16_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_102512__k12

theorem PEqualNP.Outside.V_meta_102512__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880296129444577519441489690624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880296129444577519441489690624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_102512__k12.wg, 18⟩, PEqualNP.Outside.V_meta_102512__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_102512__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_102512__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
