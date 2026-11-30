import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96931__k13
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
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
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
  bif Nat.blt i 406 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 414 then (match t.seps[i-406]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 447 then (match t.kws[i-414]? with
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
  | i::l,c => bif Nat.blt i 406 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 414 then (match t.seps[i-406]? with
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
    cases h1 : Nat.blt i 406
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 414
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-406]? with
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
      cases h1 : Nat.blt i 406
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 414
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 447
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-414]? with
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
          cases hg : t.seps[i-406]? with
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
    (fun i _ ih c => bi (Nat.blt i 406)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 414)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 406))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 406)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 414)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 406))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 406 = i - 406 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-406]? <;> rfl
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
  bi (Nat.blt i 447) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 447
  · have g : ¬ i < 447 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 406 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 414 = false := by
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

def b0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def a0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c6:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def d8:=oA a0 b0
def d0:=oO a0 b0
def f4:=oD a0 b0
def f3:=oD b0 a0
def g5:=oA c5 b0
def e5:=oO c5 b0
def v3:=oD c5 b0
def j5:=oD b0 c5
def j1:=oA c5 a0
def d3:=oO c5 a0
def y3:=oD c5 a0
def h9:=oD a0 c5
def j0:=oA c0 b0
def d4:=oO c0 b0
def v4:=oD c0 b0
def g9:=oD b0 c0
def g8:=oA c0 a0
def e7:=oO c0 a0
def v5:=oD c0 a0
def j6:=oD a0 c0
def q1:=oA c0 c5
def c9:=oO c0 c5
def v7:=oD c0 c5
def v6:=oD c5 c0
def y2:=oA c6 b0
def m0:=oO c6 b0
def D9:=oD c6 b0
def D8:=oD b0 c6
def E0:=oA c6 a0
def n9:=oO c6 a0
def E2:=oD c6 a0
def E1:=oD a0 c6
def y4:=oA c6 c5
def j2:=oO c6 c5
def e9:=oD c6 c5
def E3:=oD c5 c6
def M8:=oA c6 c0
def j7:=oO c6 c0
def f2:=oD c6 c0
def E4:=oD c0 c6
def f7:=oO c7 b0
def k7:=oD b0 c7
def a1e:=oA c7 a0
def d1:=oO c7 a0
def j4:=oD a0 c7
def a1f:=oA c7 c5
def e8:=oO c7 c5
def e0:=oO c7 c0
def t9:=oA c7 c6
def n6:=oO c7 c6
def d2:=oO c8 b0
def j3:=oD b0 c8
def f9:=oO c8 a0
def k8:=oD a0 c8
def e6:=oO c8 c5
def f8:=oO c8 c0
def d7:=oO c8 c7
def B9:=oA d8 c5
def k4:=oO d8 c5
def S1:=oD d8 c5
def M9:=oD c5 d8
def C0:=oA d8 c0
def m6:=oO d8 c0
def S2:=oD d8 c0
def d5:=oO d8 c7
def S3:=oD d8 c7
def A1:=oD c7 d8
def d6:=oO d8 c8
def S4:=oD d8 c8
def A2:=oD c8 d8
def e3:=oA d0 c5
def k0:=oO d0 c5
def i0:=oD d0 c5
def e4:=oA d0 c0
def k1:=oO d0 c0
def i3:=oD d0 c0
def d9:=oA d0 c6
def s8:=oD d0 c6
def h7:=oA d0 c7
def k2:=oO d0 c7
def j8:=oD d0 c7
def h8:=oA d0 c8
def k3:=oO d0 c8
def j9:=oD d0 c8
def m5:=oD d0 d8
def w2:=oO f4 c5
def F3:=oD f4 c5
def R2:=oD c5 f4
def F4:=oO f4 c0
def T0:=oD f4 c0
def T1:=oO f4 c7
def T2:=oD f4 c7
def T3:=oO f4 c8
def T4:=oD f4 c8
def z3:=oO f3 c5
def S5:=oD f3 c5
def R1:=oD c5 f3
def A3:=oO f3 c0
def F2:=oD f3 c0
def S6:=oO f3 c7
def S7:=oD f3 c7
def S8:=oO f3 c8
def S9:=oD f3 c8
def f5:=oO g5 a0
def N0:=oD a0 g5
def i7:=oO g5 c0
def i8:=oO g5 c7
def g6:=oO g5 c8
def o0:=oO g5 d8
def z8:=oO g5 f3
def t0:=oA e5 a0
def T5:=oD e5 a0
def u4:=oA e5 c0
def m7:=oO e5 c0
def u5:=oD e5 c0
def a0B:=oA e5 c6
def a0C:=oO e5 c6
def q9:=oA e5 c7
def w9:=oO e5 c7
def k9:=oD e5 c7
def m8:=oO e5 c8
def A4:=oD e5 c8
def v8:=oA e5 d0
def R7:=oD e5 f4
def F0:=oD e5 g5
def R3:=oO v3 a0
def R4:=oD a0 v3
def q3:=oD d0 v3
def y9:=oO v3 f4
def z4:=oO j5 a0
def z5:=oD a0 j5
def T6:=oO j5 c0
def A5:=oD j5 c0
def T7:=oO j5 c8
def T8:=oD j5 c8
def R8:=oO j5 d8
def N4:=oO j5 f3
def r5:=oO j1 c0
def C3:=oO j1 c8
def z0:=oA d3 c0
def n0:=oO d3 c0
def E5:=oD d3 c0
def E6:=oA d3 c6
def a0J:=oO d3 c6
def N5:=oD d3 c6
def H6:=oA d3 c7
def k6:=oO d3 c7
def o8:=oO d3 c8
def V1:=oD d3 c8
def u8:=oO h9 c0
def A7:=oD h9 c0
def i5:=oO h9 c7
def A8:=oO h9 c8
def V2:=oD h9 c8
def w3:=oO j0 a0
def R5:=oD a0 j0
def q2:=oO j0 c5
def R6:=oD c5 j0
def y5:=oO j0 c6
def N1:=oD c6 j0
def C1:=oO j0 c7
def s0:=oO j0 d8
def z2:=oO j0 f3
def o5:=oO j0 g5
def a21:=oO j0 j1
def a1W:=oO j0 d3
def o6:=oA d4 a0
def z6:=oD d4 a0
def s9:=oA d4 c5
def y6:=oD d4 c5
def a0D:=oA d4 c6
def a0E:=oO d4 c6
def a0F:=oA d4 c7
def m9:=oO d4 c7
def T9:=oD d4 c7
def l4:=oO d4 c8
def f6:=oA d4 d0
def N7:=oD d4 f4
def v9:=oA d4 e5
def a22:=oO d4 j1
def J4:=oA d4 d3
def a1y:=oO d4 d3
def Q7:=oD d4 j0
def z1:=oD d0 v4
def F1:=oO v4 f4
def w1:=oO v4 v3
def s1:=oO g9 a0
def F5:=oD a0 g9
def u7:=oO g9 c5
def A6:=oO g9 c7
def U0:=oD g9 c7
def i4:=oO g9 c8
def N8:=oO g9 d8
def R9:=oO g9 f3
def E8:=oO g9 j5
def a0c:=oO g9 h9
def i6:=oO g8 c5
def S0:=oD c5 g8
def g7:=oO g8 c7
def i9:=oO g8 c8
def J2:=oO g8 g5
def D3:=oO g8 e5
def q4:=oO g8 j1
def z9:=oA e7 c5
def u6:=oD e7 c5
def a0K:=oA e7 c6
def a0L:=oO e7 c6
def a0M:=oA e7 c7
def l7:=oO e7 c7
def A9:=oD e7 c7
def s5:=oA e7 c8
def C4:=oO e7 c8
def l0:=oD e7 c8
def D1:=oO e7 g5
def G9:=oA e7 e5
def w0:=oA e7 d3
def Q9:=oD e7 g8
def N9:=oO v5 c6
def O0:=oD c6 v5
def A0:=oO v5 y3
def E7:=oO j6 c5
def N6:=oD c5 j6
def V3:=oO j6 c7
def V4:=oD j6 c7
def E9:=oO j6 h9
def O9:=oO q1 c6
def P0:=oD c6 q1
def v1:=oO q1 c7
def v2:=oO q1 c8
def a1t:=oO q1 d8
def a1E:=oO q1 d0
def k5:=oD c6 c9
def x4:=oO c9 c7
def x5:=oO c9 c8
def a1u:=oA c9 d8
def G6:=oO c9 d8
def a1F:=oA c9 d0
def B2:=oD d0 c9
def y7:=oO y2 c0
def N2:=oD c0 y2
def O7:=oO y2 d8
def P2:=oO y2 j5
def Q1:=oO y2 j0
def y8:=oA m0 a0
def N3:=oD m0 a0
def a0G:=oA m0 c7
def a0H:=oO m0 c7
def O1:=oA m0 d0
def P5:=oD m0 v3
def P9:=oA m0 d4
def Q8:=oD m0 y2
def O8:=oO D9 f4
def P1:=oD e5 D9
def Q2:=oO D9 v4
def O2:=oO D8 f3
def P6:=oO D8 g5
def Q0:=oO D8 g9
def O3:=oO E0 c5
def O4:=oD c5 E0
def O5:=oO E0 c0
def O6:=oD c0 E0
def a1g:=oO E0 c7
def P4:=oO E0 h9
def Q3:=oO E0 g8
def a0N:=oA n9 c7
def a0O:=oO n9 c7
def P3:=oD d3 E2
def Q4:=oO E2 v5
def Q5:=oO y4 q1
def a0P:=oA j2 c7
def a0Q:=oO j2 c7
def Z5:=oA j2 d0
def X9:=oD d0 j2
def R0:=oD j2 y4
def P7:=oO e9 c0
def P8:=oD c0 e9
def X8:=oA e9 d0
def Q6:=oO e9 v7
def a0S:=oA j7 c7
def a0T:=oO j7 c7
def Z6:=oA j7 d0
def Y6:=oD d0 j7
def Y5:=oA f2 d0
def q5:=oA f7 a0
def U1:=oD f7 a0
def a1n:=oA f7 c0
def U2:=oD f7 c0
def a0I:=oA f7 c6
def l5:=oO f7 c8
def U3:=oD f7 c8
def a2b:=oA f7 d3
def a1z:=oO f7 d3
def D4:=oO f7 g8
def H1:=oA f7 e7
def a1B:=oO f7 e7
def a2e:=oA f7 c9
def a1O:=oO f7 c9
def s2:=oA f7 m0
def F6:=oO k7 a0
def F7:=oD a0 k7
def U4:=oO k7 c0
def U5:=oO k7 c8
def U6:=oD k7 c8
def a1h:=oO a1e c6
def a1m:=oO a1e j1
def p0:=oO a1e g8
def x2:=oO a1e E0
def l8:=oA d1 b0
def G0:=oD d1 b0
def a1i:=oA d1 c5
def C5:=oA d1 c0
def V5:=oD d1 c0
def g0:=oA d1 c6
def l9:=oO d1 c8
def V6:=oD d1 c8
def a1L:=oA d1 e5
def a1j:=oA d1 d3
def a1X:=oO d1 j0
def a24:=oA d1 d4
def a2M:=oA d1 c9
def a2t:=oO d1 c9
def r0:=oA d1 n9
def t8:=oO j4 b0
def G1:=oD b0 j4
def V7:=oO j4 c0
def V8:=oO j4 c8
def V9:=oD j4 c8
def a0d:=oO j4 g9
def a1k:=oO a1f c0
def a1l:=oO a1f c6
def x3:=oO a1f y4
def a0R:=oA e8 c6
def p7:=oO e8 c8
def H9:=oO e8 d8
def Y0:=oD d0 e8
def a1Z:=oO e8 j0
def y0:=oO e8 g8
def s3:=oA e8 j2
def w5:=oA e0 b0
def G5:=oD e0 b0
def W7:=oD e0 a0
def a0U:=oA e0 c6
def p8:=oO e0 c8
def a1w:=oA e0 d8
def I3:=oO e0 d8
def a1H:=oA e0 d0
def Y7:=oD d0 e0
def a1U:=oA e0 e5
def a2z:=oA e0 d3
def s4:=oA e0 j7
def B7:=oA n6 b0
def B8:=oA n6 c0
def l6:=oA d2 a0
def F8:=oD d2 a0
def C2:=oA d2 c5
def U7:=oD d2 c5
def g4:=oA d2 c6
def U8:=oD d2 c7
def a2h:=oO d2 j1
def a2i:=oA d2 d3
def a1A:=oO d2 d3
def a2j:=oA d2 e7
def a1C:=oO d2 e7
def a2m:=oA d2 c9
def a1P:=oO d2 c9
def w7:=oA d2 d1
def a1D:=oO d2 d1
def a1R:=oO d2 e8
def a2n:=oA d2 e0
def a28:=oO d2 e0
def t7:=oO j3 a0
def F9:=oD a0 j3
def U9:=oO j3 c5
def V0:=oO j3 c7
def a0i:=oO j3 h9
def a0e:=oD f7 j3
def a0j:=oO j3 j4
def q6:=oA f9 b0
def W0:=oD f9 b0
def a1o:=oA f9 c5
def W2:=oD f9 c5
def W3:=oD f9 c7
def D2:=oO f9 g5
def H0:=oA f9 e5
def a25:=oA f9 d4
def a2R:=oA f9 c9
def a2v:=oO f9 c9
def H3:=oA f9 f7
def a0t:=oD f9 j4
def a2x:=oO f9 e8
def a2S:=oA f9 e0
def a2H:=oO f9 e0
def G2:=oO k8 b0
def G3:=oD b0 k8
def W4:=oO k8 c5
def W5:=oO k8 c7
def o9:=oA e6 b0
def W6:=oD e6 b0
def w4:=oA e6 a0
def G4:=oD e6 a0
def a1v:=oA e6 d8
def I0:=oO e6 d8
def a1G:=oA e6 d0
def Y1:=oD d0 e6
def a26:=oA e6 d4
def a2E:=oA e6 e7
def a2f:=oA e6 f7
def a2N:=oA e6 d1
def a3d:=oA e6 e0
def a33:=oO e6 e0
def I4:=oO f8 d8
def Y8:=oD d0 f8
def x8:=oO f8 g5
def a2p:=oO f8 j1
def q7:=oA d7 b0
def B0:=oD d7 b0
def q8:=oA d7 a0
def B1:=oD d7 a0
def a1x:=oA d7 d8
def C8:=oO d7 d8
def X4:=oD d7 d8
def G7:=oA d7 d0
def a1V:=oA d7 e5
def a2A:=oA d7 d3
def a2a:=oA d7 d4
def a2J:=oA d7 e7
def D7:=oA d7 c9
def C6:=oO B9 c0
def H7:=oO B9 c7
def H8:=oO B9 c8
def a2o:=oO B9 j0
def J0:=oO B9 g8
def a1p:=oO B9 a1f
def H4:=oO k4 j0
def a23:=oO k4 g8
def C7:=oA k4 c9
def a2c:=oO k4 a1e
def W8:=oO S1 c7
def W9:=oO S1 c8
def I1:=oO C0 c7
def I2:=oO C0 c8
def K4:=oO C0 g5
def a1Y:=oO C0 j1
def a20:=oO C0 a1e
def a2r:=oO m6 g5
def G8:=oO m6 j1
def H2:=oO m6 a1e
def X0:=oO S2 c7
def X1:=oO S2 c8
def a1q:=oA d5 c0
def p5:=oO d5 g5
def a1J:=oO d5 j1
def a2C:=oO d5 j0
def p3:=oO d5 g8
def a3r:=oO d5 q1
def X2:=oO S3 c8
def a1r:=oA d6 c5
def a1s:=oA d6 c0
def p6:=oO d6 g5
def a1K:=oO d6 j1
def a2D:=oO d6 j0
def p4:=oO d6 g8
def a3w:=oO d6 q1
def a2d:=oO d6 a1e
def X3:=oO S4 c7
def K3:=oA e3 d4
def L3:=oO e3 g8
def n8:=oO e3 q1
def r6:=oO e3 a1f
def n7:=oA k0 c0
def X5:=oD k0 c0
def s6:=oA k0 c6
def C9:=oA k0 c7
def X6:=oD k0 c7
def I5:=oA k0 c8
def X7:=oD k0 c8
def x6:=oA k0 j2
def a0o:=oD i0 v4
def a09:=oD i0 v5
def Y2:=oO i0 v7
def a0w:=oA i0 j7
def L2:=oO e4 g5
def I9:=oA e4 d3
def s7:=oA k1 c6
def I6:=oA k1 c7
def Y3:=oD k1 c7
def D0:=oA k1 c8
def Y4:=oD k1 c8
def x7:=oA k1 j7
def a0k:=oD i3 v3
def a06:=oD i3 y3
def a0y:=oA i3 j2
def a3G:=oO d9 q1
def a3F:=oO d9 c9
def u2:=oO d9 t9
def Y9:=oD k2 c5
def p9:=oA k2 c0
def Z0:=oD k2 c0
def I7:=oA k2 c8
def Z1:=oD k2 c8
def a07:=oD j8 y3
def a0p:=oD j8 v4
def q0:=oA k3 c5
def Z2:=oD k3 c5
def r7:=oA k3 c0
def Z3:=oD k3 c0
def u3:=oA k3 c6
def I8:=oA k3 c7
def Z4:=oD k3 c7
def a08:=oD j9 y3
def a0q:=oD j9 v4
def a01:=oO F3 c0
def a02:=oO F3 c7
def a03:=oO F3 v7
def a04:=oD F4 c8
def Z7:=oD z3 c0
def Z8:=oD z3 c7
def Z9:=oD z3 v7
def a00:=oO F2 c8
def a2V:=oO f5 j0
def a37:=oO f5 h8
def a2W:=oO i8 j0
def L8:=oO i8 g8
def J5:=oO i8 q1
def M5:=oO i8 C0
def J1:=oA g6 a0
def a1I:=oA g6 c0
def a2X:=oO g6 j0
def M0:=oO g6 g8
def a3H:=oA g6 e7
def J6:=oO g6 q1
def M6:=oO g6 C0
def a2s:=oO o0 j0
def a2U:=oA o0 e7
def a2T:=oA t0 d4
def a1M:=oO t0 g8
def a1Q:=oO t0 a1e
def a1N:=oA m7 c7
def B3:=oD m7 c7
def a2Y:=oA m7 d0
def a0W:=oA a0C e8
def a2K:=oO q9 k4
def a18:=oA w9 m0
def a1S:=oA m8 a0
def J3:=oA m8 c6
def a1T:=oA m8 c7
def a05:=oD m8 c7
def a3a:=oA m8 d0
def a2k:=oA m8 d3
def r8:=oA m8 j2
def B4:=oO A5 c8
def a0h:=oO T8 h9
def a2q:=oA C3 b0
def a30:=oO C3 g8
def K0:=oO z0 c7
def K1:=oO z0 c8
def a2u:=oA n0 c8
def B5:=oD n0 c8
def K2:=oO E6 t9
def a0Z:=oA a0J e8
def a2w:=oA k6 b0
def K7:=oA k6 c9
def a19:=oA k6 n9
def v0:=oA k6 j2
def a3R:=oA k6 d2
def a2y:=oA o8 b0
def H5:=oA o8 e5
def B6:=oO A7 c7
def a0l:=oA i5 b0
def w8:=oA i5 c6
def a0m:=oO V2 c7
def a3e:=oO w3 h7
def a3f:=oO q2 q9
def a27:=oO o6 a1e
def a0X:=oA a0E e0
def a2L:=oO a0F m6
def a3h:=oA m9 d0
def a1b:=oA m9 m0
def M1:=oA m9 k6
def a29:=oA l4 a0
def J7:=oA l4 c6
def a2l:=oA l4 e7
def J9:=oA l4 c9
def u9:=oA l4 j7
def a3N:=oA l4 d1
def M2:=oA l4 o8
def a0a:=oO U0 c8
def a0b:=oA i4 a0
def w6:=oA i4 c6
def a3i:=oO i6 a1e
def K5:=oA g7 b0
def a2B:=oA g7 c5
def a3J:=oA g7 e5
def a2Z:=oO g7 j1
def L6:=oO g7 B9
def a3j:=oO i9 a1e
def L7:=oO i9 B9
def a32:=oO q4 a1e
def K6:=oO a0K t9
def a17:=oA a0L e0
def a2F:=oA l7 b0
def a2G:=oA l7 c8
def a0n:=oD l7 c8
def a1c:=oA l7 n9
def r9:=oA l7 j7
def a3b:=oO s5 r5
def a2I:=oA C4 b0
def a2P:=oA C4 d4
def a0s:=oO V4 g9
def a31:=oA x4 b0
def a1d:=oA x4 j2
def a1a:=oA x4 j7
def a3B:=oA x4 d5
def a34:=oA x5 b0
def a35:=oA x5 a0
def a38:=oA x5 d4
def a3C:=oA x5 d6
def a0V:=oO a0G a0
def a0Y:=oO a0N b0
def a0v:=oA P7 k1
def a0x:=oO Y5 c5
def a2g:=oA l5 a0
def x9:=oA l5 c5
def a0f:=oD l5 c5
def J8:=oA l5 c6
def a3o:=oA l5 d0
def n4:=oA l5 d1
def D5:=oA l5 e8
def a3S:=oA l5 k6
def M3:=oA D4 e8
def a0g:=oD F6 c8
def n5:=oO l8 c8
def a3W:=oO l8 g6
def a3V:=oO l8 o5
def D6:=oO C5 c8
def a3L:=oO g0 j0
def a40:=oO g0 c9
def a3T:=oA g0 l5
def a2O:=oA l9 b0
def y1:=oA l9 c0
def a0r:=oD l9 c0
def K8:=oA l9 c6
def a3l:=oA l9 d0
def a2Q:=oA l9 f7
def a3M:=oA l9 l4
def a0u:=oO V9 k7
def a3s:=oO a1k B9
def K9:=oA p7 b0
def a36:=oA p7 a0
def a3m:=oA p7 e5
def a3p:=oA p7 d3
def a39:=oA p7 f7
def a3c:=oA p7 d1
def a3D:=oA p7 d5
def a3u:=oA H9 c9
def a3g:=oO w5 c8
def a3k:=oA p8 b0
def L0:=oA p8 a0
def a3n:=oA p8 d4
def a3q:=oA p8 e7
def a3E:=oA p8 d6
def a3P:=oO l6 g7
def a3K:=oO l6 q4
def a3O:=oO l6 p0
def a3Q:=oO g4 j1
def a3U:=oO g4 c9
def a3Z:=oA g4 l9
def L5:=oA D2 f8
def a3X:=oA a2x b0
def a3z:=oA I0 c9
def a3x:=oA I4 c9
def L1:=oA C8 c6
def a3y:=oA C8 e8
def a3A:=oA C8 e0
def a3t:=oA C8 e6
def a3v:=oA C8 f8
def L9:=oO H7 q8
def a0A:=oO W9 q7
def M7:=oO I2 q7
def a0z:=oO X0 q8
def a43:=oA p5 l7
def a41:=oA a1J m9
def a44:=oA p6 C4
def a42:=oA a1K l4
def M4:=oO K3 c8
def L4:=oO I9 c7
def a3I:=oO a1I c7
def a3Y:=oO a2B c8
def b0_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(14,0),(8,0)],0x1000fc001000fc001000fc00100000000000000000000000000000000000000200073b0200073b0200073b020000000000000000000000000000000000000004ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [447]
def b0_P : List Nat := []
noncomputable def b0_D6 : List StD := ([
([b0,a0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([D8,b0,a0,c5,c0,c6],0x1000000000000000),
([E1,b0,a0,c5,c0,c6],0x1000000000000000),
([E3,b0,a0,c5,c0,c6],0x1000000000000000),
([E4,b0,a0,c5,c0,c6],0x1000000000000000),
([g9,b0,a0,c5,c0,c6],0x1000000000000000),
([j6,b0,a0,c5,c0,c6],0x1000000000000000),
([v6,b0,a0,c5,c0,c6],0x1000000000000000),
([f2,b0,a0,c5,c0,c6],0x1000000000000000),
([j5,b0,a0,c5,c0,c6],0x1000000000000000),
([h9,b0,a0,c5,c0,c6],0x1000000000000000),
([v7,b0,a0,c5,c0,c6],0x1000000000000000),
([e9,b0,a0,c5,c0,c6],0x1000000000000000),
([f3,b0,a0,c5,c0,c6],0x1000000000000000),
([y3,b0,a0,c5,c0,c6],0x1000000000000000),
([v5,b0,a0,c5,c0,c6],0x1000000000000000),
([E2,b0,a0,c5,c0,c6],0x1000000000000000),
([f4,b0,a0,c5,c0,c6],0x1000000000000000),
([v3,b0,a0,c5,c0,c6],0x1000000000000000),
([v4,b0,a0,c5,c0,c6],0x1000000000000000),
([D9,b0,a0,c5,c0,c6],0x1000000000000000),
([d8,b0,a0,c5,c0,c6],0x1000000000000000),
([g5,b0,a0,c5,c0,c6],0x1000000000000000),
([j0,b0,a0,c5,c0,c6],0x1000000000000000),
([y2,b0,a0,c5,c0,c6],0x1000000000000000),
([b0,j1,a0,c5,c0,c6],0x1000000000000000),
([b0,g8,a0,c5,c0,c6],0x1000000000000000),
([b0,E0,a0,c5,c0,c6],0x1000000000000000),
([b0,a0,d0,c5,c0,c6],0x1000000000000000),
([b0,a0,q1,c5,c0,c6],0x1000000000000000),
([b0,a0,y4,c5,c0,c6],0x1000000000000000),
([b0,a0,c5,e5,c0,c6],0x1000000000000000),
([b0,a0,c5,d3,c0,c6],0x1000000000000000),
([b0,a0,c5,M8,c0,c6],0x1000000000000000),
([b0,a0,c5,c0,d4,c6],0x1000000000000000),
([b0,a0,c5,c0,e7,c6],0x1000000000000000),
([b0,a0,c5,c0,c9,c6],0x1000000000000000),
([b0,a0,c5,c0,c6,m0],0x1000000000000000),
([b0,a0,c5,c0,c6,n9],0x1000000000000000),
([b0,a0,c5,c0,c6,j2],0x1000000000000000),
([b0,a0,c5,c0,c6,j7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([E4,f2,b0,a0,c5],0x10000000000),
([E3,e9,b0,a0,c0],0x10000000000),
([v6,v7,b0,a0,c6],0x10000000000),
([E1,E2,b0,c5,c0],0x10000000000),
([j6,v5,b0,c5,c6],0x10000000000),
([h9,y3,b0,c0,c6],0x10000000000),
([D8,D9,a0,c5,c0],0x10000000000),
([g9,v4,a0,c5,c6],0x10000000000),
([j5,v3,a0,c0,c6],0x10000000000),
([f3,f4,c5,c0,c6],0x10000000000),
([s8,b0,a0,c5,c0],0x10000000000),
([N5,b0,a0,c5,c0],0x10000000000),
([u5,b0,a0,c5,c6],0x10000000000),
([E5,b0,a0,c5,c6],0x10000000000),
([P0,b0,a0,c5,c0],0x10000000000),
([y6,b0,a0,c0,c6],0x10000000000),
([Q6,b0,a0,c0,c6],0x10000000000),
([O6,b0,a0,c5,c6],0x10000000000),
([O4,b0,a0,c0,c6],0x10000000000),
([E9,b0,c5,c0,c6],0x10000000000),
([N1,b0,a0,c5,c0],0x10000000000),
([N2,b0,a0,c5,c6],0x10000000000),
([Q0,a0,c5,c0,c6],0x10000000000),
([E8,a0,c5,c0,c6],0x10000000000),
([N3,b0,c5,c0,c6],0x10000000000),
([Q4,b0,c5,c0,c6],0x10000000000),
([O2,a0,c5,c0,c6],0x10000000000),
([M9,b0,a0,c0,c6],0x10000000000),
([N0,b0,c5,c0,c6],0x10000000000),
([N4,a0,c5,c0,c6],0x10000000000),
([y9,a0,c5,c0,c6],0x10000000000),
([w1,a0,c5,c0,c6],0x10000000000),
([O8,a0,c5,c0,c6],0x10000000000),
([Q2,a0,c5,c0,c6],0x10000000000),
([b0,a0,O0,c5,c0],0x10000000000),
([N8,a0,c5,c0,c6],0x10000000000),
([b0,a0,d9,c5,c0],0x10000000000),
([b0,a0,P8,c5,c6],0x10000000000),
([P6,a0,c5,c0,c6],0x10000000000),
([b0,a0,c5,u4,c6],0x10000000000),
([b0,a0,c5,E6,c0],0x10000000000),
([b0,a0,c5,z0,c6],0x10000000000),
([o0,a0,c5,c0,c6],0x10000000000),
([b0,a0,N6,c0,c6],0x10000000000),
([z2,a0,c5,c0,c6],0x10000000000),
([b0,a0,s9,c0,c6],0x10000000000),
([o5,a0,c5,c0,c6],0x10000000000),
([b0,P4,c5,c0,c6],0x10000000000),
([P2,a0,c5,c0,c6],0x10000000000),
([b0,y8,c5,c0,c6],0x10000000000),
([O7,a0,c5,c0,c6],0x10000000000),
([b0,a0,Q5,c0,c6],0x10000000000),
([b0,Q3,c5,c0,c6],0x10000000000),
([Q1,a0,c5,c0,c6],0x10000000000),
([d8,d0,c5,c0,c6],0x10000000000),
([g5,a0,e5,c0,c6],0x10000000000),
([j0,a0,c5,d4,c6],0x10000000000),
([y2,a0,c5,c0,m0],0x10000000000),
([b0,g8,c5,e7,c6],0x10000000000),
([b0,a0,y4,c0,j2],0x10000000000),
([b0,P3,c5,c0,c6],0x10000000000),
([b0,a0,c5,c0,N9],0x10000000000),
([P1,a0,c5,c0,c6],0x10000000000),
([b0,a0,c5,c0,y5],0x10000000000),
([b0,a0,c5,c0,O9],0x10000000000),
([b0,a0,E7,c0,c6],0x10000000000),
([b0,a0,c5,P7,c6],0x10000000000),
([z1,a0,c5,c0,c6],0x10000000000),
([b0,a0,c5,y7,c6],0x10000000000),
([b0,a0,c5,O5,c6],0x10000000000),
([P5,a0,c5,c0,c6],0x10000000000),
([b0,a0,k4,c0,c6],0x10000000000),
([b0,a0,O3,c0,c6],0x10000000000),
([N7,a0,c5,c0,c6],0x10000000000),
([b0,f5,c5,c0,c6],0x10000000000),
([b0,c5,w0,c0,c6],0x10000000000),
([a0,v8,c5,c0,c6],0x10000000000),
([a0,O1,c5,c0,c6],0x10000000000),
([a0,c5,v9,c0,c6],0x10000000000),
([a0,c5,c0,P9,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([R0,b0,a0,c0],0x1000000),
([Q9,b0,c5,c6],0x1000000),
([Q8,a0,c5,c0],0x1000000),
([Q7,a0,c5,c6],0x1000000),
([F0,a0,c0,c6],0x1000000),
([m5,c5,c0,c6],0x1000000),
([d8,d9,c5,c0],0x1000000),
([y2,y8,c5,c0],0x1000000),
([g5,a0,u4,c6],0x1000000),
([j0,a0,s9,c6],0x1000000),
([a0,c5,d4,y5],0x1000000),
([a0,c5,y7,m0],0x1000000),
([d0,k4,c0,c6],0x1000000),
([f5,e5,c0,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([y8,c5,y7],0x1000),
([a0,s9,y5],0x1000),
([d9,k4,c0],0x1000),
([f5,u4,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
theorem b0_C4x1:lv true b0_T b0_t 3 b0_D3 b0_D4 1:=lF (by decide +kernel)
theorem b0_C4x2:lv true b0_T b0_t 3 b0_D3 b0_D4 2:=lF (by decide +kernel)
theorem b0_C4x3:lv true b0_T b0_t 3 b0_D3 b0_D4 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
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
def b1_T : Nat := 0xfff0fef0ffe00000fff0fef0ffe00000
def b1_R : List Nat := [0, 1, 2, 3, 4, 5]
def b1_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,16,24),(4,5,21),(5,4,36)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x10fef0000000000010fef0000000000000000000000000000000000000000001000010ffe0000001000010ffe00000000000000000000000000000000000000f000e001fe000000f000e001fe000000000000000000000000000000000000000f010f001e0000000f010f001e0000000000000000000000000000000000000003004300060000000300430006000000000000000000000000000000000000000100210002000000010021000200000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D7 : List StD := ([
([b0,a0,c5,c0,c6,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D6 : List StD := []
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := by intro s h; cases h
theorem b1_C7x0:lv true b1_T b1_t 6 b1_D6 b1_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I7 : LevelN true b1_T 7 b1_D7 := levelStep b1_B b1_W b1_I6 (chunks 24 b1_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C7x0
  ))
theorem b1_L : LowN true b1_R b1_T 8 := lowSearch b1_B b1_I7 (by decide +kernel)
def b2_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x53f0000053f0000053f0000053f00000000000000000000000000000000000000053a0000053a0000053a0000053a0000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a40))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D4 : List StD := ([
([b0,a0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_L : LowN true b2_R b2_T 5 := lowSearch b2_B b2_I4 (by decide +kernel)
def b3_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fe000002fe000002fe000002fe0000000000000000000000000000000000000002fc000002fc000002fc000002fc000000000000000000000000000000000010103c0010103c0010103c0010103c000000000000000000000000000000000004040c0004040c0004040c0004040c000000000000000000000000000000000002020400020204000202040002020400))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [447]
noncomputable def b3_D4 : List StD := ([
([b0,a0,c5,c0,c6],0x100000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([b0,d3,c0,c6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D2 : List StD := []
theorem b3_I2 : LevelN true b3_T 2 b3_D2 := by intro s h; cases h
theorem b3_C3x0:lv true b3_T b3_t 2 b3_D2 b3_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 24 b3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  ))
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xfac00000fac00000fac00000fac00000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfac00000fac00000fac00000fac00000000000000000000000000000000000003ac000003ac000003ac000003ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a400000))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := []
noncomputable def b4_D4 : List StD := ([
([b0,a0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_d : List Nat := [447]
def b5_P : List Nat := []
noncomputable def b5_D5 : List StD := ([
([b0,a0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([g9,b0,a0,c5,c0],0x10000000000),
([j6,b0,a0,c5,c0],0x10000000000),
([v6,b0,a0,c5,c0],0x10000000000),
([j5,b0,a0,c5,c0],0x10000000000),
([h9,b0,a0,c5,c0],0x10000000000),
([v7,b0,a0,c5,c0],0x10000000000),
([f3,b0,a0,c5,c0],0x10000000000),
([y3,b0,a0,c5,c0],0x10000000000),
([v5,b0,a0,c5,c0],0x10000000000),
([f4,b0,a0,c5,c0],0x10000000000),
([v3,b0,a0,c5,c0],0x10000000000),
([v4,b0,a0,c5,c0],0x10000000000),
([d8,b0,a0,c5,c0],0x10000000000),
([g5,b0,a0,c5,c0],0x10000000000),
([j0,b0,a0,c5,c0],0x10000000000),
([b0,j1,a0,c5,c0],0x10000000000),
([b0,g8,a0,c5,c0],0x10000000000),
([b0,a0,d0,c5,c0],0x10000000000),
([b0,a0,q1,c5,c0],0x10000000000),
([b0,a0,c5,e5,c0],0x10000000000),
([b0,a0,c5,d3,c0],0x10000000000),
([b0,a0,c5,c0,d4],0x10000000000),
([b0,a0,c5,c0,e7],0x10000000000),
([b0,a0,c5,c0,c9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([v6,v7,b0,a0],0x1000000),
([j6,v5,b0,c5],0x1000000),
([g9,v4,a0,c5],0x1000000),
([j5,v3,a0,c0],0x1000000),
([f3,f4,c5,c0],0x1000000),
([y6,b0,a0,c0],0x1000000),
([u6,b0,a0,c0],0x1000000),
([S0,b0,a0,c0],0x1000000),
([E9,b0,c5,c0],0x1000000),
([R6,b0,a0,c0],0x1000000),
([E8,a0,c5,c0],0x1000000),
([z6,b0,c5,c0],0x1000000),
([A0,b0,c5,c0],0x1000000),
([R5,b0,c5,c0],0x1000000),
([R9,a0,c5,c0],0x1000000),
([F1,a0,c5,c0],0x1000000),
([w1,a0,c5,c0],0x1000000),
([b0,R2,a0,c0],0x1000000),
([R4,b0,c5,c0],0x1000000),
([b0,a0,R1,c0],0x1000000),
([R8,a0,c5,c0],0x1000000),
([b0,z5,c5,c0],0x1000000),
([z8,a0,c5,c0],0x1000000),
([b0,a0,s9,c0],0x1000000),
([b0,o6,c5,c0],0x1000000),
([b0,a0,z9,c0],0x1000000),
([s0,a0,c5,c0],0x1000000),
([b0,q4,c5,c0],0x1000000),
([o5,a0,c5,c0],0x1000000),
([d8,d0,c5,c0],0x1000000),
([g5,a0,e5,c0],0x1000000),
([b0,j1,d3,c0],0x1000000),
([b0,a0,z3,c0],0x1000000),
([b0,z4,c5,c0],0x1000000),
([b0,a0,w2,c0],0x1000000),
([q3,a0,c5,c0],0x1000000),
([b0,a0,q2,c0],0x1000000),
([b0,a0,i6,c0],0x1000000),
([b0,R3,c5,c0],0x1000000),
([R7,a0,c5,c0],0x1000000),
([b0,w3,c5,c0],0x1000000),
([b0,c5,w0,c0],0x1000000),
([a0,f6,c5,c0],0x1000000),
([a0,c5,v9,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D2 : List StD := ([
([F0,a0,c0],0x1000),
([m5,c5,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
def b6_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b6_B b5_B b5_L (by decide +kernel)
def b6_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ee000007ee000007ee000007ee0000000000000000000000000000000000001106f8001106f8001106f8001106f800000000000000000000000000000000000100780001007800010078000100780000000000000000000000000000000000004418000044180000441800004418000000000000000000000000000000000000220800002208000022080000220800))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D6 : List StD := ([
([b0,a0,c5,c0,c6],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
def b7_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b7_B b5_B b5_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa800003fa800003fa800003fa80000000000000000000000000000000000005728c0005728c0005728c0005728c000000000000000000000000000000000000520c0000520c0000520c0000520c000000000000000000000000000000000000108c0000108c0000108c0000108c0000000000000000000000000000000000000a8400000a8400000a8400000a84000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D6 : List StD := ([
([b0,a0,c5,c0,c6],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D5 : List StD := []
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := by intro s h; cases h
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
theorem b7_L : LowN true b7_R b7_T 7 := lowSearch b7_B b7_I6 (by decide +kernel)
def b8_T : Nat := 0xffccf080ffccf080ffccf080ffccf080
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xf4c00000f4c00000f4c00000f4c000000000000000000000000000000000000330c7000330c7000330c7000330c7000000000000000000000000000000000000300f0800300f0800300f0800300f0800000000000000000000000000000000000cc308000cc308000cc308000cc30800000000000000000000000000000000000441080004410800044108000441080))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := []
noncomputable def b8_D4 : List StD := ([
([b0,a0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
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
def b9_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
def b9_Z : List SliceD := []
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  intro s h; cases h
def b9_C : List (Nat × List (Nat × Nat × Nat)) := []
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3f2000003f2000003f2000003f200000000000000000000000000000000000005f2040005f2040005f2040005f2040000000000000000000000000000000000005a0c08005a0c08005a0c08005a0c080000000000000000000000000000000000120c0800120c0800120c0800120c0800000000000000000000000000000000000a0408000a0408000a0408000a04080))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := []
noncomputable def b9_D4 : List StD := ([
([b0,a0,c5,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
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
def b10_T : Nat := 0xeeeeeee0eeeceee0eeeaeee0eca8eca0
def b10_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19),(5,6,38),(6,6,70)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xffff0000ffff0000ffff0000ffff,8,[5, 6, 0, 1, 3, 2]) := mkSlice (w:=0) b10_B b1_B b1_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0x44444444444444444444444444444444,5,[4, 5, 2, 6, 3]) := mkSlice (w:=2) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0x22222222222222222222222222222222,5,[4, 6, 3, 5, 2]) := mkSlice (w:=1) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[6, 1, 5, 4, 3]) := mkSlice (w:=1) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0x550055005500550055005500550055,5,[4, 5, 2, 6, 1]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0xaaaaaaaa00000000aaaaaaaa,5,[4, 6, 3, 1, 2]) := mkSlice (w:=1) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S6 : SliceN true b10_R b10_T (0x3030303030303030303030303030303,5,[4, 6, 3, 5, 0]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S7 : SliceN true b10_R b10_T (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 4, 2]) := mkSlice (w:=2) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S8 : SliceN true b10_R b10_T (0xcccccccccccccccc,5,[4, 5, 2, 0, 3]) := mkSlice (w:=2) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S9 : SliceN true b10_R b10_T (0xf000f000f000f000f000f000f000f,5,[5, 6, 1, 0, 4]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S10 : SliceN true b10_R b10_T (0xf0f00000f0f00000f0f00000f0f0000,7,[3, 6, 5, 0, 1]) := mkSlice (w:=16) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S11 : SliceN true b10_R b10_T (0xf0f0f0f000000000f0f0f0f,7,[4, 0, 6, 3, 1]) := mkSlice (w:=0) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S12 : SliceN true b10_R b10_T (0xf0f0f0f000000000f0f0f0f00000000,5,[6, 1, 4, 0, 3]) := mkSlice (w:=32) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S13 : SliceN true b10_R b10_T (0xf0f0f0f0f0f0f0f,5,[4, 5, 0, 3, 1]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S14 : SliceN true b10_R b10_T (0xf0f0f0f0f0f0f0f0000000000000000,5,[5, 0, 4, 1, 3]) := mkSlice (w:=64) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S15 : SliceN true b10_R b10_T (0xff000000ff000000ff000000ff0000,7,[2, 5, 6, 1, 0]) := mkSlice (w:=16) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S16 : SliceN true b10_R b10_T (0xff00ff0000000000ff00ff,5,[4, 6, 1, 2, 0]) := mkSlice (w:=0) b10_B b9_B b9_L (by decide +kernel)
theorem b10_S17 : SliceN true b10_R b10_T (0xff00ff0000000000ff00ff00000000,5,[6, 1, 4, 0, 2]) := mkSlice (w:=32) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S18 : SliceN true b10_R b10_T (0xff00ff00ff00ff,7,[4, 1, 5, 2, 0]) := mkSlice (w:=0) b10_B b7_B b7_L (by decide +kernel)
theorem b10_S19 : SliceN true b10_R b10_T (0xff00ff00ff00ff0000000000000000,5,[5, 0, 4, 1, 2]) := mkSlice (w:=64) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S20 : SliceN true b10_R b10_T (0xffff000000000000ffff0000,7,[3, 6, 2, 0, 1]) := mkSlice (w:=16) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S21 : SliceN true b10_R b10_T (0xffff0000ffff0000,7,[2, 5, 3, 1, 0]) := mkSlice (w:=16) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S22 : SliceN true b10_R b10_T (0xffffffff0000000000000000,5,[4, 2, 3, 0, 1]) := mkSlice (w:=64) b10_B b3_B b3_L (by decide +kernel)
theorem b10_S23 : SliceN true b10_R b10_T (0xffffffff00000000,5,[4, 2, 3, 1, 0]) := mkSlice (w:=32) b10_B b3_B b3_L (by decide +kernel)
def b10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[5, 6, 0, 1, 3, 2]),(0x44444444444444444444444444444444,5,[4, 5, 2, 6, 3]),(0x22222222222222222222222222222222,5,[4, 6, 3, 5, 2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[6, 1, 5, 4, 3]),(0x550055005500550055005500550055,5,[4, 5, 2, 6, 1]),(0xaaaaaaaa00000000aaaaaaaa,5,[4, 6, 3, 1, 2]),(0x3030303030303030303030303030303,5,[4, 6, 3, 5, 0]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 4, 2]),(0xcccccccccccccccc,5,[4, 5, 2, 0, 3]),(0xf000f000f000f000f000f000f000f,5,[5, 6, 1, 0, 4]),(0xf0f00000f0f00000f0f00000f0f0000,7,[3, 6, 5, 0, 1]),(0xf0f0f0f000000000f0f0f0f,7,[4, 0, 6, 3, 1]),(0xf0f0f0f000000000f0f0f0f00000000,5,[6, 1, 4, 0, 3]),(0xf0f0f0f0f0f0f0f,5,[4, 5, 0, 3, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,5,[5, 0, 4, 1, 3]),(0xff000000ff000000ff000000ff0000,7,[2, 5, 6, 1, 0]),(0xff00ff0000000000ff00ff,5,[4, 6, 1, 2, 0]),(0xff00ff0000000000ff00ff00000000,5,[6, 1, 4, 0, 2]),(0xff00ff00ff00ff,7,[4, 1, 5, 2, 0]),(0xff00ff00ff00ff0000000000000000,5,[5, 0, 4, 1, 2]),(0xffff000000000000ffff0000,7,[3, 6, 2, 0, 1]),(0xffff0000ffff0000,7,[2, 5, 3, 1, 0]),(0xffffffff0000000000000000,5,[4, 2, 3, 0, 1]),(0xffffffff00000000,5,[4, 2, 3, 1, 0])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,b10_S8,b10_S9,b10_S10,b10_S11,b10_S12,b10_S13,b10_S14,b10_S15,b10_S16,b10_S17,b10_S18,b10_S19,b10_S20,b10_S21,b10_S22,b10_S23,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(7,[]),(4,[]),(10,[]),(6,[]),(11,[]),(5,[]),(18,[]),(8,[]),(15,[]),(0,[]),(0,[(0,2,3)]),(10,[(0,3,4)]),(11,[(0,1,4)]),(18,[(0,1,4)]),(0,[(1,2,3)]),(10,[(1,3,4)]),(11,[(1,1,4)]),(18,[(1,1,4)]),(10,[(2,3,4)]),(11,[(2,1,4)]),(0,[(2,2,3)]),(18,[(3,1,4)]),(15,[(2,3,4)]),(0,[(3,2,3)]),(11,[(3,1,4)]),(18,[(2,1,4)]),(15,[(1,0,4)]),(18,[(1,3,4)]),(18,[(3,3,4)]),(11,[(1,1,3)]),(10,[(3,0,3)]),(11,[(2,1,3)]),(17,[]),(20,[]),(23,[]),(18,[(1,2,4)]),(18,[(3,2,4)]),(21,[]),(11,[(1,1,2)]),(14,[]),(22,[]),(11,[(2,1,2)]),(18,[(1,1,3)]),(15,[(3,0,3)]),(18,[(2,1,3)]),(10,[(1,0,4)]),(11,[(1,3,4)]),(11,[(3,3,4)]),(18,[(1,1,2)]),(18,[(2,1,2)]),(11,[(1,2,4)]),(11,[(3,2,4)]),(9,[]),(18,[(2,0,3)]),(13,[]),(11,[(2,0,3)]),(16,[]),(15,[(0,3,4)]),(20,[(0,3,4)]),(0,[(0,2,3),(1,0,6)]),(12,[]),(18,[(0,1,4),(1,2,5)]),(18,[(0,1,4),(2,2,5)]),(21,[(0,3,4)]),(0,[(0,2,3),(1,1,6)]),(11,[(0,1,4),(1,2,5)]),(19,[]),(11,[(0,1,4),(2,2,5)]),(15,[(1,3,4)]),(21,[(1,3,4)]),(20,[(1,3,4)]),(0,[(1,2,3),(3,5,6)]),(18,[(1,1,4),(3,3,5)]),(0,[(1,2,3),(3,4,6)]),(11,[(1,1,4),(3,3,5)]),(0,[(1,2,3),(3,0,6)]),(18,[(1,1,4),(3,2,5)]),(0,[(1,2,3),(3,1,6)]),(11,[(1,1,4),(3,2,5)]),(0,[(1,4,5)]),(0,[(1,1,5)]),(0,[(1,0,4)]),(0,[(1,0,1)]),(15,[(3,3,4)]),(10,[(2,3,4),(3,3,4)]),(11,[(2,1,4),(3,1,4)]),(0,[(2,2,3),(3,2,3)]),(18,[(3,1,4),(2,1,4)]),(21,[(3,3,4)]),(10,[(3,3,4)]),(20,[(3,3,4)]),(10,[(3,2,3)]),(18,[(1,3,4),(3,2,5)]),(0,[(1,2,4)]),(15,[(1,2,4)]),(11,[(2,1,3),(1,2,5)]),(0,[(1,3,5)]),(0,[(1,1,2)]),(0,[(1,0,3)]),(10,[(1,2,4)]),(18,[(2,1,3),(1,2,5)]),(15,[(3,2,3)]),(11,[(1,3,4),(3,2,5)]),(10,[(0,0,3)]),(10,[(2,0,3)]),(10,[(0,0,4)]),(10,[(2,0,4)]),(18,[(2,3,4)]),(18,[(0,1,3)]),(11,[(0,2,4)]),(11,[(0,1,3)]),(18,[(0,2,4)]),(11,[(2,3,4)]),(11,[(0,1,2)]),(18,[(2,2,4)]),(18,[(0,1,2)]),(11,[(2,2,4)]),(15,[(0,3,4),(1,0,5)]),(10,[(0,3,4),(1,0,5)]),(3,[(1,1,2)]),(15,[(0,3,4),(1,1,5)]),(10,[(0,3,4),(1,2,5)]),(7,[(1,1,2)]),(15,[(0,3,4),(1,2,5)]),(10,[(0,3,4),(1,1,5)]),(15,[(1,3,4),(1,2,4)]),(10,[(1,3,4),(1,2,4)]),(15,[(1,3,4),(3,0,5)]),(10,[(1,3,4),(3,0,5)]),(15,[(1,3,4),(3,1,5)]),(10,[(1,3,4),(3,2,5)]),(15,[(1,3,4),(3,2,5)]),(10,[(1,3,4),(3,1,5)]),(0,[(1,2,3),(0,5,6)]),(0,[(1,2,3),(0,4,6)]),(15,[(3,3,4),(2,3,4)]),(15,[(3,3,4),(1,2,4)]),(10,[(3,3,4),(1,2,4)]),(18,[(0,0,4)]),(0,[(1,1,2),(1,0,1)]),(0,[(1,0,3),(1,0,1)]),(11,[(0,0,4)]),(10,[(1,0,3),(3,2,5)]),(10,[(3,0,3),(1,1,5)]),(10,[(1,0,4),(3,1,5)]),(10,[(3,0,4),(1,2,5)])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(1,0)],0x111111011111110111151101115111400000000000000000000000000000000000040000024402400000000000000000000000000000000000000000000000000002000000040000024202400000000000000000000000000000000000000000000e0000000c0000000a0240000800000000000000000000000000000000000000000e0002000e0004000e0044004c0000000000000000000000000000000000000000e0002000e0004000e0242024a00000000000000000000000000000000044444460444c4460444044604c084c20000000000000000000000000000000002222222022242220222a222024a824a0))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,447]
def b10_P : List Nat := [42,12,35,63,58,36,18,37,43,44,56,53,40,57,55,15,19,34,49,20,21,54,71,41,30,47,97,16,14,22,102,25,74,76,28,92,48,17,33,50,62,67,94,29,61,66,78,73,80,72,104,13,59,31,46,89,86,23,26,39,52,24,27,38,51,131,87,32,45,60,85,98,91,93,105,122,125,130,103,113,95,68,69,100,101,112,115,116,119,141,144,120,121,123,124,126,127,70,128,129,132,133,134,135,138,139,140,81,110,111,114,117,118,136,137,142,143,145,146,147,148,64,65,75,77,79,82,83,84,88,90,96,99,106,107,108,109]
noncomputable def b10_D10 : List StD := ([
([b0,a0,c5,c0,c6,c7,c8],0x10020200000000002000002000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D9 : List StD := ([
([f2,b0,a0,c5,c0,c7,c8],0x100000650006000060000000200),
([e9,b0,a0,c5,c0,c7,c8],0x1001d1b000001d00001d00000002000),
([j3,b0,a0,c5,c0,c6,c7,c8],0x10001d000001191a01d0001901d001001901d0010001901d00100),
([k8,b0,a0,c5,c0,c6,c7,c8],0x10001d00000192e01d000000001901d00000020000),
([k7,b0,a0,c5,c0,c6,c7,c8],0x100600187c00600000180060000000000020000),
([j4,b0,a0,c5,c0,c6,c7,c8],0x1006003187d0060000018006030018006030001800603000),
([b0,a0,c5,c0,j2,c7,c8],0x1000000000001d000001d00000),
([b0,a0,c5,c0,j7,c7,c8],0x100000000000060000060000),
([g9,b0,a0,c5,c0,c6,c7,c8],0x1000000002a00002a0004f002a0004f0002a0004f00),
([j6,b0,a0,c5,c0,c6,c7,c8],0x100000000580000000005800000000000),
([j5,b0,a0,c5,c0,c6,c7,c8],0x100006e00000006e00000000000000000),
([h9,b0,a0,c5,c0,c6,c7,c8],0x100003a00000003a0006f003a0006f0003a0006f000),
([f3,b0,a0,c5,c0,c6,c7,c8],0x103e07a2d07a2d07e03e02d7a02d02d3e02d02d0000000000000020000),
([f4,b0,a0,c5,c0,c6,c7,c8],0x104b07b4807b4804b04804804b07f0487b0480000000000000020000),
([d8,b0,a0,c5,c0,c6,c7,c8],0x10283c06c3d06c3d03c02806c3d03c02803d00000000000003c028026c3d0000),
([b0,a0,d0,c5,c0,c6,c7,c8],0x1004e704e702c004e7002907000024e7000000000000000),
([b0,a0,c5,e5,c0,c6,c7,c8],0x1000039000390005c000000390005c000390005c000),
([b0,a0,c5,d3,c0,c6,c7,c8],0x1000018d000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,c8],0x100000000000018c0000000000000000),
([b0,a0,c5,c0,e7,c6,c7,c8],0x1000002b00000002b004d0002b00004d002b00004d0),
([b0,a0,c5,c0,c9,c6,c7,c8],0x1000000200000000000001f0000001f000),
([b0,a0,c5,c0,c6,c7,f7,c8],0x1018000606003181880300600000018000603001800060300),
([b0,a0,c5,c0,c6,c7,d1,c8],0x10000606200189000600000000060000006000),
([b0,a0,c5,c0,c6,c7,e0,c8],0x1000000000000000006d300000036d00000),
([b0,a0,c5,c0,c6,c7,c8,d2],0x100001d2001d00000003801d000001d0000001d000),
([b0,a0,c5,c0,c6,c7,c8,f9],0x10019001d001d000001001191c01d00001901d0010001901d0010),
([b0,a0,c5,c0,c6,c7,c8,e6],0x100000000000000001e100000011e000000),
([b0,a0,c5,c0,c6,c7,c8,d7],0x100006060600000000001000600010006000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D8 : List StD := ([
([f3,f4,c5,c0,c6,c7,c8],0x1007818b07818b028b0018b780028a018b000000000000),
([j9,b0,a0,c5,c0,c6,c7],0x10696a00696a01dc0696a00000000000101010100),
([l0,b0,a0,c5,c0,c6,c7],0x106b00011919b06b001906b00101906b00100101001001),
([j3,k8,b0,a0,c5,c0,c6,c7],0x100000100000000000000000190001000),
([j8,b0,a0,c5,c0,c6,c8],0x105f6801fe05f68005f6800000000000404040400),
([k9,b0,a0,c5,c0,c6,c8],0x105b03181a905b00001805b03001805b03000405b040040),
([k7,j4,b0,a0,c5,c0,c6,c8],0x100030000000000000180030000000000),
([k7,f2,b0,a0,c5,c0,c7,c8],0x107c00005b00053000050000005b050007c050050002),
([j4,f2,b0,a0,c5,c0,c7,c8],0x100000500050000530000006050007d00305050302),
([i3,b0,a0,c5,c6,c7,c8],0x1004a2f04a2f001fd04a2f0000000000004a2f000),
([g9,j6,b0,a0,c5,c6,c7,c8],0x10000000000000000000000000000),
([f2,j5,b0,a0,c5,c0,c7,c8],0x100000000000000006e05000000000002),
([f2,h9,b0,a0,c5,c0,c7,c8],0x100000000000000003a0506f00000000002),
([j3,e9,b0,a0,c5,c0,c7,c8],0x1001b0000011b00001b00000001b01d00001a01b01a0101e02),
([k8,e9,b0,a0,c5,c0,c7,c8],0x102e06b000001b000011b00000001b06b000102e01b00002),
([g9,e9,b0,a0,c5,c0,c7,c8],0x100000000000000000000001b02a004f0002),
([j6,e9,b0,a0,c5,c0,c7,c8],0x100000000000000000000001b058000002),
([i0,b0,a0,c0,c6,c7,c8],0x100497049701fc00497000000000000497000),
([f2,f3,b0,a0,c5,c0,c7,c8],0x1000000000007e000007e05300000007a07a790002),
([j5,h9,b0,a0,c0,c6,c7,c8],0x10000000000000000000000000000),
([e9,f3,b0,a0,c5,c0,c7,c8],0x100000000000000001e103e002d000007a2d07a0002),
([f2,f4,b0,a0,c5,c0,c7,c8],0x100000000000000004b0530480000007b07b480002),
([e9,f4,b0,a0,c5,c0,c7,c8],0x1000000007f000000001e107f00000007b4c07b0002),
([j3,f3,a0,c5,c0,c6,c7,c8],0x10000000001990000000000000000000),
([j4,f4,b0,c5,c0,c6,c7,c8],0x100000019a0000000000000000000000),
([g9,f3,a0,c5,c0,c6,c7,c8],0x10000000007900000000000007e000000),
([h9,f4,b0,c5,c0,c6,c7,c8],0x10000004c000000000000000007f00000),
([f2,d8,b0,a0,c5,c0,c7,c8],0x100000000000000003c05300000006c06c18e0002),
([e9,d8,b0,a0,c5,c0,c7,c8],0x100000000000000001b102800000006c3d06c0002),
([f3,f4,b0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([f3,f4,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j9,b0,a0,d0,c5,c0,c6,c7],0x1000000006a6900000000000000000000),
([j8,b0,a0,d0,c5,c0,c6,c8],0x100000000685f00000000000000000000),
([s8,b0,a0,d0,c5,c0,c7,c8],0x100000001d060000000000000000004e00),
([f2,b0,a0,d0,c5,c0,c7,c8],0x100000002c053000000002c000000004e04e2f0200),
([i3,b0,a0,d0,c5,c6,c7,c8],0x10000000002f4a0000000000000000000),
([k9,b0,a0,c5,e5,c0,c6,c8],0x10005b01805b030000000000000000000000),
([f2,b0,a0,c5,e5,c0,c7,c8],0x10000390505c00000000000000000002000),
([f2,b0,a0,c5,d3,c0,c7,c8],0x1000018d05000000000000000000002000),
([e9,b0,a0,d0,c5,c0,c7,c8],0x100000001b10290000290000000000004e704e0200),
([l0,b0,a0,c5,c0,e7,c6,c7],0x1001906b000006b010000000000000000000),
([f3,d8,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([f4,d8,b0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([U6,b0,a0,c5,c0,c6,c7,c8],0x10000000001a000000000000001a02001a00),
([V9,b0,a0,c5,c0,c6,c7,c8],0x100000030000000000000000100203000),
([b0,a0,c5,c0,c6,c7,i4],0x101903b03b00001011919803b00101903b001001903b0010),
([T8,b0,a0,c5,c0,c6,c7,c8],0x10000000001a000000000000001a02001a00),
([V2,b0,a0,c5,c0,c6,c7,c8],0x102e000003a0000000000000000102e0203a000),
([S9,b0,a0,c5,c0,c6,c7,c8],0x100000000010000000000000040200100),
([T4,b0,a0,c5,c0,c6,c7,c8],0x100004b004b000000000000000000204b000),
([b0,a0,c5,c0,c6,c7,d6],0x101905a5e05a5e011ab01aa05a5e010191aa05a5e000000000000),
([S4,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000104020000),
([A2,d8,b0,a0,c5,c0,c6,c7],0x10000000000000000181ca05e000000000003c),
([j9,b0,a0,c5,c0,c6,c7,c8],0x10101001002c0100100000000000000402010100),
([A4,b0,a0,c5,c0,c6,c7,c8],0x1001390039003901a001a000000000000001a0203901a00),
([V1,b0,a0,c5,c0,c6,c7,c8],0x102e0000018d000018d000000000000000000),
([U3,b0,a0,c5,c0,c6,c7,c8],0x101a00018800188001a01a0001a18000001a180000001a02018801a00),
([V6,b0,a0,c5,c0,c6,c7,c8],0x102e0000189018902e002e00000000000000020102e00),
([j3,b0,a0,c5,c0,c6,c7,d2],0x10000000000000000000000000000),
([k8,b0,a0,c5,c0,c6,c7,f9],0x1019000000000000000000000000000),
([k8,b0,a0,c5,c0,c6,c7,e6],0x102e00000000001e0000000000002e00000),
([k8,b0,a0,c5,c0,c6,c7,d7],0x10001d00002e02e02e0010000002e000000018f002e00),
([U0,b0,a0,c5,c0,c6,c7,c8],0x107c000000002a0000000000000102a02002a00),
([V4,b0,a0,c5,c0,c6,c7,c8],0x100000030000000000000000100203000),
([b0,a0,c5,c0,c6,i5,c8],0x101803f03f031819f0303f0000018003f0300180403f0300),
([S7,b0,a0,c5,c0,c6,c7,c8],0x1000000003e03e0000000000000002003e00),
([T2,b0,a0,c5,c0,c6,c7,c8],0x100000030000000000000000100203000),
([b0,a0,c5,c0,c6,d5,c8],0x10180595d0595d0181fa030595d018040595d000000000000),
([S3,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000001028020000),
([A1,d8,b0,a0,c5,c0,c6,c8],0x10000000000000000191fb05d0000000000028),
([k8,k7,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000000000),
([j3,j4,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000000000),
([j8,b0,a0,c5,c0,c6,c7,c8],0x104004004030029029000000000000040020402900),
([T9,b0,a0,c5,c0,c6,c7,c8],0x1040000000018c018c000000000000000000),
([A9,b0,a0,c5,c0,c6,c7,c8],0x10002b400303002b02b0000000000000100202b02b00),
([U8,b0,a0,c5,c0,c6,c7,c8],0x1040000403038003800000000000000020403800),
([W3,b0,a0,c5,c0,c6,c7,c8],0x1010003003001c01c007d19000007d190000001c0020301c00),
([k7,b0,a0,c5,c0,c6,f7,c8],0x1018000000000000000000000000000),
([j4,b0,a0,c5,c0,c6,d1,c8],0x10000000000000000000000000000),
([k7,b0,a0,c5,c0,c6,e0,c8],0x107c00000000000000004000007c000000),
([k7,b0,a0,c5,c0,c6,c8,d7],0x100060303030000007c000040000000018f03000),
([k5,b0,a0,c5,c0,c9,c7,c8],0x1001b0501b05001b05000001f000001f0000000000),
([A5,b0,a0,c5,c0,c6,c7,c8],0x10000000004f0000000000000102a02004f00),
([A7,b0,a0,c5,c0,c6,c7,c8],0x10000006f000000000000000010580206f000),
([F2,b0,a0,c5,c0,c6,c7,c8],0x100000000079000000000000004020000),
([T0,b0,a0,c5,c0,c6,c7,c8],0x100000048000000000000000010020000),
([S2,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000103020000),
([g9,b0,a0,c5,c0,c6,c7,i4],0x1003b00000003b000000000000001903b00100),
([j4,g9,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000007d00000000000000),
([k7,j6,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000000000),
([i3,b0,a0,c5,c0,c6,c7,c8],0x100002c002f0002f0000000000000104020000),
([u5,b0,a0,c5,c0,c6,c7,c8],0x10000005c0004f04f000000000000102a02004f00),
([E5,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([U2,b0,a0,c5,c0,c6,c7,c8],0x1000002a03002a02a0002a30000000000102a02002a00),
([V5,b0,a0,c5,c0,c6,c7,c8],0x101890000580000580580000000000001002005800),
([f2,b0,a0,c5,c0,c7,f7,c8],0x1018800003000505000305300005050000020060500),
([f2,b0,a0,c5,c0,c7,d1,c8],0x1018901890500000503f000050000053000002001ad0500),
([g9,b0,a0,c5,d4,c6,c7,c8],0x10000000000000000000000000000),
([j6,b0,a0,c5,e7,c6,c7,c8],0x10000000000000000000000000000),
([j6,b0,a0,c5,c9,c6,c7,c8],0x100000000580000001f0000000005800000),
([S5,b0,a0,c5,c0,c6,c7,c8],0x10000000002d000000000000003e020000),
([F3,b0,a0,c5,c0,c6,c7,c8],0x10000004c000000000000000010020000),
([S1,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000001028020000),
([k8,j5,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000000000),
([j6,j5,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000000000),
([i0,b0,a0,d0,c0,c6,c7,c8],0x10000000007490000000000000000000),
([j3,h9,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000001a0000000000000),
([h9,b0,a0,c5,c0,c6,i5,c8],0x10003f0003f000000000000000018003f03000),
([g9,h9,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000002a0000003a0000000),
([i0,b0,a0,c5,c0,c6,c7,c8],0x1000000700290700000000000001029020000),
([e9,b0,a0,c5,c0,d4,c7,c8],0x1001b018c00000000000000000000020000),
([e9,b0,a0,c5,c0,e7,c7,c8],0x1001b02b0000004d00000000000000020000),
([y6,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([u6,b0,a0,c5,c0,c6,c7,c8],0x10000006f0004d06f000000000000102b0204d000),
([U7,b0,a0,c5,c0,c6,c7,c8],0x1038000006e010006e0000000000000380206e000),
([W2,b0,a0,c5,c0,c6,c7,c8],0x100003a003a01001c000000013a0000001c01c0203a000),
([e9,b0,a0,c5,c0,c7,c8,d2],0x10103803801b03b000000011b000001b0000020001b01ac00),
([e9,b0,a0,c5,c0,c7,c8,f9],0x1001c001b01b001c00001e01b00001011b0000020001b01d00),
([j5,b0,a0,e5,c0,c6,c7,c8],0x10000000000000000000000000000),
([h9,b0,a0,d3,c0,c6,c7,c8],0x10000000000000000000000000000),
([j5,b0,a0,c0,c9,c6,c7,c8],0x100000006e0000000000001f0006e000000),
([f3,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j4,b0,d0,c5,c0,c6,c7,c8],0x1000000680029029000000000000000002900),
([f3,b0,a0,c5,c0,j2,c7,c8],0x1000000790007a0000000199002d07900019903e02d07902d00),
([f3,b0,a0,c5,c0,j7,c7,c8],0x10000007a0002d00000007e0000007e06d302d002d00),
([h9,b0,d0,c5,c0,c6,c7,c8],0x10000007000000000000000002900000),
([T5,b0,a0,c5,c0,c6,c7,c8],0x10000000002d0000000000000000000),
([z6,b0,a0,c5,c0,c6,c7,c8],0x1000000000790000000000000000000),
([A0,b0,a0,c5,c0,c6,c7,c8],0x10000000001f0000299001f000000004020000),
([U1,b0,a0,c5,c0,c6,c7,c8],0x10000000003e0000000000000000000),
([W7,b0,a0,c5,c0,c6,c7,c8],0x10000000001af0001af0000000000002001af00),
([F8,b0,a0,c5,c0,c6,c7,c8],0x10000000001990000000000000000000),
([G4,b0,a0,c5,c0,c6,c7,c8],0x10000000001e0000001e000000004020000),
([B1,b0,a0,c5,c0,c6,c7,c8],0x10000000001b90001b90000000000002001b900),
([f4,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([f3,b0,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j3,a0,d0,c5,c0,c6,c7,c8],0x100002c002c0006a00000000000000002c000),
([f4,b0,a0,c5,c0,j2,c7,c8],0x1000000480007b0007f00000000001e107f04c048000),
([f4,b0,a0,c5,c0,j7,c7,c8],0x10000007b0004c00019a04c004c00000004b019a04c04804c00),
([g9,a0,d0,c5,c0,c6,c7,c8],0x10000000002f00000000000002c000000),
([y9,b0,a0,c5,c0,c6,c7,c8],0x10000004c0000000000000000000000),
([F1,b0,a0,c5,c0,c6,c7,c8],0x1000000480000000000000000000000),
([w1,b0,a0,c5,c0,c6,c7,c8],0x10000001f00000000000028f01f00010020000),
([G0,b0,a0,c5,c0,c6,c7,c8],0x100000019a0000000000000000000000),
([G5,b0,a0,c5,c0,c6,c7,c8],0x10000006d00000000000006d00010020000),
([W0,b0,a0,c5,c0,c6,c7,c8],0x10000004b0000000000000000000000),
([W6,b0,a0,c5,c0,c6,c7,c8],0x10000001dd00000000001e00000000201dd000),
([B0,b0,a0,c5,c0,c6,c7,c8],0x10000001e80000000000100000000201e8000),
([f4,b0,c5,d3,c0,c6,c7,c8],0x10000004c0000000000000000000000),
([f3,a0,c5,c0,d4,c6,c7,c8],0x1000000000000079000000000000000),
([f4,b0,c5,c0,c6,c7,d1,c8],0x1000000000019a007f007f00000000000000),
([f3,a0,c5,c0,c6,c7,c8,d2],0x100000007e0007e000019900000000000000),
([f4,a0,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000104020000),
([d8,b0,a0,c5,c0,c6,c7,d6],0x100000000000000000000003c01905e5a0000),
([d8,b0,a0,c5,c0,c6,d5,c8],0x100000000000000000000001802805d590000),
([d8,b0,a0,c5,c0,j2,c7,c8],0x100000018e0006c00000000000005e02803d018e000),
([d8,b0,a0,c5,c0,j7,c7,c8],0x10000006c0003d00000000000003c05d03d003d00),
([z8,b0,a0,c5,c0,c6,c7,c8],0x10000000002d0000000000000000000),
([o0,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000001028020000),
([z2,b0,a0,c5,c0,c6,c7,c8],0x1000000000790000000000000000000),
([s0,b0,a0,c5,c0,c6,c7,c8],0x100000000018e0000000000000104020000),
([o5,b0,a0,c5,c0,c6,c7,c8],0x10000000001f00000000028e001f00104020000),
([G1,b0,a0,c5,c0,c6,c7,c8],0x10000000003e0000000000000000000),
([l8,b0,a0,c5,c0,c6,c7,c8],0x1028000000028028000000002800000102802002800),
([w5,b0,a0,c5,c0,c6,c7,c8],0x101a81df000000001a8000000001a8000001002001a800),
([G3,b0,a0,c5,c0,c6,c7,c8],0x10000000001990000000000000000000),
([q6,b0,a0,c5,c0,c6,c7,c8],0x10000000005e00000001000000104020000),
([o9,b0,a0,c5,c0,c6,c7,c8],0x10000000001e00000001e00001e0004020000),
([q7,b0,a0,c5,c0,c6,c7,c8],0x10000000001b80000000101b800000002001b800),
([d8,b0,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,G2,a0,c5,c0,c6,c7,c8],0x100002c002c000000000000202c0000002c000),
([b0,t8,a0,c5,c0,c6,c7,c8],0x100000068000000000010020000000000),
([b0,z1,a0,c5,c0,c6,c7,c8],0x10000000000000000100200002c000000),
([b0,q3,a0,c5,c0,c6,c7,c8],0x100000070000000000100200000070000),
([b0,z5,a0,c5,c0,c6,c7,c8],0x10000004c0000000000000000000000),
([b0,t0,a0,c5,c0,c6,c7,c8],0x10000003d00000000001028020000000000),
([b0,F5,a0,c5,c0,c6,c7,c8],0x1000000480000000000000000000000),
([b0,o6,a0,c5,c0,c6,c7,c8],0x10000000000000000104020000000000),
([b0,q4,a0,c5,c0,c6,c7,c8],0x10000001f000000029801f00104020000000000),
([b0,F7,a0,c5,c0,c6,c7,c8],0x100000019a0000000000000000000000),
([b0,q5,a0,c5,c0,c6,c7,c8],0x10000005d0000002800001028020000000000),
([b0,p0,a0,c5,c0,c6,c7,c8],0x10000006d0000004006d0010020000000000),
([b0,F9,a0,c5,c0,c6,c7,c8],0x10000004b0000000000000000000000),
([b0,l6,a0,c5,c0,c6,c7,c8],0x103c0003c003c000001000001040203c000000000),
([b0,w4,a0,c5,c0,c6,c7,c8],0x101e1ae000001de000001e00000040201de000000000),
([b0,q8,a0,c5,c0,c6,c7,c8],0x10000001e900000101ae000000201e9000000000),
([d8,a0,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,t7,c5,c0,c6,c7,c8],0x10000000006a000402000000000000000),
([b0,a0,F6,c5,c0,c6,c7,c8],0x10000000029029000020029000002900000000),
([b0,a0,s1,c5,c0,c6,c7,c8],0x10000000002f000402000002f0000000000),
([b0,a0,z4,c5,c0,c6,c7,c8],0x1000000000000290200002900000000000),
([b0,a0,h8,d0,c5,c0,c6,c7],0x1000000006a00000000000000000000),
([b0,a0,h7,d0,c5,c0,c6,c8],0x1000000006800000000000000000000),
([b0,a0,d9,d0,c5,c0,c7,c8],0x10000000000000004e0000000000000),
([b0,a0,e4,d0,c5,c6,c7,c8],0x10000000002f0000000000000000000),
([b0,a0,e3,d0,c0,c6,c7,c8],0x100000000070000000000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8],0x100000000000002000000000000000),
([b0,a0,d0,c5,c0,j2,c7,c8],0x10000002f0004e006a0290702f00029000006a00702f000),
([b0,a0,d0,c5,c0,j7,c7,c8],0x10000004e0007002c06807007006807007002c000000),
([b0,a0,c5,U9,c0,c6,c7,c8],0x1000039003901a01a0203901001a000139000000000000),
([b0,a0,c5,W4,c0,c6,c7,c8],0x102e0000018d0000000018d00000000000000),
([b0,a0,c5,u7,c0,c6,c7,c8],0x10000005c0102a0204f0004f05c000005c000000000),
([b0,a0,c5,E7,c0,c6,c7,c8],0x10000000000000000000000000000),
([g9,b0,a0,c5,u7,c0,c6,c7,c8],0x100000000000000000000000005c0000390000000),
([b0,a0,c5,z3,c0,c6,c7,c8],0x10000002d0103e0200002d000000000000000),
([b0,a0,c5,w2,c0,c6,c7,c8],0x10000004c0000000000000000000000),
([b0,a0,c5,k4,c0,c6,c7,c8],0x10000003d010280200003d000000000000000),
([j3,b0,a0,c5,e5,c0,c6,c7,c8],0x1000000001a00000000000000000000000001e000),
([A4,b0,a0,c5,e5,c0,c6,c7,c8],0x1000000001a00000000000000000001a000000000),
([g9,b0,a0,c5,e5,c0,c6,c7,c8],0x1000000002a0000000000000000000003900001f000),
([u5,b0,a0,c5,e5,c0,c6,c7,c8],0x1000000002a00000000000000000004f000000000),
([b0,a0,c5,k0,c0,c6,c7,c8],0x100000000020000000000000000000),
([b0,a0,c5,c0,U4,c6,c7,c8],0x10300000000000018c0018c0000000000000),
([b0,a0,c5,c0,V7,c6,c7,c8],0x10000102b02002b030002b02b02b0000000002b300000),
([b0,a0,c5,c0,T6,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,u8,c6,c7,c8],0x10000102b020006f00004d04d04d0000000000004d0),
([b0,a0,c5,c0,A3,c6,c7,c8],0x1000000000000079000000000000000),
([b0,a0,c5,c0,F4,c6,c7,c8],0x100001040200048000048000000000000000),
([b0,a0,c5,c0,m6,c6,c7,c8],0x100001030200018e000018e000000000000000),
([j4,b0,a0,c5,c0,e7,c6,c7,c8],0x100007d00000000000000000000000000006d0000),
([A9,b0,a0,c5,c0,e7,c6,c7,c8],0x100007d000000000000000030000000000000000),
([b0,a0,c5,c0,k1,c6,c7,c8],0x100000020000000000000000000000),
([b0,a0,c5,c0,m7,c6,c7,c8],0x1000010020005c05c000000000000000000),
([A5,b0,a0,c5,c0,c9,c6,c7,c8],0x10000004f00000000000000000001f00000000000),
([b0,a0,c5,c0,n0,c6,c7,c8],0x1000002b0200000004d04d00000000000000),
([A7,b0,a0,c5,c0,c9,c6,c7,c8],0x10000006f00000000000001f00000000000000000),
([b0,a0,c5,c0,c6,c7,V0,c8],0x101a01000200303003001a01a01a0018819000000000000),
([b0,a0,c5,c0,c6,c7,W5,c8],0x10000020003030302e02e002e00000000000000),
([b0,a0,c5,c0,c6,c7,A6,c8],0x1010000202a4002a0303002a02a02a00000000000000),
([b0,a0,c5,c0,c6,c7,V3,c8],0x1010189000200000005800580580000000000000),
([b0,a0,c5,c0,c6,c7,S6,c8],0x101000020003003003e03e03e00000000000000),
([b0,a0,c5,c0,c6,c7,T1,c8],0x1004000000040300007f00000000000000),
([b0,a0,c5,c0,c6,c7,d5,c8],0x101018000205d0030303002802802800000000000000),
([b0,a0,c5,c0,g0,c7,d1,c8],0x10004001ad0000000403f04000060000000000),
([j3,b0,a0,c5,c0,c6,c7,f7,c8],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,k2,c8],0x100000200000000000000000000000),
([b0,a0,c5,c0,c6,c7,m9,c8],0x101000020003003000000000000000000),
([b0,a0,c5,c0,c6,c7,l7,c8],0x10002b00200000002b002b00000000000000),
([b0,a0,c5,c0,c6,c7,c8,U5],0x1000020007c007c07c038038003800000000000000),
([b0,a0,c5,c0,c6,c7,c8,V8],0x1001c01c020007d07d007d01c001c01c00000000001c180000),
([b0,a0,c5,c0,c6,c7,c8,T7],0x10038038020006e0006e000006e0000000000000),
([b0,a0,c5,c0,c6,c7,c8,A8],0x1001c002013a003a03a003a01c01c001c00000000000000),
([b0,a0,c5,c0,c6,c7,c8,S8],0x1000100000007e00100100000000000000),
([b0,a0,c5,c0,c6,c7,c8,T3],0x10040020004b04b004b01000100000000000000),
([b0,a0,c5,c0,g4,c7,c8,d2],0x1010001ac0001ab03b001ab00000000000001d00000),
([b0,a0,c5,c0,c6,c7,c8,d6],0x10040190205e003c03c003c010100100000000000000),
([b0,a0,c5,c0,c6,c7,c8,k3],0x100002000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,m8],0x10100020003900039000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,o8],0x1001c00200000001c0001c00000000000000),
([b0,a0,c5,c0,c6,c7,c8,l5],0x101000200030003000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,l9],0x1001c00200000001c0001c00000000000000),
([b0,a0,c5,c0,c6,c7,d2,f9],0x100190000000001000100000000000000),
([b0,a0,c5,c0,c6,c7,d2,e6],0x1003803800000000000000000001e000000),
([b0,a0,c5,c0,c6,c7,d2,d7],0x10000018f01d0000038038038038000000001000000),
([b0,a0,c5,c0,c6,f7,d1,c8],0x100180000000303000000000000000000),
([b0,a0,c5,c0,c6,d1,e0,c8],0x101890189000000000000000400000000000),
([j4,b0,a0,c5,c0,c6,c7,c8,f9],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,c6,d1,c8,d7],0x1000006018f030303030000004000000000000),
([b0,a0,c5,d4,c9,c6,c7,c8],0x10000000018c000018c00000000000001f000),
([g9,b0,a0,c5,c0,c6,c7,A6,c8],0x10000000000000000000000000030001880000000),
([g9,b0,a0,c5,c0,c6,c7,f7,c8],0x10000000000000000000000000000018806d000000),
([h9,b0,a0,c5,c0,u8,c6,c7,c8],0x10000000000000000000004d0000000002b000000),
([h9,b0,a0,c5,c0,e7,c6,c7,c8],0x100003a000000000000000000000000002b001f0000),
([b0,a0,d3,c0,c9,c6,c7,c8],0x1000000018d000018d000000001f000000000),
([h9,b0,a0,c5,c0,c6,c7,c8,A8],0x10000000000000000000001c00000000001c00000),
([h9,b0,a0,c5,c0,c6,c7,c8,f9],0x1000000000000000000000000000001e001c00000),
([u6,b0,a0,c5,c0,e7,c6,c7,c8],0x100003a00000000000000006f0000000000000000),
([b0,d0,c5,d3,c0,c6,c7,c8],0x1000000002900000000000000000000),
([f3,b0,a0,c5,c0,c9,c6,c7,c8],0x10000007a2d000000000000000000000000000000),
([b0,d0,c5,c0,c6,c7,d1,c8],0x10000000000002902902900000000000000),
([f3,b0,a0,c5,c0,c6,c7,e0,c8],0x1000000000000000000000000000000000000),
([f3,b0,a0,c5,c0,c6,c7,c8,e6],0x10000000000000000000000000000001000000),
([f3,b0,a0,c5,c0,c6,c7,c8,d7],0x10000000000000000000000000000001000000),
([B1,b0,a0,c5,c0,c6,c7,c8,d7],0x100000000000000004010000000000000000000),
([a0,d0,c5,c0,d4,c6,c7,c8],0x100002c000000000000000000000000),
([f4,b0,a0,c5,c0,c9,c6,c7,c8],0x10000007b4c000000000000000000000000000000),
([f4,b0,a0,c5,c0,c6,c7,e0,c8],0x10000000000000000000000000000000400000),
([a0,d0,c5,c0,c6,c7,c8,d2],0x100000002c02c002c000000000000000000),
([f4,b0,a0,c5,c0,c6,c7,c8,e6],0x1000000000000000000000000000000000000),
([f4,b0,a0,c5,c0,c6,c7,c8,d7],0x10000000000000000000000000000000400000),
([B0,b0,a0,c5,c0,c6,c7,c8,d7],0x100000000000000000000004004000000000000),
([d8,b0,a0,c5,c0,c9,c6,c7,c8],0x10000006c3d000000000000000000000000001f0000),
([d8,b0,a0,c5,c0,c6,c7,d5,c8],0x10000000000000000000000000000018002800000),
([d8,b0,a0,c5,c0,c6,c7,e0,c8],0x100000000000000000000000000000046d0400000),
([d8,b0,a0,c5,c0,c6,c7,c8,d6],0x10000000000000000000000000000003c01900000),
([d8,b0,a0,c5,c0,c6,c7,c8,e6],0x1000000000000000000000000000001e101000000),
([d8,b0,a0,c5,c0,c6,c7,c8,d7],0x100028000000000000000000000000004010400000),
([q7,b0,a0,c5,c0,c6,c7,c8,d7],0x10001df000000000000000000040104000000000000),
([b0,q8,a0,c5,c0,c6,c7,c8,d7],0x10001ae000000000000040104000000000000000000),
([b0,a0,d0,c5,c0,c9,c6,c7,c8],0x10000004e70000000000001ff01f00000000000000000),
([b0,a0,d0,c5,c0,c6,c7,e0,c8],0x10000000000000000046d04028900000000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8,e6],0x100000000000000001e1010028800000000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8,d7],0x10000000000000000401040618f00000000000000000),
([b0,a0,c5,e5,c0,e7,c6,c7,c8],0x1000039000000002b000000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,c8,f9],0x100000000000001c00000000000000000000000),
([b0,a0,c5,d3,c0,d4,c6,c7,c8],0x1000000000000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,c8,d2],0x1000028d00000000000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,d1,c8],0x10000028c0000000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,f7,c8],0x1000000018800000000000000000000000000000),
([b0,a0,c5,c0,c9,m7,c6,c7,c8],0x10000000005c0000000000000000000000001f000),
([b0,a0,c5,c0,c9,n0,c6,c7,c8],0x10000000004d000000000000000001f0000000000),
([b0,a0,c5,c0,c6,c7,f7,c8,f9],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,c8,d2],0x1000000061ad003b1ac000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D7 : List StD := ([
([f2,f3,f4,c5,c0,c7,c8],0x1000000000000000000780781d900),
([e9,f3,f4,c5,c0,c7,c8],0x10000000000000000007818b07800),
([j9,j8,b0,a0,c5,c0,c6],0x1000000000000000000000),
([j9,s8,b0,a0,c5,c0,c7],0x1000000000000000000000),
([j8,s8,b0,a0,c5,c0,c8],0x1000000000000000000000),
([j9,f2,b0,a0,c5,c0,c7],0x1000000000000690691cf00000000),
([j8,f2,b0,a0,c5,c0,c8],0x10000000000005f05f1cd00000000),
([k9,f2,b0,a0,c5,c0,c8],0x10000000000005b05b00000000),
([j9,i3,b0,a0,c5,c6,c7],0x1000000000000000000000),
([j8,i3,b0,a0,c5,c6,c8],0x1000000000000000000000),
([Y6,i3,b0,a0,c5,c7,c8],0x100000000000000000018a018a004a),
([s8,i3,b0,a0,c5,c7,c8],0x1000000000000000000000),
([Y5,i3,b0,a0,c5,c7,c8],0x10000000000000000004a0004a),
([i3,f2,b0,a0,c5,c7,c8],0x100000000000004a2f00000000),
([j9,e9,b0,a0,c5,c0,c7],0x1000000000000691d806900000000),
([l0,e9,b0,a0,c5,c0,c7],0x10000000000006b06b00000000),
([j8,e9,b0,a0,c5,c0,c8],0x10000000000005f1ce05f00000000),
([i3,e9,b0,a0,c5,c7,c8],0x100000000000004a000000004a18a),
([g9,j6,e9,b0,a0,c5,c7,c8],0x10000000000000000000000000000),
([j9,i0,b0,a0,c0,c6,c7],0x1000000000000000000000),
([j8,i0,b0,a0,c0,c6,c8],0x1000000000000000000000),
([X9,i0,b0,a0,c0,c7,c8],0x100000000000000000019e007049),
([s8,i0,b0,a0,c0,c7,c8],0x1000000000000000000000),
([f2,i0,b0,a0,c0,c7,c8],0x1000000000000000000490004919e),
([i3,i0,b0,a0,c6,c7,c8],0x1000000000000000000000),
([f2,j5,h9,b0,a0,c0,c7,c8],0x10000000000000000000000000000),
([X8,i0,b0,a0,c0,c7,c8],0x10000000000000000004900049),
([i0,e9,b0,a0,c0,c7,c8],0x1000000000000049700000000),
([k8,G4,b0,c5,c0,c6,c7],0x1000000000000000000000),
([k8,B1,b0,c5,c0,c6,c7],0x10000010000000000000000),
([j6,A0,b0,c5,c6,c7,c8],0x1000000000000000000000),
([j4,f2,f4,b0,c5,c0,c7,c8],0x100000000000050000000000000000),
([f2,h9,f4,b0,c5,c0,c7,c8],0x10000000000000000000000000000),
([j3,e9,f3,a0,c5,c0,c7,c8],0x1000000000001e00000000000000000),
([g9,e9,f3,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([k7,G5,a0,c5,c0,c6,c8],0x1000000000000000000000),
([k7,B0,a0,c5,c0,c6,c8],0x10003000000000000000000),
([j5,w1,a0,c0,c6,c7,c8],0x1000000000000000000000),
([f3,f4,c5,c0,c6,c7,c8],0x1000000000000000000000),
([j9,b0,a0,h7,c5,c0,c6],0x1000000000000000000000),
([A1,A2,b0,a0,c5,c0,c6],0x1000000000000000000000),
([j8,b0,a0,h8,c5,c0,c6],0x1000000000000000000000),
([j9,b0,a0,d9,c5,c0,c7],0x1000000000000000000000),
([j8,b0,a0,d9,c5,c0,c8],0x1000000000000000000000),
([f3,f4,c5,c0,j2,c7,c8],0x100000018b1d900078000000000000),
([f3,f4,c5,c0,j7,c7,c8],0x10000007800018b000000000000),
([j9,b0,a0,e4,c5,c6,c7],0x1000000000000000000000),
([j8,b0,a0,e4,c5,c6,c8],0x1000000000000000000000),
([j9,b0,a0,e3,c0,c6,c7],0x1000000000000000000000),
([j8,b0,a0,e3,c0,c6,c8],0x1000000000000000000000),
([i3,b0,a0,h8,c5,c6,c7],0x1000000000000000000000),
([i3,b0,a0,h7,c5,c6,c8],0x1000000000000000000000),
([i3,b0,a0,d9,c5,c7,c8],0x1000000000000000000000),
([i3,b0,a0,e3,c6,c7,c8],0x1000000000000000000000),
([k9,f2,b0,a0,c5,e5,c0,c8],0x1000000000000005b000000000050000),
([a0q,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([a0g,b0,a0,c5,c0,c6,c7],0x1000001dc0000000000000000),
([a08,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([j9,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([k8,b0,t7,c5,c0,c6,c7],0x10000010000000000000000),
([j3,G2,a0,c5,c0,c6,c7],0x10002c000000000000000000),
([X7,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([a04,b0,a0,c5,c0,c6,c7],0x10004b00100000000000010000),
([Y4,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([B5,b0,a0,c5,c0,c6,c7],0x10000019b0000000000000000),
([Z1,b0,a0,c5,c0,c6,c7],0x1000000000000000000000),
([a0n,b0,a0,c5,c0,c6,c7],0x10000019b0000000000000000),
([l0,j4,b0,a0,c5,c0,c6,c7],0x10000000000000000000000000000),
([l0,A9,b0,a0,c5,c0,c6,c7],0x10000000000000000000000000000),
([a0u,b0,a0,c5,c0,c6,c8],0x10003000000000000000000),
([k8,k7,b0,a0,c5,c0,c6,d7],0x10000000000000000000000000000),
([a0p,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([a07,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([j8,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([j4,b0,F6,c5,c0,c6,c8],0x100000290000000000000000),
([k7,t8,a0,c5,c0,c6,c8],0x10003000000000000000000),
([Z8,b0,a0,c5,c0,c6,c8],0x10003003e00000000000040000),
([j3,k9,b0,a0,c5,c0,c6,c8],0x10000000000000000000000000000),
([A4,k9,b0,a0,c5,c0,c6,c8],0x10000000000000000000000000000),
([X6,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([Y3,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([B3,b0,a0,c5,c0,c6,c8],0x10003000000000000000000),
([Z4,b0,a0,c5,c0,c6,c8],0x1000000000000000000000),
([a05,b0,a0,c5,c0,c6,c8],0x10003000000000000000000),
([j9,b0,a0,c5,c0,j2,c7],0x10006a1cf00690000000000000000),
([j8,b0,a0,c5,c0,j2,c8],0x1000681cd005f0000000000000000),
([j9,b0,a0,c5,c0,j7,c7],0x100069001d80000000000000000),
([j8,b0,a0,c5,c0,j7,c8],0x10005f001ce0000000000000000),
([A5,k5,b0,a0,c5,c0,c7,c8],0x100000000000000000000001b000000),
([A7,k5,b0,a0,c5,c0,c7,c8],0x100000000000000000000000500000),
([k9,g9,b0,a0,c5,c0,c6,c8],0x100000000000000001a9000000000000),
([k9,u5,b0,a0,c5,c0,c6,c8],0x10000000000000000000000000000),
([f2,b0,a0,c5,c0,c7,d6],0x100000000000000019d0005a05a1c800),
([f2,b0,a0,c5,c0,i5,c8],0x100000000000000000303f03f00),
([f2,b0,a0,c5,c0,d5,c8],0x1000000000000000000590591be00),
([k5,j6,b0,a0,c5,c9,c7,c8],0x10000000001f0000000000000000000),
([a06,b0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([i3,b0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([j6,b0,s1,c5,c6,c7,c8],0x10000002f000000000000000),
([g9,z1,a0,c5,c6,c7,c8],0x1000000000000000000000),
([Y8,i3,b0,a0,c5,c6,c7,c8],0x10000000000000000000000000000),
([Y7,i3,b0,a0,c5,c6,c7,c8],0x10000000000000000000000000000),
([i3,b0,a0,c5,j2,c7,c8],0x10000004a00000000000018a000),
([i3,b0,a0,c5,j7,c7,c8],0x100000018a00018a0000000002000),
([B2,i3,b0,a0,c5,c6,c7,c8],0x10000000000000000000000004a18a0000),
([X5,b0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([Z0,b0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([Z3,b0,a0,c5,c6,c7,c8],0x1000000000000000000000),
([a0r,b0,a0,c5,c6,c7,c8],0x10000004000000000000000),
([f2,F3,b0,a0,c5,c0,c7,c8],0x1000000000000000005300000000000),
([i0,b0,a0,h8,c0,c6,c7],0x1000000000000000000000),
([l0,h9,b0,a0,c5,c0,c6,c7],0x1000000000000000019b000000000000),
([i0,b0,a0,h7,c0,c6,c8],0x1000000000000000000000),
([i0,b0,a0,d9,c0,c7,c8],0x1000000000000000000000),
([i0,b0,a0,e4,c6,c7,c8],0x1000000000000000000000),
([f2,h9,b0,a0,c5,c0,i5,c8],0x100000000003f0000000500000000000),
([l0,e9,b0,a0,c5,c0,e7,c7],0x10000000006b000000000000001e00000),
([l0,u6,b0,a0,c5,c0,c6,c7],0x10000000000000000000000000000),
([f2,i0,b0,a0,c5,c0,c7,c8],0x100000000000000000000000004919e0002),
([e9,b0,a0,c5,c0,c7,i4],0x100000000000000001003b03b00),
([e9,b0,a0,c5,c0,c7,d6],0x10000000000000000005a1c905a00),
([e9,b0,a0,c5,c0,d5,c8],0x100000000000000019c000591bf05900),
([F2,e9,b0,a0,c5,c0,c7,c8],0x100000000000000000000001e1000000),
([g9,e9,b0,a0,c5,c0,c7,i4],0x100000000000003b0000000001e000000),
([i3,e9,b0,a0,c5,c0,c7,c8],0x10000000000000000004a18a00000000002),
([f3,m5,c5,c0,c6,c7,c8],0x1000000000000000000000),
([k5,j5,b0,a0,c0,c9,c7,c8],0x100000000000001f000000000000000),
([a0o,b0,a0,c0,c6,c7,c8],0x1000000000000000000000),
([j6,j5,b0,a0,c9,c6,c7,c8],0x10000000000000000000000000000),
([i0,b0,a0,c0,c6,c7,c8],0x1000000000000000000000),
([h9,b0,z4,c0,c6,c7,c8],0x1000000000000000000000),
([j5,q3,a0,c0,c6,c7,c8],0x10000007000000000000000),
([Y1,i0,b0,a0,c0,c6,c7,c8],0x10000000000000000000000000000),
([Y0,i0,b0,a0,c0,c6,c7,c8],0x10000000000000000000000000000),
([i0,b0,a0,c0,j2,c7,c8],0x1000000719e00000007000002000),
([i0,b0,a0,c0,j7,c7,c8],0x1000000490000000000007000),
([B2,i0,b0,a0,c0,c6,c7,c8],0x10000000000000000000000004970000),
([Y2,b0,a0,c0,c6,c7,c8],0x1000000000000000000000),
([Y9,b0,a0,c0,c6,c7,c8],0x1000000000000000000000),
([Z2,b0,a0,c0,c6,c7,c8],0x1000000000000000000000),
([a0f,b0,a0,c0,c6,c7,c8],0x10000003000000000000000),
([j4,f2,b0,d0,c5,c0,c7,c8],0x100000000500000000000000000000),
([f2,h9,b0,d0,c5,c0,c7,c8],0x10000000000000000000000000000),
([e9,f3,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f4,m5,c5,c0,c6,c7,c8],0x1000000000000000000000),
([e9,z6,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([e9,F8,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,f4,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([j3,e9,a0,d0,c5,c0,c7,c8],0x100000001e000000000000000000000),
([g9,e9,a0,d0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,y9,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,G0,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f4,z8,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f2,f4,b0,c5,d3,c0,c7,c8],0x10000000000000000000000000000),
([f3,F5,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f4,G1,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f3,F9,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f3,a0,c5,c0,c6,c7,i4],0x1001da00000001da000000000000),
([f3,a0,c5,c0,c6,c7,d6],0x1000000000000000000000),
([f4,b0,c5,c0,c6,i5,c8],0x10001db0001db000000000000000),
([f4,b0,c5,c0,c6,d5,c8],0x1000000000000000000000),
([A2,b0,a0,c5,c0,c6,d5],0x1000000000000000000000),
([A1,b0,a0,c5,c0,c6,d6],0x1000000000000000000000),
([j3,j4,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j4,g9,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([f2,f4,b0,c5,c0,c7,d1,c8],0x100000000000000000050000000000),
([j3,h9,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([g9,h9,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([e9,f3,a0,c5,c0,d4,c7,c8],0x10000000000000000000000000000),
([e9,f3,a0,c5,c0,c7,c8,d2],0x1000000000000000001e00000000000),
([m5,b0,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f2,b0,t8,a0,c5,c0,c7,c8],0x100000000000000000300000000000),
([f2,b0,q3,a0,c5,c0,c7,c8],0x100000000000000000000000000020),
([e9,z2,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([e9,s0,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([e9,G3,b0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([e9,q6,b0,a0,c5,c0,c7,c8],0x100000000000100000000000000000),
([m5,a0,c5,c0,c6,c7,c8],0x1000000000000000000000),
([f2,b0,z5,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,b0,t0,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,b0,F7,a0,c5,c0,c7,c8],0x10000000000000000000000000000),
([f2,b0,q5,a0,c5,c0,c7,c8],0x100000000300000000000000000000),
([e9,b0,a0,t7,c5,c0,c7,c8],0x100000000000100000000000000000),
([e9,b0,a0,s1,c5,c0,c7,c8],0x100000000000000000000000000200),
([b0,a0,h7,h8,c5,c0,c6],0x1000000000000000000000),
([b0,a0,d9,h8,c5,c0,c7],0x1000000000000000000000),
([b0,a0,d9,h7,c5,c0,c8],0x1000000000000000000000),
([b0,a0,e4,h7,c5,c6,c8],0x1000000000000000000000),
([b0,a0,e4,d9,c5,c7,c8],0x1000000000000000000000),
([b0,a0,e3,h8,c0,c6,c7],0x1000000000000000000000),
([b0,a0,e3,d9,c0,c7,c8],0x1000000000000000000000),
([b0,a0,e3,e4,c6,c7,c8],0x1000000000000000000000),
([f3,f4,c5,c0,c9,c6,c7,c8],0x10000007818b0000000000000000000000),
([f3,f4,c5,c0,c6,c7,e0,c8],0x10000000000000000000000000000),
([f3,f4,c5,c0,c6,c7,c8,e6],0x10000000000000000000000000000),
([f3,f4,c5,c0,c6,c7,c8,d7],0x10000000000000000000000000000),
([b0,a0,Z5,c5,c0,c7,c8],0x10000000002f01ea00000000000),
([b0,a0,Z6,c5,c0,c7,c8],0x10000000001eb0700000000000),
([j6,b0,a0,c5,u7,c6,c7,c8],0x10000000000000000000000000000),
([f2,b0,a0,c5,z3,c0,c7,c8],0x1000005300000000000000000000000),
([f2,b0,a0,c5,w2,c0,c7,c8],0x10000000000000000000000000000),
([f2,b0,a0,c5,k4,c0,c7,c8],0x1000000000000000000000000001bc00),
([l0,b0,a0,c5,e5,c0,c6,c7],0x1000019b000000000000000000000000),
([k9,b0,a0,c5,c0,e7,c6,c8],0x1001a900000000000000000000000000),
([j9,b0,a0,c5,c0,c9,c6,c7],0x1000696a0000000000000000000000000),
([B5,b0,a0,c5,c0,c9,c6,c7],0x10001f80000000000000000000000000),
([j8,b0,a0,c5,c0,c9,c6,c8],0x10005f680000000000000000000000000),
([B3,b0,a0,c5,c0,c9,c6,c8],0x10001ee0000000000000000000000000),
([b0,a0,c5,c0,w8,i5,c8],0x1018003f00030003f000000000000),
([l0,b0,a0,c5,c0,c6,c7,f7],0x10000000000000000000000000000),
([j9,b0,a0,c5,c0,c6,c7,e0],0x10000000000000000000000000000),
([b0,a0,c5,c0,w6,c7,i4],0x101903b00003b0001000000000000),
([b0,a0,c5,c0,c6,c7,a0a],0x1000000000198000000000000),
([b0,a0,c5,c0,c6,a0m,c8],0x10000003000000000000000),
([b0,a0,c5,c0,c6,c7,X2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,X3,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,B4],0x10010000000198000000000000),
([b0,a0,c5,c0,c6,c7,a00],0x10000000001000000000000),
([b0,a0,c5,c0,c6,c7,X1],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,W9],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6],0x1000000000000000000000),
([q6,a0,c5,c0,c6,c7,d2],0x10000000001000000000000),
([b0,l6,c5,c0,c6,c7,f9],0x10000003c000000000000000),
([o9,a0,c5,c0,c6,c7,d2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,p6],0x1000000000000000000000),
([q7,a0,c5,c0,c6,c7,d2],0x10000000001000000000000),
([b0,a0,c5,c0,c6,c7,n5],0x100100000001aa000000000000),
([b0,a0,c5,c0,c6,c7,p4],0x1000000000000000000000),
([b0,a0,c5,c0,c6,B6,c8],0x100040003000000000000000),
([b0,a0,c5,c0,c6,X0,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a02,c8],0x10000003000000000000000),
([b0,a0,c5,c0,c6,W8,c8],0x1000000000000000000000),
([j3,b0,a0,c5,c0,c6,i5,c8],0x10000000000000000000000000000),
([j3,t8,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8],0x1000000000000000000000),
([l8,a0,c5,c0,c6,f7,c8],0x100000000028000000000000),
([b0,q5,c5,c0,c6,d1,c8],0x10000003000000000000000),
([b0,a0,c5,c0,c6,d5,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p5,c8],0x1000000000000000000000),
([b0,p0,c5,c0,c6,d1,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p3,c8],0x1000000000000000000000),
([b0,q8,c5,c0,c6,d1,c8],0x10000003000000000000000),
([b0,a0,c5,c0,c6,n4,c8],0x100040003000000000000000),
([j4,b0,a0,c5,c0,c6,c7,i4],0x10000000000000000000000000000),
([j4,b0,t7,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0j,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j8,b0,a0,c5,c0,c6,c8,e6],0x10000000000000000000000000000),
([k9,b0,a0,c5,c0,c6,c8,f9],0x10000000000000000000000000000),
([b0,a0,c5,c0,j2,c7,d6],0x10000005e1c80005a000000000000),
([b0,a0,c5,c0,j2,d5,c8],0x10000005d1be0005900000000000019c),
([b0,a0,c5,c0,j7,c7,d6],0x10000005a0001c900000000000019d),
([b0,a0,c5,c0,j7,d5,c8],0x1000000590001bf000000000000),
([k5,b0,a0,c5,c0,m7,c7,c8],0x100050000000000000000000000000),
([k5,b0,a0,c5,c0,n0,c7,c8],0x1001b00000000000000000000000000),
([B2,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000000020000),
([j4,b0,s1,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,m6,j7,c7,c8],0x100000020001bd000000000000),
([o5,a0,c5,d4,c6,c7,c8],0x1000000000000000000000),
([g9,b0,a0,c5,c0,w6,c7,i4],0x100000000000000000003b0001ba000000),
([a0s,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([g9,b0,a0,c5,c0,c6,i5,c8],0x1000000000000000000000019f000000),
([g9,t8,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0d,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([k5,b0,a0,c5,d4,c9,c7,c8],0x10000000000000000001f0000000000),
([a0k,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000000020000),
([Z7,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([i3,b0,a0,c5,c9,c6,c7,c8],0x10000004a2f0000000000000000000000),
([u5,b0,a0,c5,c9,c6,c7,c8],0x10000000000000000000000000000),
([i3,b0,a0,c5,c6,c7,e0,c8],0x10000000000000000000000000000),
([i3,b0,a0,c5,c6,c7,c8,e6],0x10000000000000000000000000000),
([i3,b0,a0,c5,c6,c7,c8,d7],0x10000000000000000000000000000),
([j3,q3,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([g9,q3,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,k4,c0,j2,c7,c8],0x10000003d1bc0002000000000000),
([b0,q4,d3,c0,c6,c7,c8],0x1000000000000000000000),
([h9,b0,a0,c5,c0,w8,i5,c8],0x10000000000000003f000000001bb00000),
([h9,b0,a0,c5,c0,c6,c7,i4],0x10000000000000000000000019800000),
([a0h,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([h9,b0,t7,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0i,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([k5,b0,a0,d3,c0,c9,c7,c8],0x100000000000001f000000000000000),
([a09,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000000020000),
([h9,b0,s1,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0c,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000000020000),
([e9,b0,a0,c5,c0,A3,c7,c8],0x10000000000000000000000000000),
([e9,b0,a0,c5,c0,F4,c7,c8],0x1001e100000000000000000000000000),
([e9,b0,a0,c5,c0,m6,c7,c8],0x100000000000000000000000001bd000),
([a03,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j5,b0,a0,c0,u8,c6,c7,c8],0x10000000000000000000000000000),
([i0,b0,a0,c0,c9,c6,c7,c8],0x10000004970000000000000000000000),
([i0,b0,a0,c0,c6,c7,e0,c8],0x10000000000000000000000000000),
([i0,b0,a0,c0,c6,c7,c8,e6],0x10000000000000000000000000000),
([i0,b0,a0,c0,c6,c7,c8,d7],0x10000000000000000000000000000),
([u6,b0,a0,c0,c9,c6,c7,c8],0x10000000000000000000000000000),
([b0,d0,c5,c0,c6,i5,c8],0x10001cc0001cc00019c000000000000),
([b0,d0,c5,c0,c6,d5,c8],0x100000000019c000000000000),
([f3,b0,a0,c5,c0,j2,c7,c8],0x10000000000000000000000000000),
([a0,d0,c5,c0,c6,c7,i4],0x1001cb000019d0001cb000000000000),
([a0,d0,c5,c0,c6,c7,d6],0x100000019d000000000000000),
([f4,b0,a0,c5,c0,j7,c7,c8],0x10000000000000000000000000000),
([X4,b0,a0,c5,c0,c6,c7,c8],0x101ca000000000000000000000000000),
([f3,a0,c5,c0,c6,c7,d2,e6],0x10000000000000000000000000000),
([f3,a0,c5,c0,c6,c7,d2,d7],0x10000000000000000000000000000),
([f4,b0,c5,c0,c6,d1,e0,c8],0x10000000000000000000000000000),
([f4,b0,c5,c0,c6,d1,c8,d7],0x10000000000000000000000000000),
([f3,a0,c5,d4,c9,c6,c7,c8],0x10000000000000000000000000000),
([f4,b0,d3,c0,c9,c6,c7,c8],0x10000000000000000000000000000),
([a0l,b0,a0,c5,c0,c6,i5,c8],0x1000000000000000000000019f000000),
([l8,b0,a0,c5,c0,c6,c8,d7],0x10000000000000000000000000000),
([b0,a0b,a0,c5,c0,c6,c7,i4],0x10000000000000000019800000000000),
([b0,l6,a0,c5,c0,c6,c7,d7],0x10000000000000000000000000000),
([b0,a0,G7,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,Z9,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,u7,c0,c6,c7,i4],0x10000000000000000000000000000),
([b0,a0,c5,G9,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,H4,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,H0,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,H5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,i4],0x10000000019800000000000000000000),
([b0,a0,c5,c0,a01,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,u8,c6,i5,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,G8,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,H1,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,H2,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,i5,c8],0x1000019f000000000000000000000000),
([b0,a0,c5,c0,c9,c6,c7,B4],0x10000001ef0000000000000000000000),
([b0,a0,c5,c0,c9,c6,c7,d6],0x10000005a5e0000000000000000000000),
([b0,a0,c5,c0,c9,c6,B6,c8],0x10000001f90000000000000000000000),
([b0,a0,c5,c0,c9,c6,d5,c8],0x1000000595d0000000000000000000000),
([b0,a0,c5,c0,G6,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,u7,c0,c9,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,u8,c9,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,A6,i4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0t,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d5,d6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0e,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,H3,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,f7,i4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,w7,c8],0x100000200000000000000000000000),
([b0,a0,c5,c0,c6,c7,e0,d6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,i5,c8,A8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,i5,c8,f9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,d6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,e6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d1,d2,d7],0x1000001ed01ec0000000000000000000000),
([b0,a0,c5,A3,c9,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,m6,c9,c6,c7,c8],0x100000018e0000000000000000000000),
([b0,a0,w2,c0,c9,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,k4,c0,c9,c6,c7,c8],0x10000003d0000000000000000000000),
([b0,a0,d3,d4,c9,c6,c7,c8],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([l0,k9,b0,a0,c5,c0,c6],0x1000000000000000000000),
([B5,k5,b0,a0,c5,c0,c7],0x1000000000000000000000),
([B3,k5,b0,a0,c5,c0,c8],0x1000000000000000000000),
([a0y,i3,b0,a0,c5,c7,c8],0x1000000000000000000000),
([j6,e9,b0,s1,c5,c7,c8],0x1000000000000000000000),
([f2,j5,q3,a0,c0,c7,c8],0x1000000000000000000000),
([e9,f3,m5,c5,c0,c7,c8],0x1000000000000000000000),
([a0w,i0,b0,a0,c0,c7,c8],0x1000000000000000000000),
([f2,f4,m5,c5,c0,c7,c8],0x1000000000000000000000),
([f2,f4,b0,c5,c0,i5,c8],0x1000000000000000000000),
([e9,f3,a0,c5,c0,c7,i4],0x1000000000000000000000),
([i3,b0,a0,c5,a0x,c7,c8],0x1000000000000000000000),
([l0,b0,a0,c5,c0,c6,i5],0x1000000000000000000000),
([k9,b0,a0,c5,c0,c6,i4],0x1000000000000000000000),
([k5,b0,a0,c5,c0,c7,B4],0x1000000000000000000000),
([k5,b0,a0,c5,c0,B6,c8],0x1000000000000000000000),
([g9,b0,a0,c5,u9,c7,i4],0x100000000000000001ba00000),
([f3,m5,c5,c0,j2,c7,c8],0x1000000000000000000000),
([h9,b0,a0,c0,v0,i5,c8],0x1000000000000000001bb0000),
([i0,b0,a0,c0,a0v,c7,c8],0x1000000000000000000000),
([f2,b0,d0,c5,c0,i5,c8],0x1000000000000000000000),
([f4,m5,c5,c0,j7,c7,c8],0x1000000000000000000000),
([e9,a0,d0,c5,c0,c7,i4],0x1000000000000000000000),
([f4,b0,c5,c0,w8,i5,c8],0x1000000000000000000000),
([f3,a0,c5,c0,w6,c7,i4],0x1000000000000000000000),
([j3,d0,c5,c0,c6,i5,c8],0x1000000000000000000000),
([j4,d0,c5,c0,c6,c7,i4],0x1000000000000000000000),
([g9,d0,c5,c0,c6,i5,c8],0x1000000000000000000000),
([h9,d0,c5,c0,c6,c7,i4],0x1000000000000000000000),
([b0,a0,c5,c0,c6,i5,i4],0x1000000000000000000000),
([b0,t7,c5,c0,c6,i5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,i5,a0A],0x1000000000000000000000),
([t8,a0,c5,c0,c6,c7,i4],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0z,i4],0x1000000000000000000000),
([b0,a0,c5,c0,c6,w7,d7],0x100018f000000000000000000),
([b0,s1,c5,c0,c6,i5,c8],0x1000000000000000000000),
([q3,a0,c5,c0,c6,c7,i4],0x1000000000000000000000),
([b0,d0,c5,c0,w8,i5,c8],0x1000000000000000000000),
([a0,d0,c5,c0,w6,c7,i4],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([d0,c5,c0,c6,i5,i4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D4 : List StD := []
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := by intro s h; cases h
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
theorem b10_C6x1:lv true b10_T b10_t 5 b10_D5 b10_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  · exact b10_C6x1
  ))
theorem b10_C7x0:lv true b10_T b10_t 6 b10_D6 b10_D7 0:=lF (by decide +kernel)
theorem b10_C7x1:lv true b10_T b10_t 6 b10_D6 b10_D7 1:=lF (by decide +kernel)
theorem b10_C7x2:lv true b10_T b10_t 6 b10_D6 b10_D7 2:=lF (by decide +kernel)
theorem b10_C7x3:lv true b10_T b10_t 6 b10_D6 b10_D7 3:=lF (by decide +kernel)
theorem b10_C7x4:lv true b10_T b10_t 6 b10_D6 b10_D7 4:=lF (by decide +kernel)
theorem b10_C7x5:lv true b10_T b10_t 6 b10_D6 b10_D7 5:=lF (by decide +kernel)
theorem b10_C7x6:lv true b10_T b10_t 6 b10_D6 b10_D7 6:=lF (by decide +kernel)
theorem b10_C7x7:lv true b10_T b10_t 6 b10_D6 b10_D7 7:=lF (by decide +kernel)
theorem b10_C7x8:lv true b10_T b10_t 6 b10_D6 b10_D7 8:=lF (by decide +kernel)
theorem b10_C7x9:lv true b10_T b10_t 6 b10_D6 b10_D7 9:=lF (by decide +kernel)
theorem b10_C7x10:lv true b10_T b10_t 6 b10_D6 b10_D7 10:=lF (by decide +kernel)
theorem b10_C7x11:lv true b10_T b10_t 6 b10_D6 b10_D7 11:=lF (by decide +kernel)
theorem b10_C7x12:lv true b10_T b10_t 6 b10_D6 b10_D7 12:=lF (by decide +kernel)
theorem b10_C7x13:lv true b10_T b10_t 6 b10_D6 b10_D7 13:=lF (by decide +kernel)
theorem b10_C7x14:lv true b10_T b10_t 6 b10_D6 b10_D7 14:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 24 b10_D7 15 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  · exact b10_C7x1
  · exact b10_C7x2
  · exact b10_C7x3
  · exact b10_C7x4
  · exact b10_C7x5
  · exact b10_C7x6
  · exact b10_C7x7
  · exact b10_C7x8
  · exact b10_C7x9
  · exact b10_C7x10
  · exact b10_C7x11
  · exact b10_C7x12
  · exact b10_C7x13
  · exact b10_C7x14
  ))
theorem b10_C8x0:lv true b10_T b10_t 7 b10_D7 b10_D8 0:=lF (by decide +kernel)
theorem b10_C8x1:lv true b10_T b10_t 7 b10_D7 b10_D8 1:=lF (by decide +kernel)
theorem b10_C8x2:lv true b10_T b10_t 7 b10_D7 b10_D8 2:=lF (by decide +kernel)
theorem b10_C8x3:lv true b10_T b10_t 7 b10_D7 b10_D8 3:=lF (by decide +kernel)
theorem b10_C8x4:lv true b10_T b10_t 7 b10_D7 b10_D8 4:=lF (by decide +kernel)
theorem b10_C8x5:lv true b10_T b10_t 7 b10_D7 b10_D8 5:=lF (by decide +kernel)
theorem b10_C8x6:lv true b10_T b10_t 7 b10_D7 b10_D8 6:=lF (by decide +kernel)
theorem b10_C8x7:lv true b10_T b10_t 7 b10_D7 b10_D8 7:=lF (by decide +kernel)
theorem b10_C8x8:lv true b10_T b10_t 7 b10_D7 b10_D8 8:=lF (by decide +kernel)
theorem b10_C8x9:lv true b10_T b10_t 7 b10_D7 b10_D8 9:=lF (by decide +kernel)
theorem b10_C8x10:lv true b10_T b10_t 7 b10_D7 b10_D8 10:=lF (by decide +kernel)
theorem b10_C8x11:lv true b10_T b10_t 7 b10_D7 b10_D8 11:=lF (by decide +kernel)
theorem b10_C8x12:lv true b10_T b10_t 7 b10_D7 b10_D8 12:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 24 b10_D8 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  · exact b10_C8x1
  · exact b10_C8x2
  · exact b10_C8x3
  · exact b10_C8x4
  · exact b10_C8x5
  · exact b10_C8x6
  · exact b10_C8x7
  · exact b10_C8x8
  · exact b10_C8x9
  · exact b10_C8x10
  · exact b10_C8x11
  · exact b10_C8x12
  ))
theorem b10_C9x0:lv true b10_T b10_t 8 b10_D8 b10_D9 0:=lF (by decide +kernel)
theorem b10_C9x1:lv true b10_T b10_t 8 b10_D8 b10_D9 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I9 : LevelN true b10_T 9 b10_D9 := levelStep b10_B b10_W b10_I8 (chunks 24 b10_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C9x0
  · exact b10_C9x1
  ))
theorem b10_C10x0:lv true b10_T b10_t 9 b10_D9 b10_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I10 : LevelN true b10_T 10 b10_D10 := levelStep b10_B b10_W b10_I9 (chunks 24 b10_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C10x0
  ))
theorem b10_L : LowN true b10_R b10_T 11 := lowSearch b10_B b10_I10 (by decide +kernel)
def b11_T : Nat := 0xfffffeeefff80000fffffeeefff80000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,16,20),(3,16,24),(4,3,19),(5,1,33)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) b11_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x1111111111111111,6,[2, 3, 5, 4]) := mkSlice (w:=0) b11_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0xf000f000f000f,6,[0, 1, 4, 5]) := mkSlice (w:=0) b11_B b5_B (lower_down b5_L) (by decide +kernel)
def b11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]),(0x1111111111111111,6,[2, 3, 5, 4]),(0xf000f000f000f,6,[0, 1, 4, 5])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(1,[(0,2,3)]),(2,[(0,2,3)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(1,1,3)]),(1,[(1,1,2)]),(0,[(0,0,4)]),(1,[(0,1,2)]),(1,[(0,0,3)]),(0,[(0,1,4)]),(1,[(0,1,3)]),(2,[(0,1,3)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[],[(34,17,36,19,15,33),(19,36,17,34,15,20),(33,18,36,19,15,34),(34,17,36,19,18,33),(44,17,40,20,36,24),(19,36,18,33,15,20),(33,18,36,19,17,34),(19,36,18,33,17,34),(19,40,17,34,18,44),(19,36,17,34,18,44),(19,40,18,33,17,34),(19,40,17,34,15,24),(19,40,18,33,17,44),(44,18,40,20,36,24),(19,36,18,33,17,44),(19,40,18,33,15,24)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(16,0),(0,5),(0,18),(0,19),(0,9)],0x222000ff80000000222000ff80000000000000000000000000000000000000888002efff800000888002efff80000000000000000000000000000000000000444000efff800000444000efff80000000000000000000000000000000000000000222000f800000000222000f8000000000000000000000000000000000000000001100000ffff0000011000000000000000000000000000000000000000000007feee000000000007feee000000000000000000000000000000000000000001110006fff8000001110006fff80000000000000000000000000000000000000001100007f800000001100007f80000000000000000000000000000000000000000100000780000000010000078000000000000000000000000000000000000000004440018000000000444001800000000000000000000000000000000000000000222000800000000022200080000))
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [414,0,1,415,416,417,418,2,3,4,5,6,447]
def b11_P : List Nat := [419,420,9,424,8,421,422,423,11,426,12,428,14,15,427,7,10,425,13,429]
noncomputable def b11_D9 : List StD := ([
([b0,a0,c5,c0,c6,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D8 : List StD := ([
([b0,a0,c5,e5,c0,c6,c7],0x1000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7],0x102000100000000000000000),
([b0,a0,c5,c0,d4,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7],0x102010000000000000000000),
([b0,a0,c5,c0,t9,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,m0,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,n9,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,j2,c7],0x10000000000028000000000028),
([b0,a0,c5,c0,c6,j7,c7],0x1000000000005000005000005),
([b0,a0,c5,c0,c6,c7,f7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1],0x100000100010000000000000),
([b0,a0,c5,c0,c6,c7,e8],0x10060600000000101000000000),
([b0,a0,c5,c0,c6,c7,e0],0x1000600000000101030000030003),
([b0,a0,c5,c0,c6,c7,n6],0x10000060006000000202000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([b0,a0,c5,c6,s4,c7],0x1000000000000000),
([b0,a0,c0,c6,s3,c7],0x1000000000000000),
([b0,c5,c0,c6,r0,c7],0x1000000000000000),
([a0,c5,c0,c6,s2,c7],0x1000000000000000),
([b0,a0,c5,a0B,c0,c6,c7],0x1000000000000000000000),
([b0,a0,c5,q9,c0,c6,c7],0x100000000290000000000000),
([b0,a0,c5,E6,c0,c6,c7],0x100001f00000001b0000000001b01b),
([b0,a0,c5,H6,c0,c6,c7],0x1000000002b0000000000000),
([b0,a0,c5,c0,a0D,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,a0F,c6,c7],0x100000000000001900000000),
([b0,a0,c5,c0,a0K,c6,c7],0x1001f0000000001d000000001d001d),
([b0,a0,c5,c0,a0M,c6,c7],0x10000101e01900001e000001e00019000),
([b0,a0,c5,c0,a0I,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,g0,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,a0R,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,a0U,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0G,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,s2,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0N,c7],0x1000001000000000101000000),
([b0,a0,c5,c0,c6,r0,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0P,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,s3,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0C,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0J,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0S,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,s4,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a0E,c7],0x100004000000005000000000),
([b0,a0,c5,c0,c6,a0L,c7],0x1010004000000000000050000),
([b0,a0,c5,c0,c6,c7,w9],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,k6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,m9],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,l7],0x1000000000000300000003003),
([b0,a0,c5,B8,c6,c7,n6],0x1000000000000000000000),
([b0,a0,x3,c0,c6,c7,n6],0x1000000000000000000000),
([b0,x2,c5,c0,c6,c7,n6],0x1000000000000000000000),
([B7,a0,c5,c0,c6,c7,n6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0H],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0O],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0Q],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a0T],0x1000000000000000000000),
([b0,a0,c5,c0,c6,e8,n6],0x100000000000002002000000),
([b0,a0,c5,c0,c6,e0,n6],0x100000000000002020000000),
([b0,a0,c5,c0,m0,c7,n6],0x1000000000000000000000),
([b0,a0,c5,c0,n9,c7,n6],0x10000020002000000202000000),
([b0,a0,c5,d4,c6,c7,e0],0x1000000400000300030000180003),
([b0,a0,c5,e7,c6,c7,e0],0x100020301040000030301c0000003003),
([b0,a0,c5,t9,c6,s4,c7],0x1000000000000000000000),
([b0,a0,c5,c6,j7,c7,e0],0x100000000000004000004000),
([b0,a0,e5,c0,c6,c7,e8],0x10000000000000000007000),
([b0,a0,d3,c0,c6,c7,e8],0x1000200000000001a00000000),
([b0,a0,c0,t9,c6,s3,c7],0x1000000000000000000000),
([b0,a0,c0,c6,j2,c7,e8],0x1000000000000000000000),
([b0,c5,d3,c0,c6,n9,c7],0x101020000000001a0000000000),
([b0,c5,c0,e7,c6,n9,c7],0x10102000001c00000000000000),
([b0,c5,c0,t9,c6,r0,c7],0x1000000000000000000000),
([b0,c5,c0,c6,n9,c7,d1],0x1000000000000000000000),
([a0,c5,e5,c0,c6,m0,c7],0x10000000000070000000000),
([a0,c5,c0,d4,c6,m0,c7],0x100000001800000000000000),
([a0,c5,c0,t9,c6,s2,c7],0x1000000000000000000000),
([a0,c5,c0,c6,m0,c7,f7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,m0,c7,e8],0x1002a000000000000000000000000070),
([b0,a0,c5,c0,c6,m0,c7,e0],0x10000000004000000000000000001800),
([b0,a0,c5,c0,c6,n9,c7,e8],0x1002c000200000000000000001a0000000),
([b0,a0,c5,c0,c6,n9,c7,e0],0x1001000200004000000000001c00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([b0,x2,c5,B8,c6,c7],0x1000000000000000),
([b0,x2,x3,c0,c6,c7],0x1000000000000000),
([B7,a0,c5,B8,c6,c7],0x1000000000000000),
([B7,a0,x3,c0,c6,c7],0x1000000000000000),
([b0,a0,c5,c6,s4,c7],0x1000000000000000),
([b0,a0,c5,c6,a1a,c7],0x1000000000000000),
([b0,a0,c5,c6,a0X,c7],0x1000000000000000),
([b0,a0,c5,c6,a17,c7],0x10000000000100000),
([b0,a0,c0,c6,s3,c7],0x1000000000000000),
([b0,a0,c0,c6,a1d,c7],0x1000000000000000),
([b0,a0,c0,c6,a0W,c7],0x1000000000000000),
([b0,a0,c0,c6,a0Z,c7],0x1000000000000000),
([b0,a0,c6,s3,s4,c7],0x1000000000000000),
([b0,c5,c0,c6,r0,c7],0x1000000000000000),
([b0,c5,c0,c6,a19,c7],0x1000000000000000),
([b0,c5,c0,c6,a1c,c7],0x1000000000000000),
([b0,c5,c0,c6,a0V,c7],0x1000000000000000),
([b0,c5,c6,r0,s4,c7],0x1000000000000000),
([b0,c0,c6,r0,s3,c7],0x1000000000000000),
([a0,c5,c0,c6,s2,c7],0x1000000000000000),
([a0,c5,c0,c6,a18,c7],0x1000000000000000),
([a0,c5,c0,c6,a1b,c7],0x1000000000000000),
([a0,c5,c0,c6,a0Y,c7],0x100000000000000101),
([a0,c5,c6,s2,s4,c7],0x1000000000000000),
([a0,c0,c6,s2,s3,c7],0x1000000000000000),
([c5,c0,c6,s2,r0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
theorem b11_C6x0:lv false b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
theorem b11_C6x1:lv false b11_T b11_t 5 b11_D5 b11_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  · exact b11_C6x1
  ))
theorem b11_C7x0:lv false b11_T b11_t 6 b11_D6 b11_D7 0:=lF (by decide +kernel)
theorem b11_C7x1:lv false b11_T b11_t 6 b11_D6 b11_D7 1:=lF (by decide +kernel)
theorem b11_C7x2:lv false b11_T b11_t 6 b11_D6 b11_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  ))
theorem b11_C8x0:lv false b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_C9x0:lv false b11_T b11_t 8 b11_D8 b11_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN false b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 24 b11_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  ))
theorem b11_L : LowN false b11_R b11_T 10 := lowSearch b11_B b11_I9 (by decide +kernel)
def b12_T : Nat := 0xfffafcf8ffc00000fffafcf8ffc00000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,34,35),(1,20,22),(2,18,22),(3,16,24),(4,6,22),(5,3,35)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0xcccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 5, 3, 4]) := mkSlice (w:=0) b12_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0xff00ff00ff00ff,7,[0, 1, 4, 2, 5]) := mkSlice (w:=0) b12_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0xffff0000ffff0000,5,[0, 1, 2, 5, 3]) := mkSlice (w:=16) b12_B b2_B (lower_down b2_L) (by decide +kernel)
def b12_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,5,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f,5,[0, 1, 5, 3, 4]),(0xff00ff00ff00ff,7,[0, 1, 4, 2, 5]),(0xffff0000ffff0000,5,[0, 1, 2, 5, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(5,[]),(4,[]),(0,[]),(1,[]),(1,[(1,0,1)]),(1,[(1,1,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(1,[(0,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(4,[(1,2,3)]),(1,[(0,1,4)]),(0,[(0,1,4)]),(4,[(0,3,4)]),(1,[(1,1,4)]),(1,[(1,3,4)]),(0,[(1,3,4)]),(4,[(1,2,4)]),(0,[(0,0,1),(1,2,5)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,3),(1,4,5)]),(0,[(0,1,4),(1,0,5)]),(1,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(1,3,5)]),(4,[(0,3,4),(1,2,5)]),(0,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(0,[(1,3,4),(0,1,5)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[],[(22,41,50,36,15,24),(42,19,50,24,15,35),(49,15,41,22,19,36),(36,19,41,22,15,49),(22,41,21,35,50,36)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(14,0),(0,9),(28,0),(17,0),(0,21),(0,30)],0xc00afcf8c0000000c00afcf8c00000000000000000000000000000000000000060e004f8ffc0000060e004f8ffc0000000000000000000000000000000000000000103000001fff500010300000000000000000000000000000000000000000000040000003fafcf0004000000000000000000000000000000000000000000000a020c007fc000000a020c007fc00000000000000000000000000000000000000004030000003ffe000403000000000000000000000000000000000000000000003afcf800000000003afcf8000000000000000000000000000000000000000003020038ffc0000003020038ffc0000000000000000000000000000000000000050204003fc00000050204003fc00000000000000000000000000000000000000050307003c000000050307003c000000000000000000000000000000000000000100c1800c0000000100c1800c0000000000000000000000000000000000000000a040800400000000a040800400000))
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,1,2,414,415,3,4,5,416,6,417,7,447]
def b12_P : List Nat := [20,23,24,25,26,27,28,29,30,31,32,8,9,10,11,12,13,418,14,15,16,17,18,19,21,22]
noncomputable def b12_D8 : List StD := ([
([b0,a0,c5,c0,c6,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D7 : List StD := ([
([b0,j1,a0,c5,c0,c6,c7],0x100000000000000001c00000),
([b0,E0,a0,c5,c0,c6,c7],0x100000000000000001e00000),
([b0,a1e,a0,c5,c0,c6,c7],0x1000000000000000000000),
([b0,a0,y4,c5,c0,c6,c7],0x100000002a000000000290028000),
([b0,a0,a1f,c5,c0,c6,c7],0x10000002f00000000002e002d000),
([b0,a0,c5,d3,c0,c6,c7],0x100000000000000001d00000),
([b0,a0,c5,c0,t9,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,n9,c7],0x100000000000000001f00000),
([b0,a0,c5,c0,c6,j2,c7],0x100000000002c0000002b00000),
([b0,a0,c5,c0,c6,c7,d1],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,e8],0x100000000000000000000380),
([b0,a0,c5,c0,c6,c7,n6],0x1000003a00000000000039001010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D6 : List StD := ([
([b0,a0,a1i,c0,c6,c7],0x1000000000000000),
([b0,a1m,c5,c0,c6,c7],0x1000000000000000),
([b0,a0,x3,c0,c6,c7],0x1000000000001b001a00),
([b0,x2,c5,c0,c6,c7],0x100000000000190000),
([b0,a0,c5,c0,a1h,c7],0x1000000000000000),
([b0,a0,c5,c0,a1l,c7],0x10000001800000700600),
([b0,a0,c5,r5,c6,c7],0x10000000000020000),
([b0,a0,c5,a1k,c6,c7],0x1000000000000000),
([b0,c5,a1j,c0,c6,c7],0x10000000000050000),
([b0,c5,c0,c6,r0,c7],0x1000000000000000),
([b0,a0,c5,H6,c0,c6,c7],0x10000000000000000300000),
([b0,a0,c5,c0,c6,c7,a1g],0x10000000000000000040000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D5 : List StD := []
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := by intro s h; cases h
theorem b12_C6x0:lv false b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_C7x0:lv false b12_T b12_t 6 b12_D6 b12_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN false b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 24 b12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  ))
theorem b12_C8x0:lv false b12_T b12_t 7 b12_D7 b12_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN false b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 24 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
theorem b12_L : LowN false b12_R b12_T 9 := lowSearch b12_B b12_I8 (by decide +kernel)
def b13_T : Nat := 0xeeeeeee0eeeceee0eeeaeee0eca8eca0
def b13_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19),(5,6,38),(6,6,70)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0xffff0000ffff0000ffff0000ffff,8,[5, 6, 0, 1, 3, 2]) := mkSlice (w:=0) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0xffff0000ffff0000ffff0000ffff0000,10,[2, 5, 3, 6, 1, 0]) := mkSlice (w:=16) b13_B b11_B b11_L (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xffffffff00000000ffffffff,9,[4, 6, 3, 2, 0, 1]) := mkSlice (w:=0) b13_B b12_B b12_L (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0xffffffffffffffff,9,[4, 5, 2, 3, 1, 0]) := mkSlice (w:=0) b13_B b12_B b12_L (by decide +kernel)
theorem b13_S4 : SliceN false b13_R b13_T (0x44444444444444444444444444444444,5,[4, 5, 2, 6, 3]) := mkSlice (w:=2) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S5 : SliceN false b13_R b13_T (0x22222222222222222222222222222222,5,[4, 6, 3, 5, 2]) := mkSlice (w:=1) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S6 : SliceN false b13_R b13_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[6, 1, 5, 4, 3]) := mkSlice (w:=1) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S7 : SliceN false b13_R b13_T (0x550055005500550055005500550055,5,[4, 5, 2, 6, 1]) := mkSlice (w:=0) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S8 : SliceN false b13_R b13_T (0xaaaaaaaa00000000aaaaaaaa,5,[4, 6, 3, 1, 2]) := mkSlice (w:=1) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S9 : SliceN false b13_R b13_T (0x3030303030303030303030303030303,5,[4, 6, 3, 5, 0]) := mkSlice (w:=0) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S10 : SliceN false b13_R b13_T (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 4, 2]) := mkSlice (w:=2) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S11 : SliceN false b13_R b13_T (0xcccccccccccccccc,5,[4, 5, 2, 0, 3]) := mkSlice (w:=2) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S12 : SliceN false b13_R b13_T (0xf000f000f000f000f000f000f000f,5,[5, 6, 1, 0, 4]) := mkSlice (w:=0) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S13 : SliceN false b13_R b13_T (0xf0f00000f0f00000f0f00000f0f0000,7,[3, 6, 5, 0, 1]) := mkSlice (w:=16) b13_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b13_S14 : SliceN false b13_R b13_T (0xf0f0f0f000000000f0f0f0f,7,[4, 0, 6, 3, 1]) := mkSlice (w:=0) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S15 : SliceN false b13_R b13_T (0xf0f0f0f000000000f0f0f0f00000000,5,[6, 1, 4, 0, 3]) := mkSlice (w:=32) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S16 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f,5,[4, 5, 0, 3, 1]) := mkSlice (w:=0) b13_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b13_S17 : SliceN false b13_R b13_T (0xf0f0f0f0f0f0f0f0000000000000000,5,[5, 0, 4, 1, 3]) := mkSlice (w:=64) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S18 : SliceN false b13_R b13_T (0xff000000ff000000ff000000ff0000,7,[2, 5, 6, 1, 0]) := mkSlice (w:=16) b13_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b13_S19 : SliceN false b13_R b13_T (0xff00ff0000000000ff00ff,5,[4, 6, 1, 2, 0]) := mkSlice (w:=0) b13_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b13_S20 : SliceN false b13_R b13_T (0xff00ff0000000000ff00ff00000000,5,[6, 1, 4, 0, 2]) := mkSlice (w:=32) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S21 : SliceN false b13_R b13_T (0xff00ff00ff00ff,7,[4, 1, 5, 2, 0]) := mkSlice (w:=0) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S22 : SliceN false b13_R b13_T (0xff00ff00ff00ff0000000000000000,5,[5, 0, 4, 1, 2]) := mkSlice (w:=64) b13_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b13_S23 : SliceN false b13_R b13_T (0xffff000000000000ffff,7,[6, 0, 1, 3, 2]) := mkSlice (w:=0) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S24 : SliceN false b13_R b13_T (0xffff000000000000ffff0000,7,[3, 6, 2, 0, 1]) := mkSlice (w:=16) b13_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b13_S25 : SliceN false b13_R b13_T (0xffff0000ffff,7,[5, 0, 1, 3, 2]) := mkSlice (w:=0) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S26 : SliceN false b13_R b13_T (0xffff0000ffff0000,7,[2, 5, 3, 1, 0]) := mkSlice (w:=16) b13_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b13_S27 : SliceN false b13_R b13_T (0xffffffff0000000000000000,5,[4, 2, 3, 0, 1]) := mkSlice (w:=64) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S28 : SliceN false b13_R b13_T (0xffffffff00000000,5,[4, 2, 3, 1, 0]) := mkSlice (w:=32) b13_B b3_B (lower_down b3_L) (by decide +kernel)
def b13_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[5, 6, 0, 1, 3, 2]),(0xffff0000ffff0000ffff0000ffff0000,10,[2, 5, 3, 6, 1, 0]),(0xffffffff00000000ffffffff,9,[4, 6, 3, 2, 0, 1]),(0xffffffffffffffff,9,[4, 5, 2, 3, 1, 0]),(0x44444444444444444444444444444444,5,[4, 5, 2, 6, 3]),(0x22222222222222222222222222222222,5,[4, 6, 3, 5, 2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[6, 1, 5, 4, 3]),(0x550055005500550055005500550055,5,[4, 5, 2, 6, 1]),(0xaaaaaaaa00000000aaaaaaaa,5,[4, 6, 3, 1, 2]),(0x3030303030303030303030303030303,5,[4, 6, 3, 5, 0]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 4, 2]),(0xcccccccccccccccc,5,[4, 5, 2, 0, 3]),(0xf000f000f000f000f000f000f000f,5,[5, 6, 1, 0, 4]),(0xf0f00000f0f00000f0f00000f0f0000,7,[3, 6, 5, 0, 1]),(0xf0f0f0f000000000f0f0f0f,7,[4, 0, 6, 3, 1]),(0xf0f0f0f000000000f0f0f0f00000000,5,[6, 1, 4, 0, 3]),(0xf0f0f0f0f0f0f0f,5,[4, 5, 0, 3, 1]),(0xf0f0f0f0f0f0f0f0000000000000000,5,[5, 0, 4, 1, 3]),(0xff000000ff000000ff000000ff0000,7,[2, 5, 6, 1, 0]),(0xff00ff0000000000ff00ff,5,[4, 6, 1, 2, 0]),(0xff00ff0000000000ff00ff00000000,5,[6, 1, 4, 0, 2]),(0xff00ff00ff00ff,7,[4, 1, 5, 2, 0]),(0xff00ff00ff00ff0000000000000000,5,[5, 0, 4, 1, 2]),(0xffff000000000000ffff,7,[6, 0, 1, 3, 2]),(0xffff000000000000ffff0000,7,[3, 6, 2, 0, 1]),(0xffff0000ffff,7,[5, 0, 1, 3, 2]),(0xffff0000ffff0000,7,[2, 5, 3, 1, 0]),(0xffffffff0000000000000000,5,[4, 2, 3, 0, 1]),(0xffffffff00000000,5,[4, 2, 3, 1, 0])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,b13_S5,b13_S6,b13_S7,b13_S8,b13_S9,b13_S10,b13_S11,b13_S12,b13_S13,b13_S14,b13_S15,b13_S16,b13_S17,b13_S18,b13_S19,b13_S20,b13_S21,b13_S22,b13_S23,b13_S24,b13_S25,b13_S26,b13_S27,b13_S28,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(6,[]),(10,[]),(7,[]),(9,[]),(14,[]),(21,[]),(17,[]),(15,[]),(1,[]),(2,[]),(3,[]),(1,[(0,4,5)]),(2,[(0,4,5)]),(3,[(0,4,5)]),(1,[(1,4,5)]),(2,[(1,4,5)]),(3,[(1,4,5)]),(13,[]),(3,[(0,2,5)]),(1,[(1,0,5)]),(3,[(1,2,5)]),(18,[]),(2,[(0,2,4)]),(1,[(1,2,5)]),(2,[(1,2,4)]),(1,[(1,1,5)]),(3,[(1,1,5)]),(1,[(1,3,5)]),(2,[(1,1,4)]),(3,[(0,2,4)]),(1,[(1,0,4)]),(3,[(1,2,4)]),(2,[(0,2,5)]),(1,[(1,2,4)]),(2,[(1,2,5)]),(1,[(1,1,4)]),(3,[(1,1,4)]),(1,[(1,3,4)]),(2,[(1,1,5)]),(1,[(1,0,2)]),(23,[]),(3,[(1,1,2)]),(1,[(1,0,1)]),(25,[]),(1,[(1,0,3)]),(1,[(1,1,2)]),(2,[(1,1,2)]),(1,[(1,2,3)]),(24,[]),(1,[(1,1,3)]),(1,[(0,4,5),(1,0,6)]),(14,[(0,1,4)]),(1,[(0,4,5),(1,2,6)]),(2,[(0,4,5),(1,2,6)]),(1,[(0,4,5),(1,1,6)]),(3,[(0,4,5),(1,1,6)]),(1,[(0,4,5),(1,3,6)]),(2,[(0,4,5),(1,1,6)]),(1,[(0,4,5),(1,2,5)]),(1,[(0,4,5),(1,1,5)]),(1,[(0,4,5),(1,3,5)]),(1,[(0,4,5),(1,0,1)]),(14,[(1,1,4)]),(0,[(0,2,5)]),(13,[(1,3,4)]),(8,[]),(18,[(1,0,4)]),(0,[(1,2,3)]),(1,[(1,4,5),(1,0,5)]),(12,[]),(1,[(1,4,5),(1,2,5)]),(23,[(1,1,2)]),(20,[]),(1,[(1,4,5),(1,1,5)]),(25,[(1,1,2)]),(1,[(1,4,5),(1,3,5)]),(11,[]),(1,[(1,4,5),(1,0,4)]),(1,[(1,4,5),(1,1,4)]),(1,[(1,4,5),(0,0,6)]),(3,[(1,4,5),(0,2,6)]),(1,[(1,4,5),(1,0,6)]),(1,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,2,6)]),(1,[(1,4,5),(1,2,6)]),(3,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(1,1,6)]),(26,[]),(2,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,3,6)]),(1,[(1,4,5),(1,3,6)]),(1,[(1,4,5),(1,0,2)]),(1,[(1,4,5),(1,0,1)]),(1,[(1,4,5),(1,0,3)]),(3,[(0,2,5),(1,4,6)]),(21,[(0,3,4)]),(3,[(0,2,5),(1,3,6)]),(3,[(0,2,5),(1,1,6)]),(16,[]),(14,[(1,1,3)]),(14,[(1,1,2)]),(13,[(1,1,3)]),(14,[(1,3,4)]),(13,[(1,0,4)]),(14,[(1,2,4)]),(13,[(1,1,4)]),(14,[(1,2,3)]),(22,[]),(0,[(1,2,4)]),(1,[(1,0,5),(1,2,5)]),(1,[(1,0,5),(1,1,5)]),(1,[(1,0,5),(1,3,5)]),(1,[(1,0,5),(1,0,4)]),(1,[(1,0,5),(0,4,6)]),(1,[(1,0,5),(1,1,4)]),(19,[]),(1,[(1,0,5),(1,2,6)]),(3,[(1,2,5),(0,1,6)]),(1,[(1,0,5),(0,1,6)]),(1,[(1,0,5),(1,1,6)]),(1,[(1,0,5),(1,3,6)]),(1,[(1,0,5),(1,1,2)]),(21,[(1,3,4)]),(1,[(1,0,5),(1,1,3)]),(2,[(0,2,4),(1,5,6)]),(14,[(0,1,3)]),(21,[(1,2,4)]),(18,[(1,1,4)]),(18,[(1,0,3)]),(21,[(1,2,3)]),(1,[(1,2,5),(1,1,5)]),(13,[(1,0,3)]),(1,[(1,2,5),(1,0,4)]),(1,[(1,2,5),(1,2,4)]),(1,[(1,2,5),(0,4,6)]),(1,[(1,2,5),(1,4,6)]),(1,[(1,2,5),(1,1,4)]),(1,[(1,2,5),(1,3,4)]),(1,[(1,2,5),(1,0,2)]),(1,[(1,2,5),(1,0,6)]),(1,[(1,2,5),(1,0,1)]),(1,[(1,2,5),(1,0,3)]),(1,[(1,2,5),(1,1,2)]),(1,[(1,2,5),(1,1,6)]),(25,[(1,1,3)]),(18,[(1,2,4)]),(1,[(1,2,5),(1,3,6)]),(1,[(1,2,5),(1,1,3)]),(1,[(1,1,5),(1,3,5)]),(1,[(1,1,5),(1,0,4)]),(1,[(1,1,5),(1,2,4)]),(1,[(1,1,5),(1,1,4)]),(28,[]),(1,[(1,1,5),(0,4,6)]),(1,[(1,1,5),(1,3,4)]),(1,[(1,1,5),(1,0,2)]),(1,[(1,1,5),(1,0,1)]),(1,[(1,1,5),(1,0,3)]),(23,[(1,1,3)]),(1,[(1,1,5),(1,2,3)]),(23,[(1,0,1)]),(24,[(1,1,3)]),(1,[(1,1,5),(1,3,6)]),(1,[(1,3,5),(1,0,4)]),(1,[(1,3,5),(1,2,4)]),(1,[(1,3,5),(1,1,4)]),(1,[(1,3,5),(1,3,4)]),(27,[]),(1,[(1,3,5),(0,4,6)]),(2,[(1,1,4),(0,5,6)]),(1,[(1,3,5),(1,0,2)]),(1,[(1,3,5),(1,0,1)]),(1,[(1,3,5),(1,0,3)]),(1,[(1,3,5),(1,1,2)]),(21,[(0,0,4)]),(1,[(1,3,5),(1,1,3)]),(3,[(0,2,4),(1,5,6)]),(21,[(0,1,3)]),(1,[(1,0,4),(0,5,6)]),(1,[(1,0,4),(1,0,2)]),(1,[(1,0,4),(1,0,3)]),(1,[(1,0,4),(1,2,6)]),(23,[(1,2,4)]),(13,[(1,2,4)]),(1,[(1,0,4),(1,1,6)]),(1,[(1,0,4),(1,3,6)]),(1,[(1,0,4),(1,1,2)]),(1,[(1,0,4),(1,1,3)]),(2,[(0,2,5),(1,4,6)]),(14,[(0,3,4)]),(2,[(0,2,5),(1,3,6)]),(2,[(0,2,5),(1,1,6)]),(1,[(1,2,4),(0,5,6)]),(2,[(1,2,5),(0,4,6)]),(1,[(1,2,4),(1,0,1)]),(1,[(1,2,4),(1,1,6)]),(1,[(1,2,4),(0,3,6)]),(2,[(1,2,5),(0,1,6)]),(1,[(1,2,4),(1,3,6)]),(1,[(1,1,4),(0,5,6)]),(3,[(1,1,4),(0,5,6)]),(1,[(1,1,4),(1,0,2)]),(1,[(1,1,4),(1,0,3)]),(1,[(1,1,4),(1,1,2)]),(14,[(0,0,4)]),(1,[(1,1,4),(1,1,3)]),(1,[(1,1,4),(1,3,6)]),(1,[(1,3,4),(0,5,6)]),(1,[(1,3,4),(1,0,1)]),(1,[(1,3,4),(1,2,3)]),(1,[(1,0,2),(0,5,6)]),(1,[(1,0,2),(1,5,6)]),(1,[(1,0,2),(0,4,6)]),(1,[(1,0,2),(1,4,6)]),(23,[(1,3,4)]),(1,[(1,0,2),(1,0,1)]),(1,[(1,0,2),(1,0,3)]),(1,[(1,0,2),(1,1,2)]),(1,[(1,0,2),(1,2,3)]),(1,[(1,0,2),(1,1,6)]),(1,[(1,0,2),(1,3,6)]),(1,[(1,0,2),(1,1,3)]),(1,[(1,0,1),(1,1,2)]),(1,[(1,0,1),(1,1,3)]),(1,[(1,0,1),(1,3,6)]),(1,[(1,0,3),(0,5,6)]),(14,[(0,1,2)]),(14,[(0,2,4)]),(1,[(1,0,3),(0,4,6)]),(1,[(1,0,3),(1,2,3)]),(1,[(1,0,3),(1,1,3)]),(23,[(1,0,4)]),(1,[(1,1,2),(0,5,6)]),(21,[(0,2,4)]),(23,[(0,2,3)]),(1,[(1,1,2),(0,4,6)]),(1,[(1,1,2),(1,1,3)]),(23,[(1,0,3)]),(1,[(1,1,2),(1,3,6)]),(1,[(1,2,3),(1,1,3)]),(2,[(0,1,4)]),(3,[(0,1,5)]),(1,[(1,1,3),(0,5,6)]),(2,[(0,1,5)]),(23,[(0,0,2)]),(3,[(0,1,4)]),(1,[(1,1,3),(0,4,6)]),(1,[(0,4,5),(1,0,6),(1,1,6)]),(1,[(0,4,5),(1,0,6),(1,3,6)]),(1,[(0,4,5),(1,2,6),(1,1,6)]),(1,[(0,4,5),(1,2,6),(1,3,6)]),(1,[(0,4,5),(1,1,6),(1,3,6)]),(1,[(0,4,5),(1,1,6),(1,2,5)]),(1,[(0,4,5),(1,1,6),(0,5,7)]),(1,[(0,4,5),(1,1,6),(1,3,5)]),(13,[(0,3,4),(1,2,5)]),(14,[(0,1,4),(1,2,5)]),(1,[(0,4,5),(1,3,6),(1,2,5)]),(1,[(0,4,5),(1,3,6),(1,1,5)]),(1,[(0,4,5),(1,3,6),(1,0,1)]),(23,[(0,1,2)]),(23,[(0,1,4)]),(25,[(0,1,4)]),(1,[(1,4,5),(1,2,5),(1,0,2)]),(6,[(1,1,2)]),(1,[(1,4,5),(1,1,5),(1,1,4)]),(1,[(1,4,5),(1,3,5),(1,0,4)]),(1,[(1,4,5),(1,3,5),(1,0,3)]),(1,[(1,4,5),(1,0,4),(1,0,2)]),(1,[(1,4,5),(0,0,6),(0,2,6)]),(14,[(1,1,4),(0,3,5)]),(14,[(1,1,4),(0,0,5)]),(1,[(1,4,5),(0,0,6),(0,3,6)]),(14,[(1,1,4),(0,2,5)]),(1,[(1,4,5),(0,2,6),(0,1,6)]),(1,[(1,4,5),(0,1,6),(0,3,6)]),(13,[(1,0,1)]),(21,[(0,3,4),(1,2,5)]),(13,[(0,1,4)]),(1,[(1,0,5),(1,0,4),(0,6,7)]),(1,[(1,0,5),(1,1,4),(0,6,7)]),(1,[(1,0,5),(1,1,3),(0,6,7)]),(18,[(1,0,1)]),(1,[(1,2,5),(1,0,4),(1,0,2)]),(1,[(1,2,5),(1,2,4),(0,6,7)]),(1,[(1,2,5),(0,4,6),(1,1,7)]),(1,[(1,2,5),(0,4,6),(1,3,7)]),(1,[(1,2,5),(0,4,6),(1,0,7)]),(1,[(1,2,5),(1,1,4),(0,6,7)]),(2,[(1,2,4),(0,5,6)]),(1,[(1,2,5),(1,0,2),(1,0,1)]),(1,[(1,2,5),(1,0,2),(1,0,3)]),(1,[(1,2,5),(1,0,2),(1,1,6)]),(1,[(1,2,5),(1,0,2),(1,3,6)]),(1,[(1,2,5),(1,1,3),(0,6,7)]),(1,[(1,1,5),(1,0,4),(0,6,7)]),(1,[(1,1,5),(1,1,4),(0,5,7)]),(1,[(1,1,5),(1,1,4),(0,6,7)]),(1,[(1,1,5),(0,4,6),(1,0,1)]),(1,[(1,1,5),(1,0,2),(1,0,1)]),(1,[(1,1,5),(1,0,3),(0,6,7)]),(23,[(1,0,1),(0,4,5)]),(23,[(0,2,4)]),(1,[(1,3,5),(1,0,4),(0,6,7)]),(3,[(1,2,4),(0,5,6)]),(23,[(1,2,3)]),(1,[(1,3,5),(1,1,4),(1,1,3)]),(1,[(1,3,5),(1,1,4),(0,6,7)]),(1,[(1,3,5),(1,3,4),(0,5,7)]),(1,[(1,3,5),(1,3,4),(0,6,7)]),(1,[(1,3,5),(0,4,6),(1,1,7)]),(1,[(1,3,5),(0,4,6),(1,0,7)]),(1,[(1,3,5),(0,4,6),(1,2,7)]),(1,[(1,3,5),(1,0,2),(1,0,3)]),(1,[(1,3,5),(1,0,1),(1,1,3)]),(14,[(1,1,2),(0,0,5)]),(1,[(1,3,5),(1,1,2),(1,1,3)]),(1,[(1,3,5),(1,0,6)]),(21,[(0,0,4),(1,3,5)]),(1,[(1,3,5),(1,1,3),(0,5,7)]),(1,[(1,0,4),(0,5,6),(1,1,7)]),(1,[(1,0,4),(0,5,6),(1,3,7)]),(1,[(1,0,4),(0,5,6),(1,2,7)]),(1,[(1,0,4),(0,5,6),(1,0,2)]),(1,[(1,0,4),(1,0,2),(1,1,6)]),(1,[(1,0,4),(1,0,2),(1,1,2)]),(1,[(1,0,4),(1,2,6),(0,5,7)]),(1,[(1,0,4),(1,3,6),(0,5,7)]),(14,[(0,3,4),(1,1,5)]),(18,[(0,1,4)]),(14,[(0,3,4),(1,2,5)]),(1,[(1,2,4),(1,1,6),(0,5,7)]),(1,[(1,1,4),(0,5,6),(1,3,7)]),(1,[(1,1,4),(0,5,6),(1,0,7)]),(1,[(1,1,4),(0,5,6),(1,2,7)]),(1,[(1,1,4),(0,5,6),(1,1,2)]),(1,[(1,1,4),(0,5,6),(1,1,3)]),(1,[(1,1,4),(1,0,2),(1,1,2)]),(1,[(1,1,4),(1,0,3),(1,1,3)]),(14,[(0,0,4),(1,3,5)]),(1,[(1,1,4),(1,3,6),(0,5,7)]),(1,[(1,0,2),(0,4,6),(1,5,7)]),(1,[(1,0,2),(1,0,1),(1,1,2)]),(1,[(1,0,2),(1,0,1),(1,2,3)]),(1,[(1,0,2),(1,0,1),(1,1,3)]),(1,[(1,0,2),(1,0,1),(1,3,7)]),(1,[(1,0,2),(1,0,3),(1,2,3)]),(1,[(1,0,2),(1,0,3),(0,5,7)]),(1,[(1,0,2),(1,0,3),(1,1,2)]),(1,[(1,0,2),(1,0,3),(1,1,3)]),(1,[(1,0,2),(1,1,2),(0,4,7)]),(1,[(1,0,2),(1,1,2),(1,1,3)]),(1,[(1,0,2),(1,1,2),(1,3,7)]),(1,[(1,0,2),(1,2,3),(1,1,3)]),(1,[(1,0,2),(1,3,6),(0,5,7)]),(14,[(0,2,3)]),(21,[(0,2,3)]),(1,[(1,0,1),(1,1,2),(0,4,7)]),(1,[(1,0,1),(1,1,3),(0,4,7)]),(1,[(1,0,3),(0,5,6),(1,2,7)]),(1,[(1,0,3),(0,5,6),(1,2,3)]),(1,[(1,0,3),(0,4,6),(1,5,7)]),(1,[(1,0,3),(0,4,6),(1,1,3)]),(1,[(1,0,3),(1,1,3),(0,4,7)]),(1,[(1,1,2),(0,5,6),(1,1,3)]),(23,[(0,2,3),(1,1,5)]),(1,[(1,1,2),(0,4,6),(1,5,7)]),(1,[(1,1,2),(1,1,3),(0,5,7)]),(1,[(1,1,2),(1,3,6),(0,5,7)]),(1,[(1,2,3),(1,1,3),(0,5,7)]),(3,[(0,1,5),(1,2,6)]),(1,[(1,1,3),(0,5,6),(1,0,7)]),(23,[(0,0,2),(1,1,5)]),(1,[(1,1,3),(0,4,6),(1,5,7)]),(2,[(0,1,5),(1,2,6)]),(1,[(0,4,5),(1,1,6),(0,5,7),(1,3,8)]),(1,[(1,4,5),(1,2,5),(1,0,4),(1,0,2)]),(13,[(0,1,4),(1,2,5)]),(1,[(1,2,5),(1,0,4),(1,0,2),(0,6,7)]),(1,[(1,2,5),(1,0,2),(1,0,1),(1,1,6)]),(1,[(1,2,5),(1,0,2),(1,0,3),(1,3,6)]),(1,[(1,3,5),(1,1,4),(1,1,3),(0,6,7)]),(23,[(1,3,4),(0,0,5)]),(25,[(0,1,4),(1,3,5)]),(25,[(0,1,4),(1,0,5)]),(1,[(1,0,4),(0,5,6),(1,1,7),(1,0,2)]),(1,[(1,0,4),(0,5,6),(1,3,7),(1,0,2)]),(1,[(1,0,4),(1,0,2),(1,1,6),(1,1,2)]),(18,[(0,1,4),(1,2,5)]),(23,[(0,1,2),(1,0,5)]),(1,[(1,1,4),(0,5,6),(1,3,7),(1,1,2)]),(23,[(0,2,3),(1,4,5)]),(23,[(0,2,3),(1,0,5)]),(1,[(1,0,2),(1,0,1),(1,1,2),(0,4,8)]),(1,[(1,0,2),(1,0,1),(1,1,2),(1,3,7)]),(1,[(1,0,2),(1,0,1),(1,1,2),(1,3,8)]),(1,[(1,0,2),(1,0,1),(1,2,3),(1,1,3)]),(1,[(1,0,2),(1,0,1),(1,2,3),(1,3,7)]),(1,[(1,0,2),(1,0,3),(0,5,7),(1,2,3)]),(1,[(1,0,2),(1,0,3),(1,1,2),(1,1,3)]),(1,[(1,0,2),(1,0,3),(1,1,2),(1,3,8)]),(1,[(1,2,5),(1,0,4),(1,0,2),(0,6,7),(1,1,9)]),(1,[(1,2,5),(1,0,4),(1,0,2),(0,6,7),(1,3,9)])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(73,99),(73,124),(70,99),(82,50),(49,25),(49,81),(19,81),(19,50)],[(41,22,124,5,25,38),(5,50,22,49,25,38),(41,22,124,5,99,10),(49,22,50,5,25,38),(10,81,25,82,99,73),(41,50,124,49,99,10),(5,50,124,49,25,38),(38,25,124,10,50,5),(5,50,22,49,99,38),(73,22,124,5,25,70),(49,22,50,19,25,38),(82,25,81,10,22,73),(70,50,99,38,22,82),(41,22,99,10,25,38),(38,25,124,10,22,41),(19,124,22,5,25,10),(41,81,99,73,25,49),(73,50,124,19,25,82),(19,124,50,5,25,10),(38,81,124,19,22,49),(38,81,124,19,99,5),(10,81,25,19,22,73),(73,22,124,5,81,10),(5,50,22,19,25,38),(38,25,50,5,22,41),(73,22,81,10,25,70),(38,81,124,82,50,5),(38,25,50,5,22,73),(73,22,81,10,25,38),(38,25,124,10,22,73),(10,81,25,19,22,49),(5,50,22,19,25,82),(73,22,124,5,25,38)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(17,0),(15,0),(94,0),(89,0),(114,0),(119,0),(61,0),(58,0),(20,0),(86,0),(42,0),(12,0),(3,0),(1,0),(83,0),(75,0)],0x11110105010100000000000000000000000000000000000000000000000000001101010701000000000000000000000000000000000000000000000000000000111111011111110111151101115111400000000000000000000000000000000011111107110311071115110701470100000000000000000000000000000000000000000e0002000e0004000a02420000000000000000000000000000000000001111011b011301120110000000000000000000000000000000000000000000001011001b000000000000000000000000000000000000000000000000000000000000000e0002000e0004000e02000000000000000000000000000000000000000111011b011201120000000000000000000000000000000000000000000000001111111c1111111400000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000011111190000000000000000000000000000000000000000000000000000000011001108000000000000000000000000000000000000000000000000000000001110111611101115111010141250000000000000000000000000000000000000110111191101111511011111114000000000000000000000000000000000000000040000024402400000000000000000000000000000000000000000000000000002000000040000024202400000000000000000000000000000000000000000000e0000000c0000000a0240000800000000000000000000000000000000000000000e0002000e0004000e0044004c0000000000000000000000000000000000000000e0002000e0004000e0242024a00000000000000000000000000000000044444460444c4460444044604c084c20000000000000000000000000000000002222222022242220222a222024a824a0))
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,2,3,4,5,414,6,415,7,8,9,447]
def b13_P : List Nat := [418,416,74,42,71,419,421,417,19,45,423,67,110,23,425,422,426,424,428,14,109,285,427,30,10,53,98,17,132,59,130,430,207,177,15,78,56,18,58,28,20,16,104,26,11,36,420,12,64,38,43,229,128,29,429,118,192,106,24,40,217,85,34,103,37,279,81,101,13,33,48,84,102,50,134,82,335,27,22,441,68,25,129,245,57,230,236,35,39,21,32,235,243,163,202,410,147,185,69,193,91,108,323,324,31,107,141,146,41,213,228,331,406,97,66,99,267,431,79,100,194,191,148,434,345,111,433,181,220,318,442,87,155,65,172,203,178,44,72,105,156,46,51,333,52,54,274,149,411,358,90,154,165,169,171,175,215,227,244,47,265,259,438,272,83,86,120,179,313,443,444,200,445,446,77,49,137,150,164,246,387,258,264,263,180,131,273,92,275,88,277,288,289,199,339,367,89,93,94,119,123,135,139,143,145,153,157,432,159,162,166,168,170,182,184,187,188,198,208,209,218,222,223,225,226,233,308,384,392,254,257,261,76,439,73,276,278,280,121,284,127,138,440,407,300,55,408,307,309,310,312,317,319,409,320,325,332,336,237,342,347,349,359,61,62,80,96,116,122,126,133,136,140,144,151,158,160,161,167,173,174,176,435,186,190,195,197,201,436,204,206,437,210,211,219,221,231,234,238,239,240,241,242,248,249,404,405,378,379,380,381,382,383,385,386,388,389,390,391,393,394,395,396,397,398,399,400,401,402,403,250,251,252,253,255,256,260,262,266,268,269,270,271,281,282,283,286,287,290,291,292,293,294,295,296,297,298,299,301,302,303,304,305,306,311,314,315,316,321,322,326,327,328,329,330,334,337,338,340,341,343,344,346,348,350,351,352,353,354,355,356,357,360,361,362,363,364,365,366,368,369,370,371,372,412,373,374,375,413,376,377,60,63,70,75,95,112,113,114,115,117,124,125,142,152,183,189,196,205,212,214,216,224,232,247]
noncomputable def b13_D11 : List StD := ([
([b0,a0,c5,c0,c6,c7,c8],0x105d03903906805d03906805d039006805d0390006805d039000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D10 : List StD := ([
([d8,b0,a0,c5,c0,c6,c7,c8],0x102c018d018d04b02c018d04b02c018d004b02c018d0004b02c018d00004b02c018d0000),
([g5,b0,a0,c5,c0,c6,c7,c8],0x100190059001900000590019000590019000000390000),
([j0,b0,a0,c5,c0,c6,c7,c8],0x10001e000007b01e0007b01e00007b01e000000390000),
([b0,j1,a0,c5,c0,c6,c7,c8],0x10019001d90019000001d90019000003900001d900190000),
([b0,g8,a0,c5,c0,c6,c7,c8],0x10001e000007f01e0007f01e0000039000007f01e0000),
([b0,a0,d0,c5,c0,c6,c7,c8],0x103c05a05a04e03c05a04e03c05a00684e05d3c05a0004e03c05a00004e03c05a0000),
([b0,a0,q1,c5,c0,c6,c7,c8],0x10000000000000390000019000000190000),
([b0,a0,c5,e5,c0,c6,c7,c8],0x1001ba01ba019f001ba019f05d01ba00001ba00019f001ba000019f00191ba0000),
([b0,a0,c5,d3,c0,c6,c7,c8],0x1001bb01bb018e001bb018e001bb00001bb00018e001bb000018e00191bb0000),
([b0,a0,c5,c0,d4,c6,c7,c8],0x1001aa01aa005c01aa0001aa0005c01aa00005c01aa000005c01e1aa0000),
([b0,a0,c5,c0,e7,c6,c7,c8],0x1001b801b806805e01b80001b80005e01b800005e01b8000005e01e1b80000),
([b0,a0,c5,c0,c9,c6,c7,c8],0x1001dd01dd0001dd0001dd00001dd000001dd000000191dd0000),
([b0,a0,c5,c0,c6,c7,f7,c8],0x105805d0019e019e019e058005d019e000019e0058005d019e00058005d019e000),
([b0,a0,c5,c0,c6,c7,d1,c8],0x106a05d001890189018906a005d01890005d0189006a005d01890006a005d0189000),
([b0,a0,c5,c0,c6,c7,e8,c8],0x1000029a039006b00029a0000006b0001940006b000194000),
([b0,a0,c5,c0,c6,c7,e0,c8],0x1005d002c802c802c800002c800001e2c800005d01e4000005d01e4000),
([b0,a0,c5,c0,c6,c7,c8,d2],0x1003806806e06e06e0068006e006803806e0006803806e00006803806e000),
([b0,a0,c5,c0,c6,c7,c8,f9],0x1007c06801b901b901b900001b9006807c01b90006807c01b900006807c01b9000),
([b0,a0,c5,c0,c6,c7,c8,e6],0x100068029e029e029e000029e00001929e0006800191a00006800191a000),
([b0,a0,c5,c0,c6,c7,c8,f8],0x1000039002e8000000018f02e8000018f01e1a0000018f01e1a000),
([b0,a0,c5,c0,c6,c7,c8,d7],0x10005d029f029f029f0005d029f00680019a29f0006805d0419a00006805d0419a000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D9 : List StD := ([
([b0,a0,d9,c5,c0,c7,c8],0x10401a0401a0400404040401a040005a01a040005a05a),
([b0,a0,e4,c5,c6,c7,c8],0x1000198007e01980000007e019800007e0198000198),
([b0,a0,e3,c0,c6,c7,c8],0x10018b0019c0018b0000019c0018b00019c0018b00018b),
([b0,a0,c5,c0,g0,c7,c8],0x101a04018901a040401a0490404901a040189004901a040400490),
([b0,a0,c5,c0,g4,c7,c8],0x10406e0404a040401a040404a01a040404a001a0406e04a00),
([b0,a0,c5,c0,c6,c7,d6],0x103e04f04f003e04f003e04f0003e04f00003e04f0004f),
([b0,a0,c5,c0,c6,c7,g6],0x100190000190000000190000019000),
([b0,a0,c5,c0,c6,c7,i9],0x10001e000001f901e0001f901e00001f901e000),
([b0,a0,c5,c0,c6,c7,v2],0x10000000000000190000019000),
([b0,a0,c5,c0,c6,d5,c8],0x101ad04d04d01ad004d01ad004d001ad004d0001ad004d0004d),
([b0,a0,c5,c0,c6,i8,c8],0x10019001f80019000001f800190001f80019000),
([b0,a0,c5,c0,c6,g7,c8],0x10001e0000001e00001e000001e000),
([b0,a0,c5,c0,c6,v1,c8],0x10000000000000190000019000),
([b0,a0,c5,i7,c6,c7,c8],0x10019001ec0019000001ec00190001ec0019000),
([b0,a0,i6,c0,c6,c7,c8],0x10001e000001cc01e0001cc01e00001cc01e000),
([b0,f5,c5,c0,c6,c7,c8],0x10019001ea0019000001ea00190001ea0019000),
([a0,f6,c5,c0,c6,c7,c8],0x10001e000001fa01e0001fa01e00001fa01e000),
([d8,b0,a0,c5,c0,c6,c7,d6],0x10000004f00204f000000000000003e04f0000),
([d8,b0,a0,c5,c0,c6,d5,c8],0x10000004d00204d00000000000001ad004d0000),
([o0,b0,a0,c5,c0,c6,c7,c8],0x10102880288010602880103a028801f00000010102880010010102880000),
([s0,b0,a0,c5,c0,c6,c7,c8],0x10000004be0180286dc04be01800000180705f0001f0000394001800),
([o5,b0,a0,c5,c0,c6,c7,c8],0x10701de01de03b0701de02a06d01de01de03b06d01de005070701de001f0070701de00500),
([l8,b0,a0,c5,c0,c6,c7,c8],0x102c01bf01bf0102c01bf0102c01bf01b029802c01bf003a0102c01bf00100102c01bf00102c0),
([w5,b0,a0,c5,c0,c6,c7,c8],0x107b01bc01bc01af01bc01bc02f07b01bc01f01af07b01bc006d0707b01bc001f00707b01bc001f00),
([q6,b0,a0,c5,c0,c6,c7,c8],0x10000004cd00204cd004b000004b01000004b003940000),
([o9,b0,a0,c5,c0,c6,c7,c8],0x105901df01df0590601df05906c01df02a05906c01df0018c0590101df00100590101df005900),
([q7,b0,a0,c5,c0,c6,c7,c8],0x101bd01ac01ac02bf01bd01ac02bf01bd01ac06f02bf01bd01ac006c02bf01bd01ac001001bd01bd01ac00100),
([g5,b0,a0,c0,c9,c6,c7,c8],0x10019002a001903b0019002a001902a02a02b001901f002a0000000),
([b0,t0,a0,c5,c0,c6,c7,c8],0x10200003a6049c003a049c00020000020394000003a0018000),
([b0,o6,a0,c5,c0,c6,c7,c8],0x10000002e9002802e90000000002e90000000000),
([b0,q4,a0,c5,c0,c6,c7,c8],0x10200001b02bd007902bd000202bd0000202bd0000079005000),
([b0,q5,a0,c5,c0,c6,c7,c8],0x100000029d0202c029d01b00000002c029d000002c029d0000),
([b0,p0,a0,c5,c0,c6,c7,c8],0x10000004db0607f04db01b00000000394000007f048b0000),
([b0,l6,a0,c5,c0,c6,c7,c8],0x100004b002bb00202bb00000004b002bb00004b028f000004b),
([b0,w4,a0,c5,c0,c6,c7,c8],0x101d900001ae604d9001ae04d900020000020394000001ae002f9000),
([b0,q8,a0,c5,c0,c6,c7,c8],0x10000004e904e802ec04e906f00000004e80394000002ec06eb0000),
([b0,g8,a0,c5,c9,c6,c7,c8],0x100000501e007901e0001b00000000000794800500180),
([b0,a0,h8,d0,c5,c0,c6,c7],0x10002fc0102fc01801cd01a2af0000004e00000000000004e0),
([b0,a0,h7,d0,c5,c0,c6,c8],0x10002fe01802fe018028c0419a0000003c00000003c0000000),
([b0,a0,d9,d0,c5,c0,c7,c8],0x10000180101801a0400000000000000000000),
([b0,a0,e4,d0,c5,c6,c7,c8],0x1000018010198007e0198000019801800000000000000),
([b0,a0,e3,d0,c0,c6,c7,c8],0x100000018b019c0018b0018069018b01800000000000000),
([b0,a0,v8,c5,c0,c6,c7,c8],0x10019002d810019000002d8001901f002f001902f0002d8001901f000),
([b0,a0,f5,c5,c0,c6,c7,c8],0x1000000190000000190001ea001900002f00029000),
([b0,a0,f6,c5,c0,c6,c7,c8],0x10001e00000101e00001e00002901e00290001fa01e0000),
([b0,a0,w3,c5,c0,c6,c7,c8],0x100000000283e901e00001e001800000180005f0002f00),
([b0,a0,c5,q9,e5,c0,c6,c8],0x10003df02cf0419a00000000000000000001f0000),
([b0,a0,c5,k4,c0,c6,c7,c8],0x10200003a602a900202a90003a02a900002000001010018100018),
([b0,a0,c5,v9,c0,c6,c7,c8],0x100000000019000000000190000000000),
([b0,a0,c5,q2,c0,c6,c7,c8],0x100000000501e00056d01e00001b0000001f000505018),
([b0,a0,c5,w0,c0,c6,c7,c8],0x1000000000190000000000000000000),
([b0,a0,c5,i6,c0,c6,c7,c8],0x100000000201e000791cc01e0000200000048790000018),
([b0,a0,c5,k0,c0,c6,c7,c8],0x10000002cd0002cd40006902cd000000000000000),
([b0,a0,c5,c0,m6,c6,c7,c8],0x10000002aa0002aa000283ee02aa000000000705f00000),
([b0,a0,c5,c0,s5,e7,c6,c7],0x1002dc038a000000002038a00000000006000000),
([b0,a0,c5,c0,i7,c6,c7,c8],0x10019005f001903b1ec001900000005f001905f05f007001900002a),
([b0,a0,c5,c0,r5,c6,c7,c8],0x1000000190001900000000000002b000501f0018),
([b0,a0,c5,c0,k1,c6,c7,c8],0x10000002ce40002ce000202ce000000000000000),
([b0,a0,c5,c0,m7,c6,c7,c8],0x10200001c0398001b03980001990398000020000001c0001a900),
([b0,a0,c5,c0,n0,c6,c7,c8],0x10000003af0003af00029c03af000000000706000700),
([b0,a0,c5,c0,c6,c7,d5,c8],0x1002c0004d04d0002c04d02002c04d01b002c02c00020102c02c04d01020),
([b0,a0,c5,c0,g0,c7,d1,c8],0x101a00000000002049040401b00040000000029020),
([b0,a0,c5,c0,c6,c7,C1,c8],0x1000001e0000000001e00000002007b07b01e0020),
([b0,a0,c5,c0,c6,c7,g7,c8],0x1000001e01e00000007f01e0007f07f0006007807f01e001b0),
([b0,a0,c5,c0,c6,c7,k2,c8],0x10000038d40000038d000038d00000000000000),
([b0,a0,c5,c0,c6,c7,w9,c8],0x10000049d0000049d000000000000000000),
([b0,a0,c5,c0,c6,c7,k6,c8],0x104c0003b803b8400280004bc3b80000004c0001ca0000004bc02900),
([b0,a0,c5,c0,c6,c7,m9,c8],0x101ab05c001dc01dc01dc01ab005c01dc010001dc01f060001dc060601ab005c01dc03f00),
([b0,a0,c5,c0,c6,c7,l7,c8],0x1000003ba4000003ba00003ba0000000070000700),
([b0,a0,c5,c0,c6,c7,x4,c8],0x1000003be000003be000000000000707000700),
([b0,a0,c5,c0,g4,c7,c8,d2],0x1001be01c006e01be01d4a01a0701a000101a02b00001a0702f001a01c06e01d00),
([b0,a0,c5,c0,c6,c7,c8,d6],0x10003e04f04f0004b004f004b0204f004b04b000004b04b0100100),
([b0,a0,c5,c0,c6,c7,c8,g6],0x10000190190018c059001900000018c059001903b60059059001903b1001),
([b0,a0,c5,c0,c6,c7,c8,C3],0x1000019000000190000001d901d90000000001d10018),
([b0,a0,c5,c0,c6,c7,c8,k3],0x1000038e400000038e0002038e00000000000000),
([b0,a0,c5,c0,c6,c7,c8,m8],0x1001c003994000001b03990001880399000020000001c001d00),
([b0,a0,c5,c0,c6,c7,c8,o8],0x1001da003b900000603b90001da03b900018e01da0000006002900),
([b0,a0,c5,c0,c6,c7,c8,l4],0x1001c002ac4002ac0000000101fb2ac000001fb00480001c01c9000),
([b0,a0,c5,c0,c6,c7,c8,C4],0x100004c8000000000204c8000000000010000),
([b0,a0,c5,c0,c6,c7,c8,x5],0x1002d003bf0000000002d03bf0000200001001000018),
([b0,a0,c5,c0,c6,c7,c8,l5],0x10003802b9402b902b90305803802b900002eb2b901ee00002eb0606005803801be0300),
([b0,a0,c5,c0,c6,c7,c8,l9],0x100003bc40000003bc00003bc01ff006a00000000029020),
([b0,a0,c5,c0,c6,c7,c8,p7],0x100002be02be00306b002be000000206b002be03200106b002be031001),
([b0,a0,c5,c0,c6,c7,c8,p8],0x100004de00000000004de00000006010018f04dd0010),
([b0,a0,c5,c0,c6,c7,d2,f9],0x1003ad03ad02ba02ba02ba0002902ba0002902af2ba01ff0000000000000),
([b0,a0,c5,c0,c6,c7,d2,e6],0x100188018802bc02bc02bc0001fc02bc00018805b2bc02b02f02f018805b1a02f02f010018801a0001),
([b0,a0,c5,c0,c6,c7,d2,d7],0x1038003802990299402990003802990003802eb299004bb0703801be2eb07001003801c1be01c01c01),
([b0,a0,c5,c0,c6,c7,f9,f8],0x100000000000002806de00000000003ad5f0000),
([b0,a0,c5,c0,c6,c7,e6,f8],0x10002d00000000002d06ea00002d00000101000018),
([b0,a0,c5,c0,c6,c7,e6,d7],0x100003ca03ca000002af3ca000000202001a2af0200101001a2af01001),
([b0,a0,c5,c0,c6,c7,f8,d7],0x10000004df000000018f04df000000028010018f04dd0010),
([b0,a0,c5,c0,c6,f7,d1,c8],0x1028d028d002b802b802b805f030302b80600019a2b801ee0000000000000),
([b0,a0,c5,c0,c6,f7,e8,c8],0x10028d003a9003a90310030319a3a900000060010419a0360028d000403001),
([b0,a0,c5,c0,c6,d1,e0,c8],0x10000000001e904cb060004cb01b000000002901b0402901b0),
([b0,a0,c5,c0,c6,d1,c8,d7],0x1006a06a003bb01a00003bb006a003bb0006a00004c04cc06a04c9040020),
([b0,a0,c5,c0,c6,e8,e0,c8],0x103d0003c803c8003d000319a3c800000060600419a036003d01f00419a01f0028),
([b0,a0,c5,c0,c6,e8,c8,d7],0x100003c903c900306b00319a3c9000000206b00419a03200106b00419a031001),
([b0,a0,c5,c0,c6,e0,c8,d7],0x10000004dc000000004dc000000060700704006f0),
([b0,a0,c5,d4,c9,c6,c7,c8],0x10101db01db0101f01db0019901db01f01019901db00048019901db0482b0480480019901db01f0001),
([b0,a0,c5,c9,c6,c7,e0,c8],0x100002890289001b0002890000006060028901b0001f0028901f001f),
([b0,a0,c5,c9,c6,c7,c8,f8],0x10000000002d04d80002d04d800002d0000001002a0018),
([B9,d8,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000018d00000),
([b0,a0,d3,c0,c9,c6,c7,c8],0x1028000003ae002803ae0000000000000029002a0290290),
([b0,a0,c0,c9,c6,c7,e8,c8],0x100003bd0003d1b0003bd03d0001933bd0028000197d01b02803d000197d01f01f028),
([b0,a0,c0,c9,c6,c7,c8,e6],0x1001d000000004cf0000000000002a003a8002a0018),
([C0,d8,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000000000018d00000),
([b0,d0,c5,d3,c0,c6,c7,c8],0x10101ef01ef01802801ef04c06901ef001806901ef018004c06901ef0000000000),
([b0,d0,c5,c0,c6,c7,d1,c8],0x1000000000049a0106903c049a01f003c03c0006901c003c001c01c0),
([d8,g5,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000103a018d00000001900000),
([d8,j0,b0,a0,c5,c0,c6,c7,c8],0x100000000000000000000000018d00000000018000),
([a0,d0,c5,c0,d4,c6,c7,c8],0x1000001c029b00029b001801029b00180000000000000),
([a0,d0,c5,c0,c6,c7,c8,d2],0x1001c002df00004e002df004e0102df01804e04e00000000004c0),
([d8,b0,j1,a0,c5,c0,c6,c7,c8],0x100000000000000000018d000000000000000000),
([g5,j0,b0,a0,c5,c0,c6,c7,c8],0x10000000005000000000000000190050003b0301e00000),
([d8,b0,g8,a0,c5,c0,c6,c7,c8],0x100000000000000000018d000000000000000000),
([j0,b0,j1,a0,c5,c0,c6,c7,c8],0x10000005000500000001d07b051e050000000001f00051900018050),
([g5,b0,g8,a0,c5,c0,c6,c7,c8],0x100000000000000000019000000000003b0301e00000),
([d8,b0,a0,d0,c5,c0,c6,c7,c8],0x1000000000004b02c00000000000000000000018000),
([d8,b0,a0,q1,c5,c0,c6,c7,c8],0x1000000000000018d00000000000000000000000),
([d8,b0,a0,c5,k4,c0,c6,c7,c8],0x1000000002000002a9000000000000000002000000),
([d8,b0,a0,c5,e5,c0,c6,c7,c8],0x1000000002c00000000000000000000002000000),
([d8,b0,a0,c5,d3,c0,c6,c7,c8],0x10000000000000000000000000000002000000),
([d8,b0,a0,c5,c0,m6,c6,c7,c8],0x10000000002aa000000000000000000000000000),
([d8,b0,a0,c5,c0,d4,c6,c7,c8],0x100000000000006bc0010000000000000010101aa000100),
([d8,b0,a0,c5,c0,e7,c6,c7,c8],0x100004b00000000000000000000000000000000),
([d8,b0,a0,c5,c0,c9,c6,c7,c8],0x1000002c018d00600002800000000000000100001b000000),
([d8,b0,a0,c5,c0,c6,c7,d5,c8],0x10000000000002020000000000000000002c000200),
([d8,b0,a0,c5,c0,c6,c7,f7,c8],0x1000000000049800010498000000000000000100019e05f0100),
([d8,b0,a0,c5,c0,c6,c7,d1,c8],0x10000000000000000000000000000000000200),
([d8,b0,a0,c5,c0,c6,c7,e8,c8],0x102020000000606bd00003a02800000000010000020202029a402803a00),
([d8,b0,a0,c5,c0,c6,c7,e0,c8],0x1000000000000060060000000000000000000600),
([d8,b0,a0,c5,c0,c6,c7,c8,d6],0x10000000000000000000000000000004b000000),
([d8,b0,a0,c5,c0,c6,c7,c8,d2],0x1002c0100000004990010049900000000000000000106e070100),
([d8,b0,a0,c5,c0,c6,c7,c8,f9],0x1000000000000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,c8,e6],0x10020200000000000000000000100000000200000),
([d8,b0,a0,c5,c0,c6,c7,c8,f8],0x1000000000000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,c8,d7],0x10002c00000000202020000000000102c0000000000200),
([b0,j1,g8,a0,c5,c0,c6,c7,c8],0x1000000000000000000190000001e000000000000),
([g5,b0,a0,d0,c5,c0,c6,c7,c8],0x10000001eb00002a0590028e0000000000000000106905a02a0000),
([j0,b0,a0,d0,c5,c0,c6,c7,c8],0x10000000000007b000500000000000000005a0018000),
([g5,b0,a0,c5,c0,d4,c6,c7,c8],0x1000000000000000000000000000001019901aa0000290),
([g5,b0,a0,c5,c0,e7,c6,c7,c8],0x10000590028e0007a000029c002a000000000000006029c01b8005f000),
([g5,b0,a0,c5,c0,c6,c7,c8,d2],0x1000028e0000005b000002b000000000000000018806e07002f0),
([g5,b0,a0,c5,c0,c6,c7,c8,f9],0x1000028e0000001ce000002a00000000000000001da01b905f000),
([g5,b0,a0,c5,c0,c6,c7,c8,f8],0x1000028e0000003b000003b00000000000000002d02e803b000),
([j0,b0,a0,c5,e5,c0,c6,c7,c8],0x10000001a901d07b1f01a901a90001a90000000180000000000201ba1a900002f0),
([o0,b0,a0,c5,d3,c0,c6,c7,c8],0x1000000288000000002900000000000000060600290000),
([j0,b0,a0,c5,d3,c0,c6,c7,c8],0x100000000000002fa00000000000000000201bb00000),
([j0,b0,a0,c5,c0,c6,c7,f7,c8],0x10300000003f003f0050303f000000000000000581ab00019e3001f05f0),
([j0,b0,a0,c5,c0,c6,c7,d1,c8],0x1000000000000507b0000000000000000000189001b00),
([j0,b0,a0,c5,c0,c6,c7,e8,c8],0x1030300000003030007b06d030007b00300003000006b3d003029a3006d30280),
([s0,b0,a0,c5,c0,e7,c6,c7,c8],0x100000000000000180000000000000000000000),
([o5,b0,a0,c5,c0,c9,c6,c7,c8],0x100002a057051de02a01f05002a01f0500000050502a00001f01f0002a01f01dd500500180),
([l8,b0,a0,c5,c0,c6,c7,d1,c8],0x1029804c90001bf00001b01bf003a02c01bf000000000000000200001b0200),
([w5,b0,a0,c5,c0,c6,c7,e0,c8],0x107070001bc000001bc006d701f01bc01f0078029000007000000700078001b00),
([q6,b0,a0,c5,c0,c6,c7,c8,f9],0x1000000000000000000000000000000000000),
([o9,b0,a0,c5,c0,c6,c7,c8,e6],0x10010101df000101001df00590018c02a018c05900000101000000018c01001000),
([q7,b0,a0,c5,c0,c6,c7,c8,d7],0x10001bd01ac01ac01ac01010701ac01010101ac006f02bf04cc000010101bd0000001bd01bd04010200),
([b0,j1,a0,d0,c5,c0,c6,c7,c8],0x10000001eb000001d90005000690000018005a01800000000000),
([b0,g8,a0,d0,c5,c0,c6,c7,c8],0x1000000000018007f0000000000005a00180000000000),
([b0,j1,a0,c5,c0,d4,c6,c7,c8],0x100000000019b00000000000001019901aa001f0000000000),
([b0,j1,a0,c5,c0,e7,c6,c7,c8],0x100001d900000000000000000005e01b8000000001800002f),
([b0,j1,a0,c5,c0,c6,c7,c8,d2],0x1000000001d9005b0000000000000018806e02b0000000000),
([b0,j1,a0,c5,c0,c6,c7,c8,f9],0x100000000000000000000000001b9000000000002f),
([b0,j1,a0,c5,c0,c6,c7,c8,f8],0x100000000000000000000000002e800002f900000001),
([b0,t0,a0,c5,e5,c0,c6,c7,c8],0x1000000003a00000000000000020000000000000),
([b0,g8,a0,c5,e5,c0,c6,c7,c8],0x1000000007f0000000000000001b01ba000000000000),
([b0,g8,a0,c5,d3,c0,c6,c7,c8],0x100000000000000000000000601bb00000000000029),
([b0,g8,a0,c5,c0,c6,c7,f7,c8],0x100000000003f000303f04800000001ab00019e0048000000000),
([b0,g8,a0,c5,c0,c6,c7,d1,c8],0x10000000000000001b000000000018900200000000029),
([b0,g8,a0,c5,c0,c6,c7,e8,c8],0x103030000000303000079079300000003d0303029a3007930000300300031),
([b0,o6,a0,c5,c0,d4,c6,c7,c8],0x100000000000002e9004800000004802901aa00048000000000),
([b0,q4,a0,c5,c0,c9,c6,c7,c8],0x100000502bd001b00001b000000000001b01dd00000000504805001f),
([b0,q5,a0,c5,c0,c6,c7,f7,c8],0x1000000000029d0001029d00000000100019e0601000000000),
([b0,p0,a0,c5,c0,c6,c7,e0,c8],0x10000000000000600600000000000060007807f000001f),
([b0,l6,a0,c5,c0,c6,c7,c8,d2],0x10028f07000004b002bb002f002bb0000000000706e0702f000000000),
([b0,w4,a0,c5,c0,c6,c7,c8,e6],0x10020200000000000000000000020000018c02f0000001),
([b0,q8,a0,c5,c0,c6,c7,c8,d7],0x10002ec0000000020202000000000000002006f04bb02ec000001),
([b0,a0,e3,d0,c5,c0,c6,c7,c8],0x100000018b018069018b01800005001806905a0180000690000000000000),
([b0,a0,e4,d0,c5,c0,c6,c7,c8],0x10000001980000180000050005a00180000000000000000),
([b0,a0,d0,q1,c5,c0,c6,c7,c8],0x100000000000005a00000000000000000000000),
([b0,a0,d0,c5,e5,c0,c6,c7,c8],0x10000006be003c01cb000000019f0001a900001c0000000000000),
([b0,a0,d0,c5,d3,c0,c6,c7,c8],0x100000000000001ef00018e0000004c06901ef000004c0000000),
([b0,a0,d0,c5,k0,c0,c6,c7,c8],0x100000004e03c0000000000000000000000000000),
([b0,a0,d0,c5,c0,d4,c6,c7,c8],0x1000003c01cb00029b000000005c029b000001c00000001c029b00000),
([b0,a0,d0,c5,c0,e7,c6,c7,c8],0x100004e00000000000005e0000000000000000000),
([b0,a0,d0,c5,c0,k1,c6,c7,c8],0x100004e03c0000000000000000000000000000000),
([b0,a0,d0,c5,c0,c9,c6,c7,c8],0x100001803c038f01801f038f0018028038f00018018018018018018001f00018018001800001802a00),
([b0,a0,d0,c5,c0,c6,c7,f7,c8],0x100000000006bf0000005803c0040300003c00000003c03db0000),
([b0,a0,d0,c5,c0,c6,c7,d1,c8],0x100000000000003c0006a03c004000003c00069000000000),
([b0,a0,d0,c5,c0,c6,c7,k2,c8],0x104e000000000000000003c000000000000000000),
([b0,a0,d0,c5,c0,c6,c7,e8,c8],0x1010100000002806c8000069028016b06903c014013069006903c0006900100001000),
([b0,a0,d0,c5,c0,c6,c7,e0,c8],0x1000000000000028001f00004000000002800003c00000),
([b0,a0,d0,c5,c0,c6,c7,c8,d2],0x1003c01c01cb00004e002df0000004e003801a000001c0000004e01c03d90000),
([b0,a0,d0,c5,c0,c6,c7,c8,f9],0x100000000000000004e007c01a00004e0000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8,k3],0x1003c0000000000000004e0000000000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8,e6],0x1001010000180180049b000049b01801804e01801a18018018004e01000180004e00018000),
([b0,a0,d0,c5,c0,c6,c7,c8,f8],0x100000000000180180001800018f01a0000000018000000000),
([b0,a0,d0,c5,c0,c6,c7,c8,d7],0x10003c000000001010100000040000000010001c03c00000),
([b0,a0,s9,c5,c0,d4,c6,c7,c8],0x100000000000000001019901aa00000000002900000000),
([b0,a0,z9,c5,c0,e7,c6,c7,c8],0x1000000000000000005e01b800000000000000180000),
([b0,a0,C2,c5,c0,c6,c7,c8,d2],0x100005b0005059005b000002b00018806e07000000002f00000000),
([b0,a0,a1o,c5,c0,c6,c7,c8,f9],0x100000000000000000001b900000000000000000),
([b0,a0,c5,u4,e5,c0,c6,c7,c8],0x100000000780000201ba0000000000000000000001a900),
([b0,a0,c5,e5,d3,c0,c6,c7,c8],0x10000000000000000006cc0000000000000001000),
([b0,a0,c5,z0,d3,c0,c6,c7,c8],0x1000000000000601bb0000000000000000000002900),
([b0,a0,c5,e5,k0,c0,c6,c7,c8],0x1000000019f000001c000000000000000000000000),
([b0,a0,c5,e5,c0,d4,c6,c7,c8],0x10000000006c90005c01fe00000000000000000000000),
([b0,a0,c5,e5,c0,e7,c6,c7,c8],0x1000019f000000005e000000000000000000001f0000),
([b0,a0,c5,e5,c0,c9,c6,c7,c8],0x10000001ba000000000000000000000000001f0000),
([b0,a0,c5,e5,c0,m7,c6,c7,c8],0x10000000000001c000000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,f7,c8],0x100000000006ca058000403000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,d1,c8],0x1020200020001a901b06cd020200402000000000000200010000001c),
([b0,a0,c5,e5,c0,c6,c7,w9,c8],0x1000000000000000000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,e0,c8],0x10106f000000006ce01b078200401b0000000001b00060001f000000),
([b0,a0,c5,e5,c0,c6,c7,c8,d2],0x10001c0000019f006cb019f003801a0000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,c8,f9],0x1002000000000007c00000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,c8,e6],0x10000000000019f00000000000000000010000000),
([b0,a0,c5,e5,c0,c6,c7,c8,m8],0x10001c00000000019f01c00000000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,c8,f8],0x100101000000000018f00000000000000006cf0000000),
([b0,a0,c5,e5,c0,c6,c7,c8,d7],0x10000049e001a910106f049e0201c0040200000002019f02000200101c000000),
([b0,a0,c5,d3,k0,c0,c6,c7,c8],0x1000000018e00000000000000000000000000000),
([b0,a0,c5,d3,c0,d4,c6,c7,c8],0x100004806000039a0029029039a00700039a0029480000000000000000),
([b0,a0,c5,d3,c0,e7,c6,c7,c8],0x1000018e00000000000000000000000000000000),
([b0,a0,c5,d3,c0,c9,c6,c7,c8],0x10000001bb0000000000003ae0000000000000004801f0018),
([b0,a0,c5,d3,c0,n0,c6,c7,c8],0x1000018e00000000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,f7,c8],0x10600000006006d906010019e403f6000002900000000000000100),
([b0,a0,c5,d3,c0,c6,c7,d1,c8],0x1004c0000000000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,k6,c8],0x1004c0000000004c0001ca0000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,e0,c8],0x10606000000006db060000000002800000000006000060028),
([b0,a0,c5,d3,c0,c6,c7,c8,d2],0x1006002f00048018e003ab02f003803ab07002f003ab0000000000000001004c),
([b0,a0,c5,d3,c0,c6,c7,c8,f9],0x10000000000018e0000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,c8,e6],0x10000000000018e000000006da000000000002f000010018),
([b0,a0,c5,d3,c0,c6,c7,c8,o8],0x100000000000018e01da00000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,c8,f8],0x10060280000000000280000000000000000480000010018),
([b0,a0,c5,d3,c0,c6,c7,c8,d7],0x1000004bd0060280604bd0018e04c00000002800018e04c000006000001001),
([b0,a0,c5,a1n,c0,c6,c7,f7,c8],0x10300000003f003f01ab0003f19e00050303f001f0003000600000007b00),
([b0,a0,c5,C5,c0,c6,c7,d1,c8],0x1000000001e901e900000189000507f001b01b000000000030002900),
([b0,a0,c5,c0,d4,e7,c6,c7,c8],0x100000704a8005e6000001e4a8000001e0707a02b000000000000000),
([b0,a0,c5,c0,d4,k1,c6,c7,c8],0x1000005c01fe001c000003ea00000000000000000000000),
([b0,a0,c5,c0,d4,c9,c6,c7,c8],0x1000005c701db001f00001f019b1db00001f01e00000007002b0290000000018),
([b0,a0,c5,c0,d4,m7,c6,c7,c8],0x1000005c01fe001c000006d800000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,f7,c8],0x1000001fe005805c0049f000049f0000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,d1,c8],0x10290000290001b0039b007029039b0002905c039b0200000000000000001c),
([b0,a0,c5,c0,d4,c6,c7,e8,c8],0x1010100039c00100039c00701f039c00000199019901f002905c002800000000001),
([b0,a0,c5,c0,d4,c6,c7,e0,c8],0x10000039d0005c0039d00001e39d000701f01e01b01f007029000000000000),
([b0,a0,c5,c0,d4,c6,c7,m9,c8],0x1000001fe001ab005c01dc00001dc0000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,c8,d2],0x1005c01c01fe000003801a00000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,c8,f9],0x10029004a9000007c60000000290004a90048000000000000000),
([b0,a0,c5,c0,d4,c6,c7,c8,e6],0x10010104aa00018c00100000000004aa0010290000000000000018),
([b0,a0,c5,c0,d4,c6,c7,c8,l4],0x1005c01c01fe000001c01c900000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,c8,d7],0x100002ea002ea0201c05c02ea0000001010102ea0201029000000001c05c00000),
([b0,a0,c5,c0,e7,k1,c6,c7,c8],0x1000005e0000000000000000000000000000000),
([b0,a0,c5,c0,e7,c9,c6,c7,c8],0x1000005e01b80000006000002800000000000000001802b02a0),
([b0,a0,c5,c0,e7,n0,c6,c7,c8],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,f7,c8],0x106000000658060039e0060039e0007a06039e0600000000000005f000),
([b0,a0,c5,c0,e7,c6,c7,d1,c8],0x100000006a05e00000000005e000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,e8,c8],0x102020000026b005e04bf000604bf00005e029c029c0280005e000000060028000),
([b0,a0,c5,c0,e7,c6,c7,e0,c8],0x1000000005e0000000007a060006000000000605e00000),
([b0,a0,c5,c0,e7,c6,c7,l7,c8],0x10000000005e000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,c8,d2],0x1005e60707000700704af0000007a02f004af0700000000000007000),
([b0,a0,c5,c0,e7,c6,c7,c8,f9],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,c8,e6],0x1002020000000000000000000000000002f00018000),
([b0,a0,c5,c0,e7,c6,c7,c8,C4],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,c8,d7],0x10000000000000000202020000000000060705e00000),
([b0,a0,c5,c0,c9,m7,c6,c7,c8],0x1000000001c06df0001b000001b00000000000000001f001f0),
([b0,a0,c5,c0,c9,n0,c6,c7,c8],0x10000000029c06e8000600000280000000000000001f002b02a0),
([b0,a0,c5,c0,c9,c6,c7,f7,c8],0x101ee00000058101f004ac0101f004ac003a800000001b01ee006048029000007000),
([b0,a0,c5,c0,c9,c6,c7,d1,c8],0x101ff00001b00201b004ca001b01b04ca000000000000201b0001b01ee0020001f),
([b0,a0,c5,c0,c9,c6,c7,e0,c8],0x1000000000028900001e2890000000001b01b001b06028001f00071b01f00),
([b0,a0,c5,c0,c9,c6,c7,x4,c8],0x100000000003be000000000000000000001f000701f00),
([b0,a0,c5,c0,c9,c6,c7,c8,d2],0x1001ee002b000570038704b80000002b02b004b800001ff000700000007002b018),
([b0,a0,c5,c0,c9,c6,c7,c8,f9],0x1001ff00000007c01b9000600000280000000000001ff00004802a0),
([b0,a0,c5,c0,c9,c6,c7,c8,e6],0x1000000000029e0000000004cf00000000002a02b0002a0100),
([b0,a0,c5,c0,c9,c6,c7,c8,x5],0x10001b0000002d03bf0001b000001b000000000002a00002a0102a0),
([b0,a0,c5,c0,c9,c6,c7,c8,d7],0x100000006f01b0029f6e900000030000006f1ff00002002806f1ee0000720100),
([b0,a0,c5,c0,c6,c7,f7,k2,c8],0x10580000000400003f0003000000000000000000000),
([b0,a0,c5,c0,c6,c7,f7,w9,c8],0x10580000000400003f0003000000000000000000000),
([b0,a0,c5,c0,c6,c7,f7,m9,c8],0x105801ab000000404ae00003f003000000000000000000000),
([b0,a0,c5,c0,c6,c7,f7,c8,d2],0x1003800038004004ab003f0580004ab000000000000000000000),
([b0,a0,c5,c0,c6,c7,f7,c8,f9],0x10010000039f00003f105f060039f060006039f00000000010000000),
([b0,a0,c5,c0,c6,c7,f7,c8,e6],0x1001000004ad00003f10101004ad0000003a8060580206000010000000),
([b0,a0,c5,c0,c6,c7,f7,c8,f8],0x1001ab0580018f003aa000005801ab003aa010100103aa010105f005f00001ab0580018f0000),
([b0,a0,c5,c0,c6,c7,f7,c8,l5],0x10005800004001be003f003003000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,k2,c8],0x106a000000040000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,k6,c8],0x1004c000000401ca000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,l7,c8],0x106a00000004000001e900000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,c8,d2],0x10027000386a004003ac1a0006a07003ac020003803ac000000000001000001c),
([b0,a0,c5,c0,c6,c7,d1,c8,f9],0x1007c00000001a00000000007c00000000000000000),
([b0,a0,c5,c0,c6,c7,d1,c8,e6],0x100206a006a00001a2002000606dd0000000206a00000020010600001),
([b0,a0,c5,c0,c6,c7,d1,c8,f8],0x10000000001a000000020028018f000000000000105f0000),
([b0,a0,c5,c0,c6,c7,d1,c8,l9],0x10006a0000400000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,e8,c8,d2],0x100188018800380014004b9003106b07004b9018801880001880020290038000006b0188000001),
([b0,a0,c5,c0,c6,c7,e8,c8,f9],0x100007c0004ce00003202800604ce01da00001da028006b007c000020290060000),
([b0,a0,c5,c0,c6,c7,e8,c8,f8],0x10002d0018f0029a3d000006b003d03d02d02d0002d02d3d03d2028028018f0000106b02d010000),
([b0,a0,c5,c0,c6,c7,e0,m9,c8],0x1001ab00000004ae000005c030000000000000000705c0000),
([b0,a0,c5,c0,c6,c7,e0,l7,c8],0x100000000400000000000000000000007005e0000),
([b0,a0,c5,c0,c6,c7,e0,x4,c8],0x100000000000000000000000000000070700000),
([b0,a0,c5,c0,c6,c7,e0,c8,d2],0x100700380380047004ba00000001b01fc07004ba0002907000000070380000),
([b0,a0,c5,c0,c6,c7,e0,c8,f9],0x1000000000000000060006006000000000290607c0000),
([b0,a0,c5,c0,c6,c7,e0,c8,e6],0x10018c78001d000000000000000000600606000061b01fc02f100000),
([b0,a0,c5,c0,c6,c7,e0,c8,p8],0x1000000000000000000000000000007007018f0000),
([b0,a0,c5,c0,c6,c7,c8,d2,k3],0x100003801c001a0000004e001d000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,d2,m8],0x100003801c001a00000019f001d000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,d2,l4],0x100003801c001a01c90000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,d2,l5],0x10000038001a01be00003058001d000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,f9,k3],0x100007c0001a00000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,f9,o8],0x1000001da0000000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,f9,C4],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,f9,l9],0x1000007c001a00000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,e6,m8],0x1000001c001a000000000000000000000001000000),
([b0,a0,c5,c0,c6,c7,c8,e6,o8],0x1000001da00000000000000000000000010000000),
([b0,a0,c5,c0,c6,c7,c8,e6,x5],0x1000002d000000000000000000000000101000000),
([b0,a0,c5,c0,c6,c7,c8,e6,p7],0x1000000004da00003001d01d0000001d00206b00000101000000),
([b0,a0,c5,c0,c6,c7,c8,d7,l5],0x1000000380401be058038003000300000000058000000100380000),
([b0,a0,c5,c0,c6,c7,c8,d7,l9],0x10000007c04000000000000000000000010007c0000),
([b0,a0,c5,c0,c6,c7,c8,d7,p7],0x1000000004da06b00030003000000300206b00000101000000),
([b0,a0,c5,c0,c6,c7,c8,d7,p8],0x1000000000000000000000000000001010018f0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D8 : List StD := ([
([b0,a0,h7,h8,c5,c0,c6],0x103dd03dd01800028c0001cd0000001cd000028c00),
([b0,a0,e4,h7,c5,c6,c8],0x1001802ff0007e002ff018000007e0000000),
([b0,a0,e4,d9,c5,c7,c8],0x100180100000018019800000000000),
([b0,a0,e3,h8,c0,c6,c7],0x10002fd00003dc02fd0000000000019c00),
([b0,a0,e3,d9,c0,c7,c8],0x1000000002ab0018b00000000000),
([b0,a0,e3,e4,c6,c7,c8],0x10000002cc01802fb02cc0500000000000),
([b0,a0,c5,x6,c0,c7,c8],0x1000000002ab0000000002ab002cd00),
([b0,a0,c5,c0,x7,c7,c8],0x1000000004000000001a0402ce0702a0),
([b0,a0,c5,c0,c6,c7,d6],0x10000003fb00203fb000000000000),
([b0,a0,c5,c0,c6,c7,p6],0x102ca01d801d800601d8002ca01d801f0000000101d80010),
([b0,a0,c5,c0,c6,c7,n5],0x103e019d019d003e019d003e019d01b0203e019d00003e019d0020),
([b0,a0,c5,c0,c6,c7,p4],0x100000038900280389000000000000),
([b0,a0,c5,c0,c6,d5,c8],0x10000003ed0003ed000000000000),
([b0,a0,c5,c0,c6,d5,d6],0x10000003ce00203ce000000000000),
([b0,a0,c5,c0,c6,p5,c8],0x1028d01cf01cf01001cf01001cf01f0000001001cf0010),
([b0,a0,c5,c0,c6,p3,c8],0x1000000388000388000000000000),
([b0,a0,c5,c0,c6,n4,c8],0x10000002d90002d90000000070000),
([b0,a0,c5,c0,v0,c7,c8],0x101a00490049001a0490000490004901a04902f02b002f),
([b0,a0,c5,c0,r8,c7,c8],0x1040028a0040004000040000028a03ff05e900),
([b0,a0,c5,c0,r9,c7,c8],0x101a0001a000048c000000001a040707048c0),
([b0,a0,c5,c0,u9,c7,c8],0x10400404a0400040000400004a0404a04a02b02cb),
([b0,a0,c5,c9,c6,c7,i9],0x100000501e002a801e0001b00000482a80050018),
([b0,a0,c5,c9,c6,g7,c8],0x100000501e0001e000000001b0050018),
([b0,a0,c0,c9,c6,c7,g6],0x100190051d001901d0019002a001902a02a01d001901f002a),
([b0,a0,c0,c9,c6,i8,c8],0x10019002a001903de0019002a001902a02a02b001901f002a),
([b0,a0,c9,c6,c7,e6,f8],0x10002d0000002d048e0002d0000101002a018),
([b0,a0,c9,c6,e8,e0,c8],0x103d0001fd01fd003d1b0001fd0606001fd01b03d01f001fd01f028),
([b0,f5,c0,c9,c6,c7,c8],0x1000000190001900000002b00000),
([a0,f6,c5,c9,c6,c7,c8],0x100000501e001e801e0001e80050001b0000),
([d8,b0,a0,d9,c5,c0,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,e4,c5,c6,c7,c8],0x1000000000000000000000000018000),
([o5,b0,g8,a0,c5,c6,c7,c8],0x100000050000000000000000000000),
([d8,b0,a0,e3,c0,c6,c7,c8],0x10000000000000000000000000000),
([g5,b0,q4,a0,c0,c6,c7,c8],0x100000050000000000000000000000),
([g5,b0,g8,a0,c9,c6,c7,c8],0x1000000500000000000000003b07900000),
([B9,b0,a0,c5,c0,c6,c7,d6],0x10000000000000000000000004f0000),
([B9,b0,a0,c5,c0,c6,d5,c8],0x10000000000000000000000004d0000),
([C0,b0,a0,c5,c0,c6,c7,d6],0x10000000000000000000000004f0000),
([C0,b0,a0,c5,c0,c6,d5,c8],0x10000000000000000000000004d0000),
([a1u,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000390000),
([d8,b0,a0,c5,c0,g0,c7,c8],0x10000000000000000000000000000),
([a1w,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,g4,c7,c8],0x102f800000000000000000000002f800000),
([a1v,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a1x,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,H8],0x100000000000000000000004b000000),
([d8,b0,a0,c5,c0,c6,c7,I2],0x100000000000000000000004b000000),
([d8,b0,a0,c5,c0,c6,c7,g6],0x1000000000000000000000000190000),
([d8,b0,a0,c5,c0,c6,c7,i9],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,c7,v2],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,H7,c8],0x1000000000000000000000002c00000),
([d8,b0,a0,c5,c0,c6,I1,c8],0x1000000000000000000000002c00000),
([d8,b0,a0,c5,c0,c6,d5,d6],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,i8,c8],0x1000000000000000000000000190000),
([d8,b0,a0,c5,c0,c6,g7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,c0,c6,v1,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,C6,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,c5,i7,c6,c7,c8],0x1000000000000000000000000190000),
([g5,b0,a0,d9,c5,c0,c7,c8],0x10000002a0002a00000000000002c902ef05f005a00),
([g5,b0,a0,e4,c5,c6,c7,c8],0x100000000000000000000003b0301980000),
([d8,b0,a0,C7,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,a0,i6,c0,c6,c7,c8],0x10000000000000000000000000000),
([j0,b0,a0,d9,c5,c0,c7,c8],0x1000000000000000000000000005a00),
([j0,b0,a0,e3,c0,c6,c7,c8],0x100000000000000000000000018b00500),
([g5,b0,a0,c5,c0,g4,c7,c8],0x10000002b00028e02b00000000000002ef06e07000),
([g5,b0,a0,c5,c0,c6,c7,d6],0x1000000000000000000000002ca04f0000),
([g5,b0,a0,c5,c0,c6,c7,i9],0x100000000000000000000000301e0000),
([g5,b0,a0,c5,c0,c6,d5,c8],0x100000000000000000000001004d0000),
([g5,b0,a0,c5,c0,c6,g7,c8],0x100000000000000000000003b001e0000),
([a2U,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([K4,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000390000),
([o0,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,b0,f5,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([o0,b0,a0,c5,c0,c6,c7,p6],0x100000000000000000000000101d80000),
([o0,b0,a0,c5,c0,c6,p5,c8],0x100000000000000000000001001cf0000),
([j0,b0,a0,c5,c0,g0,c7,c8],0x10000000002b0000000000000000000),
([j0,b0,a0,c5,c0,c6,c7,d6],0x10000000000000000000000004f0000),
([j0,b0,a0,c5,c0,c6,c7,g6],0x100000000050000000000000001900500),
([j0,b0,a0,c5,c0,c6,d5,c8],0x10000000000000000000000004d0000),
([j0,b0,a0,c5,c0,c6,i8,c8],0x100000000050000000000000001900500),
([s0,b0,a0,c5,c0,s5,c6,c7],0x10000000000000000000000000000),
([a2o,b0,a0,c5,c0,c6,c7,c8],0x1000000000000000000000000390000),
([s0,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j0,b0,a0,c5,i7,c6,c7,c8],0x100000000050000000000000001900500),
([o5,b0,a0,c5,c0,c6,c7,c8],0x10000000005000000000000000390000),
([g5,b0,a0,q2,c0,c6,c7,c8],0x1000000000500000000000003b06d00000),
([a2s,b0,a0,c5,c0,c6,c7,c8],0x10000000005ee0000000000000000000),
([l8,b0,a0,c5,c0,g0,c7,c8],0x1070000707002f801b00000000000002000020490),
([K5,b0,a0,c5,c0,c6,c7,c8],0x101af000000078048900000000000000000200),
([l8,b0,a0,c5,c0,c6,c7,n5],0x101010000003e019d000000000000003e019d00203e0),
([a2w,b0,a0,c5,c0,c6,c7,c8],0x10100000003a03a000000003ec0000000003a00),
([a2F,b0,a0,c5,c0,c6,c7,c8],0x107000000005f80000000000000000000),
([a31,b0,a0,c5,c0,c6,c7,c8],0x107000000006d00000007000000000000),
([a2q,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a2y,b0,a0,c5,c0,c6,c7,c8],0x10000000005ef0000000000000000000),
([a2I,b0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a34,b0,a0,c5,c0,c6,c7,c8],0x10000000006980000000000000000000),
([a2O,b0,a0,c5,c0,c6,c7,c8],0x10000000005fd00000000000000000200),
([K9,b0,a0,c5,c0,c6,c7,c8],0x10000000006c000000000000000006c00),
([a3k,b0,a0,c5,c0,c6,c7,c8],0x10000000006ab0000000000000000000),
([q6,b0,a0,c5,c0,c6,c7,d6],0x10000000000000000000000000000),
([q6,b0,a0,c5,c0,c6,c7,d2],0x10000000005dd000000000000001000100),
([o9,b0,a0,c5,c0,c6,c7,g6],0x10000000006c00000000000000019005900),
([o9,b0,a0,c5,c0,c6,c7,d2],0x100000000000000000000000100000),
([q7,b0,a0,c5,c0,c6,c7,d2],0x1001c00000005ea00000000000000000100),
([q6,b0,a0,c5,c0,c6,c7,f8],0x10000000000000000000000000000),
([o9,b0,a0,c5,c0,c6,c7,f8],0x100000000069c0103b000000000000300000),
([q7,b0,a0,c5,c0,c6,c7,f8],0x10000000006ac0101af000000000000000100),
([l8,b0,a0,c5,c0,c6,d5,c8],0x10100000003a05a8000000000000020000202c0),
([l8,b0,a0,c5,c0,c6,f7,c8],0x1000000003a05ce00000000000000000100),
([K5,b0,a0,c5,c0,c6,g7,c8],0x101af000000078048901b0000000000001af00001b07f0),
([l8,b0,a0,c5,c0,c6,e0,c8],0x10100000003a05fa01b0000000000001d00001b00),
([l8,b0,a0,c5,c0,c6,c8,d7],0x100038b0101038b03a01038b00029800000100000101000202c0),
([q7,b0,a0,c5,c0,c6,e0,c8],0x10000000006aa06f01af0000000000000006f00),
([w5,b0,a0,c5,c0,c6,c8,d7],0x100038c001af038c002f038c0001af000007000001af0700000),
([o5,b0,a0,c5,i7,c6,c7,c8],0x100000000050000000000000001900500),
([g5,b0,a0,i6,c0,c6,c7,c8],0x100000000000000000000003b07901e0000),
([b0,j1,a0,d9,c5,c0,c7,c8],0x1000000000000000000005a00000000),
([b0,j1,a0,e4,c5,c6,c7,c8],0x1000000000500000002f90019800500000000),
([g5,b0,a0,d4,c9,c6,c7,c8],0x100000019b0000000000000000101990000290),
([g5,b0,a0,c9,c6,c7,c8,f8],0x10000000050018a000000000000002d0000),
([K4,b0,a0,i6,c0,c6,c7,c8],0x100000000000000000000003b0301e0000),
([o0,b0,a0,c0,c9,c6,c7,c8],0x10000005eb0106000000000000001d0300000),
([o9,b0,a0,c0,c9,c6,c7,c8],0x100000068903b060003b000000000000300000),
([b0,g8,a0,d9,c5,c0,c7,c8],0x1000000000000000000005a00000000),
([b0,g8,a0,e3,c0,c6,c7,c8],0x100000000000000000018b0000000000),
([b0,j1,a0,c5,c0,g4,c7,c8],0x1000000000000000005db00000000000),
([b0,j1,a0,c5,c0,c6,c7,d6],0x10000000000000000004f0000000000),
([b0,j1,a0,c5,c0,c6,c7,i9],0x10000000000000000001e0000000000),
([b0,j1,a0,c5,c0,c6,d5,c8],0x10000000000000000004d0000000000),
([b0,j1,a0,c5,c0,c6,g7,c8],0x10000000000000000001e0000000000),
([b0,t0,a0,c5,q9,c0,c6,c8],0x100003a0000000000000003a000000000),
([b0,a2T,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a1Y,a0,c5,c0,c6,c7,c8],0x1000000000000000000390000000000),
([b0,t0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([o0,b0,f5,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([j0,b0,f5,c5,c0,c6,c7,c8],0x10000000005000000000000000190000),
([b0,g8,a0,c5,c0,g0,c7,c8],0x100000000000000000018900000000007),
([b0,g8,a0,c5,c0,c6,c7,d6],0x10000000000000000004f0000000000),
([b0,g8,a0,c5,c0,c6,c7,g6],0x1000000000000000000190000000000),
([b0,g8,a0,c5,c0,c6,d5,c8],0x10000000000000000004d0000000000),
([b0,g8,a0,c5,c0,c6,i8,c8],0x1000000000000000000190000000000),
([b0,J0,a0,c5,c0,c6,c7,c8],0x1000000000000000000390000000000),
([b0,o6,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([d8,a0,f6,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,o6,a0,c5,c0,c6,c7,p4],0x10000000000000000000000000000),
([b0,o6,a0,c5,c0,c6,p3,c8],0x10000000000000000000000000000),
([b0,g8,a0,c5,i7,c6,c7,c8],0x1000000000000000000190000000000),
([b0,g8,a0,c5,r5,c6,c7,c8],0x10000000000000000000000000000),
([b0,q4,a0,c5,c0,c6,c7,c8],0x1000000000000000000390000000000),
([b0,j1,a0,i6,c0,c6,c7,c8],0x10000000000000000001e0000000000),
([b0,a1M,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a20,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a1Q,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a27,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a32,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,l6,a0,c5,c0,g4,c7,c8],0x10200000000000000002000000000004a),
([b0,J1,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a1S,a0,c5,c0,c6,c7,c8],0x102000000000000000000000000000),
([b0,a29,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a35,a0,c5,c0,c6,c7,c8],0x1020000000000020000000000000000),
([b0,a2g,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a36,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,L0,a0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,l6,a0,c5,c0,c6,c7,d6],0x100000000000000000000000000004b),
([b0,J1,a0,c5,c0,c6,c7,g6],0x101ae000005b800002a000000001902a00000000059),
([b0,l6,a0,c5,c0,c6,c7,f9],0x10000000000000000000000000000),
([b0,l6,a0,c5,c0,c6,c7,e6],0x102000000000000000000000000000),
([b0,l6,a0,c5,c0,c6,c7,d7],0x10000000202000000000000200028f00000),
([b0,q8,a0,c5,c0,c6,c7,e6],0x100000069f00006f000000000600001ae00000),
([b0,w4,a0,c5,c0,c6,c7,d7],0x1000006069e001ae01ae000200001ae0200200001ae000001c),
([b0,a0,h7,h8,d0,c5,c0,c6],0x10000000000000000000000000000),
([b0,q5,a0,c5,c0,c6,d5,c8],0x10000000000000000000000000000),
([b0,q5,a0,c5,c0,c6,d1,c8],0x10000000000000000000000000000),
([b0,q5,a0,c5,c0,c6,e8,c8],0x10000005cf0000280000000006000000000),
([b0,p0,a0,c5,c0,c6,g7,c8],0x10000000000000000000000000000),
([b0,p0,a0,c5,c0,c6,d1,c8],0x10000000000000000000000000000),
([b0,l6,a0,c5,c0,c6,n4,c8],0x100000000000000000000000000001ad),
([b0,q8,a0,c5,c0,c6,d1,c8],0x10000000000000000000000000000),
([b0,p0,a0,c5,c0,c6,e8,c8],0x100000069900002800000000000007900000),
([b0,q8,a0,c5,c0,c6,e8,c8],0x100000069a000028000000000600001ae00000),
([b0,a0,d9,h8,d0,c5,c0,c7],0x10000000000000000000000000000),
([b0,a0,d9,h7,d0,c5,c0,c8],0x10000000000000000000000000000),
([b0,a0,e4,h8,d0,c5,c6,c7],0x10000000000000000000000000000),
([b0,a0,e4,h7,d0,c5,c6,c8],0x10000000000000000000000000000),
([b0,a0,e4,d9,d0,c5,c7,c8],0x10000000000000000000000000000),
([b0,J0,a0,c5,i7,c6,c7,c8],0x1000000000000000000190000000000),
([b0,o6,a0,c5,c9,c6,c7,c8],0x1000000002800000000000000000000),
([b0,p0,a0,c5,c9,c6,c7,c8],0x100000068c060790000000000000007900000),
([b0,a0,e3,h8,d0,c0,c6,c7],0x10000000000000000000000000000),
([b0,a0,e3,h7,d0,c0,c6,c8],0x10000000000000000000000000000),
([b0,a0,e3,d9,d0,c0,c7,c8],0x10000000000000000000000000000),
([b0,a0,e3,e4,d0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,e3,h8,c5,c0,c6,c7],0x100003dc02fd00000028d02fc0000000000000000),
([b0,a0,e3,d9,c5,c0,c7,c8],0x1000002ab00000002ab00018b0000000000000),
([b0,a0,e3,e4,c5,c6,c7,c8],0x100001802fb02cc00050501d0301980050000000000000),
([b0,q4,a0,i6,c0,c6,c7,c8],0x10000000000000000001e0000000000),
([b0,g8,a0,d3,c9,c6,c7,c8],0x10000000000000000060000000000029),
([b0,g8,a0,c9,c6,c7,e8,c8],0x103030000000502e0000003d02e02e02e00000300002e1),
([b0,a0,e4,h7,c5,c0,c6,c8],0x10002ff000180000002fe001800000000000000),
([b0,a0,e4,d9,c5,c0,c7,c8],0x1000000180000000001980000000000000),
([b0,a0,e3,e4,c0,c6,c7,c8],0x10000002cc00018b000005050000000000000),
([b0,a0,d9,q1,c5,c0,c7,c8],0x10000000000000000000000000000),
([g5,a0,f6,c5,c0,c6,c7,c8],0x100000000000000000000003b0301e0000),
([b0,a0,d9,c5,e5,c0,c7,c8],0x100000400000000000000000000000),
([b0,a0,e4,c5,e5,c6,c7,c8],0x1000007e01a900000001a9000000000000000),
([b0,a0,a21,c5,c0,c6,c7,c8],0x1000000500050000395000000000000000),
([b0,a0,d9,c5,d3,c0,c7,c8],0x10000000000000000000000000000),
([b0,a0,e4,c5,d3,c6,c7,c8],0x10000000002fa0000000000000000000),
([b0,g8,f5,c5,c0,c6,c7,c8],0x1000000000000000000190000000000),
([b0,a0,J2,c5,c0,c6,c7,c8],0x1000000000000039000000000000000),
([b0,a0,h8,c5,k0,c0,c6,c7],0x100001cd01a00000000000000000000000),
([b0,a0,h7,c5,k0,c0,c6,c8],0x1000028c0400000000000000000000000),
([b0,a0,d0,c5,s6,c0,c7,c8],0x1000000000001a04001cb00000000000000),
([b0,a0,d9,c5,k0,c0,c7,c8],0x100001a0400000000000000000000000),
([b0,a0,d0,c5,x6,c0,c7,c8],0x1000000000001a04005a00000000000000),
([b0,a0,d0,c5,n7,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,e4,c5,k0,c6,c7,c8],0x1000007e00000000000000000000000),
([b0,a0,d9,c5,c0,d4,c7,c8],0x10001c00000000000700000000000000),
([b0,a0,d9,c5,c0,e7,c7,c8],0x1001a00000000000000000000000000),
([b0,a0,h8,c5,c0,k1,c6,c7],0x1001cd01a0000000000000000000000000),
([b0,a0,h7,c5,c0,k1,c6,c8],0x10028c040000000000000000000000000),
([b0,a0,d0,c5,c0,s7,c7,c8],0x1000000000001a0401cb000000000000000),
([b0,a0,d9,c5,c0,k1,c7,c8],0x1001a040000000000000000000000000),
([b0,a0,d0,c5,c0,x7,c7,c8],0x1000000000001a0405a000000000000000),
([b0,a0,d0,n8,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,d9,c5,c0,c9,c7,c8],0x10001c007d0007d0000000000000000002a00),
([b0,a0,a1F,c5,c0,c6,c7,c8],0x100001801f050180280500003950505000050000000500),
([b0,a0,a2Y,c5,c0,c6,c7,c8],0x10000005fe0000000000000000000000),
([b0,a0,a2V,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,d0,c5,c0,g0,c7,c8],0x10000000002f001a04901cb00490000000000000),
([b0,a0,h8,c5,c0,c6,c7,k2],0x1001a00000000000000000000000000),
([b0,a0,d0,c5,c0,u2,c7,c8],0x1000000000001a0401cb000000000000000),
([b0,a0,d0,c5,p9,c6,c7,c8],0x10000000000007e0000000000000000),
([b0,a0,d0,r6,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,a1H,c5,c0,c6,c7,c8],0x10000000028001f00000000000007e00000),
([b0,a0,a3h,c5,c0,c6,c7,c8],0x10000006a9000000000000000001fa06a80000),
([b0,a0,a3e,c5,c0,c6,c7,c8],0x100000000000004000000000000000),
([b0,a0,d0,c5,c0,g4,c7,c8],0x101c000002cb000004a0401cb04a0001c00000000000),
([b0,a0,d0,c5,c0,u3,c7,c8],0x1000000000001a0401cb000000000000000),
([b0,a0,d0,c5,r7,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,d0,q0,c0,c6,c7,c8],0x10000000000019c00000000000000000),
([b0,a0,a1G,c5,c0,c6,c7,c8],0x102000000000000000000000000000),
([b0,a0,a3a,c5,c0,c6,c7,c8],0x101c0000069d00000004000000000000000),
([b0,a0,a37,c5,c0,c6,c7,c8],0x100000000000000001ea000000000000),
([b0,a0,G7,c5,c0,c6,c7,c8],0x101cd0000001010000000200000001c01cd00000),
([b0,a0,a3o,c5,c0,c6,c7,c8],0x10000006ba0000000400000000006b906b80000),
([b0,a0,a3l,c5,c0,c6,c7,c8],0x1000000000000040006ad000000000000),
([b0,a0,e3,k0,c0,c6,c7,c8],0x1000000019c000000000000000000000),
([b0,a0,e4,c5,k1,c6,c7,c8],0x1000007e00000000000000000000000),
([b0,a0,d0,c5,c0,c6,c7,c8],0x100000000000004000000000000000),
([b0,a0,d0,c5,c0,c6,c7,d6],0x1000000000004b03e0000000000000000),
([b0,a0,d0,c5,c0,c6,c7,g6],0x10000001eb00002a059001eb000000000000000),
([b0,a0,d0,c5,c0,c6,c7,i9],0x1000000000018001f90000000000000000),
([b0,a0,d0,c5,c0,c6,c7,v2],0x10000000000000000000000000000),
([b0,a0,h7,c5,c0,c6,c8,k3],0x100400000000000000000000000000),
([b0,a0,d0,c5,c0,c6,d5,c8],0x1000000000001ad02c0000000000000000),
([b0,a0,d0,c5,c0,c6,i8,c8],0x10000001eb00002a01f8001eb000000000000000),
([b0,a0,d0,c5,c0,c6,g7,c8],0x1000000000018007f0000000000000000),
([b0,a0,d0,c5,c0,c6,v1,c8],0x10000000000000000000000000000),
([b0,a0,d9,c5,c0,c7,k2,c8],0x101a000000000000000000000000000),
([b0,a0,d9,c5,c0,c7,c8,k3],0x100400000000000000000000000000),
([b0,a0,e4,c5,c6,c7,f7,c8],0x1000000000000003f00000000000000),
([b0,a0,e4,c5,c6,c7,d1,c8],0x10000000007e0000000000000000000),
([b0,a0,e4,c5,c6,c7,k2,c8],0x10000000000000000000000000000),
([b0,a0,e4,c5,c6,c7,e8,c8],0x10303000000002fb000303030007e00000000030),
([b0,a0,e4,c5,c6,c7,c8,k3],0x1007e00000000000000000000000000),
([b0,a0,d0,c5,i7,c6,c7,c8],0x10000001eb000001ec001eb000000000000000),
([b0,a0,e3,c0,d4,c6,c7,c8],0x100000000019b0000000000000000000),
([b0,a0,f6,c5,c9,c6,c7,c8],0x10000001e0010000005000000290001e8005000),
([b0,a0,e3,c0,e7,c6,c7,c8],0x1000019c000000000000000000000000),
([b0,a0,e3,c0,k1,c6,c7,c8],0x1000019c000000000000000000000000),
([b0,a0,e3,c0,c6,c7,k2,c8],0x1019c000000000000000000000000000),
([b0,a0,e3,c0,c6,c7,c8,d2],0x10000000019c005b000000000000000000),
([b0,a0,e3,c0,c6,c7,c8,f9],0x10000000000000000000000000000),
([b0,a0,e3,c0,c6,c7,c8,k3],0x10000000000000000000000000000),
([b0,a0,e3,c0,c6,c7,c8,f8],0x10000000000000000000000000000),
([b0,a0,q1,c5,c0,c6,c7,d6],0x100000000000004f000000000000000),
([b0,a0,q1,c5,c0,c6,d5,c8],0x100000000000004d000000000000000),
([b0,a0,z9,c5,c0,s5,c6,c7],0x1000000000002dc038a0000000000000000),
([b0,a0,C2,c5,c0,g4,c7,c8],0x100002c9002b0002c902b0028a06e0700000000000000),
([b0,a0,a1r,c5,c0,c6,c7,d6],0x100000000000004f000000000000000),
([b0,a0,a1p,c5,c0,c6,d5,c8],0x10000002ee000002004d01b0000000003a00000),
([b0,a0,a2B,c5,c0,c6,g7,c8],0x10000005000001d001e07f0000000007800000),
([b0,a0,c5,u4,q9,c0,c6,c8],0x100006d00003df006d00000000000000006d00),
([b0,a0,c5,a1t,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,k4,c0,c6,c7,c8],0x100000000000005b9000000000000000),
([b0,a0,c5,k4,c0,c6,c7,d6],0x10000000020000059c000000000000000),
([b0,a0,c5,k4,c0,c6,d5,c8],0x1000000000000059b000000000000000),
([b0,a0,c5,q9,k0,c0,c6,c8],0x100002cf04001c000000000000000000000),
([b0,a0,c5,e5,s6,c0,c7,c8],0x100000000400000000000000000000),
([b0,a0,c5,e5,n7,c6,c7,c8],0x1000000001c00000000000000000000),
([b0,a0,c5,G9,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,d0,i6,c0,c6,c7,c8],0x10000000000001cc0000000000000000),
([b0,a0,c5,q9,c0,m7,c6,c8],0x100000001c000000000000000000000),
([b0,a0,c5,H4,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,e5,c0,g0,c7,c8],0x1000000004900000000000000000000),
([b0,a0,c5,a1L,c0,c6,c7,c8],0x10200001b05ba003a00003a03a003a0000000000000),
([b0,a0,c5,a2K,c0,c6,c7,c8],0x10200001b048a003a00003a03a48a01b0003a000000100000),
([b0,a0,c5,a1U,c0,c6,c7,c8],0x10200006d078006d00006d06d000020000006d00000),
([b0,a0,c5,a3f,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,e5,c0,g4,c7,c8],0x101c0000004a0400000000000000000000),
([b0,a0,c5,H0,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,e5,c0,J3,c7,c8],0x101c0000001a0400000000000000000000),
([b0,a0,c5,H5,c0,c6,c7,c8],0x100000000000000000000001000000),
([b0,a0,c5,a1V,c0,c6,c7,c8],0x1003e800106f03e806c02cf00106c06c06c006c02cf02000001c06c00000),
([b0,a0,c5,a3m,c0,c6,c7,c8],0x10000106f06af006c000006c06f006ae0000001000000),
([b0,a0,c5,e5,c0,c6,c7,d6],0x1000000003e00000000000000000000),
([b0,a0,c5,e5,c0,c6,c7,i9],0x1000000001f900000000000000000000),
([b0,a0,c5,q9,c0,c6,c8,m8],0x10040000001c00000000000000000000),
([b0,a0,c5,e5,c0,c6,d5,c8],0x1000000002c00000000000000000000),
([b0,a0,c5,e5,c0,c6,g7,c8],0x1000000007800000000000000000000),
([b0,a0,f5,c0,c9,c6,c7,c8],0x1000000000000000000000000002900),
([b0,a0,c5,d3,s6,c0,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,n7,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,J4,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,a23,c0,c6,c7,c8],0x100000000000005bd000000000000000),
([b0,a0,c5,a2b,c0,c6,c7,c8],0x10000005cd0000600001f00000000000000),
([b0,a0,c5,d3,c0,g0,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,a2c,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,K2,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,a2z,c0,c6,c7,c8],0x1000000000000000000000007900000),
([b0,a0,c5,a3i,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,g4,c7,c8],0x101ca00000001ca000000000000000000100),
([b0,a0,c5,a2i,c0,c6,c7,c8],0x1060003f8005dc00005f00002b00000000000000),
([b0,a0,c5,a2k,c0,c6,c7,c8],0x1020000000000005de000000000000000),
([b0,a0,c5,a2A,c0,c6,c7,c8],0x1000000000000000000000001ae00000),
([b0,a0,c5,a3p,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,d6],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,p6],0x10000001d8000000002900000000000000),
([b0,a0,c5,d3,c0,c6,c7,i9],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,c7,K1],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,d5,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,p5,c8],0x10000001cf000000002900000000000000),
([b0,a0,c5,d3,c0,c6,g7,c8],0x10000000000000000000000000000),
([b0,a0,c5,d3,c0,c6,K0,c8],0x10000000000000000000000000000),
([b0,a0,c5,I5,k0,c0,c6,c7],0x1000001a00000000000000000000000),
([b0,a0,c5,C9,k0,c0,c6,c8],0x100000400000000000000000000000),
([b0,a0,c5,s6,k0,c0,c7,c8],0x100001a0400000000000000000000000),
([b0,a0,c5,n7,k0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,a1E,c0,c6,c7,c8],0x100000000040000000000000000000),
([b0,a0,c5,D3,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,a1W,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,k0,c0,c6,c7,c8],0x100000000040000000000000000000),
([b0,e3,f5,d0,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,C5,c0,g0,c7,c8],0x1000001e9000018900048b01b01b01b000000003000700),
([b0,a0,c5,a1s,c0,c6,c7,d6],0x10000000004f0000000000000000000),
([b0,a0,c5,a1I,c0,c6,c7,g6],0x1000000000190000500590000000000000),
([b0,a0,c5,a1q,c0,c6,d5,c8],0x10000000004d000000180000000000000),
([b0,a0,c5,c0,m6,c6,c7,c8],0x10000000005bc0000000000000000000),
([b0,a0,c5,c0,m6,c6,c7,d6],0x100000000059e0000000000000000000),
([b0,a0,c5,c0,m6,c6,d5,c8],0x100000000059d0000000000000000000),
([b0,a0,c5,c0,d4,s7,c7,c8],0x1000001c00003ea0000000000000000000),
([b0,a0,n8,c0,d4,c6,c7,c8],0x100000000019b0000000000000000000),
([b0,a0,c5,c0,a2r,c6,c7,c8],0x10000000004880000488001f0000000000000),
([b0,a0,c5,c0,d4,g0,c7,c8],0x101c90001c90490000700002b002b0000000000000),
([b0,a0,c5,c0,a24,c6,c7,c8],0x103eb000000000005bf05be0201b0000000000000),
([b0,a0,c5,c0,a2L,c6,c7,c8],0x10000000005f90000000000000000000),
([b0,a0,c5,c0,d4,g4,c7,c8],0x101c00001c00004a0000000000000000000),
([b0,a0,c5,c0,a25,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a26,c6,c7,c8],0x1000000000000018c00018c000000000000),
([b0,a0,c5,c0,d4,J7,c7,c8],0x101c00001c00002ac0000000000000000000),
([b0,a0,c5,c0,a2P,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a38,c6,c7,c8],0x1000000000000069b0010000000000000),
([b0,a0,c5,c0,a2a,c6,c7,c8],0x100000000000005cc02001af000000000000),
([b0,a0,c5,c0,a3n,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,d6],0x100000000000005a90010000000000000),
([b0,a0,c5,c0,d4,c6,c7,g6],0x10000000000000000000000000000),
([b0,a0,c5,c0,d4,c6,c7,p4],0x1000000000000038900480000000000000),
([b0,a0,c5,c0,d4,c6,c7,J6],0x10000000000000000000000000000),
([b0,a0,c5,c0,d4,c6,d5,c8],0x1000000000000059f0010000000000000),
([b0,a0,c5,c0,d4,c6,i8,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,d4,c6,p3,c8],0x1000000000000038800480000000000000),
([b0,a0,c5,c0,d4,c6,J5,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,s5,k1,c6,c7],0x1002dc01a0000000000000000000000000),
([b0,a0,c5,c0,e7,s7,c7,c8],0x100001a000000000000000000000000),
([b0,a0,n8,c0,e7,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,G8,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,s5,n0,c6,c7],0x10000000000000000000000000000),
([b0,a0,c5,c0,H1,c6,c7,c8],0x100000000000020000000000000000),
([b0,a0,c5,c0,e7,g0,c7,c8],0x100001a04900000000000000000000000),
([b0,a0,c5,c0,H2,c6,c7,c8],0x100000000000060006000000003ee00000),
([b0,a0,c5,c0,s5,c6,c7,l7],0x1001a00000000000000000000000000),
([b0,a0,c5,c0,e7,K6,c7,c8],0x100001a0400000000000000000000000),
([b0,a0,c5,c0,e7,g4,c7,c8],0x103cb0004a01c000000000000000000007000),
([b0,a0,c5,c0,a2j,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a2E,c6,c7,c8],0x1020000000000000000000002f000000),
([b0,a0,c5,c0,a2l,c6,c7,c8],0x10000000005df0000000000000000000),
([b0,a0,c5,c0,a3b,c6,c7,c8],0x102000000000000000000000000000),
([b0,a0,c5,c0,a2J,c6,c7,c8],0x10000000000020200200000000702dc00000),
([b0,a0,c5,c0,a3q,c6,c7,c8],0x1000000000006060006000000006bb00000),
([b0,a0,c5,c0,e7,c6,c7,d6],0x100004b000000000000000000000000),
([b0,a0,c5,c0,e7,c6,c7,g6],0x1000018c007a0007a00007a002a0000000000000),
([b0,a0,c5,c0,e7,c6,d5,c8],0x100001ad000000000000000000000000),
([b0,a0,c5,c0,e7,c6,i8,c8],0x100001f8007a0007a00007a002a0000000000000),
([b0,a0,c5,c0,D0,k1,c6,c7],0x10001a0000000000000000000000000),
([b0,a0,c5,c0,I6,k1,c6,c8],0x100040000000000000000000000000),
([b0,a0,c5,c0,s7,k1,c7,c8],0x1001a040000000000000000000000000),
([b0,a0,n8,c0,k1,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a22,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,D1,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,k1,c6,c7,c8],0x100000040000000000000000000000),
([b0,a0,c5,c0,a2e,c6,c7,c8],0x1000000395000505003ef50500001ee00050006d00000),
([b0,a0,c5,c0,c9,g0,c7,c8],0x10000049000000049000000000000002b0490),
([b0,a0,c5,c0,a2M,c6,c7,c8],0x1000000395001c8050000505000000000000050),
([b0,a0,c5,c0,c9,g4,c7,c8],0x107d0004a01c0007d00007d00000000000007002b0),
([b0,a0,c5,c0,a2m,c6,c7,c8],0x1000000395000505050050000000500000000),
([b0,a0,c5,c0,a2R,c6,c7,c8],0x10000003900000000000000002f0000050),
([b0,a0,c5,c0,D7,c6,c7,c8],0x10048f0050503950501c80505050505050048f000050002ae000050),
([b0,a0,c5,c0,c9,c6,c7,d6],0x1000003e04f00600002800000000000000100),
([b0,a0,c5,c0,c9,c6,d5,c8],0x100000104d000000300000000000000100),
([b0,a0,c5,c0,a1N,m7,c6,c8],0x100001c000000000000000000000000),
([b0,a0,c5,c0,G6,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a2u,n0,c6,c7],0x10000000000000000000000000000),
([b0,a0,c5,c0,m7,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,n0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,a1y,c6,c7,c8],0x100000040000000000000000000000),
([b0,a0,c5,c0,c6,c7,d5,d6],0x1000000000000202000000000000000),
([b0,a0,c5,p9,c6,c7,f7,c8],0x100000000003f000000000000000000),
([b0,a0,c5,c0,c6,c7,p5,c8],0x1003a00001cf00001cf0000030000000000000),
([b0,a0,c5,c0,c6,c7,a2C,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2W,c8],0x100000000003000000000000000000),
([b0,a0,c5,c0,c6,c7,H3,c8],0x100000000000002000000000000000),
([b0,a0,c5,c0,c6,c7,a2f,c8],0x106c000000101005d90006c06c06f018c0060000006c0000),
([b0,a0,c5,c0,c6,c7,a2Q,c8],0x100000000000000000000001000000),
([b0,a0,c5,c0,c6,c7,a39,c8],0x1002ad00006c03000300000301f80000001000000),
([b0,a0,c5,c0,c6,c7,f7,d6],0x100000000003d8000103d800000000000000),
([b0,a0,c5,c0,c6,c7,f7,i9],0x100000000003f000303f0480000000000000),
([b0,a0,c5,c0,g0,c7,k2,c8],0x101a00000000000490000000000000000),
([b0,a0,c5,p9,c6,c7,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a1J,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,g0,c7,k6,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,p3,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,g0,c7,l7,c8],0x101a000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2Z,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,w7,c8],0x102028f2980200420029800703fa0202028f03fa00000000000000),
([b0,a0,c5,c0,c6,c7,a2N,c8],0x1002ad00000000000000000000000000),
([b0,a0,c5,c0,c6,c7,n4,c8],0x1000004000000000000000000028f0000),
([b0,a0,c5,y1,c6,c7,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3c,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,d6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,n5],0x10202002019d00001b019d0003e019d00000000000000),
([b0,a0,c5,c0,c6,c7,d1,i9],0x10000000000000001b0000000000000),
([b0,a0,c5,c0,c6,c7,d1,D6],0x100000000000001f9001b00000000030000),
([b0,a0,c5,c0,g0,c7,c8,l9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,I7,k2],0x100001a000000000000000000000000),
([b0,a0,c5,c0,u2,c7,k2,c8],0x101a000000000000000000000000000),
([b0,a0,c5,p9,c6,c7,k2,c8],0x10000000000000000000000000000),
([b0,a0,r6,c0,c6,c7,k2,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,D4,c8],0x100000000003f000000000000000000),
([b0,a0,c5,c0,c6,c7,a1X,c8],0x100000400000000000000000000000),
([b0,a0,c5,c0,c6,c7,e8,d6],0x1000000000605aa00002ca02800000000010000),
([b0,a0,c5,c0,c6,c7,e8,i9],0x10000000002e02e00002a802a82e00000000030000),
([b0,a0,c5,c0,c6,c7,H9,c8],0x1000000000030000030000000000000),
([b0,a0,c5,c0,K2,c7,k6,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a1Z,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,y0,c8],0x100000000002e000002e0000000000000),
([b0,a0,c5,c0,c6,c7,a1z,c8],0x100000400000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2n,c8],0x1003fe00000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2S,c8],0x10000000000000600600000002900780000),
([b0,a0,c5,c0,c6,c7,a3d,c8],0x102ae02ad018c000078000780002ae02ae0018c00200001fc002ae0000),
([b0,a0,c5,c0,c6,c7,e0,d6],0x1000000000000060060000000000000),
([b0,a0,c5,c0,c6,c7,I3,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2G,l7],0x100001a000000000000000000000000),
([b0,a0,c5,c0,K6,c7,l7,c8],0x101a000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a1B,c8],0x100000400000000000000000000000),
([b0,a0,c5,c0,c6,c7,a1O,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a2t,c8],0x100000400000000000000000000000),
([b0,a0,c5,c0,g4,c7,c8,k3],0x1004000004a000000000000000000000),
([b0,a0,q0,c0,c6,c7,c8,d2],0x10000000019c005b000000000000000000),
([b0,a0,c5,c0,g4,c7,c8,m8],0x100400000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,p6],0x10003f8001d8000001d8000001d0000000000000),
([b0,a0,c5,c0,g4,c7,c8,l4],0x1001c0000001fb004a000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2D],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2X],0x100000000003b000000000000000000),
([b0,a0,x9,c0,c6,c7,c8,d2],0x100005b000501d005b000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,n5],0x10003e04019d00001d019d000000029800000000000),
([b0,a0,c5,c0,c6,c7,c8,a3g],0x10000000000000000000000000000),
([b0,a0,c5,c0,g4,c7,c8,l5],0x1000000001d001d000000000000000000),
([b0,a0,q0,c0,c6,c7,c8,f9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1K],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,p4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a30],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2d],0x10000000000000000000000003e0000),
([b0,a0,c5,c0,c6,c7,c8,a3j],0x10000000000000000000000001f90000),
([b0,a0,c5,c0,c6,I8,c8,k3],0x100004000000000000000000000000),
([b0,a0,c5,c0,u3,c7,c8,k3],0x100400000000000000000000000000),
([b0,a0,c5,r7,c6,c7,c8,k3],0x10000000000000000000000000000),
([b0,a0,q0,c0,c6,c7,c8,k3],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2h],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,D2],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,a1T,c8,m8],0x100004000000000000000000000000),
([b0,a0,c5,c0,J3,c7,c8,m8],0x100400000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,I0],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1A],0x100004000000000000000000000000),
([b0,a0,c5,c0,J7,c7,c8,l4],0x1001c0000001fb002ac000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,I4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,x8],0x1000000000018a000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2p],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1C],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1P],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2v],0x10000000000000000000000000000),
([b0,a0,c5,c0,J8,c7,c8,l5],0x100000000003000000000000000000),
([b0,a0,x9,c0,c6,c7,c8,l5],0x100005da00050003000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,C8],0x10003e04000000000000000000003e0000),
([b0,a0,c5,c0,K8,c7,c8,l9],0x10000000000000000000000000000),
([b0,a0,c5,y1,c6,c7,c8,l9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1D],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a1R],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2x],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a28],0x1000040000003000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a2H],0x100004000000000000000000000000),
([b0,a0,c5,c0,c6,c7,c8,a33],0x10000000000000000000000000000),
([b0,a0,c5,c0,g4,c7,d2,f9],0x100000001fb0001d000000000000000000),
([b0,a0,c5,c0,c6,c7,d6,d2],0x1003e000000001d000000000000000000),
([b0,a0,c5,c0,g4,c7,d2,e6],0x100000001fb0001d000001d0000000000000),
([b0,a0,c5,c0,c6,c7,g6,d2],0x100005b0000005b000001d0000000000000),
([b0,a0,c5,c0,c6,c7,d6,f9],0x10000000000000000000000000000),
([b0,a0,c5,c0,g4,c7,d2,d7],0x1040040001c01fb04a01d01d0000000201a800001c001c00001c),
([b0,a0,c5,c0,c6,c7,d2,C3],0x100000000005b000000000000000000),
([b0,a0,c5,c0,c6,c7,g6,f9],0x100001ce0000001ce000001d0000000000000),
([b0,a0,c5,c0,c6,c7,d6,e6],0x1003e00000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6,I0],0x1003e00000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6,f8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6,I4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6,d7],0x10000000000000000000000003e0000),
([b0,a0,c5,c0,c6,c7,d6,C8],0x10003e0000000000000000000003e0000),
([b0,a0,c5,c0,c6,c7,g6,D2],0x100001ce0000001ce000001d0000000000000),
([b0,a0,c5,c0,c6,c7,g6,f8],0x1000018a00000018a000003b0000000000000),
([b0,a0,c5,c0,c6,c7,g6,x8],0x1000018a00000018a000001d0000000000000),
([b0,a0,c5,c0,c6,c7,d2,o8],0x100000000001d000001d0000000000000),
([b0,a0,c5,c0,c6,c7,d2,l9],0x10000000001d01d000000000000000000),
([b0,a0,c5,c0,c6,c7,d2,p7],0x10000000001d01d000001d002000000000001),
([b0,a0,c5,c0,c6,c7,C3,f8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,f9,l4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,e6,l4],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,e6,l5],0x100000000001d000001d0000000000000),
([b0,a0,c5,c0,c6,c7,e6,p8],0x10000000000000000000000002d0000),
([b0,a0,c5,c0,c6,c7,m8,d7],0x100000400001d01d00000002020000001c0000),
([b0,a0,c5,c0,c6,c7,o8,f8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,f8,l9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,f8,p7],0x1000000000303000003003d00000000000),
([b0,a0,c5,c0,c6,c7,l4,d7],0x100000401c0000000000001a80000001c0000),
([b0,a0,c5,c0,c6,c7,x5,d7],0x1000000000000000002020000002d0000),
([b0,a0,c5,c0,c6,d5,f7,c8],0x100000000003000000000000000000),
([b0,a0,c5,c0,g0,f7,d1,c8],0x1000000003003000000000000000000),
([b0,a0,c5,c0,c6,d5,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,f7,g7,c8],0x100000000003f000000000000000000),
([b0,a0,c5,c0,c6,C1,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,e8,c8],0x1000000000030000030000000000000),
([b0,a0,c5,c0,c6,d5,H9,c8],0x1000000000030000030000000000000),
([b0,a0,c5,c0,c6,d5,e0,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,I3,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,d6],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,d2],0x1002c0100000003cf001003cf00000000000000),
([b0,a0,c5,c0,c6,d5,c8,f9],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,e6],0x1002000000000000000000000100000),
([b0,a0,c5,c0,c6,d5,c8,f8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8,d7],0x100000000000000000000000102c0000),
([b0,a0,c5,c0,c6,d5,c8,C8],0x10001ad000000000000000000001010000),
([b0,a0,c5,c0,g0,d1,e0,c8],0x10000000001e900000000000000070000),
([b0,a0,c5,c0,c6,g7,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,g0,d1,c8,d7],0x1001a01a000000000000000000001a8070000),
([b0,a0,c5,c0,c6,C1,e8,c8],0x100000000002e000002e0000000000000),
([b0,a0,c5,c0,c6,i8,c8,d2],0x100005b0000005b000002b0000000000000),
([b0,a0,c5,c0,c6,i8,c8,f9],0x100001ce0000001ce000002a0000000000000),
([b0,a0,c5,c0,c6,i8,c8,f8],0x1000018a00000018a000003de0000000000000),
([b0,a0,c5,c0,c6,f7,k6,c8],0x100000000003000003000000003ec00000),
([b0,a0,c5,c0,c6,g7,D4,c8],0x100000000003f000000000000000000),
([b0,a0,c5,c0,c6,g7,e8,c8],0x100000000002e000002e0000000000000),
([b0,a0,c5,c0,c6,g7,y0,c8],0x100000000002e000002e0000000000000),
([b0,a0,c5,c0,c6,d1,m9,c8],0x100000000003000000000000000000),
([b0,a0,c5,c0,c6,n4,c8,d2],0x1002070007001ad002d9002f002d900000000000000),
([b0,a0,c5,c0,c6,d1,c8,l5],0x100000000003000000000000000000),
([b0,a0,c5,c0,c6,d1,c8,p8],0x100000000000000000000000010000),
([b0,a0,c5,c0,c6,d1,d2,d7],0x1000270041a801a1a8001a80703f9002028b03f90000000000100001c),
([b0,a0,c5,c0,c6,d1,e6,d7],0x10002ad0001a002005fc000002dd00200000020100001),
([b0,a0,c5,c0,c6,d1,f8,d7],0x10000001a000000203002de000000001a8010000),
([b0,a0,c5,c0,c6,e8,m9,c8],0x1000000000030000030000000000000),
([b0,a0,c5,c0,c6,D5,c8,d2],0x100005b000501f8005b000002b0000000000000),
([b0,a0,c5,c0,c6,e8,c8,l5],0x1000000000030000030000000000000),
([b0,a0,c5,c0,c6,e8,c8,p8],0x1000000000030000030000000002d0000),
([b0,a0,c5,c0,c6,e8,d2,d7],0x100000403fc000703fc000002da002028b00000018800001),
([b0,a0,c5,c0,c6,e8,f8,d7],0x1000003d000003000003003d030000002d0000),
([b0,a0,c5,c0,c6,k6,e0,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,k6,c8,d7],0x1000004c04003003000003004c00000028b0100004c),
([b0,a0,c5,c0,c6,e0,c8,l9],0x1000000000000000000000001d00000),
([b0,a0,c5,c0,c6,e0,c8,p7],0x1000000003003000003003d0000001d00000),
([b0,a0,c5,c0,c6,e0,d2,d7],0x1038003fe1d0041d03fd000001d01d0703fd02db01d00700000070000),
([b0,a0,c5,c0,c6,e0,e6,d7],0x10002ad0000000000000060000001d02f0000),
([b0,a0,c5,c0,c6,l7,c8,d7],0x10000004000000000000000007070000),
([b0,a0,c5,c0,c6,x4,c8,d7],0x1000000000000000000000007070000),
([b0,a0,c5,c0,v0,c7,d1,c8],0x100000189049001b000204904001b00049000001b0000203da),
([b0,a0,c5,c0,r8,c7,c8,d2],0x10028a006e3ff00001a002b0001000000002f0000000),
([b0,a0,c5,c0,r9,c7,d1,c8],0x1000001890000000040000000000703002900),
([b0,a0,c5,c0,u9,c7,c8,d2],0x1001d401d04a04a004a01a07002b01d002b02b001d00070004a0004a002cb),
([b0,a0,c5,i7,d4,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,s9,d4,c9,c6,c7,c8],0x100000019b0000010199000000000290000000),
([b0,a0,c5,d4,r5,c6,c7,c8],0x100000019b0000000000000000000000),
([b0,a0,c5,i7,e7,c6,c7,c8],0x100001ec007a0007a00007a000000000000000),
([b0,a0,c5,m6,c9,c6,c7,c8],0x10000002aa000000280000000000000000),
([b0,a0,c5,i7,D1,c6,c7,c8],0x100001ec007a0007a00007a000000000000000),
([b0,a0,c5,i7,c6,c7,c8,d2],0x100005b0000005b000000000000000000),
([b0,a0,c5,i7,c6,c7,c8,f9],0x100001ce0000001ce000000000000000000),
([b0,a0,c5,i7,c6,c7,c8,f8],0x1000018a00000018a000000000000000000),
([b0,a0,c5,i7,c6,c7,c8,x8],0x1000018a00000018a000000000000000000),
([b0,a0,c5,r5,c6,c7,c8,f8],0x10000000000000000000000000000),
([b0,a0,c5,c9,c6,c7,g7,c8],0x10000000050501e000000000006000790000),
([b0,a0,c5,c9,c6,c7,m9,c8],0x100000000005ca01000000000060000000),
([b0,a0,c5,J9,c6,c7,c8,d2],0x100005b000501ec005b000000000000000000),
([b0,a0,c5,c9,c6,c7,c8,l4],0x100000000005cb000100000000480000000),
([b0,a0,c5,c9,c6,c7,c8,p8],0x1000000000068e0000000000060002d0000),
([b0,a0,c5,c9,c6,c7,f9,f8],0x1000000000000028000000000000000),
([b0,a0,c5,c9,c6,c7,e6,f8],0x100000000000002d048e000000000100000),
([b0,a0,c5,c9,c6,c7,f8,d7],0x10000000500068f0002d000002de0002801002d0000),
([b0,a0,c5,c9,c6,d1,e0,c8],0x10000000001c805fb0600000000000001b00001f),
([b0,a0,c5,c9,c6,e0,c8,d7],0x100000001c801b0068d00000000000606f02db00000),
([j1,a0,f6,c5,c0,c6,c7,c8],0x10000000000000000000000001e0000),
([b0,a0,e5,i6,c0,c6,c7,c8],0x10000000000001cc0000000000000000),
([b0,a0,q2,d3,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,k4,c0,c9,c6,c7,c8],0x10000002a90060000300000000000000100),
([b0,a0,i6,d3,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,z0,d3,c9,c6,c7,c8],0x10000000000006000000000000000290),
([b0,a0,q2,c0,c6,c7,e8,c8],0x1030300000002e02e000502e00006d003000030000),
([b0,a0,i6,D3,c0,c6,c7,c8],0x1000000001cc00000000000000000000),
([b0,a0,i6,c0,c6,c7,f7,c8],0x100000000003f000303f00000000000000),
([b0,a0,i6,c0,c6,c7,d1,c8],0x10000000000000000000000000000),
([b0,a0,i6,c0,c6,c7,e8,c8],0x1030300000002e02e001cc002e000000000030000),
([b0,a0,i6,c0,c6,c7,y0,c8],0x1030300000002e02e00002e02e00000000030000),
([b0,I9,f5,c5,c0,c6,c7,c8],0x1000000000000000000190000000000),
([b0,a0,d3,d4,c9,c6,c7,c8],0x10000005bb04806000290290000000000000000),
([b0,a0,d3,c9,c6,c7,e0,c8],0x10606000000005ed06000000000000600006028),
([b0,a0,d3,c9,c6,c7,c8,f8],0x100602800000000002800000000048000001018),
([b0,h8,d0,c5,d3,c0,c6,c7],0x10000000000000000000000000000),
([b0,h7,d0,c5,d3,c0,c6,c8],0x10000000000000000000000000000),
([b0,d9,d0,c5,d3,c0,c7,c8],0x10000000000000000000000000000),
([b0,e4,d0,c5,d3,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,c0,K7,c6,c7,d1,c8],0x100000000501cc00001e90000000000030000),
([b0,a0,c0,c9,c6,c7,k6,c8],0x1003000000005ec02800000000000003000290),
([b0,a0,c0,c9,c6,c7,c8,g6],0x10000019005051d0019003b00190003b1d00003b001d000010),
([b0,a0,c0,c9,c6,c7,c8,o8],0x10000000000000600000000001d0000290),
([b0,a0,c0,c9,c6,c7,c8,p7],0x10000000300068800303030003d00003001d000010),
([b0,a0,c0,c9,c6,c7,d2,e6],0x101d01d01d001d0005005e80001fc0001d00000000000018),
([b0,a0,c0,c9,c6,c7,e6,d7],0x10000000500068b0000006f002dd00001d0000010),
([b0,a0,c0,c9,c6,f7,e8,c8],0x100300000003ef505d80100303000302800030000000),
([b0,a0,c0,c9,c6,e8,e0,c8],0x10303000000001fd03d0002e1fd0002800002e600300001f0),
([b0,a0,c0,c9,c6,e8,c8,d7],0x10000048d00501b0048d0303003002803d0300030302da000010),
([b0,f5,d0,c5,c0,c6,c7,c8],0x1000000000001ea00000000000000000),
([b0,e3,d0,d3,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,a0,d4,c9,c6,c7,e8,c8],0x10101000000019905c8010000002901990002800000001),
([b0,a0,d4,c9,c6,c7,c8,e6],0x10010100000005c900010002900000000000018),
([b0,a0,c9,c6,c7,e8,c8,f8],0x10002d002d00000003d002d05ff03d02802802d000103d02d01000),
([b0,a0,c9,c6,c7,e0,c8,e6],0x100001d0000000000068a0600606000601fc010000),
([o6,a0,f6,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,h8,d0,c5,c0,c6,c7,d1],0x1000000001cd0001cd00000000000000000),
([b0,d9,d0,c5,c0,c7,d1,c8],0x10000000001ed00040000000000000000),
([b0,e4,d0,c5,c6,c7,d1,c8],0x10000000007e0007e0000000000000000),
([b0,e3,d0,c0,c6,c7,d1,c8],0x10000000000000000001ed0000000000),
([b0,d0,c5,w0,c0,c6,c7,c8],0x10000000000000000000000000000),
([b0,w3,c5,d3,c0,c6,c7,c8],0x100000000000002fa000000000000000),
([b0,f5,c5,c0,d4,c6,c7,c8],0x10000000000000000000000000000),
([b0,f5,c5,c0,e7,c6,c7,c8],0x100001ea000000000000000000000000),
([b0,f5,c5,c0,D1,c6,c7,c8],0x100001ea000000000000000000000000),
([b0,f5,c5,c0,c6,c7,c8,d2],0x100000000005b000002b0000000000000),
([b0,f5,c5,c0,c6,c7,c8,f9],0x10000000000000000000000000000),
([b0,f5,c5,c0,c6,c7,c8,D2],0x10000000000000000000000000000),
([b0,f5,c5,c0,c6,c7,c8,f8],0x10000000000000000000000000000),
([a0,e4,f6,d0,c5,c6,c7,c8],0x10000000000000000000000000000),
([b0,w3,c5,c0,c6,c7,d1,c8],0x100000000000003e9000000000000000),
([b0,d0,c5,c0,g0,c7,d1,c8],0x100000000000003db03da0004900000000000),
([b0,d0,c5,c0,c6,c7,k6,c8],0x1004c000000000001ed069000000004c000000),
([b0,d0,c5,c0,c6,f7,d1,c8],0x100000000005ac0001ed01ed00000000000000),
([b0,d0,c5,c0,c6,d1,e0,c8],0x10000000000001ed0001f0000000000000),
([b0,d0,c5,c0,c6,d1,c8,d7],0x1000000000001ed0104c00000000001c00000),
([a0,K3,f6,c5,c0,c6,c7,c8],0x100000000000000003b01e801e0000000000),
([b0,d0,d3,c0,c9,c6,c7,c8],0x10000005af0180280000000000000018000000),
([a0,h8,d0,c5,c0,d4,c6,c7],0x10000000000000000000000000000),
([a0,h7,d0,c5,c0,d4,c6,c8],0x10000000000000000000000000000),
([a0,d9,d0,c5,c0,d4,c7,c8],0x10000000000000000000000000000),
([a0,e4,d0,c5,d4,c6,c7,c8],0x10000000000000000000000000000),
([a0,f6,d0,c5,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0,h7,d0,c5,c0,c6,c8,d2],0x10000000000028c00000000000000000),
([a0,d9,d0,c5,c0,c7,c8,d2],0x1000000000001a00000000000000000),
([a0,e4,d0,c5,c6,c7,c8,d2],0x10000000000000000000000000000),
([a0,e3,d0,c0,d4,c6,c7,c8],0x10000000000000000000000000000),
([a0,e3,d0,c0,c6,c7,c8,d2],0x10000000000019c00000000000000000),
([a0,d0,c5,v9,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0,f6,c5,e5,c0,c6,c7,c8],0x1000000001fa00000000000000000000),
([a0,v8,c5,c0,d4,c6,c7,c8],0x100000000019b0000000000000000000),
([a0,v8,c5,c0,c6,c7,c8,d2],0x1000000002d8005b000000000000000000),
([a0,f6,c5,d3,c0,c6,c7,c8],0x10000000000000000000000000000),
([a0,f6,c5,D3,c0,c6,c7,c8],0x1000000001fa00000000000000000000),
([a0,f6,c5,c0,c6,c7,f7,c8],0x100000000003f000000000000000000),
([a0,f6,c5,c0,c6,c7,d1,c8],0x10000000000000001b0000000000000),
([a0,f6,c5,c0,c6,c7,D4,c8],0x100000000003f000000000000000000),
([a0,f6,c5,c0,c6,c7,e8,c8],0x1030300000002e02e00001e801e82e000002e00000000),
([a0,d0,c5,c0,g4,c7,c8,d2],0x10001c000003d9002cb0000004a000000001c0000),
([a0,d0,c5,c0,c6,c7,c8,l4],0x10000000000000000000000000000),
([a0,d0,c5,c0,c6,c7,d2,f9],0x10000000000000000000000000000),
([a0,d0,c5,c0,c6,c7,d2,e6],0x1001000000005ae000001800000000010000),
([a0,d0,c5,c0,c6,c7,d2,d7],0x101c001c001c00000010010000000000000010),
([a0,d0,c5,d4,c9,c6,c7,c8],0x10000005ab00000180100000000000100000),
([d0,c5,d3,c0,d4,c6,c7,c8],0x10000000000000000000000000000),
([d0,c5,d3,c0,c6,c7,c8,d2],0x10001000004c005ad0004c00000001800000000),
([d0,c5,c0,d4,c6,c7,d1,c8],0x10000000000000000001c00010000000),
([d0,c5,c0,c6,c7,d1,c8,d2],0x100000001c0000000000104c01ed000000000),
([b0,a0,c5,d3,c0,c6,c7,d2,d7],0x1000001ca00000006028b000000000000000000000001),
([b0,a0,c5,c0,d4,c6,d1,c8,d7],0x10000001c9001a803eb000000000000000000000000000),
([b0,a0,c5,c0,c9,c6,c7,d2,d7],0x1000007d0000702990002db0001d002da000000000000000000),
([b0,a0,c5,c0,c9,c6,d1,c8,d7],0x100000000200002de000002dd03000000000000000000),
([b0,a0,c5,c0,g0,c7,d1,c8,d2],0x10020001a800400000000000000000000000000000),
([b0,a0,c5,c0,g4,c7,d1,c8,d2],0x10020001a800001be0000000000000000000000000001c),
([b0,a0,c5,c0,c6,c7,d1,c8,l4],0x1000001a8004001c9000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,d1,d2,e6],0x100020000001a0000000000000000000000000001),
([b0,a0,c5,c0,c6,c7,d1,e6,f8],0x1000000000000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,k6,c8,d2],0x10000028b001ca001be0000000000000000000000000004c),
([b0,a0,c5,c0,c6,d1,e0,c8,d2],0x10000701d00400000000000000000000000000000),
([b0,a0,c5,c0,c6,e8,e0,c8,d2],0x1000001d00400000000000000000000000000000),
([b0,a0,c5,d4,c9,c6,c7,d1,c8],0x1000002b00000001b000002900000000000000000001),
([b0,a0,c5,c9,c6,c7,d1,c8,f8],0x1000002de000000000000028000000000000000000),
([b0,a0,c5,c9,c6,c7,e0,c8,d2],0x1000002db007d00000000001fc0000000000000000000),
([b0,a0,d3,c0,c9,c6,c7,c8,d2],0x10000000000048000002b01d000000000000000000018),
([b0,a0,c0,c9,c6,c7,d1,c8,e6],0x1000002dd00000000000000600000000000000000),
([b0,a0,c0,c9,c6,c7,e8,c8,d2],0x10001d0302da007d000000000100000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D7 : List StD := ([
([g5,b0,a0,c0,r8,c7,c8],0x10000001f0000000000028a0000),
([g5,b0,a0,c9,c6,c7,i9],0x10000005000000000002a80000),
([g5,b0,a0,c9,c6,g7,c8],0x1000000500000000003b00000),
([o9,b0,a0,c9,c6,c7,f8],0x100000059803b000000000030000),
([b0,a0,d9,h7,h8,c5,c0],0x1000000000000000000000),
([b0,a0,e4,h7,h8,c5,c6],0x1000000000000000000000),
([b0,a0,e4,d9,h8,c5,c7],0x1000000000000000000000),
([b0,a0,e4,d9,h7,c5,c8],0x1000000000000000000000),
([b0,g8,a0,c5,r9,c7,c8],0x10000000000000000000007),
([b0,a0,e3,h7,h8,c0,c6],0x1000000000000000000000),
([b0,a0,e3,d9,h8,c0,c7],0x1000000000000000000000),
([b0,a0,e3,d9,h7,c0,c8],0x1000000000000000000000),
([b0,a0,e3,e4,h8,c6,c7],0x1000000000000000000000),
([b0,a0,e3,e4,h7,c6,c8],0x1000000000000000000000),
([b0,a0,e3,e4,d9,c7,c8],0x1000000000000000000000),
([b0,g8,a0,c9,c6,c7,g6],0x10000005000000000000000),
([b0,g8,a0,c9,c6,i8,c8],0x10000005000000000000000),
([b0,p0,a0,c9,c6,e8,c8],0x100000058b00000000000790000),
([b0,a0,h7,c5,n7,c6,c8],0x1000000000000000000000),
([b0,a0,d9,c5,n7,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,s6,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,x6,c7,c8],0x1000000000000000000000),
([b0,a0,h8,n8,c0,c6,c7],0x1000000000000000000000),
([b0,a0,d9,n8,c0,c7,c8],0x1000000000000000000000),
([b0,a0,h8,r6,c0,c6,c7],0x1000000000000000000000),
([b0,a0,h7,c5,r7,c6,c8],0x1000000000000000000000),
([b0,a0,e4,c5,s7,c7,c8],0x1000000000000000000000),
([b0,a0,e3,s6,c0,c7,c8],0x1000000000000000000000),
([b0,a0,d9,c5,p9,c7,c8],0x1000000000000000000000),
([b0,a0,d9,r6,c0,c7,c8],0x1000000000000000000000),
([b0,a0,d9,c5,r7,c7,c8],0x1000000000000000000000),
([b0,a0,d9,q0,c0,c7,c8],0x1000000000000000000000),
([b0,a0,d9,c5,c0,c7,d6],0x1000000000000000000000),
([b0,a0,d9,c5,c0,c7,g6],0x10000002a0002a000000000000),
([b0,a0,d9,c5,c0,c7,i9],0x1000000000000000000000),
([b0,a0,d9,c5,c0,c7,v2],0x1000000000000000000000),
([b0,a0,d9,c5,c0,d5,c8],0x1000000000000000000000),
([b0,a0,d9,c5,c0,i8,c8],0x10000002a0002a000000000000),
([b0,a0,d9,c5,c0,g7,c8],0x1000000000000000000000),
([b0,a0,d9,c5,c0,v1,c8],0x1000000000000000000000),
([b0,a0,e3,x6,c0,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,x7,c7,c8],0x1000000000000000000000),
([b0,a0,e3,n7,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e4,n8,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,g0,c7,c8],0x10000002f000000000000000),
([b0,a0,e4,c5,u2,c7,c8],0x1000000000000000000000),
([b0,a0,e4,r6,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,u3,c7,c8],0x1000000000000000000000),
([b0,a0,e4,q0,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e4,c5,c6,c7,d6],0x1000000000000000000000),
([b0,a0,e4,c5,c6,c7,g6],0x1000000000000000000000),
([b0,a0,e4,c5,c6,d5,c8],0x1000000000000000000000),
([b0,a0,e4,c5,c6,i8,c8],0x1000000000000000000000),
([b0,a0,d9,c5,i7,c7,c8],0x10000000005f000000000000),
([b0,a0,L2,c5,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,s7,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,x7,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,u2,c7,c8],0x1000000000000000000000),
([b0,a0,e3,p9,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,g4,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,u3,c7,c8],0x1000000000000000000000),
([b0,a0,e3,r7,c6,c7,c8],0x1000000000000000000000),
([b0,a0,e3,c0,c6,c7,d6],0x1000000000000000000000),
([b0,a0,e3,c0,c6,c7,i9],0x1000000000000000000000),
([b0,a0,e3,c0,c6,d5,c8],0x1000000000000000000000),
([b0,a0,e3,c0,c6,g7,c8],0x1000000000000000000000),
([g5,a0,f6,c9,c6,c7,c8],0x1000000500000000003b01e80000),
([b0,a0,c5,q9,n7,c6,c8],0x100001c00000000000000000),
([b0,a0,d9,i6,c0,c7,c8],0x1000000000000000000000),
([b0,a0,c5,a3J,c0,c6,c8],0x100007800000000000000000),
([b0,a0,L3,c0,c6,c7,c8],0x1000000000000000000000),
([b0,g8,f5,c9,c6,c7,c8],0x1000000000000000000000),
([b0,a0,J2,c9,c6,c7,c8],0x10000005000000000000000),
([b0,a0,c5,C9,I5,c0,c6],0x1000000000000000000000),
([b0,a0,c5,n7,C9,c6,c8],0x1000000000000000000000),
([b0,a0,c5,n7,s6,c7,c8],0x1000000000000000000000),
([b0,a0,c5,a3G,c0,c7,c8],0x1000000000000000000000),
([b0,e3,f5,h8,c0,c6,c7],0x1000000000000000000000),
([b0,e3,f5,d9,c0,c7,c8],0x1000000000000000000000),
([b0,e3,f5,e4,c6,c7,c8],0x1000000000000000000000),
([b0,a0,n8,c0,s5,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,a3H,c6,c7],0x1000000000000000000000),
([b0,a0,c5,c0,I6,D0,c6],0x1000000000000000000000),
([b0,a0,n8,c0,D0,c6,c7],0x1000000000000000000000),
([b0,a0,n8,c0,s7,c7,c8],0x1000000000000000000000),
([b0,a0,c5,c0,a3F,c7,c8],0x1000000000000000000000),
([b0,a0,c5,p9,g0,c7,c8],0x1000000000000000000000),
([b0,a0,c5,y1,g0,c7,c8],0x1000000000000000000000),
([b0,a0,c5,c0,g0,c7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,g0,c7,n5],0x10203cd000707003cd02000000000000),
([b0,a0,c5,c0,g0,c7,i9],0x1000000000000000000000),
([b0,a0,c5,c0,g0,c7,D6],0x10000000058a01b01b000000030000),
([b0,a0,c5,p9,u2,c7,c8],0x1000000000000000000000),
([b0,a0,r6,c0,c6,c7,I7],0x1000000000000000000000),
([b0,a0,r6,c0,u2,c7,c8],0x1000000000000000000000),
([b0,a0,r6,p9,c6,c7,c8],0x1000000000000000000000),
([a3V,a0,c5,c0,c6,c7,c8],0x1000000000000000000000),
([b0,a0,q0,c0,g4,c7,c8],0x1000000000000000000000),
([b0,a0,x9,c0,g4,c7,c8],0x100001d001d000000000000000),
([b0,a0,c5,r7,c6,I8,c8],0x1000000000000000000000),
([b0,a0,c5,r7,u3,c7,c8],0x1000000000000000000000),
([b0,a0,q0,c0,u3,c7,c8],0x1000000000000000000000),
([b0,a0,q0,r7,c6,c7,c8],0x1000000000000000000000),
([b0,a3K,c5,c0,c6,c7,c8],0x1000000000000000000000),
([b0,a0,x9,c0,J8,c7,c8],0x10000003000000000000000),
([b0,a0,c5,y1,K8,c7,c8],0x1000000000000000000000),
([a3X,a0,c5,c0,c6,c7,c8],0x1000000000000000000000),
([b0,a3O,c5,c0,c6,c7,c8],0x1000000000000000000000),
([b0,a0,c5,c0,g4,c7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,g4,c7,g6],0x10000001d00001d00000000000),
([b0,a0,c5,c0,a3Z,c7,n5],0x1000001d01d000000000000000),
([b0,a0,c5,c0,c6,c7,a3C],0x1000000000000000000000),
([b0,a0,c5,c0,L1,c7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3E],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a44],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,M6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,p6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,M7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,n5],0x1000000000000000000000),
([K9,a0,c5,c0,c6,c7,d2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3W],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a42],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,L7],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,p4],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,M0],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3w],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,M2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3M],0x1000000000000000000000),
([b0,a0,c5,c0,g0,d5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,H7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,I1,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3B,c8],0x1000000000000000000000),
([b0,a0,c5,c0,g4,d5,c8],0x10200000000000000000000),
([b0,a0,c5,c0,L1,d5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3D,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,H8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,I2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,g6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,n5],0x100200000004ec000000000000),
([b0,a0,c5,c0,c6,d5,i9],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,v2],0x1000000000000000000000),
([b0,a0,c5,c0,c6,d5,a3t],0x10000002ee000000000003a0000),
([b0,a0,c5,c0,c6,d5,a3v],0x1000000000000000000000),
([b0,a0,c5,c0,g0,g7,c8],0x1000000000000000000000),
([b0,a0,c5,c0,a3T,n4,c8],0x1000000000000000000000),
([b0,a0,c5,c0,g4,i8,c8],0x10000002b0002ef02b00000000000),
([b0,a0,c5,c0,c6,i8,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,i8,i9],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a43,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,M5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p5,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p5,p6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a41,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,g7,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,g7,g6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,g7,M7],0x10000000004ff01b00000000000),
([b0,a0,c5,c0,c6,g7,a3Y],0x1000000500000000000780000),
([b0,a0,c5,c0,c6,L6,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p3,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,p3,p4],0x1000000000000000000000),
([b0,a0,c5,c0,g4,n4,c8],0x10200000000000000000000),
([b0,a0,c5,c0,c6,L9,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,n4,c8],0x1000000000000000000000),
([b0,L0,c5,c0,c6,d1,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3P,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,n4,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,L9,g6],0x10000004ee00002a00000000000),
([b0,a0,c5,c0,c6,w7,d7],0x10200420003cc00203cc000000000000),
([b0,a0,c5,c0,c6,n4,e6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,L8,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,v1,d6],0x1000000000000000000000),
([b0,a0,c5,c0,g4,D5,c8],0x100002ed002b0002ed02b00000000000),
([b0,a0,c5,c0,c6,a3y,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3r,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,M1,c8],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3S,c8],0x100000030000300000000000),
([b0,a0,c5,c0,c6,a3A,d6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,a3I,g6],0x1000000000000000000000),
([b0,a0,c5,c0,c6,e0,n5],0x1001d000000058801b00000000000),
([b0,a0,c5,c0,a3L,c7,c8],0x1000000000000000000000),
([b0,a0,c5,c0,a3Q,c7,c8],0x1000000000000000000000),
([b0,a0,C2,c0,r8,c7,c8],0x100002c9001f0028a0000000000000),
([b0,a0,c5,C5,r9,c7,c8],0x1000000001c80000000001c800700),
([b0,a0,c5,c0,a40,c7,c8],0x10000000000000000000700),
([b0,a0,c5,c0,a3U,c7,c8],0x107d00007d0007d0000000000001f0),
([b0,a0,c5,C6,c6,c7,d6],0x1000000000000000000000),
([b0,a0,c5,C6,c6,d5,c8],0x1000000000000000000000),
([b0,a0,c5,i7,g4,c7,c8],0x10000007000000000000000),
([b0,a0,c5,i7,c6,c7,d6],0x1000000000000000000000),
([b0,a0,c5,i7,c6,c7,i9],0x1000000000000000000000),
([b0,a0,c5,i7,c6,c7,L7],0x1000000000000000000000),
([b0,a0,c5,i7,c6,d5,c8],0x1000000000000000000000),
([b0,a0,c5,i7,c6,g7,c8],0x1000000000000000000000),
([b0,a0,c5,i7,c6,L6,c8],0x1000000000000000000000),
([b0,a0,c5,d4,r9,c7,c8],0x101c90001c9000007000000000000),
([b0,a0,c5,r5,c6,c7,i9],0x1000000000000000000000),
([b0,a0,c5,r5,c6,g7,c8],0x1000000000000000000000),
([b0,a0,c5,e7,u9,c7,c8],0x103cb0004a000000000000000700),
([b0,a0,c5,J9,g4,c7,c8],0x100004fb007000000000000000),
([b0,a0,c5,a3x,c6,c7,d6],0x1000000000000000000000),
([b0,a0,c5,c9,c6,c7,p4],0x100000000280000000000000),
([b0,a0,c5,a3s,c6,d5,c8],0x10000002ee000000000003a0000),
([b0,a0,c5,c9,c6,p3,c8],0x1000000000000000000000),
([b0,a0,c5,c9,u9,c7,c8],0x107d0004a00007d00000000000702b0),
([b0,a0,C7,c0,c6,c7,d6],0x1000000000000000000000),
([b0,a0,C7,c0,c6,d5,c8],0x1000000000000000000000),
([b0,a0,q2,c0,c6,c7,g6],0x10000000005000000000000),
([b0,a0,q2,c0,c6,i8,c8],0x10000000005000000000000),
([b0,a0,e5,c0,v0,c7,c8],0x100000000490000000000000),
([b0,a0,i6,c0,g0,c7,c8],0x1000000000000000000000),
([b0,a0,i6,c0,c6,c7,d6],0x1000000000000000000000),
([b0,a0,i6,c0,c6,c7,g6],0x1000000000000000000000),
([b0,a0,i6,c0,c6,c7,M6],0x1000000000000000000000),
([b0,a0,i6,c0,c6,d5,c8],0x1000000000000000000000),
([b0,a0,i6,c0,c6,i8,c8],0x1000000000000000000000),
([b0,a0,i6,c0,c6,M5,c8],0x1000000000000000000000),
([b0,a0,d3,c0,r8,c7,c8],0x101ca00000001ca00000000000010),
([b0,a0,i6,i7,c6,c7,c8],0x1000000000000000000000),
([b0,a0,J4,c9,c6,c7,c8],0x10000004ef000000000000000),
([b0,a0,d3,c9,c6,c7,i9],0x1000000000000000000000),
([b0,a0,d3,c9,c6,c7,K1],0x1000000000000000000000),
([b0,a0,d3,c9,c6,g7,c8],0x1000000000000000000000),
([b0,a0,d3,c9,c6,K0,c8],0x1000000000000000000000),
([b0,a0,c0,K7,g0,c7,c8],0x10000058901b001e900000000030000),
([b0,a0,c0,a3z,c6,c7,d6],0x1000000000000000000000),
([b0,a0,c0,c9,c6,c7,p6],0x10000004fd0060000000000000),
([b0,a0,c0,a3u,c6,d5,c8],0x1000000000000000000000),
([b0,a0,c0,c9,c6,p5,c8],0x10000004fc0100000000000000),
([b0,a0,c0,c9,v0,c7,c8],0x100000490000000000000002b0),
([b0,f5,h8,c5,c0,c6,c7],0x1000000000000000000000),
([b0,f5,d9,c5,c0,c7,c8],0x1000000000000000000000),
([b0,f5,e4,c5,c6,c7,c8],0x1000000000000000000000),
([b0,a0,d4,c9,c6,c7,g6],0x100000019b000000000000000),
([b0,a0,d4,c9,c6,c7,J6],0x100000019b000000000000000),
([b0,a0,d4,c9,c6,i8,c8],0x100000019b000000000000000),
([b0,a0,d4,c9,c6,J5,c8],0x100000019b000000000000000),
([b0,a0,c9,c6,c7,e8,i9],0x1000000000502e000000003000),
([b0,a0,c9,c6,c7,g6,f8],0x10000000050018a00000000000),
([b0,a0,c9,c6,c7,g6,x8],0x10000000050018a00000000000),
([b0,a0,c9,c6,c7,e6,l4],0x100000000004f900000000000),
([b0,a0,c9,c6,c7,e6,p8],0x1000000000059a000000002d000),
([b0,a0,c9,c6,c7,o8,f8],0x1000000000000000000000),
([b0,a0,c9,c6,c7,f8,p7],0x1000000000058f003d000000000),
([b0,a0,c9,c6,i8,c8,f8],0x10000000050018a00000000000),
([b0,a0,c9,c6,g7,e8,c8],0x1000000000502e00000000000),
([b0,a0,c9,c6,g7,y0,c8],0x1000000000502e00000000000),
([b0,a0,c9,c6,e8,m9,c8],0x100000000004f800000000000),
([b0,a0,c9,c6,e8,c8,p8],0x1000000000058d000000002d000),
([b0,a0,c9,c6,e8,f8,d7],0x10000000500058e003d03000002d000),
([b0,a0,c9,c6,k6,e0,c8],0x100000000004fe00000000000),
([b0,a0,c9,c6,e0,c8,p7],0x1000000000058c003d000001d0000),
([b0,a0,c9,c6,e0,e6,d7],0x100000001c800059900000000000),
([b0,L3,f5,c0,c6,c7,c8],0x1000000000000000000000),
([b0,I9,f5,c9,c6,c7,c8],0x1000000000000000000000),
([b0,f5,c5,c0,g4,c7,c8],0x1000000000000000000000),
([b0,f5,c5,c0,c6,c7,d6],0x1000000000000000000000),
([b0,f5,c5,c0,c6,c7,p6],0x1000000000000000000000),
([b0,f5,c5,c0,c6,c7,i9],0x1000000000000000000000),
([b0,f5,c5,c0,c6,c7,L5],0x1000000000000000000000),
([b0,f5,c5,c0,c6,d5,c8],0x1000000000000000000000),
([b0,f5,c5,c0,c6,p5,c8],0x1000000000000000000000),
([b0,f5,c5,c0,c6,g7,c8],0x1000000000000000000000),
([b0,f5,c5,c0,c6,L4,c8],0x1000000000000000000000),
([a0,e4,f6,h7,c5,c6,c8],0x1000000000000000000000),
([a0,e4,f6,d9,c5,c7,c8],0x1000000000000000000000),
([a0,e3,e4,f6,c6,c7,c8],0x1000000000000000000000),
([b0,f5,q2,c0,c6,c7,c8],0x1000000000000000000000),
([b0,f5,i6,c0,c6,c7,c8],0x1000000000000000000000),
([b0,f5,d4,c9,c6,c7,c8],0x100000019b000000000000000),
([b0,f5,c9,c6,c7,c8,f8],0x1000000000000000000000),
([a0,f6,h7,c5,c0,c6,c8],0x1000000000000000000000),
([a0,f6,d9,c5,c0,c7,c8],0x1000000000000000000000),
([a0,L2,f6,c5,c6,c7,c8],0x1000000000000000000000),
([a0,e3,f6,c0,c6,c7,c8],0x1000000000000000000000),
([a0,K3,f6,c9,c6,c7,c8],0x10000005000003b01e8000000000),
([a0,f6,c5,c0,g0,c7,c8],0x1000000000000000000000),
([a0,f6,c5,c0,c6,c7,d6],0x1000000000000000000000),
([a0,f6,c5,c0,c6,c7,g6],0x1000000000000000000000),
([a0,f6,c5,c0,c6,c7,p4],0x1000000000000000000000),
([a0,f6,c5,c0,c6,c7,M4],0x1000000000000000000000),
([a0,f6,c5,c0,c6,d5,c8],0x1000000000000000000000),
([a0,f6,c5,c0,c6,i8,c8],0x1000000000000000000000),
([a0,f6,c5,c0,c6,p3,c8],0x1000000000000000000000),
([a0,f6,c5,c0,c6,M3,c8],0x1000000000000000000000),
([a0,f6,c5,i7,c6,c7,c8],0x1000000000000000000000),
([a0,f6,c5,r5,c6,c7,c8],0x1000000000000000000000),
([a0,f6,d3,c9,c6,c7,c8],0x1000000000000000000000),
([a0,f6,c9,c6,c7,e8,c8],0x103030000000502e00000000000),
([f5,f6,c5,c0,c6,c7,c8],0x1000000000000000000000),
([d0,c5,c0,c6,d1,d2,d7],0x1000001c000000004c00000000),
([d0,d3,d4,c9,c6,c7,c8],0x10000004ed000000000000000),
([b0,a0,c5,c0,D7,c6,c7,d2],0x1004fa00000000000000000000000000),
([b0,a0,c5,c0,D7,c6,d1,c8],0x10000000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3N,c8],0x1001a800000000000000000000000000),
([b0,a0,c5,c0,c6,c7,a3R,c8],0x10028b00000000000000000000000000),
([b0,a0,c9,c6,c7,d1,e6,f8],0x10000000000000000000000000000),
([b0,a0,c9,c6,e8,e0,c8,d2],0x1000001d007d000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([b0,a0,c5,r9,c7,i9],0x1000000000000000),
([b0,a0,c5,r9,c7,D6],0x1000001c800000001c8000),
([b0,a0,c0,r8,i8,c8],0x10000001f000000000),
([b0,a0,c0,r8,D5,c8],0x100002ed001f000000000),
([b0,a0,c9,c6,c7,M0],0x10000005000000000),
([b0,a0,c9,c6,c7,M2],0x10000004eb000000000),
([b0,a0,c9,c6,i8,i9],0x10000005000000000),
([b0,a0,c9,c6,g7,g6],0x10000005000000000),
([b0,a0,c9,c6,L8,c8],0x10000005000000000),
([b0,a0,c9,c6,M1,c8],0x10000004ea000000000),
([b0,f5,c0,r8,c7,c8],0x1000000000000000),
([b0,f5,c9,c6,c7,i9],0x1000000000000000),
([b0,f5,c9,c6,c7,L5],0x1000000000000000),
([b0,f5,c9,c6,g7,c8],0x1000000000000000),
([b0,f5,c9,c6,L4,c8],0x1000000000000000),
([a0,f6,c5,r9,c7,c8],0x1000000000000000),
([a0,f6,c9,c6,c7,g6],0x10000005000000000),
([a0,f6,c9,c6,c7,M4],0x10000005000000000),
([a0,f6,c9,c6,i8,c8],0x10000005000000000),
([a0,f6,c9,c6,M3,c8],0x10000005000000000),
([f5,f6,c9,c6,c7,c8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D5 : List StD := []
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := by intro s h; cases h
theorem b13_C6x0:lv false b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN false b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_C7x0:lv false b13_T b13_t 6 b13_D6 b13_D7 0:=lF (by decide +kernel)
theorem b13_C7x1:lv false b13_T b13_t 6 b13_D6 b13_D7 1:=lF (by decide +kernel)
theorem b13_C7x2:lv false b13_T b13_t 6 b13_D6 b13_D7 2:=lF (by decide +kernel)
theorem b13_C7x3:lv false b13_T b13_t 6 b13_D6 b13_D7 3:=lF (by decide +kernel)
theorem b13_C7x4:lv false b13_T b13_t 6 b13_D6 b13_D7 4:=lF (by decide +kernel)
theorem b13_C7x5:lv false b13_T b13_t 6 b13_D6 b13_D7 5:=lF (by decide +kernel)
theorem b13_C7x6:lv false b13_T b13_t 6 b13_D6 b13_D7 6:=lF (by decide +kernel)
theorem b13_C7x7:lv false b13_T b13_t 6 b13_D6 b13_D7 7:=lF (by decide +kernel)
theorem b13_C7x8:lv false b13_T b13_t 6 b13_D6 b13_D7 8:=lF (by decide +kernel)
theorem b13_C7x9:lv false b13_T b13_t 6 b13_D6 b13_D7 9:=lF (by decide +kernel)
theorem b13_C7x10:lv false b13_T b13_t 6 b13_D6 b13_D7 10:=lF (by decide +kernel)
theorem b13_C7x11:lv false b13_T b13_t 6 b13_D6 b13_D7 11:=lF (by decide +kernel)
theorem b13_C7x12:lv false b13_T b13_t 6 b13_D6 b13_D7 12:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN false b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  · exact b13_C7x1
  · exact b13_C7x2
  · exact b13_C7x3
  · exact b13_C7x4
  · exact b13_C7x5
  · exact b13_C7x6
  · exact b13_C7x7
  · exact b13_C7x8
  · exact b13_C7x9
  · exact b13_C7x10
  · exact b13_C7x11
  · exact b13_C7x12
  ))
theorem b13_C8x0:lv false b13_T b13_t 7 b13_D7 b13_D8 0:=lF (by decide +kernel)
theorem b13_C8x1:lv false b13_T b13_t 7 b13_D7 b13_D8 1:=lF (by decide +kernel)
theorem b13_C8x2:lv false b13_T b13_t 7 b13_D7 b13_D8 2:=lF (by decide +kernel)
theorem b13_C8x3:lv false b13_T b13_t 7 b13_D7 b13_D8 3:=lF (by decide +kernel)
theorem b13_C8x4:lv false b13_T b13_t 7 b13_D7 b13_D8 4:=lF (by decide +kernel)
theorem b13_C8x5:lv false b13_T b13_t 7 b13_D7 b13_D8 5:=lF (by decide +kernel)
theorem b13_C8x6:lv false b13_T b13_t 7 b13_D7 b13_D8 6:=lF (by decide +kernel)
theorem b13_C8x7:lv false b13_T b13_t 7 b13_D7 b13_D8 7:=lF (by decide +kernel)
theorem b13_C8x8:lv false b13_T b13_t 7 b13_D7 b13_D8 8:=lF (by decide +kernel)
theorem b13_C8x9:lv false b13_T b13_t 7 b13_D7 b13_D8 9:=lF (by decide +kernel)
theorem b13_C8x10:lv false b13_T b13_t 7 b13_D7 b13_D8 10:=lF (by decide +kernel)
theorem b13_C8x11:lv false b13_T b13_t 7 b13_D7 b13_D8 11:=lF (by decide +kernel)
theorem b13_C8x12:lv false b13_T b13_t 7 b13_D7 b13_D8 12:=lF (by decide +kernel)
theorem b13_C8x13:lv false b13_T b13_t 7 b13_D7 b13_D8 13:=lF (by decide +kernel)
theorem b13_C8x14:lv false b13_T b13_t 7 b13_D7 b13_D8 14:=lF (by decide +kernel)
theorem b13_C8x15:lv false b13_T b13_t 7 b13_D7 b13_D8 15:=lF (by decide +kernel)
theorem b13_C8x16:lv false b13_T b13_t 7 b13_D7 b13_D8 16:=lF (by decide +kernel)
theorem b13_C8x17:lv false b13_T b13_t 7 b13_D7 b13_D8 17:=lF (by decide +kernel)
theorem b13_C8x18:lv false b13_T b13_t 7 b13_D7 b13_D8 18:=lF (by decide +kernel)
theorem b13_C8x19:lv false b13_T b13_t 7 b13_D7 b13_D8 19:=lF (by decide +kernel)
theorem b13_C8x20:lv false b13_T b13_t 7 b13_D7 b13_D8 20:=lF (by decide +kernel)
theorem b13_C8x21:lv false b13_T b13_t 7 b13_D7 b13_D8 21:=lF (by decide +kernel)
theorem b13_C8x22:lv false b13_T b13_t 7 b13_D7 b13_D8 22:=lF (by decide +kernel)
theorem b13_C8x23:lv false b13_T b13_t 7 b13_D7 b13_D8 23:=lF (by decide +kernel)
theorem b13_C8x24:lv false b13_T b13_t 7 b13_D7 b13_D8 24:=lF (by decide +kernel)
theorem b13_C8x25:lv false b13_T b13_t 7 b13_D7 b13_D8 25:=lF (by decide +kernel)
theorem b13_C8x26:lv false b13_T b13_t 7 b13_D7 b13_D8 26:=lF (by decide +kernel)
theorem b13_C8x27:lv false b13_T b13_t 7 b13_D7 b13_D8 27:=lF (by decide +kernel)
theorem b13_C8x28:lv false b13_T b13_t 7 b13_D7 b13_D8 28:=lF (by decide +kernel)
theorem b13_C8x29:lv false b13_T b13_t 7 b13_D7 b13_D8 29:=lF (by decide +kernel)
theorem b13_C8x30:lv false b13_T b13_t 7 b13_D7 b13_D8 30:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I8 : LevelN false b13_T 8 b13_D8 := levelStep b13_B b13_W b13_I7 (chunks 24 b13_D8 31 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C8x0
  · exact b13_C8x1
  · exact b13_C8x2
  · exact b13_C8x3
  · exact b13_C8x4
  · exact b13_C8x5
  · exact b13_C8x6
  · exact b13_C8x7
  · exact b13_C8x8
  · exact b13_C8x9
  · exact b13_C8x10
  · exact b13_C8x11
  · exact b13_C8x12
  · exact b13_C8x13
  · exact b13_C8x14
  · exact b13_C8x15
  · exact b13_C8x16
  · exact b13_C8x17
  · exact b13_C8x18
  · exact b13_C8x19
  · exact b13_C8x20
  · exact b13_C8x21
  · exact b13_C8x22
  · exact b13_C8x23
  · exact b13_C8x24
  · exact b13_C8x25
  · exact b13_C8x26
  · exact b13_C8x27
  · exact b13_C8x28
  · exact b13_C8x29
  · exact b13_C8x30
  ))
theorem b13_C9x0:lv false b13_T b13_t 8 b13_D8 b13_D9 0:=lF (by decide +kernel)
theorem b13_C9x1:lv false b13_T b13_t 8 b13_D8 b13_D9 1:=lF (by decide +kernel)
theorem b13_C9x2:lv false b13_T b13_t 8 b13_D8 b13_D9 2:=lF (by decide +kernel)
theorem b13_C9x3:lv false b13_T b13_t 8 b13_D8 b13_D9 3:=lF (by decide +kernel)
theorem b13_C9x4:lv false b13_T b13_t 8 b13_D8 b13_D9 4:=lF (by decide +kernel)
theorem b13_C9x5:lv false b13_T b13_t 8 b13_D8 b13_D9 5:=lF (by decide +kernel)
theorem b13_C9x6:lv false b13_T b13_t 8 b13_D8 b13_D9 6:=lF (by decide +kernel)
theorem b13_C9x7:lv false b13_T b13_t 8 b13_D8 b13_D9 7:=lF (by decide +kernel)
theorem b13_C9x8:lv false b13_T b13_t 8 b13_D8 b13_D9 8:=lF (by decide +kernel)
theorem b13_C9x9:lv false b13_T b13_t 8 b13_D8 b13_D9 9:=lF (by decide +kernel)
theorem b13_C9x10:lv false b13_T b13_t 8 b13_D8 b13_D9 10:=lF (by decide +kernel)
theorem b13_C9x11:lv false b13_T b13_t 8 b13_D8 b13_D9 11:=lF (by decide +kernel)
theorem b13_C9x12:lv false b13_T b13_t 8 b13_D8 b13_D9 12:=lF (by decide +kernel)
theorem b13_C9x13:lv false b13_T b13_t 8 b13_D8 b13_D9 13:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I9 : LevelN false b13_T 9 b13_D9 := levelStep b13_B b13_W b13_I8 (chunks 24 b13_D9 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C9x0
  · exact b13_C9x1
  · exact b13_C9x2
  · exact b13_C9x3
  · exact b13_C9x4
  · exact b13_C9x5
  · exact b13_C9x6
  · exact b13_C9x7
  · exact b13_C9x8
  · exact b13_C9x9
  · exact b13_C9x10
  · exact b13_C9x11
  · exact b13_C9x12
  · exact b13_C9x13
  ))
theorem b13_C10x0:lv false b13_T b13_t 9 b13_D9 b13_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I10 : LevelN false b13_T 10 b13_D10 := levelStep b13_B b13_W b13_I9 (chunks 24 b13_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C10x0
  ))
theorem b13_C11x0:lv false b13_T b13_t 10 b13_D10 b13_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I11 : LevelN false b13_T 11 b13_D11 := levelStep b13_B b13_W b13_I10 (chunks 24 b13_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C11x0
  ))
theorem b13_L : LowN false b13_R b13_T 12 := lowSearch b13_B b13_I11 (by decide +kernel)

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
def ffun (x : Fin 7 → Bool) : Bool := (22685492237259257540487139055424181087 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [7, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b13_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b10_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96931__k13

theorem PEqualNP.Outside.V_meta_96931__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259257540487139055424181087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259257540487139055424181087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96931__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96931__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96931__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96931__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
