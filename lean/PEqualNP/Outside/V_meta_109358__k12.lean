import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109358__k12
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
  bif Nat.blt i 142 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 152 then (match t.seps[i-142]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 224 then (match t.kws[i-152]? with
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
  | i::l,c => bif Nat.blt i 142 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 152 then (match t.seps[i-142]? with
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
    cases h1 : Nat.blt i 142
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 152
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-142]? with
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
      cases h1 : Nat.blt i 142
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 152
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 224
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-152]? with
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
          cases hg : t.seps[i-142]? with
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
    (fun i _ ih c => bi (Nat.blt i 142)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 152)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 142))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 142)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 152)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 142))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 142 = i - 142 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-142]? <;> rfl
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
  bi (Nat.blt i 224) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 224
  · have g : ¬ i < 224 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 142 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 152 = false := by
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
def a0:=0xcccccccccccccccccccccccccccccccc
def b0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c5:=0xffff0000ffff0000ffff0000ffff0000
def c6:=0xffffffff00000000ffffffff00000000
def c7:=0xffffffffffffffff0000000000000000
def d7:=oA a0 c8
def i3:=oO a0 c8
def K8:=oD a0 c8
def K7:=oD c8 a0
def d8:=oA b0 c8
def i4:=oO b0 c8
def L0:=oD b0 c8
def K9:=oD c8 b0
def e6:=oA b0 a0
def q0:=oO b0 a0
def L6:=oD b0 a0
def L5:=oD a0 b0
def d5:=oA c0 c8
def i5:=oO c0 c8
def L2:=oD c0 c8
def L1:=oD c8 c0
def e7:=oA c0 a0
def o9:=oO c0 a0
def L8:=oD c0 a0
def L7:=oD a0 c0
def c9:=oA c0 b0
def q1:=oO c0 b0
def M2:=oD c0 b0
def M1:=oD b0 c0
def d6:=oA c5 c8
def i6:=oO c5 c8
def L4:=oD c5 c8
def L3:=oD c8 c5
def e3:=oA c5 a0
def f4:=oO c5 a0
def M0:=oD c5 a0
def L9:=oD a0 c5
def d1:=oA c5 b0
def p0:=oO c5 b0
def M4:=oD c5 b0
def M3:=oD b0 c5
def d0:=oA c5 c0
def q2:=oO c5 c0
def M6:=oD c5 c0
def M5:=oD c0 c5
def d9:=oA c6 c8
def j3:=oO c6 c8
def d2:=oA c6 a0
def s1:=oO c6 a0
def e8:=oA c6 b0
def s3:=oO c6 b0
def e5:=oA c6 c0
def f6:=oO c6 c0
def f2:=oA c6 c5
def s5:=oO c6 c5
def e0:=oA c7 c8
def j4:=oO c7 c8
def d3:=oA c7 a0
def s2:=oO c7 a0
def e4:=oA c7 b0
def f5:=oO c7 b0
def e9:=oA c7 c0
def s4:=oO c7 c0
def f3:=oA c7 c5
def s6:=oO c7 c5
def d4:=oA c7 c6
def s7:=oO c7 c6
def j5:=oA d7 b0
def G4:=oO d7 b0
def B4:=oD b0 d7
def j6:=oA d7 c0
def a20:=oO d7 c0
def C6:=oD c0 d7
def l8:=oA d7 c5
def i7:=oA d7 c6
def a21:=oO d7 c6
def C7:=oD c6 d7
def i8:=oA d7 c7
def a22:=oO d7 c7
def C8:=oD c7 d7
def N7:=oA i3 b0
def N8:=oA i3 c0
def H4:=oA i3 c5
def T2:=oD i3 c5
def g4:=oA i3 c6
def g5:=oA i3 c7
def W8:=oD i3 d7
def G5:=oO d8 a0
def B5:=oD a0 d8
def i9:=oA d8 c0
def a23:=oO d8 c0
def C9:=oD c0 d8
def j0:=oA d8 c5
def a24:=oO d8 c5
def D0:=oD c5 d8
def j7:=oA d8 c6
def a25:=oO d8 c6
def D1:=oD c6 d8
def l9:=oA d8 c7
def k1:=oO d8 d7
def N9:=oA i4 a0
def f7:=oA i4 c0
def T3:=oD i4 c0
def g6:=oA i4 c5
def O0:=oA i4 c6
def H6:=oA i4 i3
def W9:=oD i4 d8
def T6:=oO L0 K8
def C5:=oO K9 K7
def p4:=oA e6 c0
def a2k:=oO e6 c0
def X4:=oD c0 e6
def z3:=oA e6 c5
def p5:=oA e6 c6
def a2l:=oO e6 c6
def X5:=oD c6 e6
def z4:=oA e6 c7
def k4:=oA q0 c0
def T7:=oD q0 c0
def r0:=oA q0 c5
def T8:=oD q0 c5
def m5:=oA q0 c6
def t0:=oA q0 c7
def a26:=oO d5 a0
def B2:=oD a0 d5
def a27:=oO d5 b0
def D2:=oD b0 d5
def j1:=oA d5 c5
def G6:=oO d5 c5
def B6:=oD c5 d5
def m0:=oA d5 c6
def j8:=oA d5 c7
def a28:=oO d5 c7
def D3:=oD c7 d5
def k5:=oO d5 d7
def U0:=oO d5 K7
def k2:=oO d5 d8
def M9:=oA d5 e6
def a3Y:=oO d5 e6
def I8:=oA d5 q0
def O1:=oA i5 a0
def f8:=oA i5 b0
def T4:=oD i5 b0
def g7:=oA i5 c5
def O2:=oA i5 c7
def O9:=oA i5 i3
def U3:=oD i5 K8
def v5:=oA i5 i4
def Q5:=oA i5 e6
def a47:=oA i5 q0
def X0:=oD i5 d5
def T9:=oD i3 L2
def V4:=oO L2 L0
def U4:=oO L1 d7
def H7:=oO L1 K7
def q3:=oO L1 K9
def a2m:=oO e7 b0
def X6:=oD b0 e7
def z5:=oA e7 c5
def z6:=oA e7 c6
def p6:=oA e7 c7
def a2n:=oO e7 c7
def X7:=oD c7 e7
def a3u:=oO e7 d8
def Q0:=oA e7 i4
def a2u:=oO e7 e6
def m6:=oA o9 b0
def t7:=oA o9 c5
def t8:=oA o9 c6
def m7:=oA o9 c7
def I5:=oA o9 d8
def a3E:=oA o9 i4
def M7:=oA o9 q0
def X2:=oD o9 e7
def U5:=oO L8 c5
def U6:=oD c5 L8
def U1:=oO L7 b0
def U2:=oD b0 L7
def v6:=oO L7 L5
def g0:=oA c9 c5
def M8:=oO c9 c5
def p3:=oD c5 c9
def A0:=oA c9 c6
def A1:=oA c9 c7
def G8:=oO c9 d7
def Z9:=oD d7 c9
def a37:=oA c9 i3
def o5:=oA q1 c5
def P4:=oA q1 d7
def a3e:=oA q1 i3
def a29:=oO d6 b0
def B3:=oD b0 d6
def G7:=oO d6 c0
def B7:=oD c0 d6
def j9:=oA d6 c6
def a2a:=oO d6 c6
def D4:=oD c6 d6
def k0:=oA d6 c7
def a2b:=oO d6 c7
def D5:=oD c7 d6
def B8:=oO d6 d7
def k8:=oO d6 d8
def V6:=oO d6 K9
def a2M:=oA d6 e6
def a4q:=oO d6 e6
def k3:=oO d6 d5
def a2Q:=oA d6 e7
def a4r:=oO d6 e7
def N3:=oA d6 c9
def a4u:=oO d6 c9
def a0E:=oD d6 c9
def J1:=oA d6 q1
def H5:=oA i6 a0
def T5:=oD i6 a0
def g8:=oA i6 b0
def g9:=oA i6 c0
def O3:=oA i6 c6
def O4:=oA i6 c7
def U7:=oA i6 i3
def x9:=oA i6 i4
def V9:=oD i6 L0
def v7:=oA i6 i5
def A9:=oA i6 c9
def a4z:=oA i6 q1
def X1:=oD i6 d6
def V3:=oO L4 K8
def V5:=oD i4 L4
def W4:=oO L4 L2
def U8:=oO L3 K7
def W0:=oO L3 d8
def r7:=oO L3 K9
def q4:=oO L3 L1
def U9:=oO e3 b0
def V0:=oD b0 e3
def V1:=oO e3 c0
def V2:=oD c0 e3
def z8:=oA e3 c6
def z9:=oA e3 c7
def Q1:=oA e3 i4
def V8:=oO e3 L5
def Q6:=oA e3 i5
def W5:=oO e3 e7
def a5G:=oA e3 c9
def S4:=oA e3 q1
def E4:=oA f4 b0
def E5:=oA f4 c0
def E6:=oA f4 c6
def E7:=oA f4 c7
def a3v:=oA f4 d8
def a3F:=oA f4 i4
def a3Z:=oA f4 d5
def a49:=oA f4 i5
def a6q:=oA f4 c9
def a6r:=oA f4 q1
def V7:=oD q0 M0
def W6:=oO M0 L8
def a2v:=oO d1 c0
def q7:=oD c0 d1
def p7:=oA d1 c6
def a2w:=oO d1 c6
def w6:=oD c6 d1
def A2:=oA d1 c7
def a2Y:=oO d1 d7
def a41:=oO d1 d5
def a0r:=oD d5 d1
def A8:=oA d1 i5
def a6a:=oO d1 e7
def l7:=oO d1 c9
def o6:=oA p0 c0
def a2x:=oA p0 c6
def I9:=oA p0 d5
def a4e:=oA p0 i5
def a2A:=oA p0 q1
def X3:=oD p0 d1
def W2:=oO M4 c0
def W3:=oD c0 M4
def W7:=oO M4 M2
def q8:=oO M3 M1
def A4:=oA d0 c6
def T1:=oD c6 d0
def p8:=oA d0 c7
def a2B:=oO d0 c7
def w7:=oD c7 d0
def a31:=oO d0 d7
def a3x:=oO d0 d8
def a0e:=oD d8 d0
def A7:=oA d0 i4
def a5Q:=oO d0 e6
def a2C:=oA q2 c7
def I6:=oA q2 d8
def a3N:=oA q2 i4
def a2c:=oO d9 a0
def D6:=oD a0 d9
def a2d:=oO d9 b0
def D7:=oD b0 d9
def a2e:=oO d9 c5
def D8:=oD c5 d9
def j2:=oA d9 c7
def a2f:=oO d9 c7
def D9:=oD c7 d9
def k6:=oO d9 d7
def k9:=oO d9 d8
def N0:=oA d9 e6
def a4S:=oO d9 e6
def J4:=oA d9 q0
def F3:=oO d9 d5
def a2R:=oA d9 e7
def a4T:=oO d9 e7
def a3m:=oA d9 c9
def a4W:=oO d9 c9
def l4:=oO d9 d6
def a2U:=oA d9 e3
def a4U:=oA d9 f4
def N4:=oA d9 d1
def H2:=oO d9 d1
def a0Q:=oD d9 d1
def R4:=oA d9 p0
def a3T:=oA d9 d0
def a4Y:=oO d9 d0
def h7:=oA j3 a0
def O5:=oA j3 b0
def O6:=oA j3 c5
def h8:=oA j3 c7
def x7:=oA j3 i3
def P0:=oA j3 i4
def R5:=oA j3 e6
def a51:=oA j3 q0
def P2:=oA j3 i6
def R6:=oA j3 e3
def a52:=oA j3 f4
def a57:=oA j3 d1
def a58:=oA j3 p0
def r5:=oD c8 d2
def a2o:=oO d2 b0
def w4:=oD b0 d2
def T0:=oD c0 d2
def f9:=oA d2 c7
def a2p:=oO d2 c7
def q5:=oD c7 d2
def G9:=oO d2 d8
def a0d:=oD d8 d2
def a3D:=oA d2 i4
def m8:=oO d2 e6
def a40:=oO d2 d5
def F4:=oO d2 e7
def a5H:=oA d2 c9
def a6H:=oO d2 c9
def a4s:=oO d2 d6
def u5:=oO d2 e3
def a5L:=oA d2 d1
def a6I:=oO d2 d1
def a65:=oA d2 d0
def a6K:=oO d2 d0
def a2q:=oA s1 b0
def n9:=oA s1 c7
def P9:=oA s1 d8
def a3G:=oA s1 i4
def a2y:=oA s1 q0
def H8:=oD c8 e8
def X8:=oD a0 e8
def a2z:=oO e8 c5
def K6:=oD c5 e8
def A3:=oA e8 c7
def a2Z:=oO e8 d7
def P5:=oA e8 i3
def a42:=oO e8 d5
def a6b:=oO e8 e7
def F5:=oO e8 c9
def a4v:=oO e8 d6
def R0:=oA e8 i6
def a6s:=oA e8 f4
def n5:=oO e8 d1
def a7c:=oA e8 d0
def a7F:=oO e8 d0
def t9:=oA s3 c0
def m9:=oA s3 c5
def u2:=oA s3 c7
def I2:=oA s3 d7
def a3f:=oA s3 i3
def J2:=oA s3 d6
def a4D:=oA s3 i6
def K2:=oA s3 e3
def a6u:=oA s3 f4
def a2F:=oA s3 p0
def A5:=oA e5 c7
def P7:=oA e5 i3
def Q2:=oA e5 i4
def K0:=oA e5 q0
def R2:=oA e5 i6
def a6w:=oA e5 f4
def S8:=oA e5 p0
def u6:=oO e5 d0
def F6:=oA f6 c5
def F7:=oA f6 c7
def a32:=oA f6 d7
def a3h:=oA f6 i3
def a3y:=oA f6 d8
def a3O:=oA f6 i4
def a5R:=oA f6 e6
def a62:=oA f6 q0
def a4x:=oA f6 d6
def a4I:=oA f6 i6
def a6p:=oA f6 e3
def a6y:=oA f6 f4
def a7t:=oA f6 d1
def a7A:=oA f6 p0
def I0:=oD c8 f2
def Y1:=oD b0 f2
def p9:=oA f2 c7
def a2G:=oO f2 c7
def Y2:=oD c7 f2
def a34:=oO f2 d7
def a3A:=oO f2 d8
def Q3:=oA f2 i4
def a5T:=oO f2 e6
def a44:=oO f2 d5
def a6d:=oO f2 e7
def a7g:=oO f2 c9
def n6:=oA s5 c7
def I7:=oA s5 d8
def a3P:=oA s5 i4
def a2g:=oO e0 a0
def E0:=oD a0 e0
def a2h:=oO e0 c0
def E1:=oD c0 e0
def a2i:=oO e0 c5
def E2:=oD c5 e0
def a2j:=oO e0 c6
def E3:=oD c6 e0
def k7:=oO e0 d7
def E8:=oO e0 d8
def a2N:=oA e0 e6
def a5k:=oO e0 e6
def l0:=oO e0 d5
def N1:=oA e0 e7
def a5l:=oO e0 e7
def J7:=oA e0 o9
def a3n:=oA e0 c9
def a5o:=oO e0 c9
def l5:=oO e0 d6
def a2V:=oA e0 e3
def a5m:=oA e0 f4
def a3p:=oA e0 d1
def a5p:=oO e0 d1
def N5:=oA e0 d0
def H3:=oO e0 d0
def a17:=oD e0 d0
def R9:=oA e0 q2
def l6:=oO e0 d9
def N2:=oA e0 d2
def a5n:=oO e0 d2
def a0Z:=oD e0 d2
def J8:=oA e0 s1
def a3r:=oA e0 e8
def a5q:=oO e0 e8
def a3V:=oA e0 e5
def a5r:=oA e0 f6
def N6:=oA e0 f2
def a5s:=oO e0 f2
def J9:=oA e0 s5
def h9:=oA j4 a0
def O7:=oA j4 c0
def O8:=oA j4 c5
def i0:=oA j4 c6
def x8:=oA j4 i3
def P1:=oA j4 i5
def S0:=oA j4 e7
def a5t:=oA j4 o9
def P3:=oA j4 i6
def S1:=oA j4 e3
def a5u:=oA j4 f4
def a5z:=oA j4 d0
def a5A:=oA j4 q2
def y0:=oA j4 j3
def B1:=oA j4 d2
def a5v:=oA j4 s1
def S2:=oA j4 e5
def a5B:=oA j4 f6
def S3:=oA j4 f2
def a5C:=oA j4 s5
def r6:=oD c8 d3
def a2r:=oO d3 c0
def w5:=oD c0 d3
def a2s:=oO d3 c6
def q6:=oD c6 d3
def a3w:=oO d3 d8
def E9:=oO d3 e6
def H0:=oO d3 d5
def a0q:=oD d5 d3
def a48:=oA d3 i5
def n0:=oO d3 e7
def a5I:=oA d3 c9
def a6X:=oO d3 c9
def a4t:=oO d3 d6
def u7:=oO d3 e3
def a5M:=oA d3 d1
def a6Y:=oO d3 d1
def a66:=oA d3 d0
def a70:=oO d3 d0
def a4V:=oO d3 d9
def a0P:=oD d9 d3
def B0:=oA d3 j3
def o8:=oO d3 d2
def a5N:=oA d3 e8
def a6Z:=oO d3 e8
def a67:=oA d3 e5
def a71:=oA d3 f6
def a6n:=oA d3 f2
def a72:=oO d3 f2
def a2t:=oA s2 c0
def o0:=oA s2 c6
def Q4:=oA s2 d5
def a4a:=oA s2 i5
def a2D:=oA s2 o9
def J5:=oA s2 d9
def a56:=oA s2 j3
def a2J:=oA s2 s1
def S7:=oA s2 e5
def a75:=oA s2 f6
def P6:=oA e4 i3
def Q7:=oA e4 i5
def K1:=oA e4 o9
def u3:=oO e4 c9
def R1:=oA e4 i6
def a6t:=oA e4 f4
def u8:=oO e4 d1
def a7d:=oA e4 d0
def S9:=oA e4 q2
def R7:=oA e4 j3
def S6:=oA e4 s1
def a7f:=oA e4 e5
def a7O:=oA e4 f6
def a7o:=oA e4 f2
def K4:=oA e4 s5
def F0:=oA f5 c0
def F1:=oA f5 c5
def F2:=oA f5 c6
def a30:=oA f5 d7
def a3g:=oA f5 i3
def a43:=oA f5 d5
def a4f:=oA f5 i5
def a6c:=oA f5 e7
def a6k:=oA f5 o9
def a4w:=oA f5 d6
def a4E:=oA f5 i6
def a6o:=oA f5 e3
def a6v:=oA f5 f4
def a7P:=oA f5 d0
def a7Q:=oA f5 q2
def a4X:=oA f5 d9
def a59:=oA f5 j3
def a6J:=oA f5 d2
def a6P:=oA f5 s1
def a7R:=oA f5 e5
def a7S:=oA f5 f6
def a7T:=oA f5 f2
def a7U:=oA f5 s5
def H9:=oD c8 e9
def X9:=oD a0 e9
def a2E:=oO e9 c5
def Y0:=oD c5 e9
def a33:=oO e9 d7
def P8:=oA e9 i3
def a3z:=oO e9 d8
def a5S:=oO e9 e6
def a4y:=oO e9 d6
def R3:=oA e9 i6
def a6x:=oA e9 f4
def a7u:=oO e9 d1
def n7:=oO e9 d0
def a4Z:=oO e9 d9
def a6L:=oO e9 d2
def a7G:=oO e9 e8
def a7W:=oA e9 f2
def a8c:=oO e9 f2
def n4:=oA s4 c5
def u4:=oA s4 c6
def I3:=oA s4 d7
def a3i:=oA s4 i3
def J3:=oA s4 d6
def a4J:=oA s4 i6
def K3:=oA s4 e3
def a6z:=oA s4 f4
def a2H:=oA s4 q2
def I1:=oD c8 f3
def Y3:=oD c0 f3
def a2I:=oO f3 c6
def Y4:=oD c6 f3
def a35:=oO f3 d7
def a3B:=oO f3 d8
def a5U:=oO f3 e6
def a45:=oO f3 d5
def Q8:=oA f3 i5
def a6e:=oO f3 e7
def a7h:=oO f3 c9
def a50:=oO f3 d9
def R8:=oA f3 j3
def a6M:=oO f3 d2
def a7H:=oO f3 e8
def a86:=oA f3 f6
def a2L:=oO f3 f2
def n8:=oA s6 c6
def J0:=oA s6 d5
def a4j:=oA s6 i5
def J6:=oA s6 d9
def a5a:=oA s6 j3
def K5:=oA s6 e5
def a87:=oA s6 f6
def a2K:=oA s6 s5
def r8:=oD c8 d4
def q9:=oD a0 d4
def w8:=oD c5 d4
def a36:=oO d4 d7
def a00:=oD d7 d4
def A6:=oA d4 i3
def a3C:=oO d4 d8
def a5V:=oO d4 e6
def a46:=oO d4 d5
def a6f:=oO d4 e7
def a7i:=oO d4 c9
def H1:=oO d4 d6
def a0F:=oD d6 d4
def a4K:=oA d4 i6
def a6A:=oA d4 f4
def a7v:=oO d4 d1
def a81:=oO d4 d0
def I4:=oA s7 d7
def a3j:=oA s7 i3
def Q9:=oA s7 d6
def a4L:=oA s7 i6
def S5:=oA s7 e3
def a6B:=oA s7 f4
def Y5:=oD c0 j5
def Y6:=oD c6 j5
def a5J:=oO j5 d5
def a1a:=oO j5 L1
def a04:=oO j5 L7
def a2S:=oO j5 c9
def Z1:=oO j5 M1
def a5O:=oO j5 d9
def a3s:=oO j5 d2
def a2O:=oA G4 c0
def a2P:=oA G4 c5
def a6g:=oO G4 d5
def a6N:=oO G4 d9
def a53:=oO G4 d2
def w9:=oA G4 s3
def Y7:=oD c0 B4
def Y8:=oD c6 B4
def Y9:=oO B4 M1
def Z0:=oD c7 j6
def a63:=oO j6 d8
def a1e:=oO j6 K9
def a0h:=oO j6 L5
def a68:=oO j6 e0
def a3W:=oO j6 d3
def a2T:=oA a20 c5
def a5W:=oO a20 d8
def a73:=oO a20 e0
def a5w:=oO a20 d3
def x2:=oA a20 s4
def Z2:=oD c7 C6
def a4m:=oO l8 d2
def a4o:=oO l8 d3
def y1:=oD b0 i7
def Z3:=oD c7 i7
def a6C:=oO i7 d8
def a1i:=oO i7 K9
def a0I:=oO i7 L5
def a6G:=oO i7 e0
def a4R:=oO i7 d3
def a2X:=oO i7 d4
def a2W:=oA a21 c7
def a5X:=oO a21 d8
def a74:=oO a21 e0
def a5y:=oO a21 d3
def Z4:=oD b0 C7
def Z5:=oD c7 C7
def y2:=oD c0 i8
def Z6:=oD c6 i8
def a6S:=oO i8 d5
def a1m:=oO i8 L1
def a0T:=oO i8 L7
def a6W:=oO i8 d9
def a5j:=oO i8 d2
def a6h:=oO a22 d5
def a6O:=oO a22 d9
def a55:=oO a22 d2
def Z7:=oD c0 C8
def Z8:=oD c6 C8
def a38:=oO g4 b0
def a39:=oO g4 c0
def a3a:=oO g4 c7
def a3k:=oA g4 q0
def a3Q:=oA g4 o9
def v0:=oA g4 j4
def a5e:=oA g4 s2
def a8Q:=oA g4 s4
def a3b:=oO g5 b0
def a3c:=oO g5 c0
def a3d:=oO g5 c6
def a3l:=oA g5 q0
def a3R:=oA g5 o9
def u9:=oA g5 j3
def a4M:=oA g5 s1
def a8U:=oA g5 s3
def a7j:=oO G5 d5
def x3:=oA G5 o9
def a4b:=oO G5 c9
def a7I:=oO G5 d9
def a01:=oD c0 B5
def a02:=oD c6 B5
def y3:=oO B5 L7
def a03:=oD c5 i9
def a78:=oO i9 d7
def a1q:=oO i9 K7
def a0f:=oO i9 L6
def a7e:=oO i9 d6
def a1r:=oO i9 L3
def a3U:=oO i9 d1
def a0k:=oO i9 M3
def a3q:=oO i9 d0
def a07:=oO i9 M5
def a3o:=oA a23 c5
def a7w:=oO a23 d6
def a4A:=oO a23 d1
def a05:=oD c5 C9
def a06:=oO C9 M5
def x4:=oO j0 c6
def y4:=oD c6 j0
def a7n:=oO j0 d5
def a1u:=oO j0 L1
def a4l:=oO j0 c9
def a0u:=oO j0 M1
def a7p:=oO j0 d9
def a7k:=oO a24 d5
def a4c:=oO a24 c9
def a7J:=oO a24 d9
def a08:=oD c6 D0
def a09:=oD a0 j7
def a0a:=oD c5 j7
def a7B:=oO j7 d7
def a1y:=oO j7 K7
def a0G:=oO j7 L6
def a7D:=oO j7 d6
def a1z:=oO j7 L3
def a4P:=oO j7 d1
def a0K:=oO j7 M3
def a3t:=oA a25 c7
def a7x:=oO a25 d6
def a4B:=oO a25 d1
def a0b:=oD a0 D1
def a0c:=oD c5 D1
def a5f:=oO l9 c9
def a5h:=oO l9 d1
def a3H:=oO f7 a0
def a3I:=oO f7 c5
def a3J:=oO f7 c6
def v2:=oA f7 i6
def a4k:=oA f7 p0
def a4N:=oA f7 s3
def a90:=oA f7 s5
def a3K:=oO g6 a0
def a3L:=oO g6 c0
def a3M:=oO g6 c6
def v1:=oA g6 i5
def a8W:=oA g6 o9
def a3S:=oA g6 q1
def a4O:=oA g6 s3
def B9:=oA H6 i5
def a6i:=oO H6 c9
def C0:=oA H6 j3
def a7K:=oO H6 d2
def a18:=oD c0 C5
def a19:=oD c6 C5
def y7:=oO C5 L1
def a1o:=oO p4 K8
def a1c:=oO p4 L0
def a5K:=oA a2k c5
def a7q:=oO z3 d2
def y8:=oD c8 p5
def a1w:=oO p5 K8
def a1g:=oO p5 L0
def a5P:=oA a2l c7
def a1b:=oD c8 X5
def a6T:=oO z4 c9
def a5Y:=oO k4 c8
def a5Z:=oO k4 c6
def a6D:=oA k4 s3
def a95:=oA r0 i5
def a79:=oA r0 o9
def a64:=oA r0 q1
def a6E:=oA r0 s3
def a60:=oO m5 c8
def a61:=oO m5 c0
def a7a:=oA m5 o9
def a7b:=oA t0 o9
def a9n:=oA t0 j3
def a7C:=oA t0 s1
def a6F:=oA t0 s3
def a8d:=oO a26 e0
def a0g:=oD c7 B2
def a82:=oO a27 d6
def a4F:=oO a27 d0
def a0i:=oD c5 D2
def a0j:=oO D2 M3
def x5:=oO j1 c7
def y5:=oD c7 j1
def a7V:=oO j1 d8
def a1C:=oO j1 K9
def a0s:=oO j1 M2
def a7X:=oO j1 e0
def a8e:=oO G6 e0
def a0l:=oD c7 B6
def a4Q:=oO m0 d0
def a3X:=oO m0 d4
def a0m:=oD a0 j8
def a0n:=oD c5 j8
def a88:=oO j8 d7
def a1G:=oO j8 K7
def a0R:=oO j8 L8
def a8a:=oO j8 d6
def a1H:=oO j8 L3
def a5i:=oO j8 d0
def a0V:=oO j8 M5
def a83:=oO a28 d6
def a4H:=oO a28 d0
def a0o:=oD a0 D3
def a0p:=oD c5 D3
def a4d:=oO f8 c7
def v3:=oA f8 i6
def a99:=oA f8 s6
def a4g:=oO g7 a0
def a4h:=oO g7 b0
def a4i:=oO g7 c7
def a5g:=oA g7 s4
def C1:=oA O9 j4
def a8f:=oO O9 d3
def s0:=oA v5 i6
def a84:=oO v5 d1
def a7y:=oO v5 d0
def a1d:=oD c7 H7
def a1p:=oD c5 q3
def s9:=oO q3 L3
def a7Y:=oO z5 d3
def a69:=oO z6 d4
def y9:=oD c8 p6
def a1E:=oO p6 K8
def a1k:=oO p6 L2
def a1f:=oD c8 X7
def a6j:=oO m6 c7
def a6U:=oA t7 s4
def a9w:=oA t8 j4
def a89:=oA t8 s2
def a6V:=oA t8 s4
def a6l:=oO m7 c8
def a6m:=oO m7 b0
def G1:=oA M7 f4
def w1:=oO v6 L9
def G2:=oO g0 c6
def w2:=oD c6 g0
def G3:=oO g0 c7
def w3:=oD c7 g0
def a1A:=oO g0 L0
def a1s:=oO g0 L2
def a7r:=oO g0 e5
def a7Z:=oO g0 e4
def a8M:=oO g0 l8
def a9v:=oO g0 l9
def a9m:=oO g0 m0
def a7E:=oO A0 d0
def a8b:=oO A1 d1
def a7l:=oO o5 c8
def a7m:=oO o5 a0
def a8n:=oO a29 d9
def a0t:=oD c6 B3
def a8x:=oO G7 e0
def a0v:=oD c7 B7
def a0w:=oD b0 j9
def a0x:=oD c7 j9
def a8j:=oO j9 d8
def a1K:=oO j9 K9
def a0J:=oO j9 M4
def a8l:=oO j9 e0
def a4p:=oO j9 d4
def a4n:=oA a2a c7
def a8y:=oO a2a e0
def a0y:=oD b0 D4
def a0z:=oD c7 D4
def a0A:=oD c0 k0
def a0B:=oD c6 k0
def a8t:=oO k0 d5
def a1O:=oO k0 L1
def a0U:=oO k0 M6
def a8v:=oO k0 d9
def a8o:=oO a2b d9
def a0C:=oD c0 D5
def a0D:=oD c6 D5
def a1X:=oD a0 N3
def a1Y:=oD c6 N3
def a1Z:=oD c7 N3
def a4C:=oO g8 c7
def a9h:=oA g8 s4
def a4G:=oO g9 c6
def a9i:=oA g9 s3
def C2:=oA x9 j3
def a8p:=oO x9 e8
def a7M:=oO x9 f2
def C3:=oA v7 j4
def a8z:=oO v7 e9
def a8h:=oO v7 f3
def a9f:=oO A9 e5
def a9k:=oO A9 e4
def a1t:=oD c6 r7
def a1B:=oD c7 q4
def a8m:=oO z8 d3
def a8w:=oO z9 d2
def a91:=oO Q1 d2
def a9a:=oO Q6 d3
def z0:=oD c8 p7
def a1I:=oO p7 L0
def a1x:=oO p7 L4
def a7s:=oA a2w c7
def a1v:=oD c8 w6
def a8u:=oO A2 c9
def a96:=oO A8 e3
def a9b:=oO A8 e4
def a85:=oO l7 c7
def a7z:=oO o6 c6
def a8k:=oA o6 s3
def a80:=oO A4 d4
def z1:=oD c8 p8
def a1M:=oO p8 L2
def a1F:=oO p8 L4
def a1D:=oD c8 w7
def a8X:=oO A7 e3
def a92:=oO A7 e5
def a8I:=oO a2c e0
def a5D:=oO a2c d4
def a0H:=oD c7 D6
def a8J:=oO a2e e0
def x6:=oA a2e s6
def a5F:=oO a2e d4
def a0L:=oD c7 D8
def a0M:=oD a0 j2
def y6:=oD c5 j2
def a8D:=oO j2 d7
def a1S:=oO j2 K7
def a8E:=oO j2 d6
def a1T:=oO j2 L3
def a0N:=oD a0 D9
def a0O:=oD c5 D9
def a54:=oO h7 c5
def v4:=oA h7 j4
def a9r:=oA h7 s6
def a5b:=oO h8 a0
def a5c:=oO h8 b0
def a5d:=oO h8 c5
def r9:=oA x7 j4
def a8K:=oO x7 d3
def a76:=oO x7 d4
def C4:=oA P2 j4
def a8B:=oO P2 d4
def a9p:=oO R6 d1
def a1h:=oD c7 r5
def F8:=oA a2o f5
def s8:=oD c8 f9
def v8:=oD b0 f9
def F9:=oO f9 c0
def v9:=oD c0 f9
def G0:=oO f9 c5
def w0:=oD c5 f9
def a1Q:=oO f9 K8
def a8F:=oO f9 e3
def a9d:=oO f9 l8
def a8V:=oO f9 l9
def a94:=oO f9 m0
def a1j:=oD c8 q5
def a7L:=oO m8 c5
def a9A:=oA u5 j4
def a6Q:=oO n9 c8
def a6R:=oO n9 b0
def a8G:=oO A3 d1
def a8q:=oO n5 c7
def a7N:=oO m9 a0
def a8H:=oO A5 d0
def a8N:=oO P7 c9
def a8Y:=oO Q2 d2
def a9l:=oO R2 d4
def a1J:=oD c7 I0
def z2:=oD c8 p9
def a1R:=oO p9 L4
def a1L:=oD c8 Y2
def a8r:=oO n6 c8
def a8s:=oO n6 b0
def a0S:=oD c6 E0
def a1V:=oO E1 T0
def a0W:=oD c6 E2
def a0X:=oD a0 E3
def a0Y:=oD c5 E3
def a1U:=oD b0 N2
def a1W:=oD c5 N2
def a5x:=oO h9 c5
def a5E:=oO i0 c0
def a9y:=oO S1 d0
def a9B:=oO B1 e3
def a9z:=oO B1 e5
def a9D:=oO S2 d0
def a1l:=oD c6 r6
def a1n:=oD c8 q6
def a8g:=oO n0 c5
def a9s:=oO B0 e3
def a9q:=oO B0 e4
def a8L:=oO o8 c5
def a77:=oO o0 c0
def a8R:=oO P6 c9
def a98:=oO Q7 d3
def a9g:=oO R1 d4
def a9t:=oO R7 d1
def a8A:=oO n7 c6
def a8i:=oO n4 a0
def a1N:=oD c6 I1
def a1P:=oD c8 Y4
def a8C:=oO n8 c0
def a8T:=oO A6 e5
def a8P:=oO A6 e4
def a9O:=oO a2S l9
def a9x:=oO a2S z4
def a9S:=oO a3s l8
def a9e:=oO a3s z3
def a9M:=oO a2O m0
def a9o:=oO a2O z6
def a9I:=oO a2P j1
def a9N:=oO a2P j9
def a9Y:=oO a3W l8
def a9j:=oO a3W z5
def a9E:=oO a2T j0
def a9P:=oO a2T k0
def b09:=oO a4m i8
def b05:=oO a4o i7
def a9J:=oO a2X m0
def a9F:=oO a2W l9
def a8O:=oA a38 c5
def a97:=oA a39 m5
def a9L:=oA a39 i0
def a9Q:=oO a3k m0
def b00:=oO a3Q j2
def b02:=oO v0 z6
def a8Z:=oA a3b m7
def a9H:=oA a3b h8
def a8S:=oA a3c c5
def a9R:=oO a3l j8
def a9U:=oO a3l j2
def a9W:=oO u9 z4
def b01:=oO a3U l9
def a9V:=oO a3q m0
def b08:=oO a4l l9
def b0c:=oO a4P l9
def a9C:=oO a4P A3
def a9T:=oO a3t k0
def a9X:=oA a3J g9
def b06:=oO v2 A0
def b04:=oO a4k m0
def a9G:=oA a3K g7
def a93:=oA a3M c7
def a9K:=oO v1 z3
def b0d:=oO a4Q j8
def a9Z:=oO a3X j9
def a9u:=oO a5i A5
def b03:=oA a4d g8
def b0a:=oO v3 A1
def a9c:=oA a4i c6
def b07:=0xcccccccccccc88888888888888888888
def b0b:=0xcccccccc88888888cccc888888888888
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
([c8,a0,b0,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xeac8e0c0ea000000eac8e0c0ea000000
def b1_R : List Nat := [0, 1, 2, 3, 4, 5]
def b1_E : List (Nat × Nat × Nat) := [(0,24,25),(1,28,30),(2,26,30),(3,17,25),(4,9,25),(5,6,38)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x8888888888888888,4,[2, 3, 4, 5]) := mkSlice (w:=3) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0xa0a0a0a0a0a0a0a0,4,[1, 4, 3, 5]) := mkSlice (w:=5) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xcc00cc00cc00cc00,4,[0, 5, 2, 4]) := mkSlice (w:=10) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S3 : SliceN true b1_R b1_T (0xf0f00000f0f00000,4,[0, 5, 1, 3]) := mkSlice (w:=20) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S4 : SliceN true b1_R b1_T (0xff00ff0000000000,4,[1, 4, 0, 2]) := mkSlice (w:=40) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S5 : SliceN true b1_R b1_T (0xffff000000000000,4,[2, 3, 0, 1]) := mkSlice (w:=48) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x8888888888888888,4,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,4,[1, 4, 3, 5]),(0xcc00cc00cc00cc00,4,[0, 5, 2, 4]),(0xf0f00000f0f00000,4,[0, 5, 1, 3]),(0xff00ff0000000000,4,[1, 4, 0, 2]),(0xffff000000000000,4,[2, 3, 0, 1])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,b1_S3,b1_S4,b1_S5,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0xc8e0c00000000000c8e0c000000000000000000000000000000000000000000a0800c0ea0000000a0800c0ea0000000000000000000000000000000000000022082000ea00000022082000ea000000000000000000000000000000000000004240e0c04a0000004240e0c04a0000000000000000000000000000000000000040c860c04200000040c860c042000000000000000000000000000000000000002a4820402a0000002a4820402a000000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,3,4,5,224]
def b1_P : List Nat := []
noncomputable def b1_D7 : List StD := ([
([c8,a0,b0,c0,c5,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D6 : List StD := ([
([d5,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([d9,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([c8,e6,a0,b0,c0,c5,c6],0x1000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6],0x1000000000000000000000),
([c8,d2,a0,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,c9,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,e8,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,d0,c0,c5,c6],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([T1,c8,a0,b0,c0,c5],0x1000000000000000),
([K6,c8,a0,b0,c0,c6],0x1000000000000000),
([T0,c8,a0,b0,c5,c6],0x1000000000000000),
([B3,c8,a0,c0,c5,c6],0x1000000000000000),
([B2,c8,b0,c0,c5,c6],0x1000000000000000),
([C5,a0,b0,c0,c5,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D4 : List StD := []
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := by intro s h; cases h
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
theorem b1_C7x0:lv true b1_T b1_t 6 b1_D6 b1_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I7 : LevelN true b1_T 7 b1_D7 := levelStep b1_B b1_W b1_I6 (chunks 24 b1_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C7x0
  ))
theorem b1_L : LowN true b1_R b1_T 8 := lowSearch b1_B b1_I7 (by decide +kernel)
def b2_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3f2000003f2000003f2000003f200000000000000000000000000000000000005f2040005f2040005f2040005f2040000000000000000000000000000000000005a0c08005a0c08005a0c08005a0c080000000000000000000000000000000000120c0800120c0800120c0800120c0800000000000000000000000000000000000a0408000a0408000a0408000a04080))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D4 : List StD := ([
([c8,a0,b0,c0,c5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := []
noncomputable def b3_D4 : List StD := ([
([c8,a0,b0,c0,c5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
def b4_d : List Nat := [224]
def b4_P : List Nat := []
noncomputable def b4_D6 : List StD := ([
([c8,a0,b0,c0,c5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([L3,c8,a0,b0,c0,c5],0x1000000000000000),
([L9,c8,a0,b0,c0,c5],0x1000000000000000),
([M3,c8,a0,b0,c0,c5],0x1000000000000000),
([M5,c8,a0,b0,c0,c5],0x1000000000000000),
([L1,c8,a0,b0,c0,c5],0x1000000000000000),
([L7,c8,a0,b0,c0,c5],0x1000000000000000),
([M1,c8,a0,b0,c0,c5],0x1000000000000000),
([M6,c8,a0,b0,c0,c5],0x1000000000000000),
([K9,c8,a0,b0,c0,c5],0x1000000000000000),
([L5,c8,a0,b0,c0,c5],0x1000000000000000),
([M2,c8,a0,b0,c0,c5],0x1000000000000000),
([M4,c8,a0,b0,c0,c5],0x1000000000000000),
([K7,c8,a0,b0,c0,c5],0x1000000000000000),
([L6,c8,a0,b0,c0,c5],0x1000000000000000),
([L8,c8,a0,b0,c0,c5],0x1000000000000000),
([M0,c8,a0,b0,c0,c5],0x1000000000000000),
([K8,c8,a0,b0,c0,c5],0x1000000000000000),
([L0,c8,a0,b0,c0,c5],0x1000000000000000),
([L2,c8,a0,b0,c0,c5],0x1000000000000000),
([L4,c8,a0,b0,c0,c5],0x1000000000000000),
([d7,c8,a0,b0,c0,c5],0x1000000000000000),
([d8,c8,a0,b0,c0,c5],0x1000000000000000),
([d5,c8,a0,b0,c0,c5],0x1000000000000000),
([d6,c8,a0,b0,c0,c5],0x1000000000000000),
([c8,e6,a0,b0,c0,c5],0x1000000000000000),
([c8,e7,a0,b0,c0,c5],0x1000000000000000),
([c8,e3,a0,b0,c0,c5],0x1000000000000000),
([c8,a0,i3,b0,c0,c5],0x1000000000000000),
([c8,a0,c9,b0,c0,c5],0x1000000000000000),
([c8,a0,d1,b0,c0,c5],0x1000000000000000),
([c8,a0,b0,i4,c0,c5],0x1000000000000000),
([c8,a0,b0,q0,c0,c5],0x1000000000000000),
([c8,a0,b0,d0,c0,c5],0x1000000000000000),
([c8,a0,b0,c0,i5,c5],0x1000000000000000),
([c8,a0,b0,c0,o9,c5],0x1000000000000000),
([c8,a0,b0,c0,q1,c5],0x1000000000000000),
([c8,a0,b0,c0,c5,i6],0x1000000000000000),
([c8,a0,b0,c0,c5,f4],0x1000000000000000),
([c8,a0,b0,c0,c5,p0],0x1000000000000000),
([c8,a0,b0,c0,c5,q2],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([M5,M6,c8,a0,b0],0x10000000000),
([M3,M4,c8,a0,c0],0x10000000000),
([L9,M0,c8,b0,c0],0x10000000000),
([L3,L4,a0,b0,c0],0x10000000000),
([T2,c8,a0,b0,c0],0x10000000000),
([T8,c8,a0,b0,c0],0x10000000000),
([p3,c8,a0,b0,c0],0x10000000000),
([B6,c8,a0,b0,c0],0x10000000000),
([c8,a0,U6,b0,c0],0x10000000000),
([c8,a0,H4,b0,c0],0x10000000000),
([c8,a0,b0,r0,c0],0x10000000000),
([M1,M2,c8,a0,c5],0x10000000000),
([L7,L8,c8,b0,c5],0x10000000000),
([L1,L2,a0,b0,c5],0x10000000000),
([T3,c8,a0,b0,c5],0x10000000000),
([T7,c8,a0,b0,c5],0x10000000000),
([V2,c8,a0,b0,c5],0x10000000000),
([B7,c8,a0,b0,c5],0x10000000000),
([c8,a0,W3,b0,c5],0x10000000000),
([c8,a0,b0,f7,c5],0x10000000000),
([c8,a0,b0,k4,c5],0x10000000000),
([L5,L6,c8,c0,c5],0x10000000000),
([K9,L0,a0,c0,c5],0x10000000000),
([T4,c8,a0,c0,c5],0x10000000000),
([W7,c8,a0,c0,c5],0x10000000000),
([V0,c8,a0,c0,c5],0x10000000000),
([B4,c8,a0,c0,c5],0x10000000000),
([c8,a0,U2,c0,c5],0x10000000000),
([c8,a0,f8,c0,c5],0x10000000000),
([K7,K8,b0,c0,c5],0x10000000000),
([v6,c8,b0,c0,c5],0x10000000000),
([T5,c8,b0,c0,c5],0x10000000000),
([W6,c8,b0,c0,c5],0x10000000000),
([B5,c8,b0,c0,c5],0x10000000000),
([c8,a0,l7,c0,c5],0x10000000000),
([c8,V8,b0,c0,c5],0x10000000000),
([c8,H5,b0,c0,c5],0x10000000000),
([q4,a0,b0,c0,c5],0x10000000000),
([q3,a0,b0,c0,c5],0x10000000000),
([U8,a0,b0,c0,c5],0x10000000000),
([C5,a0,b0,c0,c5],0x10000000000),
([T6,a0,b0,c0,c5],0x10000000000),
([V4,a0,b0,c0,c5],0x10000000000),
([V3,a0,b0,c0,c5],0x10000000000),
([W4,a0,b0,c0,c5],0x10000000000),
([U4,a0,b0,c0,c5],0x10000000000),
([c8,W5,b0,c0,c5],0x10000000000),
([W0,a0,b0,c0,c5],0x10000000000),
([k1,a0,b0,c0,c5],0x10000000000),
([U0,a0,b0,c0,c5],0x10000000000),
([k2,a0,b0,c0,c5],0x10000000000),
([V6,a0,b0,c0,c5],0x10000000000),
([B8,a0,b0,c0,c5],0x10000000000),
([k3,a0,b0,c0,c5],0x10000000000),
([V5,a0,b0,c0,c5],0x10000000000),
([T9,a0,b0,c0,c5],0x10000000000),
([V9,a0,b0,c0,c5],0x10000000000),
([U3,a0,b0,c0,c5],0x10000000000),
([c8,V7,b0,c0,c5],0x10000000000),
([a0,H6,b0,c0,c5],0x10000000000),
([c8,G5,b0,c0,c5],0x10000000000),
([a0,U7,b0,c0,c5],0x10000000000),
([d7,i3,b0,c0,c5],0x10000000000),
([c8,a0,U1,c0,c5],0x10000000000),
([c8,a0,G4,c0,c5],0x10000000000),
([a0,b0,v5,c0,c5],0x10000000000),
([d8,a0,i4,c0,c5],0x10000000000),
([c8,b0,M7,c0,c5],0x10000000000),
([c8,a0,U9,c0,c5],0x10000000000),
([c8,a0,b0,W2,c5],0x10000000000),
([a0,b0,c0,v7,c5],0x10000000000),
([c8,a0,b0,G7,c5],0x10000000000),
([d5,a0,b0,i5,c5],0x10000000000),
([c8,a0,b0,V1,c5],0x10000000000),
([c8,e7,b0,o9,c5],0x10000000000),
([c8,a0,b0,c0,U5],0x10000000000),
([c8,a0,b0,c0,G6],0x10000000000),
([d6,a0,b0,c0,i6],0x10000000000),
([c8,a0,b0,c0,M8],0x10000000000),
([c8,a0,d1,c0,p0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D3 : List StD := ([
([X3,c8,a0,c0],0x1000000),
([d6,H5,b0,c0],0x1000000),
([X1,a0,b0,c0],0x1000000),
([d7,H4,b0,c0],0x1000000),
([d5,a0,f8,c5],0x1000000),
([X2,c8,b0,c5],0x1000000),
([X0,a0,b0,c5],0x1000000),
([d8,a0,f7,c5],0x1000000),
([W9,a0,c0,c5],0x1000000),
([W8,b0,c0,c5],0x1000000),
([i3,G4,c0,c5],0x1000000),
([G5,i4,c0,c5],0x1000000),
([a0,b0,i5,G6],0x1000000),
([a0,b0,G7,i6],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D2 : List StD := ([
([H4,G4,c0],0x1000),
([H5,b0,G7],0x1000),
([G5,f7,c5],0x1000),
([a0,f8,G6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfcccecccf0800000f8000000f0000000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b5_E : List (Nat × Nat × Nat) := [(0,58,59),(1,57,59),(2,24,28),(3,20,28),(4,12,28),(5,27,59),(6,23,87)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 6, 4]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0x88888888888888888888888888888888,5,[2, 3, 4, 5, 6]) := mkSlice (w:=3) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 5, 6, 3, 4]) := mkSlice (w:=5) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[1, 6, 5, 2, 4]) := mkSlice (w:=9) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[5, 6, 1, 2, 3]) := mkSlice (w:=17) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 4, 3, 1, 6]) := mkSlice (w:=33) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S6 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 2, 1, 5]) := mkSlice (w:=65) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S7 : SliceN true b5_R b5_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,5,[0, 3, 5, 6, 4]) := mkSlice (w:=6) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S8 : SliceN true b5_R b5_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 6, 5, 4]) := mkSlice (w:=10) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S9 : SliceN true b5_R b5_T (0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 5, 6, 3]) := mkSlice (w:=18) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S10 : SliceN true b5_R b5_T (0xf0f0f0f000000000f0f0f0f000000000,5,[0, 1, 4, 3, 6]) := mkSlice (w:=36) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S11 : SliceN true b5_R b5_T (0xf0f0f0f0f0f0f0f00000000000000000,7,[0, 1, 3, 4, 5]) := mkSlice (w:=68) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S12 : SliceN true b5_R b5_T (0xff00ff0000000000ff00ff0000000000,7,[0, 1, 2, 4, 6]) := mkSlice (w:=40) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S13 : SliceN true b5_R b5_T (0xff00ff00ff00ff000000000000000000,5,[0, 1, 4, 2, 5]) := mkSlice (w:=72) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S14 : SliceN true b5_R b5_T (0xffff000000000000ffff000000000000,5,[0, 2, 6, 1, 3]) := mkSlice (w:=48) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S15 : SliceN true b5_R b5_T (0xffff0000ffff00000000000000000000,5,[0, 3, 5, 1, 2]) := mkSlice (w:=80) b5_B b3_B b3_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 6, 4]),(0x88888888888888888888888888888888,5,[2, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,5,[1, 5, 6, 3, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[1, 6, 5, 2, 4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[5, 6, 1, 2, 3]),(0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 4, 3, 1, 6]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 2, 1, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,5,[0, 3, 5, 6, 4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0, 2, 6, 5, 4]),(0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 5, 6, 3]),(0xf0f0f0f000000000f0f0f0f000000000,5,[0, 1, 4, 3, 6]),(0xf0f0f0f0f0f0f0f00000000000000000,7,[0, 1, 3, 4, 5]),(0xff00ff0000000000ff00ff0000000000,7,[0, 1, 2, 4, 6]),(0xff00ff00ff00ff000000000000000000,5,[0, 1, 4, 2, 5]),(0xffff000000000000ffff000000000000,5,[0, 2, 6, 1, 3]),(0xffff0000ffff00000000000000000000,5,[0, 3, 5, 1, 2])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,b5_S6,b5_S7,b5_S8,b5_S9,b5_S10,b5_S11,b5_S12,b5_S13,b5_S14,b5_S15,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(9,[]),(11,[]),(12,[]),(2,[]),(3,[]),(1,[]),(5,[]),(4,[]),(6,[]),(9,[(0,1,4)]),(11,[(0,1,4)]),(11,[(0,0,1)]),(12,[(0,0,1)]),(9,[(0,0,1)]),(12,[(0,0,2)]),(9,[(0,0,4)]),(11,[(0,0,2)]),(11,[(0,0,3)]),(12,[(0,0,3)]),(9,[(0,0,2)]),(11,[(0,0,4)]),(9,[(0,0,3)]),(12,[(0,0,4)]),(7,[]),(0,[(0,0,1)]),(12,[(0,1,2)]),(8,[]),(0,[(0,0,2)]),(11,[(0,1,2)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(12,[(0,1,4)]),(0,[(0,1,2)]),(0,[(0,1,5)]),(12,[(0,2,3)]),(0,[(0,1,3)]),(9,[(0,1,2)]),(10,[]),(0,[(0,2,5)]),(11,[(0,2,3)]),(0,[(0,2,4)]),(9,[(0,3,4)]),(13,[]),(0,[(0,3,5)]),(11,[(0,3,4)]),(14,[]),(0,[(0,4,5)]),(12,[(0,3,4)]),(15,[]),(0,[(0,3,4)]),(9,[(0,2,3)]),(9,[(3,0,1)]),(12,[(0,0,1),(2,2,5)]),(9,[(3,0,4)]),(11,[(0,0,1),(2,2,5)]),(9,[(3,0,2)]),(9,[(3,0,3)]),(11,[(3,0,1)]),(12,[(0,0,2),(2,1,5)]),(11,[(3,0,2)]),(11,[(3,0,3)]),(11,[(3,0,4)]),(9,[(0,0,1),(2,2,5)]),(12,[(3,0,1)]),(11,[(0,0,2),(2,1,5)]),(12,[(3,0,2)]),(12,[(3,0,3)]),(12,[(3,0,4)]),(9,[(0,0,4),(2,3,5)]),(11,[(0,0,3),(2,4,5)]),(12,[(0,0,3),(2,4,5)]),(9,[(0,0,2),(2,1,5)]),(11,[(0,0,4),(2,3,5)]),(9,[(0,0,3),(2,4,5)]),(12,[(0,0,4),(2,3,5)]),(9,[(2,0,1)]),(11,[(2,0,1)]),(12,[(0,1,2),(2,0,5)]),(9,[(3,1,4)]),(11,[(3,1,2)]),(9,[(3,1,2)]),(11,[(3,1,4)]),(9,[(2,0,4)]),(12,[(2,0,1)]),(11,[(0,1,2),(2,0,5)]),(9,[(2,1,4)]),(12,[(3,1,2)]),(9,[(2,3,4)]),(12,[(3,1,4)]),(9,[(2,0,2)]),(11,[(0,1,4),(2,0,5)]),(9,[(2,1,2)]),(0,[(0,0,3),(2,1,6)]),(9,[(3,2,3)]),(9,[(2,0,3)]),(12,[(0,1,4),(2,0,5)]),(9,[(3,3,4)]),(0,[(0,0,4),(2,2,6)]),(9,[(2,2,3)]),(12,[(2,0,2)]),(11,[(2,0,2)]),(9,[(0,1,4),(2,0,5)]),(12,[(2,1,2)]),(11,[(2,1,2)]),(0,[(0,1,2),(2,0,6)]),(12,[(3,2,3)]),(11,[(3,2,3)]),(11,[(2,0,3)]),(12,[(0,2,3),(2,0,5)]),(11,[(2,2,3)]),(11,[(3,3,4)]),(0,[(0,1,5),(2,3,6)]),(11,[(2,0,4)]),(9,[(0,1,2),(2,0,5)]),(11,[(2,1,4)]),(11,[(2,3,4)]),(12,[(2,0,3)]),(11,[(0,2,3),(2,0,5)]),(12,[(2,2,3)]),(12,[(3,3,4)]),(0,[(0,2,5),(2,4,6)]),(12,[(2,0,4)]),(9,[(0,3,4),(2,0,5)]),(12,[(2,1,4)]),(12,[(2,3,4)]),(11,[(0,3,4),(2,0,5)]),(12,[(0,3,4),(2,0,5)]),(9,[(0,2,3),(2,0,5)]),(0,[(0,3,4),(2,5,6)]),(12,[(0,1,4),(2,2,5)]),(9,[(0,2,3),(2,1,5)]),(11,[(0,1,4),(2,2,5)]),(9,[(0,2,3),(2,4,5)]),(11,[(0,1,4),(2,3,5)]),(12,[(0,1,4),(2,3,5)]),(12,[(0,2,3),(2,1,5)]),(11,[(0,2,3),(2,1,5)]),(9,[(0,1,4),(2,2,5)]),(11,[(0,2,3),(2,4,5)]),(9,[(0,1,4),(2,3,5)]),(12,[(0,2,3),(2,4,5)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(30,0)],0x2000000e00000004000000000000000000000000000000000000000000000004cceccc008000000000000000000000000000000000000000000000000000000c4ceccc0080000008000000000000000000000000000000000000000000000010000c4cf0800000f8000000f0000000000000000000000000000000000000003000200c70800000f8000000f00000000000000000000000000000000000000030002000f080000078000000f0000000000000000000000000000000000000000ccc4ccc3080000018000000300000000000000000000000000000000000000004442444108000000800000010000000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,224]
def b5_P : List Nat := [51,40,24,27,32,35,38,16,20,22,14,43,12,18,21,17,46,49,13,15,19,23,31,50,34,39,30,33,42,45,37,29,48,26,25,28,36,41,44,47,102,123,128,114,91,118,126,85,96,109,79,82,86,90,94,95,99,101,107,108,110,117,122,112,121,78,127,76,77,83,89,106,113,115,119,124,93,98,105,129,80,81,84,88,97,100,111,120,63,69,73,74,87,92,104,116,125,53,55,59,65,70,71,72,75,138,140,52,54,56,57,58,60,61,62,64,66,67,68,103,132,133,134,130,131,135,136,137,139,141]
noncomputable def b5_D10 : List StD := ([
([c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D9 : List StD := ([
([d7,c8,a0,b0,c0,c5,c6,c7],0x101d2b0001d2b02b001d01d2b001d2b0000000000001d02b002b01d00),
([d8,c8,a0,b0,c0,c5,c6,c7],0x10001b2c002c01b2c0000001b2c01b01b2c0000000002c01b02c001b0),
([d5,c8,a0,b0,c0,c5,c6,c7],0x100182800000280018280018280018001828000000028001800280180),
([d6,c8,a0,b0,c0,c5,c6,c7],0x101e2d0001e2d02d001e01e2d001e2d0000000000001e02d002d01e00),
([d9,c8,a0,b0,c0,c5,c6,c7],0x100191f000001f00191f00191f001900191f00000001f0019001f0190),
([e0,c8,a0,b0,c0,c5,c6,c7],0x10001a2e002e01a2e0000001a2e01a01a2e0000000002e01a02e001a0),
([c8,e6,a0,b0,c0,c5,c6,c7],0x1000004a00000000000034a0034a00004b4a004b4a00034b),
([c8,e7,a0,b0,c0,c5,c6,c7],0x10000000480000000004480000448004c4800004c480044c),
([c8,d2,a0,b0,c0,c5,c6,c7],0x100000000000000000000003b00003b003b),
([c8,d3,a0,b0,c0,c5,c6,c7],0x1000005000000000000500500002f5002f50002f),
([c8,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000003c0003c03c),
([c8,a0,d1,b0,c0,c5,c6,c7],0x1000006000000060060000000003960039600390),
([c8,a0,e8,b0,c0,c5,c6,c7],0x100000000000003f7000003f0003f70004d3f0004d704d3f),
([c8,a0,b0,d0,c0,c5,c6,c7],0x100000002000020000200000003a200003a03a20),
([c8,a0,b0,e9,c0,c5,c6,c7],0x10000000003d1c0000000003d003d1c00004e3d004e1c004e3d),
([c8,a0,b0,c0,f2,c5,c6,c7],0x100003e2900000003e0003e29000000004f3e0004f29004f3e0),
([c8,a0,b0,c0,f3,c5,c6,c7],0x100000492a0004900492a0000000000000584900582a0584900),
([c8,a0,b0,c0,c5,d4,c6,c7],0x1000000100000000000010100000380381000381)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D8 : List StD := ([
([e0,c8,d3,a0,b0,c0,c5,c6],0x100000001a01a01a00000002f01a02f002f1a02f0000000),
([c8,d3,a0,b0,e9,c0,c5,c6],0x10003d050000000503d0501c000050000000003d0),
([e0,c8,a0,b0,c0,c5,d4,c6],0x1002e002e00000002e00000382e03803802e00380000000),
([c8,d3,a0,b0,c0,c5,d4,c6],0x10010050500000015010105005001000050000010),
([c8,a0,b0,c0,f3,c5,d4,c6],0x10010102a00049004900000001000100049000000),
([d9,c8,d2,a0,b0,c0,c5,c7],0x100000001901900190000003b019003b03b1903b0000000),
([c8,d2,a0,e8,b0,c0,c5,c7],0x1000003f00000003f00070000000000003f0),
([d6,c8,a0,d1,b0,c0,c6,c7],0x100001e01e01e00000000001e0390390391e03900000000),
([d6,c8,a0,b0,d0,c0,c6,c7],0x1002d02d0000002d00000003a02d03a2d03a03a00000000),
([c8,a0,d1,b0,d0,c0,c6,c7],0x10020600600206026020200600000000000600200),
([d5,c8,a0,c9,b0,c5,c6,c7],0x1000028002800000000280028003c03c2803c03c0000000),
([c8,e7,a0,c9,b0,c5,c6,c7],0x100004800000004800000000400000048000),
([c8,a0,d1,b0,c0,f2,c6,c7],0x103e00000603e0602906006000000000000003e00),
([d5,c8,a0,b0,d0,c5,c6,c7],0x100180000000180000180003a003a1803a03a0180000000),
([c8,a0,c9,b0,d0,c5,c6,c7],0x10020000020020202000000000000000200),
([d9,c8,a0,b0,c0,c5,d4,c7],0x1001f000001f00001f00000381f038038001f0380000000),
([c8,d2,a0,b0,c0,c5,d4,c7],0x10010000000001010100000100000000010),
([d8,c8,a0,c9,c0,c5,c6,c7],0x1000002c02c000000002c0002c03c03c2c03c03c0000000),
([c8,e6,a0,c9,c0,c5,c6,c7],0x1000004a00000004a000000030000004a000),
([d8,c8,a0,d1,c0,c5,c6,c7],0x10001b0001b00000001b0000390391b03903901b0000000),
([c8,a0,c9,d1,c0,c5,c6,c7],0x10006006060000600600000000000006000),
([d7,d8,a0,b0,c0,c5,c6,c7],0x10000000001b01d01d01b00001d000000001b0000),
([d7,d5,a0,b0,c0,c5,c6,c7],0x10000001800002b01802b000002b0000000180000),
([d8,d5,a0,b0,c0,c5,c6,c7],0x10000002c000280282c00000002c0000028000000),
([d7,c8,d2,b0,c0,c5,c6,c7],0x102b00002b0002b000000003b03b2b002b03b03b0000000),
([d8,d6,a0,b0,c0,c5,c6,c7],0x10000001b0001b1e01e000000000001b01e000000),
([d5,d6,a0,b0,c0,c5,c6,c7],0x1000000182d0001802d0000000000018002d00000),
([r8,c8,a0,b0,c0,c5,c6,c7],0x10000000000019907f00003803805b07f01990385b00007f01990038),
([q9,c8,a0,b0,c0,c5,c6,c7],0x10000019c0019a0000101000019a019c00000001019c019a00),
([w8,c8,a0,b0,c0,c5,c6,c7],0x1001010001c90001c8000010000011a8000000101c901c8010),
([I1,c8,a0,b0,c0,c5,c6,c7],0x107c000007800000000007c018b07805818b07c078002a002a07c0780582a),
([I0,c8,a0,b0,c0,c5,c6,c7],0x107e000000006e00000005f07e06e07e04f5f06e0290007e02906e04f29),
([Y1,c8,a0,b0,c0,c5,c6,c7],0x10000000019b01be019b0000000000003e00019b03e2901be029),
([Y3,c8,a0,b0,c0,c5,c6,c7],0x100007d001ad00007d00000000000004900492a07d01ad02a),
([Y4,c8,a0,b0,c0,c5,c6,c7],0x101af00790000000007900000000000492a004901af07902a),
([Y2,c8,a0,b0,c0,c5,c6,c7],0x101b806f0000000006f000000000003e290001b803e06f029),
([H9,c8,a0,b0,c0,c5,c6,c7],0x10000007f000007a000007a07f05a07f07a04e5a001c7f01c007a01c04e1c),
([q4,c8,a0,b0,c0,c5,c6,c7],0x100000000018e07e0000005e07e03a03a03a5e018e007e000018e03a),
([X9,c8,a0,b0,c0,c5,c6,c7],0x1000000000001bf019c0019c0000000001c19c03d001bf03d1c01c),
([q8,c8,a0,b0,c0,c5,c6,c7],0x10000019b00006d020006d000006d019b0002019b00006d0),
([Y0,c8,a0,b0,c0,c5,c6,c7],0x1007b00001c90007b000000000000001c1c903d1c007b03d01c),
([w7,c8,a0,b0,c0,c5,c6,c7],0x101b801ac001b8000200001ac000002189000000201b8000201ac0),
([H8,c8,a0,b0,c0,c5,c6,c7],0x10000000007000700001990705c01ae0704d5c0719900701ae00704d7),
([r7,c8,a0,b0,c0,c5,c6,c7],0x100000018c00007c0000007c06a0390396a039018c07c0000018c039),
([q3,c8,a0,b0,c0,c5,c6,c7],0x10000001ae0007a00000007a01ae05903c03c03c5907a01ae000003c),
([X8,c8,a0,b0,c0,c5,c6,c7],0x10000000000019a0700070000000719a003f01f800707),
([v6,c8,a0,b0,c0,c5,c6,c7],0x1000000000001bf01f800000000019f01bf01f800000),
([q7,c8,a0,b0,c0,c5,c6,c7],0x10000006b07d0007d0006b000006b007d007d0600006b0),
([K6,c8,a0,b0,c0,c5,c6,c7],0x100070001980007000000000000071c8003f70198003f07),
([w6,c8,a0,b0,c0,c5,c6,c7],0x101af001aa0060001af00001aa000006188000001af06006001aa0),
([p3,c8,a0,b0,c0,c5,c6,c7],0x100000198019807b007b000000000019807b007b019800000),
([r6,c8,a0,b0,c0,c5,c6,c7],0x1018d000000000007800002f06907802f69018d02f000780018d002f),
([r5,c8,a0,b0,c0,c5,c6,c7],0x101ab00000000006e000005d03b06e01ab03b5d03b0006e01ab0003b),
([H7,c8,a0,b0,c0,c5,c6,c7],0x10000000000404000006801ab018e0404c680404041ab0418e004004c4),
([C5,c8,a0,b0,c0,c5,c6,c7],0x100000000003003000018d018a018c04b18a03030318d030318c030004b3),
([w4,c8,a0,b0,c0,c5,c6,c7],0x1000000001bd01be01bd000000000019d00001be01bd000),
([X6,c8,a0,b0,c0,c5,c6,c7],0x10000000006d04000004000000048041bd046d004004),
([w5,c8,a0,b0,c0,c5,c6,c7],0x100001a90501ad00001a900001ad00000519e0000501ad0501a900),
([q6,c8,a0,b0,c0,c5,c6,c7],0x106c0000006c00000790790006c0000079000790506c00),
([q5,c8,a0,b0,c0,c5,c6,c7],0x1018f000018f0000006f006f000018f00006f0006f018f000),
([X7,c8,a0,b0,c0,c5,c6,c7],0x1018f000400000004000000000004480418f041ac0048004),
([X4,c8,a0,b0,c0,c5,c6,c7],0x10000006b00003000030000000031a904a036b030003),
([X5,c8,a0,b0,c0,c5,c6,c7],0x106c0000000300003000000000036c03031aa04a0003),
([E0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000001a001e801a0),
([D6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000001901ec00190),
([B2,c8,a0,b0,c0,c5,c6,c7],0x10000000000001ec000181cd000000001ec018000180),
([B5,c8,a0,b0,c0,c5,c6,c7],0x1000000000001e80001b1cc000000001e8001b0001b0),
([D7,c8,a0,b0,c0,c5,c6,c7],0x100000000001ed000001f1d800000001f0001ed01f00),
([B3,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000001e00001e01dc0),
([D2,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000002801ed0002800),
([E1,c8,a0,b0,c0,c5,c6,c7],0x100000000001e900002e1bc0000000002e002e01e900),
([B7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000002d002d001dd0),
([E2,c8,a0,b0,c0,c5,c6,c7],0x10001a1d90000001ea0000000000000001a001ea01a0),
([D8,c8,a0,b0,c0,c5,c6,c7],0x100191bb00001ee0000000000000000001901ee00190),
([E3,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000002e002e01eb00),
([D9,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000001f0001ef01f00),
([D4,c8,a0,b0,c0,c5,c6,c7],0x1000000002d1ce00001de000000000002d002d001de0),
([D5,c8,a0,b0,c0,c5,c6,c7],0x100001e1cf00000001df000000000001e00001e01df0),
([B6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000001ee018000180),
([D3,c8,a0,b0,c0,c5,c6,c7],0x101ef0281ba000000000000000000002801ef0002800),
([C9,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000001e902c002c000),
([D0,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000001ea001b0001b0),
([D1,c8,a0,b0,c0,c5,c6,c7],0x101eb002c1b900000000000000000001eb02c002c000),
([B4,c8,a0,b0,c0,c5,c6,c7],0x1000000001d1ca01dc00000000000001d001dc001d00),
([C6,c8,a0,b0,c0,c5,c6,c7],0x100002b1cb001dd000000000000000002b01dd02b000),
([C7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000002b01de02b000),
([C8,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000001d001df001d00),
([j5,c8,a0,b0,c0,c5,c6,c7],0x100000000001d001b000004b004b0001d001b00003),
([j6,c8,a0,b0,c0,c5,c6,c7],0x100000000002b018000004c00004c0002b01800004),
([d7,d9,a0,b0,c0,c5,c6,c7],0x102b0000000000190192b00000002b00000190000),
([d7,c8,d3,b0,c0,c5,c6,c7],0x101d0001d0001d0000000002f1d02f002f01d02f0000000),
([i7,c8,a0,b0,c0,c5,c6,c7],0x102b000000000019000003b00003b00001902b0003b),
([d7,e0,a0,b0,c0,c5,c6,c7],0x101d00000000001a1d01a000000001d00001a0000),
([i8,c8,a0,b0,c0,c5,c6,c7],0x101d000000000001a000002f002f000001a001d002f),
([i9,c8,a0,b0,c0,c5,c6,c7],0x10000002c000280000000003c0003c02802c000003c),
([d8,d9,a0,b0,c0,c5,c6,c7],0x101f000000001f02c002c00000002c0001f000000),
([j0,c8,a0,b0,c0,c5,c6,c7],0x10000001b00001e00000003900390001e000001b039),
([j7,c8,a0,b0,c0,c5,c6,c7],0x10000000001f0002c0000004d0004d01f0002c0007),
([j1,c8,a0,b0,c0,c5,c6,c7],0x10000000001802d0000003a00003a0002d00001803a),
([d5,e0,a0,b0,c0,c5,c6,c7],0x102e000002e000028028000000000280002e00000),
([j8,c8,a0,b0,c0,c5,c6,c7],0x10000002e000002800000004e0004e002e00028001c),
([d6,d9,a0,b0,c0,c5,c6,c7],0x102d000002d000190001900000002d00000000190),
([j9,c8,a0,b0,c0,c5,c6,c7],0x102d000000001900000004f00004f000002d0019029),
([d6,e0,a0,b0,c0,c5,c6,c7],0x101e000001a0001e001a0000000001e00000001a0),
([k0,c8,a0,b0,c0,c5,c6,c7],0x101e000001a0000000000058005800000001e01a02a),
([d9,e0,a0,b0,c0,c5,c6,c7],0x101f2e00000000001f02e000000001f000002e000),
([j2,c8,a0,b0,c0,c5,c6,c7],0x1000000000001f02e000000380003800002e01f0038),
([c8,p4,a0,b0,c0,c5,c6,c7],0x100000000000000004804a0030400000000),
([c8,e6,d2,b0,c0,c5,c6,c7],0x1000004a000004a000000030000004a00000),
([c8,p5,a0,b0,c0,c5,c6,c7],0x100000000000000000303f04a0070000000),
([c8,e7,d3,b0,c0,c5,c6,c7],0x1050005000480004800005004050000048000000),
([c8,p6,a0,b0,c0,c5,c6,c7],0x1000000000000000040503d0504801c0000000),
([c8,d2,d3,b0,c0,c5,c6,c7],0x10500050500000005000000050000500000),
([c8,f9,a0,b0,c0,c5,c6,c7],0x1000005000000001000050105001005000010),
([c8,a0,g0,b0,c0,c5,c6,c7],0x1000006002000020600602000000000060200),
([c8,a0,d1,e8,c0,c5,c6,c7],0x100060006000706006000003f03f0000003f0000),
([c8,a0,p7,b0,c0,c5,c6,c7],0x1000000000003e0607060290000003f0000000),
([c8,a0,b0,d0,c0,f3,c6,c7],0x1049000204902a020000002020000000000049000),
([c8,a0,b0,d0,e9,c5,c6,c7],0x100200001c02000000202003d003d0000003d0000),
([c8,a0,b0,p8,c0,c5,c6,c7],0x10000000204901c02a000002000003d00000000),
([c8,a0,b0,c0,f2,c5,d4,c7],0x10010102900000003e003e000100010003e000000),
([c8,a0,b0,c0,p9,c5,c6,c7],0x100002902a0100004900003e000001000000000),
([j5,d7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000004b0000000000000030),
([j6,d7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000004c0000000000000040),
([i7,d7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000003b0000000000001d000),
([i8,d7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000002f000000000002b0000),
([j5,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000004b00000000000000030),
([i9,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000003c000000000000001b00),
([j0,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000003900000000002c000000),
([j7,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000004d00000000000000070),
([j6,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000004c000000000000000040),
([i9,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000003c0000000000000001800),
([j1,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000003a0000000000280000000),
([j8,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000004e00000000000000001c0),
([j0,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000390000000000002d000000),
([j1,d6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000003a000000000001e0000000),
([j9,d6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000004f00000000000000000290),
([k0,d6,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000058000000000000000002a0),
([i7,d9,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000003b00000000000000001f000),
([i8,e0,c8,a0,b0,c0,c5,c6,c7],0x100000000000000002f00000000000000002e0000),
([j7,d9,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000004d00000000000000000070),
([j8,e0,c8,a0,b0,c0,c5,c6,c7],0x100000000000000004e00000000000000000001c0),
([j9,d9,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000004f000000000000000000290),
([j2,d9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000038000000000000001900000),
([k0,e0,c8,a0,b0,c0,c5,c6,c7],0x100000000000000005800000000000000000002a0),
([j2,e0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000380000000000000001a00000),
([j5,c8,e6,a0,b0,c0,c5,c6,c7],0x10000000000000001b0000000000000300000000),
([d5,c8,e6,a0,b0,c0,c5,c6,c7],0x10000000000000001800000000004b000000000030),
([d9,c8,e6,a0,b0,c0,c5,c6,c7],0x100000000000000019000000004b00000000000030),
([c8,p4,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000030000000400000000004b),
([c8,p5,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000003000000000070000000004b),
([j6,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000001800000000000000400000000),
([d8,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000001b0000000000004c00000000040),
([e0,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000001a000000004c000000000000040),
([c8,p4,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000004000003000000000004c),
([c8,p6,e7,a0,b0,c0,c5,c6,c7],0x1000000000000003d004000000000001c0000000004c),
([r5,c8,d2,a0,b0,c0,c5,c6,c7],0x100000000000000000000000000003b00000000),
([w4,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([q5,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i7,c8,d2,a0,b0,c0,c5,c6,c7],0x100000000000000000000000000003b00000000),
([d8,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([e0,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([r6,c8,d3,a0,b0,c0,c5,c6,c7],0x10000000000018d000000000000000002f00000000),
([w5,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000001a900000000500000000000000000),
([q6,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000006c00000050000000000000000000),
([i8,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000001a000000000000000002f000050000),
([d5,c8,d3,a0,b0,c0,c5,c6,c7],0x10000000000018000000000000002f00000000000),
([d9,c8,d3,a0,b0,c0,c5,c6,c7],0x100000000000190000000000002f0000000000000),
([c8,p5,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000003000070000000003b),
([c8,p6,d3,a0,b0,c0,c5,c6,c7],0x1000000000003d0000000050004000001c0000000002f),
([c8,f9,d2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000000000003b),
([c8,f9,d3,a0,b0,c0,c5,c6,c7],0x1000000000000000005000000005000000000002f),
([q3,c8,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000003c000000000),
([v6,c8,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([p3,c8,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i9,c8,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000003c000000000),
([d6,c8,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,p4,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000030400000000003c),
([c8,a0,g0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000003c0),
([r7,c8,a0,d1,b0,c0,c5,c6,c7],0x100000000018c00000000000000000039000000000),
([q7,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000006b0000060000000000000000000000),
([w6,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000001aa0006000000000000000000000000),
([j0,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000001b000000000000000000390006000000),
([d5,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000001800000000000000003900000000000),
([d9,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000001900000000000000390000000000000),
([c8,a0,g0,d1,b0,c0,c5,c6,c7],0x10000000000000060006000000000000000000390),
([c8,a0,p7,d1,b0,c0,c5,c6,c7],0x10000000003f000600000070029000000000000000390),
([d7,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000001d000000000000000000004d000000700),
([j7,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000001f00000000000000000007000000000),
([d6,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000001e00000000000000004d0000000000700),
([c8,p5,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000700300000000000004d),
([c8,a0,p7,e8,b0,c0,c5,c6,c7],0x1000000003e0000070000000290000000000000004d0),
([q4,c8,a0,b0,d0,c0,c5,c6,c7],0x100000018e000000000000000000003a0000000000),
([q8,c8,a0,b0,d0,c0,c5,c6,c7],0x10000006d0000000002000000000000000000000),
([w7,c8,a0,b0,d0,c0,c5,c6,c7],0x10000001ac0200000000000000000000000000000),
([d8,c8,a0,b0,d0,c0,c5,c6,c7],0x10000001b0000000000000000000003a000000000),
([j1,c8,a0,b0,d0,c0,c5,c6,c7],0x100000018000000000000000000003a00020000000),
([e0,c8,a0,b0,d0,c0,c5,c6,c7],0x10000001a00000000000000003a00000000000000),
([c8,a0,g0,b0,d0,c0,c5,c6,c7],0x100000000000000020200000000000000000003a0),
([c8,a0,b0,p8,d0,c0,c5,c6,c7],0x10000003d020000001c02a000000000000000000003a00),
([d7,c8,a0,b0,e9,c0,c5,c6,c7],0x100001d0000000000000000000000004e000001c000),
([j8,c8,a0,b0,e9,c0,c5,c6,c7],0x100002800000000000000000000001c0000000000),
([d6,c8,a0,b0,e9,c0,c5,c6,c7],0x100001e000000000000000000004e0000000001c000),
([c8,p6,a0,b0,e9,c0,c5,c6,c7],0x100004800000000000000001c004000000000000004e),
([c8,a0,b0,p8,e9,c0,c5,c6,c7],0x100002000001c000002a000000000000000000004e00),
([d8,c8,a0,b0,c0,f2,c5,c6,c7],0x10001b0000000000000000000000004f00000290000),
([j9,c8,a0,b0,c0,f2,c5,c6,c7],0x10001900000000000000000000002900000000000),
([e0,c8,a0,b0,c0,f2,c5,c6,c7],0x10001a00000000000000000004f0000000000290000),
([c8,a0,p7,b0,c0,f2,c5,c6,c7],0x10003f000000000002900007000000000000000004f0),
([d5,c8,a0,b0,c0,f3,c5,c6,c7],0x10018000000000000000000000000580000002a0000),
([k0,c8,a0,b0,c0,f3,c5,c6,c7],0x1001a000000000000000000000002a00000000000),
([d9,c8,a0,b0,c0,f3,c5,c6,c7],0x10019000000000000000000000580000000002a0000),
([c8,a0,b0,p8,c0,f3,c5,c6,c7],0x1003d000000002a0001c0000000000000000000005800),
([c8,a0,b0,c0,p9,f2,c5,c6,c7],0x1000102900002a00000000000000000000000004f000),
([c8,a0,b0,c0,p9,f3,c5,c6,c7],0x10010002a00290000000000000000000000000058000),
([r8,c8,a0,b0,c0,c5,d4,c6,c7],0x101990000000000000000000000038000000000000),
([q9,c8,a0,b0,c0,c5,d4,c6,c7],0x1019a000000000000000001000000000000000000),
([w8,c8,a0,b0,c0,c5,d4,c6,c7],0x101c8000001000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,d4,c6,c7],0x101d0000000000000000000000000003800000000),
([d6,c8,a0,b0,c0,c5,d4,c6,c7],0x101e0000000000000000000000003800000000000),
([j2,c8,a0,b0,c0,c5,d4,c6,c7],0x101f00000000000000000000000380000000010000),
([c8,f9,a0,b0,c0,c5,d4,c6,c7],0x10000000000000000001000000010000000000038),
([c8,a0,b0,c0,p9,c5,d4,c6,c7],0x103e00000102902a000000000000000000000000038000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([d9,e0,a0,b0,c0,c5,d4],0x1000000000000001f00002e000),
([c8,d2,d3,b0,c0,c5,d4],0x10050000001000010500000000),
([w3,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([y5,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([d7,e0,d3,b0,c0,c5,c6],0x1000000000000001d0001a0000),
([d7,d9,d2,b0,c0,c5,c7],0x100000000000002b0000190000),
([w2,c8,a0,b0,c0,c5,c7],0x1000000000000000000000),
([y4,c8,a0,b0,c0,c5,c7],0x1000000000000000000000),
([c8,a0,c9,d1,d0,c6,c7],0x10006020002060000000000000),
([d5,d6,a0,b0,d0,c6,c7],0x100000000000000018002d0000),
([d8,d6,a0,d1,c0,c6,c7],0x10000000000000001b01e00000),
([w0,c8,a0,b0,c0,c6,c7],0x1000000000000000000000),
([y6,c8,a0,b0,c0,c6,c7],0x1000000000000000000000),
([d8,d5,a0,c9,c5,c6,c7],0x10000000000002c00002800000),
([v9,c8,a0,b0,c5,c6,c7],0x1000000000000000000000),
([y2,c8,a0,b0,c5,c6,c7],0x1000000000000000000000),
([v8,c8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([y1,c8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([w1,c8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y3,c8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z1,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z0,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([s9,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([s8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y9,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([q5,c8,d2,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([e0,c8,d2,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([q6,c8,d3,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([d9,c8,d3,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([y5,j1,c8,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([y5,d5,c8,a0,b0,c0,c5,c6],0x10000000000000189000000000000000),
([y5,d6,c8,a0,b0,c0,c5,c6],0x10000000000001890000000000000000),
([q9,e0,c8,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([q6,e0,c8,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([w5,c8,d3,a0,b0,e9,c5,c6],0x10000000000000000000000000000),
([e0,c8,e7,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([q5,c8,d2,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([q5,c8,f9,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([e0,c8,d2,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([e0,c8,f9,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([r8,c8,d3,a0,b0,c0,c5,c6],0x1000000000000000000005b00000000),
([H9,c8,d3,a0,b0,c0,c5,c6],0x1000000000000000000005a00000000),
([r6,e0,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([q5,c8,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([E1,c8,d3,a0,b0,c0,c5,c6],0x10000000001bc0000000000000000000),
([E3,c8,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([d5,e0,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([j8,c8,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([d9,e0,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([j2,c8,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([w3,c8,a0,g0,b0,c0,c5,c6],0x1000000028a000000001db0000000000000),
([w3,c8,a0,c9,b0,c0,c5,c6],0x10000000000000000000000000000),
([w3,c8,a0,d1,b0,c0,c5,c6],0x1000001db00000000000000000000000),
([w7,c8,a0,b0,d0,c0,f3,c6],0x10000000000000000000000000000),
([w7,c8,a0,b0,d0,e9,c5,c6],0x10000000000000000000000000000),
([w7,c8,a0,b0,p8,c0,c5,c6],0x1000001c02a0000000000000189000000000),
([w3,c8,a0,b0,d0,c0,c5,c6],0x10001db0000000000000000000000000),
([y5,c8,a0,b0,d0,c0,c5,c6],0x10001ba0000000000000000000000000),
([w7,c8,a0,b0,e9,c0,c5,c6],0x1000001c00000000000000000000000),
([d7,c8,d3,b0,e9,c0,c5,c6],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,f2,c5,d4],0x10000000000000000000000000000),
([d9,c8,a0,b0,c0,f3,c5,d4],0x10000000000000000000000000000),
([w7,c8,a0,b0,c0,f3,c5,c6],0x10000002a0000000000000000000000),
([w8,c8,a0,b0,c0,f3,d4,c6],0x10000000000000000000000000000),
([q9,c8,d3,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([r8,e0,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([I1,c8,a0,b0,c0,c5,d4,c6],0x1000000000000000018b000000000000),
([r6,c8,a0,b0,c0,c5,d4,c6],0x1000000000000000069000000000000),
([q5,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([E0,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([E2,c8,a0,b0,c0,c5,d4,c6],0x1001d900000000000000000000000000),
([d7,c8,d3,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([d7,e0,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([i8,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([d6,e0,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([k0,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([w6,c8,a0,d1,b0,c0,f2,c7],0x10000000000000000000000000000),
([w4,c8,d2,a0,e8,c0,c5,c7],0x10000000000000000000000000000),
([y4,j0,c8,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([y4,d8,c8,a0,b0,c0,c5,c7],0x10000000000000018800000000000000),
([y4,d6,c8,a0,b0,c0,c5,c7],0x10000000000001880000000000000000),
([q9,d9,c8,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([q5,d9,c8,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,c8,e6,d2,b0,c0,c5,c7],0x10000000000000000000000000000),
([r8,c8,d2,a0,b0,c0,c5,c7],0x1000000000000000000005b00000000),
([H8,c8,d2,a0,b0,c0,c5,c7],0x1000000000000000000005c00000000),
([r5,d9,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([q6,c8,d2,d3,b0,c0,c5,c7],0x10000000000000000000000000000),
([q6,c8,f9,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([q6,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([D7,c8,d2,a0,b0,c0,c5,c7],0x100000000001d8000000000000000000),
([D9,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,c8,d2,d3,b0,c0,c5,c7],0x10000000000000000000000000000),
([d8,d9,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([j7,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,c8,f9,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,e0,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([j2,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([w2,c8,a0,g0,b0,c0,c5,c7],0x10000000289000000001da0000000000000),
([w2,c8,a0,c9,b0,c0,c5,c7],0x10000000000000000000000000000),
([w6,c8,a0,d1,e8,c0,c5,c7],0x10000000000000000000000000000),
([w6,c8,a0,p7,b0,c0,c5,c7],0x10000000070029000000000018800000000),
([w2,c8,a0,d1,b0,c0,c5,c7],0x1000001da00000000000000000000000),
([y4,c8,a0,d1,b0,c0,c5,c7],0x1000001b900000000000000000000000),
([d7,c8,d2,e8,b0,c0,c5,c7],0x10000000000000000000000000000),
([w6,c8,a0,e8,b0,c0,c5,c7],0x100000000700000000000000000000),
([w2,c8,a0,b0,d0,c0,c5,c7],0x10001da0000000000000000000000000),
([w6,c8,a0,b0,c0,f2,c5,c7],0x1000000000290000000000000000000),
([p3,c8,a0,c9,b0,d0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,c9,b0,d0,c6,c7],0x10000000000000000000000000000),
([q7,c8,a0,d1,b0,d0,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,d1,b0,d0,c6,c7],0x10000000000000000000000000000),
([p3,c8,a0,c9,d1,c0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,c9,d1,c0,c6,c7],0x10000000000000000000000000000),
([q8,d6,c8,a0,b0,c0,c6,c7],0x10000000000000000000000000000),
([q7,d6,c8,a0,b0,c0,c6,c7],0x10000000000000000000000000000),
([y6,j2,c8,a0,b0,c0,c6,c7],0x10000000000000000000000000000),
([y6,d9,c8,a0,b0,c0,c6,c7],0x10000000000001a80000000000000000),
([y6,e0,c8,a0,b0,c0,c6,c7],0x1000000000001a800000000000000000),
([w0,c8,f9,a0,b0,c0,c6,c7],0x100000000000001fe01fb00000000000000),
([w0,c8,d2,a0,b0,c0,c6,c7],0x10000000000000000000000000000),
([w0,c8,d3,a0,b0,c0,c6,c7],0x100000001000000000000000000000),
([p3,c8,a0,g0,b0,c0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,g0,b0,c0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,d1,e8,c0,c6,c7],0x10000000000000000000000000000),
([r7,d6,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([d5,d6,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([I0,c8,a0,d1,b0,c0,c6,c7],0x100000000000000000005f000000000),
([q4,c8,a0,d1,b0,c0,c6,c7],0x100000000000000000005e000000000),
([p3,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([B7,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([D4,c8,a0,d1,b0,c0,c6,c7],0x1000001ce00000000000000000000000),
([j1,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([d6,d9,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([j9,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([q8,c8,a0,d1,d0,c0,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,d1,d0,c0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,d0,e9,c6,c7],0x10000000000000000000000000000),
([q4,d6,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([d8,d6,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([I1,c8,a0,b0,d0,c0,c6,c7],0x100000000000000000018b0000000000),
([r7,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000006a0000000000),
([p3,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([B3,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([D5,c8,a0,b0,d0,c0,c6,c7],0x1001cf00000000000000000000000000),
([j0,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([d6,e0,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([k0,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([d5,c8,e6,a0,c9,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,e7,a0,c9,c5,c6,c7],0x10000000000000000000000000000),
([q7,c8,a0,c9,d1,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,c9,d1,c5,c6,c7],0x10000000000000000000000000000),
([y2,i8,c8,a0,b0,c5,c6,c7],0x10000000000000000000000000000),
([y2,d7,c8,a0,b0,c5,c6,c7],0x100000000000000019e0000000000000),
([q8,d5,c8,a0,b0,c5,c6,c7],0x10000000000000000000000000000),
([p3,d5,c8,a0,b0,c5,c6,c7],0x10000000000000000000000000000),
([y2,e0,c8,a0,b0,c5,c6,c7],0x10000000000019e00000000000000000),
([w5,c8,e7,d3,b0,c5,c6,c7],0x10000000000000000000000000000),
([w5,c8,p6,a0,b0,c5,c6,c7],0x100000000000400001c0000000000000),
([w5,c8,e7,a0,b0,c5,c6,c7],0x100000000000400000000000000000),
([v9,c8,f9,a0,b0,c5,c6,c7],0x100000000000001fa01f900000000000000),
([v9,c8,d2,a0,b0,c5,c6,c7],0x10000000000000000000000000000),
([v9,c8,d3,a0,b0,c5,c6,c7],0x100000001fa000000000000000000000),
([y2,c8,d3,a0,b0,c5,c6,c7],0x100000001bc000000000000000000000),
([q7,c8,a0,g0,b0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,g0,b0,c5,c6,c7],0x10000000000000000000000000000),
([v6,c8,e7,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([q3,d5,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d5,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([d5,d6,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([q4,c8,a0,c9,b0,c5,c6,c7],0x100000000000000000005e000000000),
([q7,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([H7,c8,a0,c9,b0,c5,c6,c7],0x1000000000000000000068000000000),
([B2,c8,a0,c9,b0,c5,c6,c7],0x1000000000000001cd00000000000000),
([B6,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([j6,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([j1,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([w8,c8,a0,b0,c0,f2,d4,c7],0x10000000000000000000000000000),
([d8,c8,a0,d1,c0,f2,c6,c7],0x10000000000000000000000000000),
([w8,c8,a0,b0,c0,p9,c6,c7],0x1002902a0000000000000000000000000),
([w8,c8,a0,b0,c0,f2,c6,c7],0x1002900000000000000000000000000),
([q8,c8,a0,c9,d0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,c9,d0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,d0,f3,c6,c7],0x10000000000000000000000000000),
([q4,d5,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([d8,d5,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([H9,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000005a0000000000),
([q3,c8,a0,b0,d0,c5,c6,c7],0x1000000000000000000590000000000),
([q7,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([D2,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([D3,c8,a0,b0,d0,c5,c6,c7],0x1001ba00000000000000000000000000),
([i9,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([d5,e0,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([j8,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([y1,i7,c8,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y1,d7,c8,a0,c0,c5,c6,c7],0x100000000000000019d0000000000000),
([q7,d8,c8,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([p3,d8,c8,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y1,d9,c8,a0,c0,c5,c6,c7],0x100000000000019d0000000000000000),
([w4,c8,e6,d2,c0,c5,c6,c7],0x10000000000000000000000000000),
([w4,c8,p5,a0,c0,c5,c6,c7],0x1000000000000300070000000000000),
([w4,c8,e6,a0,c0,c5,c6,c7],0x100000000000030000000000000000),
([v8,c8,f9,a0,c0,c5,c6,c7],0x100000000000001fd01fc00000000000000),
([v8,c8,d2,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y1,c8,d2,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([v8,c8,d3,a0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q9,c8,d2,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([d7,c8,d2,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([r8,d9,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([I0,c8,a0,b0,c0,c5,d4,c7],0x100000000000000005f000000000000),
([r5,c8,a0,b0,c0,c5,d4,c7],0x100000000000000005d000000000000),
([q6,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([D6,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([D8,c8,a0,b0,c0,c5,d4,c7],0x1001bb00000000000000000000000000),
([d7,d9,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([i7,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([d6,d9,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([j9,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([q8,c8,a0,g0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,g0,c0,c5,c6,c7],0x10000000000000000000000000000),
([v6,c8,e6,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([q3,d8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,d6,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([q8,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([r7,c8,a0,c9,c0,c5,c6,c7],0x100000000000000000006a000000000),
([C5,c8,a0,c9,c0,c5,c6,c7],0x1000000000000000000018a000000000),
([B5,c8,a0,c9,c0,c5,c6,c7],0x1000000000000001cc00000000000000),
([D0,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([j0,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([r7,d8,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,d5,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([q8,c8,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([H8,c8,a0,d1,c0,c5,c6,c7],0x10000000000000000005c0000000000),
([q3,c8,a0,d1,c0,c5,c6,c7],0x1000000000000000000590000000000),
([C9,c8,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([D1,c8,a0,d1,c0,c5,c6,c7],0x10001b90000000000000000000000000),
([i9,c8,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,d9,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([j7,c8,a0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([q6,d7,c8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q5,d7,c8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y3,i9,c8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y3,d8,c8,b0,c0,c5,c6,c7],0x100000000000000019f0000000000000),
([y3,d5,c8,b0,c0,c5,c6,c7],0x10000000000000019f00000000000000),
([w8,c8,a0,b0,c0,f3,c6,c7],0x10002a0000000000000000000000000),
([v6,c8,p4,b0,c0,c5,c6,c7],0x1000000000000003040000000000000),
([v6,c8,e6,b0,c0,c5,c6,c7],0x100000000000000300000000000000),
([v6,c8,e7,b0,c0,c5,c6,c7],0x100000000000000040000000000000),
([w4,c8,a0,e8,c0,c5,c6,c7],0x100000000000000070000000000000),
([r5,d7,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r5,i7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r6,d7,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r6,i8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r6,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r5,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D7,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D2,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E1,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E3,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D9,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D3,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C9,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D1,d7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([w5,c8,a0,b0,e9,c5,c6,c7],0x1000000000000001c00000000000000),
([q3,i9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,i9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r7,j0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r7,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q3,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D6,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B2,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B7,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D8,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D4,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B6,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C6,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C7,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,j7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q4,j1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,j1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q4,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q3,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E0,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B5,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B3,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E2,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D5,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D0,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B4,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C8,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d5,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,j8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i8,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j0,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q9,c8,f9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q9,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r6,c8,d2,b0,c0,c5,c6,c7],0x1000000000000000006900000000000),
([C5,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000018a00000000000),
([B4,c8,d2,b0,c0,c5,c6,c7],0x1000000001ca00000000000000000000),
([C8,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,f9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,e0,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i8,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q4,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r7,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D7,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D2,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E1,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E3,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D9,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D3,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C9,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D1,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i9,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,j9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j7,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,k0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j8,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r8,j2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r8,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([q9,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a00,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r8,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0F,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000001a80000000000),
([z2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0e,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a17,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000189000000000000),
([z1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z9,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000019f0000000),
([a0r,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0Q,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000018800000000000),
([z0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0E,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([s9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0d,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000019d00000000),
([a0q,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000019e000000000),
([r5,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r5,c8,d3,b0,c0,c5,c6,c7],0x100000000000000005d000000000000),
([a0P,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([r6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0Z,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([s8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([H7,c8,d3,b0,c0,c5,c6,c7],0x1000000000000000068000000000000),
([y9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0M,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B2,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0m,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B5,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a09,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B3,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0w,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0j,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B7,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0A,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E2,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D5,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D8,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D4,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0B,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0x,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0n,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a06,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([D0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0a,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a03,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B4,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Y9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C6,c8,d3,b0,c0,c5,c6,c7],0x100001cb000000000000000000000000),
([C6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C8,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C7,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([C7,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Y5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Y6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([M9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1b,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0b,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1a,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a04,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1f,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0o,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d9,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,j2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i8,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1j,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0N,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1n,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0X,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Z5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1m,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000019e000000000),
([a0T,c8,a0,b0,c0,c5,c6,c7],0x1000000000000001bc00000000000000),
([Z2,c8,a0,b0,c0,c5,c6,c7],0x100001cb000000000000000000000000),
([a1e,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1i,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000019d00000000),
([a0h,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0I,c8,a0,b0,c0,c5,c6,c7],0x10000000000000001d80000000000000),
([Y7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Y8,c8,a0,b0,c0,c5,c6,c7],0x1000000001ca00000000000000000000),
([N3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1r,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0k,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a07,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1v,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000018800000000000),
([a0y,c8,a0,b0,c0,c5,c6,c7],0x1000000001ce00000000000000000000),
([a0c,c8,a0,b0,c0,c5,c6,c7],0x10001b90000000000000000000000000),
([a1z,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0K,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a08,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1u,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0u,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a05,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1q,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000019f0000000),
([a1y,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j1,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1D,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000189000000000000),
([a0C,c8,a0,b0,c0,c5,c6,c7],0x100001cf000000000000000000000000),
([a0p,c8,a0,b0,c0,c5,c6,c7],0x1001ba00000000000000000000000000),
([a1H,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0V,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0l,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1C,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1G,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,j2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j9,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1L,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0O,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0D,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1P,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0Y,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0z,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1O,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1K,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a1T,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000001a80000000000),
([a1S,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0W,a0,b0,c0,c5,c6,c7],0x10001d90000000000000000000000000),
([c8,a0L,a0,b0,c0,c5,c6,c7],0x1001bb00000000000000000000000000),
([c8,a0U,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0v,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0s,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0i,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0J,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0t,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0f,a0,b0,c0,c5,c6,c7],0x10000000000000001cd0000000000000),
([c8,a0G,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a01,a0,b0,c0,c5,c6,c7],0x1000000000000001cc00000000000000),
([c8,a02,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0R,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0g,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0S,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0H,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y7,p4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y8,p5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y8,e6,a0,b0,c0,c5,c6,c7],0x10000000000000005c0000000000000),
([y7,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000590000000000000),
([c8,a1o,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000590),
([c8,a1w,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000005c0),
([y9,p6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y9,e7,a0,b0,c0,c5,c6,c7],0x1000000000000005a00000000000000),
([y7,e7,a0,b0,c0,c5,c6,c7],0x1000000000000005900000000000000),
([c8,a1E,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000005a0),
([s8,f9,a0,b0,c0,c5,c6,c7],0x10000000000000000005b06905d00000000),
([s8,d2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([s8,d3,a0,b0,c0,c5,c6,c7],0x1000000000005b00000000000000000),
([y9,d3,a0,b0,c0,c5,c6,c7],0x1000000000005a00000000000000000),
([y8,d2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a1Q,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000005b0),
([c8,a0,a1c,b0,c0,c5,c6,c7],0x1000000000000000000000000006800),
([c8,a0,a1g,b0,c0,c5,c6,c7],0x1000000000000000000000000005d00),
([c8,a0,a18,b0,c0,c5,c6,c7],0x1000000000000000000000000018a000),
([c8,a0,a19,b0,c0,c5,c6,c7],0x10000000000000000000000018a00000),
([c8,a0,a1k,b0,c0,c5,c6,c7],0x1000000000000000000000000069000),
([c8,a0,a1d,b0,c0,c5,c6,c7],0x1000000000000000000000068000000),
([c8,a0,a1l,b0,c0,c5,c6,c7],0x1000000000000000000000006900000),
([c8,a0,a1h,b0,c0,c5,c6,c7],0x100000000000000000000005d000000),
([p4,a0,B9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([p5,a0,C0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i9,c8,x3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([p6,a0,C1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([f9,a0,r9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([w1,c8,g0,b0,c0,c5,c6,c7],0x10000000000028801ff0000000000000000),
([s9,a0,g0,b0,c0,c5,c6,c7],0x1000000000005e06a000000000590000000),
([w1,c8,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y3,c8,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([s9,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([y7,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a1A,b0,c0,c5,c6,c7],0x1000000000000000000000000005e00),
([w1,c8,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([z0,a0,p7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([z0,a0,d1,b0,c0,c5,c6,c7],0x10000000005c0000000000000000000),
([s9,a0,d1,b0,c0,c5,c6,c7],0x1000000000590000000000000000000),
([c8,a0,a1I,b0,c0,c5,c6,c7],0x1000000000000000000000000005f00),
([z0,a0,e8,b0,c0,c5,c6,c7],0x1000000005f00000000000000000000),
([y8,a0,e8,b0,c0,c5,c6,c7],0x1000000005d00000000000000000000),
([c8,a0,b0,a1s,c0,c5,c6,c7],0x100000000000000000000000006a000),
([c8,a0,b0,a1p,c0,c5,c6,c7],0x1000000000000000000000000590000),
([c8,a0,b0,a1x,c0,c5,c6,c7],0x10000000000000000000000005c0000),
([c8,a0,b0,a1t,c0,c5,c6,c7],0x1000000000000000000000006a00000),
([i7,c8,a0,w9,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,g0,b0,s0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,p7,b0,C2,c0,c5,c6,c7],0x10000000000000000000000000000),
([w1,c8,b0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([z1,a0,b0,p8,c0,c5,c6,c7],0x10000000000000000000000000000),
([z1,a0,b0,d0,c0,c5,c6,c7],0x10000005a0000000000000000000000),
([s9,a0,b0,d0,c0,c5,c6,c7],0x1000000590000000000000000000000),
([c8,a0,b0,a1M,c0,c5,c6,c7],0x1000000000000000000000000018b000),
([z1,a0,b0,e9,c0,c5,c6,c7],0x100005e000000000000000000000000),
([y9,a0,b0,e9,c0,c5,c6,c7],0x1000068000000000000000000000000),
([c8,a0,b0,c0,a1F,c5,c6,c7],0x10000000000000000000000005a0000),
([c8,a0,b0,c0,a1B,c5,c6,c7],0x100000000000000000000005e000000),
([i8,c8,a0,b0,x2,c5,c6,c7],0x10000000000000000000000000000),
([a0,b0,p8,c0,C3,c5,c6,c7],0x10000000000000000000000000000),
([z2,a0,b0,c0,p9,c5,c6,c7],0x10000000000000000000000000000),
([z2,a0,b0,c0,f2,c5,c6,c7],0x10005b0000000000000000000000000),
([z0,a0,b0,c0,f2,c5,c6,c7],0x10005c0000000000000000000000000),
([c8,a0,b0,c0,a1R,c5,c6,c7],0x10000000000000000000000005b0000),
([z2,a0,b0,c0,f3,c5,c6,c7],0x1005b00000000000000000000000000),
([z1,a0,b0,c0,f3,c5,c6,c7],0x1005a00000000000000000000000000),
([j1,c8,a0,b0,c0,c5,c6,x5],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a1N,c6,c7],0x10000000000000000000000018b00000),
([c8,a0,b0,c0,c5,a1J,c6,c7],0x100000000000000000000005f000000),
([j2,c8,a0,b0,c0,x6,c6,c7],0x10000000000000000000000000000),
([a0,b0,c0,p9,c5,C4,c6,c7],0x10000000000000000000000000000),
([w0,c8,a0,b0,c0,d4,c6,c7],0x101fb000000000000000000000000000),
([y6,c8,a0,b0,c0,d4,c6,c7],0x101bb000000000000000000000000000),
([v9,c8,a0,b0,c5,d4,c6,c7],0x101f9000000000000000000000000000),
([v8,c8,a0,c0,c5,d4,c6,c7],0x10000000000000000000000000000),
([z2,a0,b0,c0,c5,d4,c6,c7],0x105f000000000000000000000000000),
([s8,a0,b0,c0,c5,d4,c6,c7],0x105d000000000000000000000000000),
([j0,c8,a0,b0,c0,c5,x4,c7],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([w2,w3,c8,a0,b0,c0,c5],0x1000000000000000000000),
([q6,q5,c8,a0,b0,c0,c5],0x1000000000000000000000),
([q9,d9,e0,a0,b0,c0,c5],0x1000000000000000000000),
([r8,c8,d2,d3,b0,c0,c5],0x1000000000000000000000),
([d9,e0,d2,d3,b0,c0,c5],0x1000000000000000000000),
([j2,c8,d2,d3,b0,c0,c5],0x1000000000000000000000),
([d9,e0,f9,a0,b0,c0,c5],0x1000000000000000000000),
([r6,c8,d2,b0,c0,c5,d4],0x1000000000000000000000),
([d7,e0,d2,b0,c0,c5,d4],0x1000000000000000000000),
([i8,c8,d2,b0,c0,c5,d4],0x1000000000000000000000),
([r5,c8,d3,b0,c0,c5,d4],0x1000000000000000000000),
([E0,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([D6,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([E2,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([D8,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([d7,d9,d3,b0,c0,c5,d4],0x1000000000000000000000),
([i8,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([i7,c8,d3,b0,c0,c5,d4],0x1000000000000000000000),
([i7,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([k0,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([j9,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([w1,w3,c8,b0,c0,c5,c6],0x1000000000000000000000),
([q9,q5,c8,b0,c0,c5,c6],0x1000000000000000000000),
([q6,d7,e0,b0,c0,c5,c6],0x1000000000000000000000),
([s9,w3,a0,b0,c0,c5,c6],0x1000000000000000000000),
([E1,d7,d3,b0,c0,c5,c6],0x1000000000000000000000),
([E3,d7,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,j8,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,e0,f9,b0,c0,c5,c6],0x1000000000000000000000),
([y5,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([a1Z,c8,a0,b0,c0,c5,c6],0x1000000000000000000000),
([C6,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([C7,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([j6,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,j2,d3,b0,c0,c5,c6],0x1000000000000000000000),
([i7,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([w3,a0,b0,s0,c0,c5,c6],0x1000000000000000000000),
([w7,a0,b0,c0,C3,c5,c6],0x1000000000000000000000),
([w1,w2,c8,b0,c0,c5,c7],0x1000000000000000000000),
([q9,q6,c8,b0,c0,c5,c7],0x1000000000000000000000),
([q5,d7,d9,b0,c0,c5,c7],0x1000000000000000000000),
([s9,w2,a0,b0,c0,c5,c7],0x1000000000000000000000),
([D7,d7,d2,b0,c0,c5,c7],0x1000000000000000000000),
([D9,d7,d2,b0,c0,c5,c7],0x1000000000000000000000),
([d7,j7,d2,b0,c0,c5,c7],0x1000000000000000000000),
([B4,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([C8,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([j5,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([d7,d9,f9,b0,c0,c5,c7],0x1000000000000000000000),
([d7,j2,d2,b0,c0,c5,c7],0x1000000000000000000000),
([i8,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([y4,c8,a0,b0,c0,c5,c7],0x1000000000000000000000),
([a1Y,c8,a0,b0,c0,c5,c7],0x1000000000000000000000),
([w2,a0,b0,s0,c0,c5,c7],0x1000000000000000000000),
([w6,a0,b0,C2,c0,c5,c7],0x1000000000000000000000),
([d5,d6,a0,c9,d1,c6,c7],0x1000000000000000000000),
([q4,c8,a0,c9,d1,c6,c7],0x1000000000000000000000),
([j1,c8,a0,c9,d1,c6,c7],0x1000000000000000000000),
([q8,d5,d6,a0,b0,c6,c7],0x1000000000000000000000),
([q7,p3,c8,a0,b0,c6,c7],0x1000000000000000000000),
([v9,w0,c8,a0,b0,c6,c7],0x1000000000000000000000),
([d5,d6,a0,g0,b0,c6,c7],0x1000000000000000000000),
([d8,d6,a0,c9,d0,c6,c7],0x1000000000000000000000),
([r7,c8,a0,c9,d0,c6,c7],0x1000000000000000000000),
([j0,c8,a0,c9,d0,c6,c7],0x1000000000000000000000),
([d8,d5,a0,d1,d0,c6,c7],0x1000000000000000000000),
([q3,c8,a0,d1,d0,c6,c7],0x1000000000000000000000),
([i9,c8,a0,d1,d0,c6,c7],0x1000000000000000000000),
([B3,d5,a0,b0,d0,c6,c7],0x1000000000000000000000),
([D5,d5,a0,b0,d0,c6,c7],0x1000000000000000000000),
([j0,d5,a0,b0,d0,c6,c7],0x1000000000000000000000),
([D2,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([D3,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([i9,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([d5,k0,a0,b0,d0,c6,c7],0x1000000000000000000000),
([j8,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([q7,d8,d6,a0,c0,c6,c7],0x1000000000000000000000),
([q8,p3,c8,a0,c0,c6,c7],0x1000000000000000000000),
([v8,w0,c8,a0,c0,c6,c7],0x1000000000000000000000),
([d8,d6,a0,g0,c0,c6,c7],0x1000000000000000000000),
([B7,d8,a0,d1,c0,c6,c7],0x1000000000000000000000),
([D4,d8,a0,d1,c0,c6,c7],0x1000000000000000000000),
([d8,j1,a0,d1,c0,c6,c7],0x1000000000000000000000),
([C9,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([D1,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([i9,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([d8,j9,a0,d1,c0,c6,c7],0x1000000000000000000000),
([j7,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([s8,w0,a0,b0,c0,c6,c7],0x1000000000000000000000),
([y6,c8,a0,b0,c0,c6,c7],0x1000000000000000000000),
([a1W,c8,a0,b0,c0,c6,c7],0x1000000000000000000000),
([w0,a0,r9,b0,c0,c6,c7],0x1000000000000000000000),
([p3,d8,d5,a0,c5,c6,c7],0x1000000000000000000000),
([q8,q7,c8,a0,c5,c6,c7],0x1000000000000000000000),
([v8,v9,c8,a0,c5,c6,c7],0x1000000000000000000000),
([d8,d5,a0,g0,c5,c6,c7],0x1000000000000000000000),
([B2,d8,a0,c9,c5,c6,c7],0x1000000000000000000000),
([B6,d8,a0,c9,c5,c6,c7],0x1000000000000000000000),
([j6,d8,a0,c9,c5,c6,c7],0x1000000000000000000000),
([d8,j1,a0,c9,c5,c6,c7],0x1000000000000000000000),
([B5,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([D0,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([j5,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([j0,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([s8,v9,a0,b0,c5,c6,c7],0x1000000000000000000000),
([y2,c8,a0,b0,c5,c6,c7],0x1000000000000000000000),
([a1V,c8,a0,b0,c5,c6,c7],0x1000000000000000000000),
([w5,a0,C1,b0,c5,c6,c7],0x1000000000000000000000),
([v9,a0,r9,b0,c5,c6,c7],0x1000000000000000000000),
([s8,v8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([y1,c8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([a1U,c8,a0,c0,c5,c6,c7],0x1000000000000000000000),
([w4,a0,C0,c0,c5,c6,c7],0x1000000000000000000000),
([v8,a0,r9,c0,c5,c6,c7],0x1000000000000000000000),
([s9,w1,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y3,c8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([a1X,c8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z1,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([z0,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([s9,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([s8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y9,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([y7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([v6,B9,b0,c0,c5,c6,c7],0x1000000000000000000000),
([q3,x3,b0,c0,c5,c6,c7],0x1000000000000000000000),
([r5,a0,w9,c0,c5,c6,c7],0x1000000000000000000000),
([w1,b0,s0,c0,c5,c6,c7],0x1000000000000000000000),
([r6,a0,b0,x2,c5,c6,c7],0x1000000000000000000000),
([q4,a0,b0,c0,c5,c6,x5],0x1000000000000000000000),
([w8,a0,b0,c0,C4,c6,c7],0x1000000000000000000000),
([r8,a0,b0,c0,x6,c6,c7],0x1000000000000000000000),
([r7,a0,b0,c0,c5,x4,c7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D5 : List StD := []
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := by intro s h; cases h
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
theorem b5_C6x1:lv true b5_T b5_t 5 b5_D5 b5_D6 1:=lF (by decide +kernel)
theorem b5_C6x2:lv true b5_T b5_t 5 b5_D5 b5_D6 2:=lF (by decide +kernel)
theorem b5_C6x3:lv true b5_T b5_t 5 b5_D5 b5_D6 3:=lF (by decide +kernel)
theorem b5_C6x4:lv true b5_T b5_t 5 b5_D5 b5_D6 4:=lF (by decide +kernel)
theorem b5_C6x5:lv true b5_T b5_t 5 b5_D5 b5_D6 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  · exact b5_C6x1
  · exact b5_C6x2
  · exact b5_C6x3
  · exact b5_C6x4
  · exact b5_C6x5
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
theorem b5_C7x9:lv true b5_T b5_t 6 b5_D6 b5_D7 9:=lF (by decide +kernel)
theorem b5_C7x10:lv true b5_T b5_t 6 b5_D6 b5_D7 10:=lF (by decide +kernel)
theorem b5_C7x11:lv true b5_T b5_t 6 b5_D6 b5_D7 11:=lF (by decide +kernel)
theorem b5_C7x12:lv true b5_T b5_t 6 b5_D6 b5_D7 12:=lF (by decide +kernel)
theorem b5_C7x13:lv true b5_T b5_t 6 b5_D6 b5_D7 13:=lF (by decide +kernel)
theorem b5_C7x14:lv true b5_T b5_t 6 b5_D6 b5_D7 14:=lF (by decide +kernel)
theorem b5_C7x15:lv true b5_T b5_t 6 b5_D6 b5_D7 15:=lF (by decide +kernel)
theorem b5_C7x16:lv true b5_T b5_t 6 b5_D6 b5_D7 16:=lF (by decide +kernel)
theorem b5_C7x17:lv true b5_T b5_t 6 b5_D6 b5_D7 17:=lF (by decide +kernel)
theorem b5_C7x18:lv true b5_T b5_t 6 b5_D6 b5_D7 18:=lF (by decide +kernel)
theorem b5_C7x19:lv true b5_T b5_t 6 b5_D6 b5_D7 19:=lF (by decide +kernel)
theorem b5_C7x20:lv true b5_T b5_t 6 b5_D6 b5_D7 20:=lF (by decide +kernel)
theorem b5_C7x21:lv true b5_T b5_t 6 b5_D6 b5_D7 21:=lF (by decide +kernel)
theorem b5_C7x22:lv true b5_T b5_t 6 b5_D6 b5_D7 22:=lF (by decide +kernel)
theorem b5_C7x23:lv true b5_T b5_t 6 b5_D6 b5_D7 23:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 24 (by omega) (by decide +kernel) (by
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
  · exact b5_C7x9
  · exact b5_C7x10
  · exact b5_C7x11
  · exact b5_C7x12
  · exact b5_C7x13
  · exact b5_C7x14
  · exact b5_C7x15
  · exact b5_C7x16
  · exact b5_C7x17
  · exact b5_C7x18
  · exact b5_C7x19
  · exact b5_C7x20
  · exact b5_C7x21
  · exact b5_C7x22
  · exact b5_C7x23
  ))
theorem b5_C8x0:lv true b5_T b5_t 7 b5_D7 b5_D8 0:=lF (by decide +kernel)
theorem b5_C8x1:lv true b5_T b5_t 7 b5_D7 b5_D8 1:=lF (by decide +kernel)
theorem b5_C8x2:lv true b5_T b5_t 7 b5_D7 b5_D8 2:=lF (by decide +kernel)
theorem b5_C8x3:lv true b5_T b5_t 7 b5_D7 b5_D8 3:=lF (by decide +kernel)
theorem b5_C8x4:lv true b5_T b5_t 7 b5_D7 b5_D8 4:=lF (by decide +kernel)
theorem b5_C8x5:lv true b5_T b5_t 7 b5_D7 b5_D8 5:=lF (by decide +kernel)
theorem b5_C8x6:lv true b5_T b5_t 7 b5_D7 b5_D8 6:=lF (by decide +kernel)
theorem b5_C8x7:lv true b5_T b5_t 7 b5_D7 b5_D8 7:=lF (by decide +kernel)
theorem b5_C8x8:lv true b5_T b5_t 7 b5_D7 b5_D8 8:=lF (by decide +kernel)
theorem b5_C8x9:lv true b5_T b5_t 7 b5_D7 b5_D8 9:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 24 b5_D8 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  · exact b5_C8x1
  · exact b5_C8x2
  · exact b5_C8x3
  · exact b5_C8x4
  · exact b5_C8x5
  · exact b5_C8x6
  · exact b5_C8x7
  · exact b5_C8x8
  · exact b5_C8x9
  ))
theorem b5_C9x0:lv true b5_T b5_t 8 b5_D8 b5_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I9 : LevelN true b5_T 9 b5_D9 := levelStep b5_B b5_W b5_I8 (chunks 24 b5_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C9x0
  ))
theorem b5_C10x0:lv true b5_T b5_t 9 b5_D9 b5_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I10 : LevelN true b5_T 10 b5_D10 := levelStep b5_B b5_W b5_I9 (chunks 24 b5_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C10x0
  ))
theorem b5_L : LowN true b5_R b5_T 11 := lowSearch b5_B b5_I10 (by decide +kernel)
def b6_T : Nat := 0xfcccecccf0800000f8000000f0000000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b6_E : List (Nat × Nat × Nat) := [(0,58,59),(1,57,59),(2,24,28),(3,20,28),(4,12,28),(5,27,59),(6,23,87)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN false b6_R b6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 6, 4]) := mkSlice (w:=1) b6_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b6_S1 : SliceN false b6_R b6_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[5, 6, 1, 2, 3]) := mkSlice (w:=17) b6_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b6_S2 : SliceN false b6_R b6_T (0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 5, 6, 3]) := mkSlice (w:=18) b6_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b6_S3 : SliceN false b6_R b6_T (0xf0f0f0f0f0f0f0f00000000000000000,7,[0, 1, 3, 4, 5]) := mkSlice (w:=68) b6_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b6_S4 : SliceN false b6_R b6_T (0xff00ff0000000000ff00ff0000000000,7,[0, 1, 2, 4, 6]) := mkSlice (w:=40) b6_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b6_S5 : SliceN false b6_R b6_T (0xffff000000000000ffff000000000000,5,[0, 2, 6, 1, 3]) := mkSlice (w:=48) b6_B b3_B (lower_down b3_L) (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 6, 4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[5, 6, 1, 2, 3]),(0xcccc0000cccc0000cccc0000cccc0000,7,[0, 2, 5, 6, 3]),(0xf0f0f0f0f0f0f0f00000000000000000,7,[0, 1, 3, 4, 5]),(0xff00ff0000000000ff00ff0000000000,7,[0, 1, 2, 4, 6]),(0xffff000000000000ffff000000000000,5,[0, 2, 6, 1, 3])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN false b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,b6_S5,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(0,[]),(2,[(0,0,2)]),(3,[(0,0,1)]),(2,[(0,2,3)]),(3,[(1,0,1)]),(2,[(0,1,4)]),(0,[(0,3,4)]),(4,[(0,0,2)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(3,[(0,0,4)]),(4,[(0,0,4)]),(4,[(0,1,4)]),(2,[(0,2,4)]),(4,[(1,0,2)]),(3,[(0,1,4)]),(0,[(0,2,3)]),(2,[(0,0,4)]),(1,[]),(3,[(1,0,3)]),(4,[(1,0,4)]),(3,[(0,1,3)]),(3,[(1,1,3)]),(4,[(1,1,2)]),(3,[(1,0,4)]),(3,[(1,0,1),(0,4,5)]),(4,[(0,0,2),(1,1,5)]),(4,[(1,0,2),(0,3,5)]),(3,[(0,0,3),(1,4,5)]),(3,[(1,0,3),(0,2,5)]),(3,[(0,0,4),(1,3,5)]),(4,[(0,0,4),(1,3,5)]),(5,[]),(4,[(1,0,4),(0,1,5)]),(4,[(1,1,2),(0,0,5)]),(4,[(0,1,4),(1,0,5)]),(2,[(1,1,2)]),(3,[(1,0,4),(0,1,5)]),(3,[(0,1,4),(1,0,5)]),(3,[(0,1,4),(1,3,5)]),(2,[(1,0,2),(0,3,5)]),(2,[(0,1,4),(1,0,5)]),(3,[(1,0,2),(0,3,5)]),(2,[(1,0,4),(0,1,5)])]
def b6_t : Tabs := (b6_C.map (mkCut false b6_Z),[(28,79),(98,121),(28,121),(28,117),(98,91),(98,55),(98,108),(28,86),(98,58),(28,108)],[(109,91,121,28,79,59),(59,86,55,28,91,98),(109,58,121,28,47,98),(109,91,121,28,79,98),(59,108,58,109,121,98),(109,55,117,28,47,87),(87,108,86,109,117,98),(59,79,47,28,91,98),(87,47,79,28,55,98),(109,91,121,87,79,59),(87,121,117,59,91,28),(87,58,86,59,91,28),(59,86,58,87,55,28),(59,117,121,87,55,28),(59,108,121,98,47,28),(59,117,121,87,55,109),(59,79,47,87,91,98),(59,86,58,87,91,98),(87,121,117,98,91,28),(109,58,108,59,121,28),(109,86,108,87,117,28),(87,58,86,59,55,98),(59,108,58,109,47,28),(109,91,108,87,79,59),(59,79,58,87,91,98),(109,55,108,59,47,87),(59,86,47,87,91,98),(87,121,86,59,91,28),(109,91,108,59,121,28),(87,58,117,59,91,28),(109,55,108,87,117,28),(59,117,91,98,55,28),(87,121,55,98,91,28),(87,47,91,28,55,98),(59,79,55,28,91,98),(59,117,58,87,55,28),(87,108,55,98,79,28),(87,58,79,28,55,98),(59,108,91,98,47,28),(59,86,47,28,91,98),(59,86,121,87,55,28),(59,108,91,109,47,28),(87,108,55,109,79,28),(87,121,86,109,117,59),(59,117,58,109,121,87),(59,79,58,109,47,28),(109,86,47,87,117,28),(87,47,117,98,79,28),(109,55,117,28,79,98),(109,91,117,28,79,59),(87,121,117,59,79,28),(109,86,121,87,79,98),(109,58,117,59,47,98),(87,108,91,109,117,98),(87,58,79,59,55,98),(109,86,117,28,47,98),(109,58,117,28,47,98),(87,47,86,59,55,98),(87,47,86,109,79,28),(59,79,121,98,47,28),(109,91,121,28,47,98),(109,55,121,28,47,87),(59,117,121,87,47,28),(59,108,55,109,121,98),(109,58,121,28,79,98),(109,86,121,28,79,98),(59,86,121,98,55,28),(59,108,121,98,55,28),(87,58,117,98,91,28),(87,108,117,98,91,28),(109,58,79,59,121,28),(59,117,121,98,55,28)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(19,0),(27,0),(0,19),(0,51),(63,0),(30,0),(0,12),(62,0),(32,0),(4,0),(0,62),(0,30),(8,0),(12,0)],0x200030000000f8000000f00000000000000000000000000000000000000000000200030000000f8000000f00000000000000000000000000000000000000000c0ccecccc0800000c0000000c000000000000000000000000000000000000000c0ccecccc0800000c00000000000000000000000000000000000000000000000000200030800000f0000000f00000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000020000000c000000000000000000000000000000000000000000000000000000300020c4f0800000f8000000f000000000000000000000000000000000000000002000000e0000000400000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000fcc82cccf0800000f80000000000000000000000000000000000000000000000988868ccf0800000f8000000f0000000000000000000000000000000000000000300000007400000078000000000000000000000000000000000000000000000022300000007c00000078000000000000000000000000000000000000000000004cceccc008000000000000000000000000000000000000000000000000000000c4ceccc0080000008000000000000000000000000000000000000000000000010000c4cf0800000f8000000f0000000000000000000000000000000000000003000200c70800000f8000000f00000000000000000000000000000000000000030002000f080000078000000f0000000000000000000000000000000000000000ccc4ccc3080000018000000300000000000000000000000000000000000000004442444108000000800000010000000))
theorem b6_W : TabsP false b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [152,153,0,1,2,154,155,156,157,158,159,3,224]
def b6_P : List Nat := [162,160,161,163,13,165,6,14,166,164,8,15,18,10,9,4,169,167,142,173,174,11,12,20,175,177,197,179,24,16,182,170,180,144,181,176,21,195,183,171,185,199,5,178,198,151,189,22,23,191,196,147,184,186,145,25,143,149,17,7,146,172,168,36,28,30,19,148,150,32,223,38,187,29,200,201,202,209,210,211,212,213,214,40,188,190,192,193,194,203,204,205,206,207,208,215,216,217,218,219,220,221,34,222,44,33,37,26,43,45,46,27,31,35,39,41,42]
noncomputable def b6_D11 : List StD := ([
([c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D10 : List StD := ([
([d7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,e8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,q0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,q1,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,p0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,q2,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,d4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s1,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s5,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,s2],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,s4],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,s6],0x1000002b00000000000000000000000),
([c8,a0,b0,c0,c5,c6,c7,s7],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D9 : List StD := ([
([c8,a0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,t0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,c0,m7,c5,c6],0x1000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a0,b0,c0,c5,c6,n9],0x1000000000000000000000),
([c8,a0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([c8,a0,b0,m5,c0,c5,c7],0x1000000000000000000000),
([c8,a0,b0,c0,t8,c5,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,c6,u2],0x1000000000000000000000),
([c8,a0,b0,g6,c0,c6,c7],0x1000000000000000000000),
([c8,a0,b0,r0,c0,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,c6,n6],0x1000000000000000000000),
([c8,a0,b0,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,t7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,o5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,f7,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,k4,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,m9,c6,c7],0x1000000000000000000000),
([c8,a0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,o6,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,i0,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,o0,c7],0x1000000000000000000000),
([c8,a0,f8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,m6,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,u4,c7],0x1000000000000000000000),
([c8,a0,b0,t9,c5,c6,c7],0x1000000000000000000000),
([c8,a0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,n8,c7],0x1000000000000000000000),
([c8,a0,l7,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,u6,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,n4,c6,c7],0x1000000000000000000000),
([k1,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,n5,c0,c5,c6,c7],0x1000000000000000000000),
([k5,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,h7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,m8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,n7,c5,c6,c7],0x1000000000000000000000),
([k8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,u5,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,u3,c0,c5,c6,c7],0x1000000000000000000000),
([k6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k9,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,u8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,h9,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l4,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,n0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,u7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l0,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,o8,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l5,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000),
([e0,c8,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([c8,d3,a0,e4,b0,c0,c5,c6],0x101a02d029000000001a000001a000000000000),
([c8,d3,a0,b0,e9,c0,c5,c6],0x1001c000000000200000007a00002000000),
([e0,c8,a0,b0,c0,c5,d4,c6],0x1001010180101010106019018010101848019010101010601f010101010601910),
([c8,d3,a0,b0,c0,c5,d4,c6],0x10040401c0404040401a02d0404070401a0404040401a001c040701c007058),
([c8,a0,e4,b0,c0,c5,d4,c6],0x100000000000000001a01a01a0000606060190001a),
([c8,a0,b0,c0,f3,c5,d4,c6],0x10005e0000000000000010000001000060),
([d9,c8,d2,a0,b0,c0,c5,c7],0x1028020000200000000000000002000000),
([c8,d2,a0,e8,b0,c0,c5,c7],0x100040000000000000000000000000),
([c8,d2,a0,b0,e5,c0,c5,c7],0x103e0000002d02c000400003e04000020020000200),
([d6,c8,a0,d1,b0,c0,c6,c7],0x10602f00000002a0000000000000000000),
([c8,e3,a0,d1,b0,c0,c6,c7],0x101a03d02c00029000290000000000000000000),
([d6,c8,a0,b0,d0,c0,c6,c7],0x10100000001003000000000000000000),
([c8,e3,a0,b0,d0,c0,c6,c7],0x104000000290402903000000000000000000),
([c8,a0,d1,b0,d0,c0,c6,c7],0x100000000000000002902c00000000000),
([d5,c8,a0,c9,b0,c5,c6,c7],0x101902e020000007f00020000020000002020000),
([c8,e7,a0,c9,b0,c5,c6,c7],0x100000000000000018c0000000000000),
([c8,a0,d1,b0,c0,f2,c6,c7],0x100000000000000001a00000060002000),
([d5,c8,a0,b0,d0,c5,c6,c7],0x10100000001003000003800000000000100),
([c8,a0,c9,b0,d0,c5,c6,c7],0x100000000000000002902c01b01b001b0001b0002901b),
([d9,c8,a0,b0,c0,c5,d4,c7],0x10010101010105051060190501010480519010101010601f010101010510480),
([c8,d2,a0,b0,c0,c5,d4,c7],0x10040404040401d01d401a02d0404070401a0404040401d4001d0407001d0707e),
([d8,c8,a0,c9,c0,c5,c6,c7],0x1019001e2001e0001e07f00020000020000001e00000),
([c8,e6,a0,c9,c0,c5,c6,c7],0x100000000000000018c0000000000000),
([c8,a0,c9,b0,e5,c5,c6,c7],0x100000000000000002d002c00020190020020202),
([d8,c8,a0,d1,c0,c5,c6,c7],0x1060000000002a000000000000000000),
([c8,a0,c9,d1,c0,c5,c6,c7],0x100000000000000002902c01b001b01b0001b0002901b),
([d7,d8,a0,b0,c0,c5,c6,c7],0x100000200000000000000000000000),
([d7,d5,a0,b0,c0,c5,c6,c7],0x1000000000000000000000790000000),
([d8,d5,a0,b0,c0,c5,c6,c7],0x101902e01e2001e0001e0000200000202000001e00000),
([d7,c8,d2,b0,c0,c5,c6,c7],0x1000020000002000000000000000000),
([d8,d6,a0,b0,c0,c5,c6,c7],0x1060002f000000000000000000000000),
([d5,d6,a0,b0,c0,c5,c6,c7],0x1010000000100000003800000000000100),
([j5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d9,a0,b0,c0,c5,c6,c7],0x1002800200000020000002000000000000),
([l8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,d3,b0,c0,c5,c6,c7],0x1000000005b00000000000000000000),
([i7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,e0,a0,b0,c0,c5,c6,c7],0x1000000005b00000000000000000000),
([i8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i9,c8,a0,b0,c0,c5,c6,c7],0x101002001e01001e000020000020000001e00000),
([d8,d9,a0,b0,c0,c5,c6,c7],0x10606005201e005000200001e002000204a0060002000),
([j0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j7,c8,a0,b0,c0,c5,c6,c7],0x10100001e010000000000000000000000),
([l9,c8,a0,b0,c0,c5,c6,c7],0x1000600190000000000006000000600000),
([k1,c8,a0,b0,c0,c5,c6,c7],0x100000200000000000000000000000),
([j1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([m0,c8,a0,b0,c0,c5,c6,c7],0x1001000001900000000201000020010000200),
([d5,e0,a0,b0,c0,c5,c6,c7],0x101001800180002e000000000006f0000100000),
([j8,c8,a0,b0,c0,c5,c6,c7],0x1010000180002e0000200000200000000000),
([k5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,d9,a0,b0,c0,c5,c6,c7],0x10102800100060000000001000000107d00000),
([k2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,e0,a0,b0,c0,c5,c6,c7],0x101000010002f00000000002b00006c0100000),
([k0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B8,c8,a0,b0,c0,c5,c6,c7],0x101000000000000000000000000000),
([k8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d9,e0,a0,b0,c0,c5,c6,c7],0x10101010101801050510601905018010184805190010101060191010010105104801),
([j2,c8,a0,b0,c0,c5,c6,c7],0x1010020018010050000200000200000000000),
([k6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([F3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([E8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l5,c8,a0,b0,c0,c5,c6,c7],0x10000020000000000002000000200000),
([l6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,p4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,d2,b0,c0,c5,c6,c7],0x1000000000000000000000019000000),
([c8,z3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,p5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,N9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,d3,b0,c0,c5,c6,c7],0x1000000000000007a0000000004800000),
([c8,p6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,O1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,d2,b0,c0,c5,c6,c7],0x10400040001a0002c000000000000000000),
([c8,a2u,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,d3,b0,c0,c5,c6,c7],0x104000040003d0029000000000000000000),
([c8,z9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d2,d3,b0,c0,c5,c6,c7],0x10404040401c0401d01d401a02d004040401a040040401d40401d01c001c01d05807e),
([c8,f9,a0,b0,c0,c5,c6,c7],0x10100001c001d0002d000000000000000000),
([c8,h7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,m8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,F4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h9,a0,b0,c0,c5,c6,c7],0x100000200000000000000000000000),
([c8,E9,a0,b0,c0,c5,c6,c7],0x100000200000000000000000000000),
([c8,n0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,o8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,N7,b0,c0,c5,c6,c7],0x101a0000200000000000000000000000),
([c8,a0,N8,b0,c0,c5,c6,c7],0x101000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,c6,c7],0x10100020001a00020100000000000000000),
([c8,a0,g5,b0,c0,c5,c6,c7],0x101000010007c000010000000000000000),
([c8,a0,g0,b0,c0,c5,c6,c7],0x10000000000000000302c01b0001b0302a030302a0303),
([c8,a0,A0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,e4,c0,c5,c6,c7],0x1000000000000000002d029000001900000),
([c8,a0,A1,b0,c0,c5,c6,c7],0x1000000000000000002000000200000),
([c8,a0,f8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,m6,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,e8,c0,c5,c6,c7],0x100000000000000000000000001000),
([c8,a0,p7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,e4,c0,c5,c6,c7],0x1000000000000000001a000000600000),
([c8,a0,A2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g8,b0,c0,c5,c6,c7],0x101a0000200000000000000000000000),
([c8,a0,E4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,l7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,A3,b0,c0,c5,c6,c7],0x1000000000000000002000000200000),
([c8,a0,O5,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a2q,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,F5,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,n5,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,d4,c7],0x10000000000000000401040000101010001901),
([c8,a0,b0,f7,c0,c5,c6,c7],0x100000000000000000200000000000),
([c8,a0,b0,g6,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,O0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,k4,c0,c5,c6,c7],0x100000000000000000000000200000),
([c8,a0,b0,m5,c0,c5,c6,c7],0x100000000000000000000000002000),
([c8,a0,b0,d0,e5,c5,c6,c7],0x1000000000000000040000001000000),
([c8,a0,b0,d0,c0,f3,c6,c7],0x1000000018d000000000000000000000),
([c8,a0,b0,A4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,e9,c5,c6,c7],0x1000000018d00000000004000000100000),
([c8,a0,b0,p8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,c0,c5,c6,c7],0x101000000000000000000000000000),
([c8,a0,b0,E5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,A5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,O7,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a2t,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,F0,c0,c5,c6,c7],0x1000000000000000002000000200000),
([c8,a0,b0,n7,c0,c5,c6,c7],0x100000000000000000000000100000),
([c8,a0,b0,c0,g7,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,O2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,m7,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,d4,c7],0x10005e0000000000000010000001000060),
([c8,a0,b0,c0,p9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,O6,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,m9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,F6,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,O8,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,F1,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,n4,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a2L,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,O3,c6,c7],0x1010200000200001a000020000000000000),
([c8,a0,b0,c0,c5,O4,c6,c7],0x101000000010000680000000000000000),
([c8,a0,b0,c0,c5,E6,c6,c7],0x101000000200001a0000200000001000000),
([c8,a0,b0,c0,c5,E7,c6,c7],0x1010000000100007800000000000100000),
([c8,a0,b0,c0,c5,a2x,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a2C,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,c6,c7],0x1000000000000000000006900000000),
([c8,a0,b0,c0,c5,o0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,F2,c6,c7],0x100000000000000000000000000200),
([c8,a0,b0,c0,c5,n8,c6,c7],0x10000000000000000000000010100100),
([c8,a0,b0,c0,c5,c6,h8,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n9,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,F7,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n6,c7],0x10000000000000000000000000000),
([j5,d7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j6,d7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([l8,d7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i7,d7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i8,d7,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j5,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i9,d8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000020000001e0000000000000),
([j0,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j7,d8,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([l9,d8,c8,a0,b0,c0,c5,c6,c7],0x1060000000000000000600000060000000000000),
([j6,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000000000079000000000),
([d7,d5,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i9,d5,c8,a0,b0,c0,c5,c6,c7],0x100000010001000000000100000202000000000000),
([d8,d5,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000200000020000000000000),
([j1,d5,c8,a0,b0,c0,c5,c6,c7],0x10000000002020000000000200000020000000000),
([m0,d5,c8,a0,b0,c0,c5,c6,c7],0x10100000000020000001000020010000200000002e000),
([j8,d5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000020000000000000),
([l8,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j0,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j1,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j9,d6,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([k0,d6,c8,a0,b0,c0,c5,c6,c7],0x100000000000000000000006c00000000000000),
([i7,d9,c8,a0,b0,c0,c5,c6,c7],0x10480000000000480000048000000200000000000000),
([d7,d9,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i8,e0,c8,a0,b0,c0,c5,c6,c7],0x1019000000000001900000190000000000000000000),
([d7,e0,c8,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j7,d9,c8,a0,b0,c0,c5,c6,c7],0x1010000000000000001000000000204a000200020000),
([d8,d9,c8,a0,b0,c0,c5,c6,c7],0x10600000000020000006000200000020000600020000),
([l9,e0,c8,a0,b0,c0,c5,c6,c7],0x10600000000000000006000000000000018000000),
([d8,e0,c8,a0,b0,c0,c5,c6,c7],0x10600000000000000006000000000000018000000),
([m0,d9,c8,a0,b0,c0,c5,c6,c7],0x1010000000002000000100002002000020005200002000),
([d5,d9,c8,a0,b0,c0,c5,c6,c7],0x10100000000020000001000020000002e0005200002000),
([j8,e0,c8,a0,b0,c0,c5,c6,c7],0x10100000000000000001000000006f00000000000),
([d5,e0,c8,a0,b0,c0,c5,c6,c7],0x1010000000000000000100000000000001000000),
([j9,d9,c8,a0,b0,c0,c5,c6,c7],0x10100000000000000010000002000000050000000),
([d6,d9,c8,a0,b0,c0,c5,c6,c7],0x1010000000000000001000000000000050000000),
([j2,d9,c8,a0,b0,c0,c5,c6,c7],0x101000000000020200001018010180202000202050200002820202000),
([k0,e0,c8,a0,b0,c0,c5,c6,c7],0x1010000000000000000100000002b00000018000000),
([d6,e0,c8,a0,b0,c0,c5,c6,c7],0x10100000000000000001000000000000018000000),
([j2,e0,c8,a0,b0,c0,c5,c6,c7],0x101000000000000000010000000000000000000),
([d9,e0,c8,a0,b0,c0,c5,c6,c7],0x101000000000000000001010600020280206000000100002),
([j5,c8,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,e6,a0,b0,c0,c5,c6,c7],0x10190000000000000000000001900000000000000),
([e0,c8,e6,a0,b0,c0,c5,c6,c7],0x101900000000000190000018000000190000000000000),
([c8,p4,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z3,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,p5,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z4,e6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j6,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,e7,a0,b0,c0,c5,c6,c7],0x1048000000000048000000000004800000000000000),
([e0,c8,e7,a0,b0,c0,c5,c6,c7],0x10480000000000000000000000480000000000000),
([c8,p4,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e6,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z5,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z6,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,p6,e7,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,e3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,e3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,e3,a0,b0,c0,c5,c6,c7],0x100000000000000002800000000000000000000),
([e0,c8,e3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([i7,c8,d2,a0,b0,c0,c5,c6,c7],0x107e00000000007e000000000007e00000000000000),
([d7,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,d2,a0,b0,c0,c5,c6,c7],0x100000200000200001e000000000002000000020000),
([d5,c8,d2,a0,b0,c0,c5,c6,c7],0x10000000000200000000002e00000020001d200002000),
([d6,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000001d0000000),
([d9,c8,d2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000020000000),
([e0,c8,d2,a0,b0,c0,c5,c6,c7],0x1000000000000001801900000001d00001d007e002002001900),
([i8,c8,d3,a0,b0,c0,c5,c6,c7],0x1058000000000005800000000000580000000000000),
([d7,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,d3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000001c000000),
([d5,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,d3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000001c000000),
([d9,c8,d3,a0,b0,c0,c5,c6,c7],0x1002800200000000004805000000001c001c0005802000004800),
([e0,c8,d3,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,p5,d2,a0,b0,c0,c5,c6,c7],0x104000000000040000000000000000000000000),
([c8,e6,d2,a0,b0,c0,c5,c6,c7],0x101a00000000001a0000000000000000000000000),
([c8,z4,d3,a0,b0,c0,c5,c6,c7],0x101a000000000001a000000000001c0000000000000),
([c8,e6,d3,a0,b0,c0,c5,c6,c7],0x101a000000000001a000000000001c0000000000000),
([c8,z6,d2,a0,b0,c0,c5,c6,c7],0x104000000000040000000000000000000000000),
([c8,e7,d2,a0,b0,c0,c5,c6,c7],0x104000000000040000000000000000000000000),
([c8,p6,d3,a0,b0,c0,c5,c6,c7],0x10400000000000400000007a00000000000000000),
([c8,e7,d3,a0,b0,c0,c5,c6,c7],0x104000000000004000000000000000000000000),
([c8,z8,d2,a0,b0,c0,c5,c6,c7],0x10400000000004000000000001d00000000000000),
([c8,f9,d2,a0,b0,c0,c5,c6,c7],0x1040000400000040001c0000000000000000000000),
([c8,z9,d3,a0,b0,c0,c5,c6,c7],0x104000000000004000000000000000000000000),
([c8,f9,d3,a0,b0,c0,c5,c6,c7],0x1040000001a0000040001d000000000000000000000),
([c8,d2,d3,a0,b0,c0,c5,c6,c7],0x104000204001a0000000401a000000000000000000000),
([c8,e6,a0,H6,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,G5,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,O9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,a26,b0,c0,c5,c6,c7],0x10000000000000000000000000000790000000790),
([c8,d2,a0,x7,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,a2c,b0,c0,c5,c6,c7],0x1010000000000100000000000100000000000000),
([e0,c8,a0,a2g,b0,c0,c5,c6,c7],0x1010000000000010000000000010000000000000),
([c8,d3,a0,x8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,c9,b0,c0,c5,c6,c7],0x10000020000000030000200000020000000000000),
([i9,c8,a0,c9,b0,c0,c5,c6,c7],0x1000002029001e0290001e07f0000000000029000000000000),
([d8,c8,a0,c9,b0,c0,c5,c6,c7],0x1000002000000002a000000000020000000000000),
([d5,c8,a0,c9,b0,c0,c5,c6,c7],0x10000000000000300000000000000000000000),
([d6,c8,a0,c9,b0,c0,c5,c6,c7],0x100002f0000000007f3000000000001b0002901b00000000),
([d9,c8,a0,c9,b0,c0,c5,c6,c7],0x101900000019000052002a0000200002801900020202020001b02020200),
([e0,c8,a0,c9,b0,c0,c5,c6,c7],0x101900001900000001803000000000019000000001b00000),
([c8,p4,a0,c9,b0,c0,c5,c6,c7],0x100000000000000000000018c000000000000000),
([c8,e6,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,c9,b0,c0,c5,c6,c7],0x100003d02c029029002900001b7f0002902c0000000000000000000),
([c8,d2,a0,c9,b0,c0,c5,c6,c7],0x102d000002c02d002c001d2002c0002d002c000202d001b0020200020020202020),
([c8,d3,a0,c9,b0,c0,c5,c6,c7],0x102d00002d029000290001c0300002d029000002d01b000000000000),
([c8,a0,i3,c9,b0,c0,c5,c6,c7],0x100000201b0001b00001b00002000000000000001b00000),
([c8,a0,g0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000007f0001b00007f07f07f07f00),
([c8,a0,A0,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,A1,c9,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000000000030000000000000000000000),
([j0,c8,a0,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,d1,b0,c0,c5,c6,c7],0x1000000000000002a0000000000000000000000),
([d5,c8,a0,d1,b0,c0,c5,c6,c7],0x1002e020000010000002a300000038000000000002001000),
([d6,c8,a0,d1,b0,c0,c5,c6,c7],0x10000000000000030000000000000000000000),
([d9,c8,a0,d1,b0,c0,c5,c6,c7],0x10605000006000050002a00000000600000000000000),
([e0,c8,a0,d1,b0,c0,c5,c6,c7],0x1060060000000001800300000000060000000000000),
([c8,z3,a0,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e6,a0,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,d1,b0,c0,c5,c6,c7],0x101a00002c02c01a0002c01d0002c001a00000000000000000000),
([c8,d3,a0,d1,b0,c0,c5,c6,c7],0x101a001a00029000029001c0030001a0000000000000000000),
([c8,a0,g0,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000290001b00002a02a02a0300),
([c8,a0,c9,d1,b0,c0,c5,c6,c7],0x100000000000000000000000029000000000000),
([c8,a0,p7,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,A2,d1,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([j7,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,e8,b0,c0,c5,c6,c7],0x1000000100010000000000000001000000000000),
([d6,c8,a0,e8,b0,c0,c5,c6,c7],0x100000010000000000000000000100000000000),
([d9,c8,a0,e8,b0,c0,c5,c6,c7],0x1010000000000200000000000100000000000000),
([e0,c8,a0,e8,b0,c0,c5,c6,c7],0x101000000000000000000000010000000000000),
([c8,p5,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e6,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,e8,b0,c0,c5,c6,c7],0x10000004000000000000000000000000000000),
([c8,d2,a0,e8,b0,c0,c5,c6,c7],0x1040000000000200000400000000000000000000),
([c8,d3,a0,e8,b0,c0,c5,c6,c7],0x104000000000000000040000000000000000000),
([d7,c8,a0,e4,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,e4,b0,c0,c5,c6,c7],0x10190000000000000000000000000000019000000),
([d6,c8,a0,e4,b0,c0,c5,c6,c7],0x106000000000000000000000060000000000000),
([d9,c8,a0,e4,b0,c0,c5,c6,c7],0x1060000000060190020280200000000500600506000001900200),
([c8,e7,a0,e4,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,e4,b0,c0,c5,c6,c7],0x101a000002900002900000001a0000000000000000000),
([c8,d2,a0,e4,b0,c0,c5,c6,c7],0x101a00002d00001a02d002002001a001a00001d00000000000000),
([c8,a0,i3,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,i3,e4,b0,c0,c5,c6,c7],0x101a00000000000000001a0000000000000000000),
([c8,a0,A0,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,c9,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,p7,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,A3,e8,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,G4,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,c9,b0,v5,c0,c5,c6,c7],0x100000200000007b00000030000000000002000000),
([d5,c8,a0,b0,a27,c0,c5,c6,c7],0x10000000000000000000000000000002000000),
([c8,a0,d1,b0,x9,c0,c5,c6,c7],0x10000000000000000000300000000000000000),
([d6,c8,a0,b0,a29,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,P0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,a2d,c0,c5,c6,c7],0x1050000005000200002000000005000004a0050002004a00),
([c8,e7,a0,b0,i4,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,i4,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,i4,c0,c5,c6,c7],0x101d00002001d00020000001d0007b00000000001d0000000),
([c8,a0,c9,b0,M7,c0,c5,c6,c7],0x100000201b0001b0001dc01b00001dc01b0000020018c0018c018c00000000),
([c8,e7,a0,b0,a2m,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,a2y,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,a2o,c0,c5,c6,c7],0x101d00002001d000200002001d0001dc00000000000000000),
([d5,c8,a0,b0,q0,c0,c5,c6,c7],0x100000038002000003800000000000380000002000000),
([d9,c8,a0,b0,q0,c0,c5,c6,c7],0x1050000005000200000050000005000000000020000),
([d7,c8,a0,b0,d0,c0,c5,c6,c7],0x10000000000000003000000000000000000000),
([d8,c8,a0,b0,d0,c0,c5,c6,c7],0x10001e0000000000002a300000000000000010010000),
([j1,c8,a0,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,d0,c0,c5,c6,c7],0x100000000000000030000000000000000000100),
([d6,c8,a0,b0,d0,c0,c5,c6,c7],0x10000000000000003000000000000000000000),
([d9,c8,a0,b0,d0,c0,c5,c6,c7],0x10100010005000000002a000000010000000100000100),
([e0,c8,a0,b0,d0,c0,c5,c6,c7],0x1010018001000180000000300000000100000001000000),
([c8,e6,a0,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z5,a0,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,d0,c0,c5,c6,c7],0x10400040001d00000402c02c02c0400000000000000000000),
([c8,d3,a0,b0,d0,c0,c5,c6,c7],0x104000040001c000290029029030040000000000000000000),
([c8,a0,g0,b0,d0,c0,c5,c6,c7],0x10000000000000000000000003001b00000303030300),
([c8,a0,c9,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000290000000000010),
([c8,a0,d1,b0,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,d0,c0,c5,c6,c7],0x100000000000000000000000404000000010100010),
([c8,a0,e4,b0,d0,c0,c5,c6,c7],0x10000000000000000000000290029000000000000),
([c8,a0,b0,i4,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,A4,d0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,p8,d0,c0,c5,c6,c7],0x1000000018d00000000000000000000000000000),
([d7,c8,a0,b0,e5,c0,c5,c6,c7],0x100000000000000200000000000002000000000),
([d8,c8,a0,b0,e5,c0,c5,c6,c7],0x10190000000000000200020000001e001e0200201901e001e01e003e0),
([d6,c8,a0,b0,e5,c0,c5,c6,c7],0x101000000000000000000000100000000000000),
([e0,c8,a0,b0,e5,c0,c5,c6,c7],0x101000001000000001900000000018010180100001803e01801801900),
([c8,e6,a0,b0,e5,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,e5,c0,c5,c6,c7],0x1040000000000002c02c00400000000000000000000),
([c8,d3,a0,b0,e5,c0,c5,c6,c7],0x10403e001c00401c00002d0002d000404000001c000000000000018b),
([c8,a0,i3,b0,e5,c0,c5,c6,c7],0x10100000000000002001000002000000000000000),
([c8,a0,d1,b0,e5,c0,c5,c6,c7],0x1000000000000000000000002c02c0000000000018b0),
([c8,a0,e4,b0,e5,c0,c5,c6,c7],0x100000000000000000000002d02d00000000001900190),
([d7,c8,a0,b0,e9,c0,c5,c6,c7],0x100000000000000000200000020000000000000),
([d8,c8,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000000000020000000000000),
([j8,c8,a0,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000000000010000000000000),
([d9,c8,a0,b0,e9,c0,c5,c6,c7],0x10100000100028000000202020000010010020202000002000),
([e0,c8,a0,b0,e9,c0,c5,c6,c7],0x101000000000000000000000010000000000000),
([c8,e6,a0,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,p6,a0,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000040000000000000000000),
([c8,d2,a0,b0,e9,c0,c5,c6,c7],0x104000004000000000204004000000000000200020020),
([c8,d3,a0,b0,e9,c0,c5,c6,c7],0x104000000000000000040000000000000000000),
([c8,a0,i3,b0,e9,c0,c5,c6,c7],0x10000000000000000020000000000000000000),
([c8,a0,A1,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,c9,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,e5,c0,c5,c6,c7],0x1000000000000000000000002000000000018b000),
([c8,a0,b0,q0,e5,c0,c5,c6,c7],0x1000000000000000000000003e000000000020200),
([c8,a0,b0,p8,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,A5,e9,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,a20,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,a23,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,c0,v7,c5,c6,c7],0x10000000000000000000003000000000000000),
([d6,c8,a0,b0,c0,G7,c5,c6,c7],0x1000000000000000000000000000000000000),
([e0,c8,a0,b0,c0,a2h,c5,c6,c7],0x1018000018000000000000000000180006f00000006f000),
([c8,e6,a0,b0,c0,i5,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,i5,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d3,a0,b0,c0,i5,c5,c6,c7],0x101c00001c0000000000001c00000000000001c000000),
([c8,a0,d1,b0,c0,i5,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,i5,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,q0,c0,i5,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,e9,c0,P1,c5,c6,c7],0x10000000000000000000000000000002000000),
([c8,e6,a0,b0,c0,a2k,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d3,a0,b0,c0,a2r,c5,c6,c7],0x101c00001c007a00000000001c0007a0000007a0000000000),
([d8,c8,a0,b0,c0,o9,c5,c6,c7],0x1000001e0000000000001e0000001e0000000000000),
([e0,c8,a0,b0,c0,o9,c5,c6,c7],0x101800001800000000000018000000180000000000000),
([c8,a0,e4,b0,c0,o9,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,c0,o9,c5,c6,c7],0x1000000000000000000000007b0000000000000),
([c8,a0,b0,e9,c0,a2D,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,c0,a2A,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,b0,c0,a2v,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,q1,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,c0,q1,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,q1,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,i3,b0,c0,q1,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,f2,c5,c6,c7],0x106000000000000002000000000002000600002000),
([d5,c8,a0,b0,c0,f2,c5,c6,c7],0x10000000000000200200000000000020000000200),
([j9,c8,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,f2,c5,c6,c7],0x10100050000000000000000001000000020000000),
([e0,c8,a0,b0,c0,f2,c5,c6,c7],0x101000000000000600000000001000000020000600),
([c8,e6,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z8,a0,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,c0,f2,c5,c6,c7],0x1040001d000000000000400000000000000000000),
([c8,d3,a0,b0,c0,f2,c5,c6,c7],0x10400000000001a001a000040000000000000000000),
([c8,a0,c9,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000202020),
([c8,a0,p7,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,f2,c5,c6,c7],0x100000000000000000000001a000000000000060),
([c8,a0,b0,i4,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,A4,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,e9,c0,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,f3,c5,c6,c7],0x106000000000000000000000060000000000000),
([d5,c8,a0,b0,c0,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([k0,c8,a0,b0,c0,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([d6,c8,a0,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,f3,c5,c6,c7],0x10102b000000000000000000001000006000000000),
([e0,c8,a0,b0,c0,f3,c5,c6,c7],0x101000000000000000000000010000000000000),
([c8,e6,a0,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,e7,a0,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,z9,a0,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,c0,f3,c5,c6,c7],0x104000000000000000400000000000000000000),
([c8,d3,a0,b0,c0,f3,c5,c6,c7],0x104000000000000000040000000000000000000),
([c8,a0,c9,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,A2,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,p8,c0,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([c8,a0,b0,d0,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,e5,c0,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([c8,a0,b0,e9,c0,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,i5,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([c8,a0,b0,c0,p9,f2,c5,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,p9,f3,c5,c6,c7],0x1002b0000000000000000000000000000000000),
([c8,a0,b0,c0,f2,f3,c5,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,a24,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,G6,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,P2,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,a2e,c6,c7],0x101010028000000000000000000100000000000000),
([e0,c8,a0,b0,c0,c5,a2i,c6,c7],0x101001000000000000000000001002b00000002b0000),
([c8,a0,c9,b0,c0,c5,i6,c6,c7],0x10002000002001b00001b000001b00000000000001b0000),
([c8,a0,e8,b0,c0,c5,i6,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,i6,c6,c7],0x101a001a000000000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,i6,c6,c7],0x10101000000000000000020020000000000000000),
([c8,a0,b0,e9,c0,c5,i6,c6,c7],0x10002000000000000000000000000000000000),
([c8,a0,b0,c0,q1,c5,i6,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,P3,c6,c7],0x100002b00000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,f4,c6,c7],0x1010100000000000000000000100000000000000),
([e0,c8,a0,b0,c0,c5,f4,c6,c7],0x1010010000000000000000000010000000000000),
([c8,a0,c9,b0,c0,c5,f4,c6,c7],0x10002000002001b00001b000001b00000000000000000),
([c8,a0,e8,b0,c0,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,f4,c6,c7],0x101a001a000000000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,f4,c6,c7],0x1010100000000000000000020000000000000000),
([c8,a0,b0,e9,c0,c5,f4,c6,c7],0x10002000000000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,q1,c5,f4,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,c9,b0,c0,c5,M8,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,a2F,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e8,b0,c0,c5,a2z,c6,c7],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,p0,c6,c7],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,p0,c6,c7],0x1050500000000000000000000500000000000000),
([c8,a0,b0,e5,c0,c5,p0,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,p0,c6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,q2,c6,c7],0x1000000000000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,q2,c6,c7],0x1018001800000000000000000000180000000000000),
([c8,a0,e4,b0,c0,c5,q2,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,q2,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,e9,c0,c5,a2E,c6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,a2H,c6,c7],0x100002b00000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,d4,c6,c7],0x10000000000005b00000010000004070007000100000),
([d8,c8,a0,b0,c0,c5,d4,c6,c7],0x10000606000190000006019000000060606060190006060107010070),
([d5,c8,a0,b0,c0,c5,d4,c6,c7],0x10000003800001019000019000000010101010019001010107001070),
([d6,c8,a0,b0,c0,c5,d4,c6,c7],0x10000000010010602f0060000000010101070106070001000070),
([j2,c8,a0,b0,c0,c5,d4,c6,c7],0x100001010018010001a05000040401000010101010004000010101070),
([d9,c8,a0,b0,c0,c5,d4,c6,c7],0x1000001028000006010200000000010010100600100107001070),
([e0,c8,a0,b0,c0,c5,d4,c6,c7],0x1000010001010000000000000001010101000010107010070),
([c8,e6,a0,b0,c0,c5,d4,c6,c7],0x100000000000000001a01a000000000000190190000001f),
([c8,e7,a0,b0,c0,c5,d4,c6,c7],0x10000000000000000404000000000000480480000001f),
([c8,e3,a0,b0,c0,c5,d4,c6,c7],0x100000000400401a03d001a00404010000000000000000001f),
([c8,f9,a0,b0,c0,c5,d4,c6,c7],0x100001010701c0101001a01d010004040010000001010100101010000101),
([c8,d2,a0,b0,c0,c5,d4,c6,c7],0x10000040000001a0402000400040001001070000002000001f),
([c8,d3,a0,b0,c0,c5,d4,c6,c7],0x1000040004040000000004004000010107000000000001f),
([c8,a0,i3,b0,c0,c5,d4,c6,c7],0x10000000010001a07c00001010101f0101a07070000001f01f01f0700007),
([c8,a0,c9,b0,c0,c5,d4,c6,c7],0x100000000000000000000002d02d02d0000701901900019019010),
([c8,a0,d1,b0,c0,c5,d4,c6,c7],0x100000000000000000000001a01a001a0007060600600601f0),
([c8,a0,A3,b0,c0,c5,d4,c6,c7],0x1000000000000000000000040401000001010000010),
([c8,a0,e8,b0,c0,c5,d4,c6,c7],0x100000000000000000000004040000001010000010),
([c8,a0,b0,d0,c0,c5,d4,c6,c7],0x100000000000000000000004040040070010101010101f00),
([c8,a0,b0,A5,c0,c5,d4,c6,c7],0x1000000000000000000000040401000001010000100),
([c8,a0,b0,e9,c0,c5,d4,c6,c7],0x100000000000000000000004040000001010000100),
([c8,a0,b0,c0,p9,c5,d4,c6,c7],0x10000005e000000000000000040400070001010001f000),
([c8,a0,b0,c0,f2,c5,d4,c6,c7],0x10000000000000000000000404000700010102001f000),
([c8,a0,b0,c0,f3,c5,d4,c6,c7],0x1000000000000000000000040400070001010001f000),
([c8,a0,b0,c0,c5,i6,d4,c6,c7],0x100001010100070001001001a068001a00070700700001f01f01f0070007),
([c8,a0,b0,c0,c5,f4,d4,c6,c7],0x10000101010007000100001a078000007070000001010010000),
([d7,c8,a0,b0,c0,c5,c6,a21,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,a25,c7],0x10060000001e00000001e000000000001e000600001e000),
([d6,c8,a0,b0,c0,c5,c6,a2a,c7],0x1010000000000000000000001007d000004d0000000),
([e0,c8,a0,b0,c0,c5,c6,a2j,c7],0x10018000000000000000000000018000000000000),
([c8,e6,a0,b0,c0,c5,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,d3,a0,b0,c0,c5,c6,j3,c7],0x1001c00000000000000001c00000000000001c00000),
([c8,a0,d1,b0,c0,c5,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,q0,c0,c5,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,j3,c7],0x100002b00000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,p0,c6,j3,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,d4,c6,y0,c7],0x101f001f0000101004d0690010006001e8000001f00000010010101f010601f),
([c8,e6,a0,b0,c0,c5,c6,a2l,c7],0x1000000000000000000000000000000000000),
([c8,d3,a0,b0,c0,c5,c6,a2s,c7],0x1001c00000000000000001c000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,s1,c7],0x1000000000000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,c6,s1,c7],0x10018000000000000000000000018000000000000),
([c8,a0,e4,b0,c0,c5,c6,s1,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,s1,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,d4,c6,a2J,c7],0x100000000000000000000007007000001010100000),
([c8,a0,d1,b0,c0,c5,c6,a2w,c7],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,s3,c7],0x1005b000000000000005b0000005b00000000000000),
([d6,c8,a0,b0,c0,c5,c6,s3,c7],0x1002f000000000000000000002f00000000000000),
([c8,e3,a0,b0,c0,c5,c6,s3,c7],0x1003d000000000000003d00000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,s3,c7],0x1007c000000000000007c00000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,s3,c7],0x10068006800000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,s3,c7],0x10078007800000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,c6,f6,c7],0x10018000000000000000000000018000000000000),
([c8,e6,a0,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,d3,a0,b0,c0,c5,c6,f6,c7],0x1001c00000000000000001c000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,d1,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,q0,c0,c5,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,f6,c7],0x100002b00000000000000000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,f6,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,p0,c6,f6,c7],0x1000000000000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,s5,c7],0x1000000001e001e000001e000000000001e0000000000),
([e0,c8,a0,b0,c0,c5,c6,s5,c7],0x10018000000180018000000000000001800180000000000),
([c8,a0,e4,b0,c0,c5,c6,s5,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,s5,c7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,a2I,c7],0x100002b00000000000000000000000000000000),
([c8,a0,b0,c0,c5,d4,c6,a2K,c7],0x100000005e005e05e0000000000007070707070001010104d07000),
([d7,c8,a0,b0,c0,c5,c6,c7,a22],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,c7,a28],0x1002010000000000000000000000000000100000),
([d6,c8,a0,b0,c0,c5,c6,c7,a2b],0x10010000000000000000000006c010000006c04d00000),
([d9,c8,a0,b0,c0,c5,c6,c7,a2f],0x1000500000000000000000000500000000002000),
([c8,e7,a0,b0,c0,c5,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,c0,c5,c6,c7,j4],0x10001d0000002000000001d0006900000000001d000000),
([c8,a0,b0,d0,c0,c5,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,c6,c7,j4],0x100000000000000000000002002000000000018b00),
([c8,a0,b0,c0,o9,c5,c6,c7,j4],0x10069000000000000000000000069000000000000),
([c8,a0,b0,c0,f2,c5,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,q2,c6,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s1,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,f6,c7,j4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s5,c7,j4],0x1000000000000000000000000000000000000),
([c8,e7,a0,b0,c0,c5,c6,c7,a2n],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,c0,c5,c6,c7,a2p],0x10001d000000000000001d0000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,c7,s2],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,c6,c7,s2],0x100050000000000000000000050000000000000),
([c8,a0,b0,e5,c0,c5,c6,c7,s2],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,c6,c7,s2],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,j3,c7,s2],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,f6,c7,s2],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,c7,f5],0x100200000000000000000000000000000200000),
([d6,c8,a0,b0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,c6,c7,f5],0x10005000020000000000000000500000000002000),
([c8,e7,a0,b0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,d2,a0,b0,c0,c5,c6,c7,f5],0x10001d00002002000000001d0000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,c6,c7,f5],0x1000000000000000000000020020000000000200),
([c8,a0,b0,c0,i5,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,o9,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,q2,c6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,j3,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s1,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,f6,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,s5,c7,f5],0x1000000000000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,c6,c7,a2B],0x10000018d00018d000018d000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,c7,s4],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,c7,s4],0x1000000000000002f02f0000000000002f000000000),
([c8,e3,a0,b0,c0,c5,c6,c7,s4],0x1000000000000003d03d000000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,c7,s4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,c7,s4],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,c7,s4],0x1000000000000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,c7,s6],0x10010002b0000000002e02e0000000000002e0000100000),
([d9,c8,a0,b0,c0,c5,c6,c7,s6],0x100105002b0010000500050028028028000028205002800502802820002801000),
([c8,a0,b0,e5,c0,c5,c6,c7,s6],0x1000002b0000000000000000003e03e00000200000100),
([c8,a0,b0,c0,i5,c5,c6,c7,s6],0x1000002b0000000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,c6,c7,a2G],0x1000000000000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,c7,s7],0x1000000000000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,c7,s7],0x1000000000000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,c7,s7],0x1000000000000000000000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,c7,s7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,i6,c6,c7,s7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,c7,s7],0x1000000000000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,j3,c7,s6],0x1000000002b0000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,f6,c7,s6],0x1000000002b0000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D8 : List StD := ([
([d9,e0,a0,b0,c0,c5,d4],0x101010105106019010101848051901010106019101010105104801),
([c8,d2,d3,b0,c0,c5,d4],0x104040401d401a02d04040401a04040401d404040701c01d05807e),
([d7,e0,d3,b0,c0,c5,c6],0x100005b00000000000000000),
([d7,d9,d2,b0,c0,c5,c7],0x102802000020000020000000000),
([c8,a0,c9,d1,d0,c6,c7],0x1000000000002902c01b01b01b000002901b),
([d5,d6,a0,b0,d0,c6,c7],0x1010000103000038000000000100),
([d8,d6,a0,d1,c0,c6,c7],0x10602f00002a000000000000000),
([d8,d5,a0,c9,c5,c6,c7],0x101902e01e2001e07f002000020200001e0000),
([d9,e0,c8,a0,b0,c0,c5,d4],0x100000000000101010601f000060000010000),
([e0,c8,d2,a0,b0,c0,c5,d4],0x1000000004f0180190000003f03f01c901d04f3f07e000019b01900),
([d9,c8,d3,a0,b0,c0,c5,d4],0x1000000006d048050000004904901c01be06d490580001a9004800),
([c8,d2,d3,a0,b0,c0,c5,d4],0x100000004070401a0000000000000000700),
([d9,c8,a0,e4,b0,c0,c5,d4],0x100004a0601900000000006060050601b8000190000),
([c8,d2,a0,e4,b0,c0,c5,d4],0x100004a01a02d0000001a0000000000000019b04f0),
([d7,e0,c8,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([e0,c8,e7,d3,b0,c0,c5,c6],0x1000000000000000048000000000000),
([e0,c8,e3,d3,b0,c0,c5,c6],0x100000000000000005d000000000000),
([e0,c8,d2,d3,b0,c0,c5,c6],0x1005a000000000000005a01cd05a01d05d07e0200205a000),
([e0,c8,f9,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([d7,e0,d3,a0,b0,c0,c5,c6],0x10000000000000000000000000000),
([l9,c8,d3,a0,b0,c0,c5,c6],0x100000005a0000000005d000000000000),
([d5,e0,d3,a0,b0,c0,c5,c6],0x100000005a00000000000000019f000000),
([j8,c8,d3,a0,b0,c0,c5,c6],0x100000002000000000000000000000),
([d6,e0,d3,a0,b0,c0,c5,c6],0x100000001cd000000000000000000006c0),
([d9,e0,d3,a0,b0,c0,c5,c6],0x100000005d05d048050000000005d0000019f004800),
([j2,c8,d3,a0,b0,c0,c5,c6],0x100000002000000000000000000000),
([d8,c8,a0,a3l,b0,c0,c5,c6],0x10000000000000000000000000000),
([d5,c8,a0,a3R,b0,c0,c5,c6],0x100000000000000000000079000000790),
([c8,d2,a0,u9,b0,c0,c5,c6],0x10000000000000000000000000000),
([d9,c8,a0,a4M,b0,c0,c5,c6],0x1000000010000000000000100000000),
([e0,d3,a0,x8,b0,c0,c5,c6],0x100000005d00005d00000000000000000),
([c8,a0,P6,g5,b0,c0,c5,c6],0x100000001a000000000000000000000),
([c8,a0,P8,g5,b0,c0,c5,c6],0x10000000000000000000000000000),
([c8,a0,A6,g5,b0,c0,c5,c6],0x1001001a0000001a0070000700007001f070001f01f07),
([c8,d3,a0,c9,e4,c0,c5,c6],0x1002d0290000030002d02900002d000000000000),
([c8,d3,a0,A1,b0,c0,c5,c6],0x100000000000200000000000000000),
([c8,a0,g5,c9,b0,c0,c5,c6],0x100201b001b0001b0000000000000001b00000),
([c8,d3,a0,d1,e4,c0,c5,c6],0x101a00290000003001a00000000000000000),
([c8,d3,a0,A3,b0,c0,c5,c6],0x100000000000200000000000000000),
([d7,c8,d3,e4,b0,c0,c5,c6],0x100000000000000001af000000000000),
([c8,e7,d3,e4,b0,c0,c5,c6],0x10000000000000000000000000000),
([c8,e3,d3,e4,b0,c0,c5,c6],0x100029000290000000000000000000000),
([c8,d2,d3,e4,b0,c0,c5,c6],0x1002d0001a02d0200200000000000005a00005a00),
([c8,f9,a0,e4,b0,c0,c5,c6],0x1002d00002d0000000000000000000000),
([c8,a0,g5,e8,b0,c0,c5,c6],0x10000000000000000000000000000),
([c8,a0,g5,e4,b0,c0,c5,c6],0x1000000000001a00000000000000000),
([e0,c8,a0,b0,e5,c0,c5,d4],0x1006f0100000019000000010101801001b9000001900),
([c8,d3,a0,b0,e5,c0,c5,d4],0x1006f040000002d000400000000000001a9006d0),
([c8,a0,e4,b0,e5,c0,c5,d4],0x100000000000000002d0000000001900190),
([c8,a0,c9,b0,a7b,c0,c5,c6],0x100000000000000000018c0000000000),
([c8,a0,e8,b0,a7C,c0,c5,c6],0x10000000000000000000000000000),
([c8,d2,a0,b0,a6F,c0,c5,c6],0x1002001d000002000001d00000000000000),
([d5,c8,a0,b0,t0,c0,c5,c6],0x100038000003800000000038000002000000),
([d9,c8,a0,b0,t0,c0,c5,c6],0x10000500000000000000050000020000),
([c8,a0,g5,b0,a3b,c0,c5,c6],0x10000000000000000000000000000),
([c8,d3,a0,b0,d0,e9,c5,c6],0x1000000000004000000007a000000000),
([c8,d3,a0,b0,A5,c0,c5,c6],0x1000000000001c00000000000000000),
([c8,a0,g5,b0,e5,c0,c5,c6],0x1000000000200100000000000000000),
([d7,c8,d3,b0,e9,c0,c5,c6],0x100000000000000002000000000000),
([c8,e7,d3,b0,e9,c0,c5,c6],0x10000000000000000000000000000),
([c8,e3,d3,b0,e9,c0,c5,c6],0x10000000000000000000000000000),
([c8,d2,d3,b0,e9,c0,c5,c6],0x1001c0401c00000020007a00000000020002000),
([c8,a0,g5,b0,e9,c0,c5,c6],0x10000000000000000000000000000),
([c8,a0,b0,t0,e5,c0,c5,c6],0x100000000000000003e0000000002000),
([c8,d3,a0,b0,c0,O2,c5,c6],0x1000000000001c000000000001c000000),
([c8,a0,b0,t0,c0,i5,c5,c6],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,m7,c5,c6],0x1000000000001e000001e000000000000),
([J7,c8,a0,b0,c0,m7,c5,c6],0x10018000000000180000018000000000000),
([e0,c8,a0,b0,c0,m7,c5,c6],0x10018000000000180000018000000000000),
([c8,a0,K1,b0,c0,m7,c5,c6],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,m7,c5,c6],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,m7,c5,c6],0x100000000000000007b000000000000),
([c8,a0,g5,b0,c0,a3c,c5,c6],0x10000000000000000000000000000),
([c8,a0,b0,c0,m7,a6l,c5,c6],0x100690000000000000069000000000000),
([c8,a0,g5,b0,c0,q1,c5,c6],0x10000000000000000000000000000),
([c8,a0,b0,c0,m7,a6m,c5,c6],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,f2,c5,d4],0x105e00000006000000000000000000600),
([c8,d3,a0,b0,c0,f2,c5,d4],0x105e00000001a00000000000000000000),
([c8,a0,e4,b0,c0,f2,c5,d4],0x100000000000000000000000000060),
([d9,c8,a0,b0,c0,f3,c5,d4],0x105e00000000000000010000600000000),
([c8,d2,a0,b0,c0,f3,c5,d4],0x105e000000000000000000000000000),
([c8,a0,b0,e5,c0,f3,c5,d4],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,f3,c5,d4],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,E7,c6],0x100000000000000001000000000000),
([c8,a0,e4,b0,c0,c5,E7,c6],0x10000000000000000000000000000),
([c8,a0,b0,e9,c0,c5,E7,c6],0x10000000000000000000000000000),
([d7,c8,d3,b0,c0,c5,d4,c6],0x100006d0005b0000000006d040703c01ad03c0006d0000),
([d7,e0,a0,b0,c0,c5,d4,c6],0x100001b90005b00003f01000000003f000103f0000),
([i8,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([l9,c8,a0,b0,c0,c5,d4,c6],0x10060019000006019019b0000060606019003f06000000),
([d5,e0,a0,b0,c0,c5,d4,c6],0x100001800102e0001901c9000000006f019001000000),
([d6,e0,a0,b0,c0,c5,d4,c6],0x10000100102f006003f00000002b0060006c100003f0),
([k0,c8,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([d9,e0,a0,b0,c0,c5,d4,c6],0x1001001800051000018000001000060000018000),
([c8,z4,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([c8,e7,d3,b0,c0,c5,d4,c6],0x1000000000000007a0000000048000000),
([c8,e3,d3,b0,c0,c5,d4,c6],0x10000400403d001a00002b0000000006d0000006d),
([c8,z9,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([c8,d2,d3,b0,c0,c5,d4,c6],0x1004001c01c001d4020004000000000001c0200000),
([c8,a0,g5,b0,c0,c5,d4,c6],0x1000010007c000001f0001a070000001f01f0700007),
([c8,a0,c9,e4,c0,c5,d4,c6],0x100000000000000002d02d00000190001901900),
([c8,a0,d1,e4,c0,c5,d4,c6],0x10000000000004a00001a001a0000600600600),
([c8,a0,A2,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,f3,d4,c6],0x1000000005e00000000000000000000),
([c8,a0,b0,c0,c5,O4,d4,c6],0x1000005e001000068001a00070000001f01f0070007),
([c8,a0,b0,c0,c5,E7,d4,c6],0x1000005e0010000780000070000001000000),
([d7,c8,a0,b0,c0,c5,c6,a2W],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,a3t],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,a4n],0x10000000000000000107d000004d000000),
([c8,e6,a0,b0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,B0,a0,b0,c0,c5,c6,h8],0x101c000000000001c000000000001c00000),
([c8,d3,a0,b0,c0,c5,c6,h8],0x10000000000001c000000000001c00000),
([c8,a0,d1,b0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,a0,R7,b0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,a0,b0,q0,c0,c5,c6,h8],0x10000000000000000000000000000),
([c8,a0,b0,c0,R8,c5,c6,h8],0x1002b00000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,h8],0x10000000000000000000000000000),
([c8,a0,b0,t0,c0,c5,c6,j3],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,h8],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,p0,c6,h8],0x10000000000000000000000000000),
([e0,a0,b0,c0,c5,d4,c6,y0],0x101f0001006c00100001e800003f03f000000000060),
([c8,e6,a0,b0,c0,c5,c6,a5P],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,n9],0x10000000000000000000000000000),
([J8,c8,a0,b0,c0,c5,c6,n9],0x101800000000000000001800000000000),
([e0,c8,a0,b0,c0,c5,c6,n9],0x1000000000000000001800000000000),
([c8,a0,S6,b0,c0,c5,c6,n9],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,n9],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,n9],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,a3d],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,a5b],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n9,a6Q],0x10000000000000000000000000000),
([c8,d2,a0,c9,b0,e5,c5,c7],0x100002d02c0002c0002d02c000202d0002000002020020),
([d7,d9,c8,d2,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,c8,e6,d2,b0,c0,c5,c7],0x1000000000000000019000000000000),
([d9,c8,e3,d2,b0,c0,c5,c7],0x100000000000000001d8000000000000),
([d7,d9,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,c8,d2,d3,b0,c0,c5,c7],0x102802005a0000000000005a3b01cb01c03b05803b02001a80000),
([d8,d9,d2,a0,b0,c0,c5,c7],0x1000000203b001e000000000200003b000000),
([j7,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([m0,c8,d2,a0,b0,c0,c5,c7],0x1000000201a80000000003b0002000000000),
([d6,d9,d2,a0,b0,c0,c5,c7],0x100000001cb000000000000000000007d0),
([d9,c8,f9,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,e0,d2,a0,b0,c0,c5,c7],0x100000003b01d80180190000000003b01900003b0000),
([j2,c8,d2,a0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d8,c8,a0,a3k,b0,c0,c5,c7],0x10000000000000000000000000000),
([d5,c8,a0,a3Q,b0,c0,c5,c7],0x1000000000000000000000790000000),
([e0,c8,a0,a5e,b0,c0,c5,c7],0x1000000010000000000000100000000),
([c8,d3,a0,v0,b0,c0,c5,c7],0x10000000000000000000000000000),
([d9,d2,a0,x7,b0,c0,c5,c7],0x100000003b00003b00000000000000000),
([c8,a0,P5,g4,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,P7,g4,b0,c0,c5,c7],0x1000000201000000000000000000000),
([c8,a0,A6,g4,b0,c0,c5,c7],0x100001a00000101890070000700007001f070001f01f07),
([c8,d2,a0,A0,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,g4,c9,b0,c0,c5,c7],0x10001b001b0001b00000200000000001b00000),
([c8,d2,a0,d1,e8,c0,c5,c7],0x100040000000000000000000000000),
([d7,c8,d2,e8,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,e6,d2,e8,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,e3,d2,e8,b0,c0,c5,c7],0x100040000000000000000000000000),
([c8,d2,a0,A3,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,d2,d3,e8,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,g4,e8,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,g4,e4,b0,c0,c5,c7],0x1000000000001a00000000000000000),
([c8,d2,a0,b0,O0,c0,c5,c7],0x1000000000001d000000000001d000000),
([c8,a0,c9,b0,a7a,c0,c5,c7],0x10000000000000000000018c00000000),
([J4,c8,a0,b0,m5,c0,c5,c7],0x100005000000050000050000000020000),
([d5,c8,a0,b0,m5,c0,c5,c7],0x100038000003800000000038000000002000),
([d9,c8,a0,b0,m5,c0,c5,c7],0x100005000000050000050000000020000),
([c8,a0,b0,K0,m5,c0,c5,c7],0x100000000000000000003e0000000200),
([c8,d2,a0,b0,d0,e5,c5,c7],0x1000000002c002c0400000000000000000),
([c8,a0,g4,b0,a38,c0,c5,c7],0x10000000000018900000000000000000),
([c8,a0,b0,m5,a60,c0,c5,c7],0x10000000000000000000000000000),
([d7,c8,d2,b0,e5,c0,c5,c7],0x1000000000200000004b0000200000000),
([c8,d2,a0,b0,A5,c0,c5,c7],0x10000000000000000000000000000),
([c8,e6,d2,b0,e5,c0,c5,c7],0x10000000000000000000000000000),
([c8,e3,d2,b0,e5,c0,c5,c7],0x1000000002c02c0000000000000000000),
([c8,d2,d3,b0,e5,c0,c5,c7],0x103e01c0401c0002d002d00000000000005a0001a8000),
([c8,f9,a0,b0,e5,c0,c5,c7],0x100000002d002d0000000000000000000),
([c8,a0,g4,b0,e5,c0,c5,c7],0x1000000000200100000000000000000),
([c8,a0,g4,b0,e9,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,b0,m5,e5,c0,c5,c7],0x100000000000000000000000002000),
([c8,a0,b0,m5,c0,i5,c5,c7],0x10000000000000000000000000000),
([c8,d3,a0,b0,c0,a6V,c5,c7],0x1001c000000000001c000000000000000),
([d8,c8,a0,b0,c0,t8,c5,c7],0x10000000000000000001e0000000000),
([e0,c8,a0,b0,c0,t8,c5,c7],0x100180000000000000000180000000000),
([c8,a0,e4,b0,c0,t8,c5,c7],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,t8,c5,c7],0x10000000000000000000000000000),
([c8,a0,b0,e9,c0,a89,c5,c7],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,a39,c5,c7],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,q1,c5,c7],0x10000000000000000000000000000),
([c8,a0,b0,m5,c0,a61,c5,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,c5,c6,a7s],0x10000000000000000000000000000),
([d7,c8,a0,b0,c0,c5,c6,u2],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,c6,u2],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,c6,u2],0x10000000000000000000000000000),
([c8,a0,i3,b0,c0,c5,c6,u2],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,s3],0x10000000000001a0000000000000000),
([c8,a0,b0,c0,c5,i6,c6,u2],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,c6,u2],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,a5c],0x10000000000000000000000000000),
([d9,c8,a0,b0,c0,c5,E6,c7],0x100000000000000001000000000000),
([c8,a0,e8,b0,c0,c5,E6,c7],0x10000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,E6,c7],0x100000000000000200000000000000),
([c8,a0,b0,c0,c5,c6,n9,a6R],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,c5,c6,F7],0x1000000000000000001800000000000),
([c8,d3,a0,b0,c0,c5,c6,F7],0x10000000000001c0000000000000000),
([c8,a0,e4,b0,c0,c5,c6,F7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f3,c5,c6,F7],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,f6],0x10000000000000000000000000000),
([c8,a0,b0,t0,c0,c5,c6,f6],0x10000000000000000000000000000),
([d5,d6,c8,a0,b0,d0,c6,c7],0x100000030000000000000000000000),
([d5,c8,e3,a0,b0,d0,c6,c7],0x1000000300000000000001bb000000000),
([d6,c8,a0,c9,b0,d0,c6,c7],0x100006e0000000000004c01cc04c06e02901b0000006e0),
([c8,e3,a0,c9,b0,d0,c6,c7],0x100002900000002902c0790000000000006e0006e),
([d5,c8,a0,d1,b0,d0,c6,c7],0x100006a0100000000038006a006b06a006a001ab001000),
([c8,a0,c9,d1,b0,d0,c6,c7],0x10000000000000000000000000000),
([d8,d6,c8,a0,d1,c0,c6,c7],0x100000030000000000000000000000),
([d8,c8,e3,a0,d1,c0,c6,c7],0x100000030000000000001ba0000000000),
([d6,c8,a0,c9,d1,c0,c6,c7],0x1002f05900000000000001ce05905905c02901b000000590),
([c8,e3,a0,c9,d1,c0,c6,c7],0x1003d02c000000002902c00000000000059000059),
([d6,c8,a0,g0,b0,c0,c6,c7],0x10002a03000303000000030302a0302a0301b000003030),
([c8,e3,a0,g0,b0,c0,c6,c7],0x10002c03000303000302c0001b000001b000030303003),
([d6,c8,a0,d1,e8,c0,c6,c7],0x100000000000000000010000000000),
([c8,e3,a0,d1,e8,c0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,d1,e4,c0,c6,c7],0x10600000000300000000605c0000000000),
([d8,d6,a0,d1,b0,c0,c6,c7],0x10000000002a0000000000000000000),
([d5,d6,a0,d1,b0,c0,c6,c7],0x100005c0105c0002a3000003800000005c0019e001000),
([l8,c8,a0,d1,b0,c0,c6,c7],0x10000005900030000000005c0000000000),
([j1,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([d6,d9,a0,d1,b0,c0,c6,c7],0x106000600590002a00000000019e0000000000),
([j9,c8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([d6,e0,a0,d1,b0,c0,c6,c7],0x106000001ce0003000000000002b00000000),
([c8,e3,a0,d1,e4,c0,c6,c7],0x101a0000000030001a0000000000000000),
([c8,z5,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([c8,e3,d2,d1,b0,c0,c6,c7],0x101a002c01a002c0002c0000000000000000000),
([c8,z8,a0,d1,b0,c0,c6,c7],0x10000000000000000000000000000),
([c8,e3,d3,d1,b0,c0,c6,c7],0x101a000002900030000000000000000000),
([d7,c8,a0,b0,a2P,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,v1,c0,c6,c7],0x100020000018a0000003000000000200000),
([d5,c8,a0,b0,a3S,c0,c6,c7],0x100000000000000000000000200000),
([d9,c8,a0,b0,a4O,c0,c6,c7],0x1050000000020000000500004a005002004a00),
([c8,Q1,a0,b0,g6,c0,c6,c7],0x10000000000000000000000000000),
([c8,e7,a0,b0,g6,c0,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,g6,c0,c6,c7],0x10000000000000000000000000000),
([c8,d2,a0,b0,g6,c0,c6,c7],0x101d002000000001d0018a0000000001d000000),
([c8,a0,b0,A7,g6,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,Q3,g6,c0,c6,c7],0x10000000000000000000000000000),
([d6,a0,d1,b0,x9,c0,c6,c7],0x10000005c0005c00003000000000000000),
([c8,a0,c9,b0,a79,c0,c6,c7],0x100020001b00001b00001b000200000000000),
([c8,e7,a0,b0,a64,c0,c6,c7],0x10000000000000000000000000000),
([c8,d2,a0,b0,a6E,c0,c6,c7],0x101d00000000001d00000000000000000),
([d5,c8,a0,b0,r0,c0,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,r0,c0,c6,c7],0x10500000000005000005000000000000),
([d6,c8,a0,b0,d0,e5,c6,c7],0x1010000000002a000000100001bd00000000),
([c8,e3,a0,b0,d0,e5,c6,c7],0x1040000000002c0400000000000000000),
([c8,a0,d1,b0,d0,e5,c6,c7],0x1000000000000000002c00000001ab005f00),
([c8,a0,b0,g6,a3K,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,A4,c0,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,d1,d0,c0,c6,c7],0x10005f000000000000005f05f004e05f019d01010000),
([c8,a0,c9,d1,d0,c0,c6,c7],0x100000000000000000000000000010),
([d6,c8,a0,b0,d0,e9,c6,c7],0x100000000000000000100000000000),
([c8,e3,a0,b0,d0,e9,c6,c7],0x100000000000040000000000000000),
([d8,d6,a0,b0,d0,c0,c6,c7],0x10001bd0000004c02a3000000000004c04c01010000),
([d5,d6,a0,b0,d0,c0,c6,c7],0x1000000000030000000000000000100),
([l8,c8,a0,b0,d0,c0,c6,c7],0x10000000006e0300000000004c00000000),
([j0,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([d6,d9,a0,b0,d0,c0,c6,c7],0x1010100000001cc02a00000010000100000000),
([d6,e0,a0,b0,d0,c0,c6,c7],0x1010010000004c0300000001002b04c00000000),
([k0,c8,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([c8,z3,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([c8,e3,d2,b0,d0,c0,c6,c7],0x10404000000402c02c000000000000000000),
([c8,e3,d3,b0,d0,c0,c6,c7],0x10400400002900290300002b00000000000000),
([c8,z9,a0,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,d0,e9,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,e8,d0,c0,c6,c7],0x10000000000000000040000000100100),
([c8,a0,d1,e4,d0,c0,c6,c7],0x1000000000000000029000000006a0019d00),
([c8,a0,A2,b0,d0,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,d0,c0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,e5,c0,c6,c7],0x10000000000000000020000000018b000),
([c8,a0,b0,r0,e5,c0,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,c6,n6],0x10000001e00001e0000000001e000000000),
([J9,c8,a0,b0,c0,c5,c6,n6],0x1018000001800000000000180018000000000),
([e0,c8,a0,b0,c0,c5,c6,n6],0x10000001800000000000180018000000000),
([c8,a0,K4,b0,c0,c5,c6,n6],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,c5,c6,n6],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,c5,c6,n6],0x10000000000000000000000000000),
([d7,c8,a0,b0,c0,a2T,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,a3o,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,a5g,c6,c7],0x1018000000000000000018006f0000006f000),
([c8,e6,a0,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,Q6,a0,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,d3,a0,b0,c0,g7,c6,c7],0x101c000000000001c000000000001c00000),
([c8,a0,A8,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,a0,e4,b0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,q0,c0,g7,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,Q8,g7,c6,c7],0x1002b00000000000000000000000000),
([d6,a0,b0,d0,c0,v7,c6,c7],0x100000000000004c04c030000000000000),
([c8,a0,b0,r0,c0,i5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,a5d],0x1000002b00000000000000000000000),
([c8,e6,a0,b0,c0,a5K,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n6,a8r],0x10000000000000000000000000000),
([c8,d3,a0,b0,c0,a6U,c6,c7],0x101c0007a000000001c0000000000000000),
([d8,c8,a0,b0,c0,t7,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,b0,c0,t7,c6,c7],0x10180000000000018000001800000000000),
([c8,a0,e4,b0,c0,t7,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,i4,c0,t7,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,o9,c6,c7],0x10000000000000000018a00000000000),
([c8,a0,b0,c0,g7,a4g,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([J1,c8,a0,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([c8,S4,a0,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([c8,a0,i3,b0,c0,o5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o5,a7l,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,a4h,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,a3L,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o5,a7m,c6,c7],0x10000000000000000000000000000),
([d8,d5,c8,a0,c9,c5,c6,c7],0x10000003000000200000200000000000),
([d5,c8,e6,a0,c9,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,e7,a0,c9,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,e7,a0,c9,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,c9,d1,c5,c6,c7],0x1002e020000000000590001ca00593a003a03a001aa020000),
([c8,e7,a0,c9,d1,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,g0,b0,c5,c6,c7],0x1000030003030000030030300302a0303002a000300),
([d5,c8,a0,c9,e4,c5,c6,c7],0x10190000000030000000001c8000001900000),
([d7,d5,a0,c9,b0,c5,c6,c7],0x10000003a0003000200000200000003a0000),
([d8,d5,a0,c9,b0,c5,c6,c7],0x1000002e00002a00000000200000000000),
([d5,d6,a0,c9,b0,c5,c6,c7],0x100001c8003a0007f30000000000003a003a00000),
([j6,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([j1,c8,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([m0,c8,a0,c9,b0,c5,c6,c7],0x101900019001aa0002a0002000019003a020202000020200),
([d5,e0,a0,c9,b0,c5,c6,c7],0x101900002e01ca0003000000000006f0001900000),
([c8,e7,a0,c9,e4,c5,c6,c7],0x10000000000000000000000000000),
([c8,z5,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z6,a0,c9,b0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,d3,c9,b0,c5,c6,c7],0x10000000000000007a0000000000000),
([c8,a0,N8,c9,b0,c5,c6,c7],0x10000001b0001b00020000000000001b0000),
([d7,c8,a0,b0,a2O,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,v2,c5,c6,c7],0x100000000000000300000000000000),
([d6,c8,a0,b0,a4k,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,a4N,c5,c6,c7],0x105000000000000000500004a0050002000),
([c8,Q0,a0,b0,f7,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,a0,b0,f7,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,f7,c5,c6,c7],0x10000000000000000000000000000),
([c8,d2,a0,b0,f7,c5,c6,c7],0x101d000020000001d0002000000001d000000),
([c8,a0,b0,A7,f7,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,Q2,f7,c5,c6,c7],0x100000000000000000200000000018b00),
([d5,a0,c9,b0,v5,c5,c6,c7],0x10000003a007b03a000030000000000200000),
([c8,d2,a0,b0,a6D,c5,c6,c7],0x101d000020000001d000200000000000000),
([I8,c8,a0,b0,k4,c5,c6,c7],0x100000038000380000000003800000200000),
([d5,c8,a0,b0,k4,c5,c6,c7],0x1000000000380000000003800000200000),
([d9,c8,a0,b0,k4,c5,c6,c7],0x105000000000050000050000000002000),
([c8,a0,b0,K0,k4,c5,c6,c7],0x1000000000000000003e000000000200),
([c8,a0,b0,k4,a5Y,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,a3H,c5,c6,c7],0x100000000000000000200000000000),
([c8,a0,d1,b0,c0,f2,d4,c7],0x100000000000000001a00000060000600),
([d8,c8,a0,d1,c0,f2,c6,c7],0x106000000000000000000200060002000),
([c8,a0,c9,d1,c0,f2,c6,c7],0x1000000000000000000000000020020),
([c8,a0,d1,e8,c0,f2,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,e4,c0,f2,c6,c7],0x100000000000000001a0000000000600),
([c8,a0,b0,g6,c0,f2,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,O6,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,c9,d0,c5,c6,c7],0x10001e00000000006e00001bf06e390039039019c000000),
([c8,e6,a0,c9,d0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,A4,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,d1,d0,c5,c6,c7],0x10000000000000000001b0000001b0000),
([d5,c8,a0,b0,d0,f3,c6,c7],0x10000000000000000000000000000),
([d7,d5,a0,b0,d0,c5,c6,c7],0x10000000006a03000000000000000000),
([d8,d5,a0,b0,d0,c5,c6,c7],0x10001e0000006a4e02a30001bb00006b000006b000000),
([d5,d6,a0,b0,d0,c5,c6,c7],0x100000000003000000000000000000),
([i9,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([m0,c8,a0,b0,d0,c5,c6,c7],0x101000000001ab02a000000100006b00000000),
([d5,e0,a0,b0,d0,c5,c6,c7],0x10100180000006a030000000006f06b000100000),
([j8,c8,a0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,d0,f3,c6,c7],0x10000000000000000000000000000),
([c8,a0,A0,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,e4,d0,c5,c6,c7],0x100000000000000002900290000006e0019c00),
([c8,a0,A1,b0,d0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,d0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,b0,c0,m9,c6,c7],0x105b00000000005b000005b000000000000),
([J2,c8,a0,b0,c0,m9,c6,c7],0x102f0000000000000002f000000000000),
([d6,c8,a0,b0,c0,m9,c6,c7],0x102f0000000000000002f000000000000),
([c8,K2,a0,b0,c0,m9,c6,c7],0x103d00000000003d00000000000000000),
([c8,e3,a0,b0,c0,m9,c6,c7],0x103d00000000003d00000000000000000),
([c8,a0,i3,b0,c0,m9,c6,c7],0x107c00000000007c00000000000000000),
([d8,c8,a0,b0,a3q,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,a4Q,c5,c6,c7],0x1010000000000000001000000000000),
([e0,c8,a0,b0,a5i,c5,c6,c7],0x1010000000000000000102b0000002b0000),
([c8,a0,A9,b0,g9,c5,c6,c7],0x100000201b0001b00001b000000000001b0000),
([c8,a0,c9,b0,g9,c5,c6,c7],0x100000200001b00001b000000000001b0000),
([c8,a0,e8,b0,g9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,e4,b0,g9,c5,c6,c7],0x101a000000000000000000000000000),
([c8,a0,b0,R2,g9,c5,c6,c7],0x1010000000000000200000000000000),
([c8,a0,b0,R3,g9,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,E5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,E5,c5,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,F6,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,F6,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,F6,c6,c7],0x10000000000000000000000000000),
([I9,c8,a0,b0,o6,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,o6,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,o6,c5,c6,c7],0x1050000000000000005000000000000),
([c8,a0,e8,b0,a7E,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,S8,o6,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,e5,c5,d4,c7],0x100000000000000002d02d00000190001901900),
([d7,c8,d2,b0,c0,c5,d4,c7],0x100000004f0000000004f040701ae04f04b0004f0000),
([d7,d9,a0,b0,c0,c5,d4,c7],0x100000001b800004901000000049000010490000),
([i7,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([d8,d9,a0,b0,c0,c5,d4,c7],0x1006005000500601901be000000001904a006000000),
([m0,c8,a0,b0,c0,c5,d4,c7],0x100000010190001901a900000101010019049010200000),
([d6,d9,a0,b0,c0,c5,d4,c7],0x1000000106006004900000000100007d10000490),
([j9,c8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([d9,e0,a0,b0,c0,c5,d4,c7],0x100100100050000500000000050010001000),
([c8,e6,d2,b0,c0,c5,d4,c7],0x1000000000000000000000019000000),
([c8,z6,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([c8,e3,d2,b0,c0,c5,d4,c7],0x1000000401a001a00000000000004f0000004f),
([c8,z8,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([c8,d2,d3,b0,c0,c5,d4,c7],0x10040040001d00000000040000001d000000),
([c8,a0,g4,b0,c0,c5,d4,c7],0x100000001a000001f0010070000001f01f0700007),
([d7,c8,a0,b0,c0,c5,a2X,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,a3X,c7],0x100000000000000000000000200000),
([d6,c8,a0,b0,c0,c5,a4p,c7],0x100000000000000006c01000006c04d00000),
([c8,e7,a0,b0,c0,c5,i0,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,i0,c7],0x10000000000000000000000000000),
([c8,B1,a0,b0,c0,c5,i0,c7],0x101d000020000001d0002000000001d000000),
([c8,d2,a0,b0,c0,c5,i0,c7],0x1000000000001d00069000000001d000000),
([c8,e7,a0,b0,c0,c5,a69,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,o0,c7],0x10000000000000000000000000000),
([J5,c8,a0,b0,c0,c5,o0,c7],0x1050000000000000005000000000000),
([d9,c8,a0,b0,c0,c5,o0,c7],0x100000000000000005000000000000),
([d8,c8,a0,c9,e5,c5,c6,c7],0x1019000000002a0002000001e01bc020202019000000),
([c8,e6,a0,c9,e5,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,g0,c0,c5,c6,c7],0x1000002a00303000003003002a03030303030000300),
([d7,d8,a0,c9,c0,c5,c6,c7],0x100000203900030002000000000000390000),
([d8,d5,a0,c9,c0,c5,c6,c7],0x1000001e00003000000001e00000000000),
([d8,d6,a0,c9,c0,c5,c6,c7],0x100002f01bc0390007f300000000000039039000000),
([j5,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,d9,a0,c9,c0,c5,c6,c7],0x1019000501e01bf0002a00020000000204a0019000000),
([j0,c8,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([l9,c8,a0,c9,c0,c5,c6,c7],0x1019000019019c000300000000190390000000000),
([c8,e6,d2,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z3,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z4,a0,c9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,N7,c9,c0,c5,c6,c7],0x100000201b0001b0000000000000001b0000),
([d9,c8,a0,b0,c0,c5,F2,c7],0x1000000000000000050000000002000),
([c8,d2,a0,b0,c0,c5,F2,c7],0x1000000000001d00000000000000000),
([d7,c8,a0,a2S,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,a4l,c0,c5,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,a5f,c0,c5,c6,c7],0x1018000000000000000018006f000000000),
([c8,Q5,a0,f8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,a0,f8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,f8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d3,a0,f8,c0,c5,c6,c7],0x101c000000000001c000000000001c00000),
([c8,a0,A8,f8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,Q7,f8,c0,c5,c6,c7],0x10000000000000000000000000000),
([I5,c8,a0,m6,c0,c5,c6,c7],0x10000000000001e000001e00000000000),
([d8,c8,a0,m6,c0,c5,c6,c7],0x10000000000001e000001e00000000000),
([e0,c8,a0,m6,c0,c5,c6,c7],0x10180000000000018000001800000000000),
([c8,d3,a0,a6T,c0,c5,c6,c7],0x101c000000000001c007a00000000000000),
([c8,a0,K1,m6,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,d1,e5,c5,c6,c7],0x1000000000000000002c02c0000005901aa000),
([c8,a0,g0,b0,e5,c5,c6,c7],0x1000000000000000002c02c0000002a02a02a00),
([c8,a0,c9,e4,e5,c5,c6,c7],0x100000000000000002d02d000000001901900),
([d7,c8,a0,b0,c0,c5,u4,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,u4,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,c5,u4,c7],0x10000000000000000000000000000),
([c8,a0,i3,b0,c0,c5,u4,c7],0x10000000000000000000000000000),
([d7,d8,a0,d1,c0,c5,c6,c7],0x10000005f00003000000000000000000),
([d8,d5,a0,d1,c0,c5,c6,c7],0x1002e020004e00002a30001ba00004e0200004e000000),
([d8,d6,a0,d1,c0,c5,c6,c7],0x100000000003000000000000000000),
([i9,c8,a0,d1,c0,c5,c6,c7],0x1000200010000000000000000000000),
([d8,d9,a0,d1,c0,c5,c6,c7],0x1060500005f00002a0000000004e04a006000000),
([j7,c8,a0,d1,c0,c5,c6,c7],0x100000010000000000000000000000),
([l9,c8,a0,d1,c0,c5,c6,c7],0x10600600019d0000300000006004e000000000),
([c8,a0,A0,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,A2,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,A1,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,d1,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,b0,t9,c5,c6,c7],0x105b00000000005b000005b000000000000),
([d6,c8,a0,b0,t9,c5,c6,c7],0x102f0000000000000002f000000000000),
([c8,e3,a0,b0,t9,c5,c6,c7],0x103d00000000003d00000000000000000),
([c8,a0,i3,b0,t9,c5,c6,c7],0x107c00000000007c00000000000000000),
([c8,a0,d1,b0,a7r,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,a3U,c0,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,a4P,c0,c5,c6,c7],0x101028000000000000001000000000000),
([e0,c8,a0,a5h,c0,c5,c6,c7],0x1010000000000000000102b0000000000),
([c8,a0,A9,g8,c0,c5,c6,c7],0x100000201b0001b00001b000000000001b0000),
([c8,a0,c9,g8,c0,c5,c6,c7],0x100000201b00000001b000000000001b0000),
([c8,a0,R0,g8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,R1,g8,c0,c5,c6,c7],0x101a000000000000000000000000000),
([d8,c8,a0,E4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,E4,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,n8,c7],0x10000000002e02e00000000002e000100000),
([J6,c8,a0,b0,c0,c5,n8,c7],0x10506c0000000500280280000500280050280002801000),
([d9,c8,a0,b0,c0,c5,n8,c7],0x10000000005002800000500280050280028001000),
([I6,c8,a0,l7,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,l7,c0,c5,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,l7,c0,c5,c6,c7],0x101800000000000000001800000000000),
([d8,c8,a0,b0,u6,c5,c6,c7],0x100000000001e0000000001e000000000),
([e0,c8,a0,b0,u6,c5,c6,c7],0x10180000000000000000180018000000000),
([d6,c8,a0,b0,c0,F1,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,b0,c0,F1,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,b0,c0,n4,c6,c7],0x10000000000000000000000000000),
([J3,c8,a0,b0,c0,n4,c6,c7],0x10000000002f02f00000000002f00000000),
([d6,c8,a0,b0,c0,n4,c6,c7],0x100000000002f00000000002f00000000),
([c8,K3,a0,b0,c0,n4,c6,c7],0x10000000003d03d000000000000000000),
([c8,e3,a0,b0,c0,n4,c6,c7],0x100000000003d000000000000000000),
([d8,c8,a0,F5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,a0,F5,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,i9,a0,b0,c0,c5,c6,c7],0x100000000000020000000000000000),
([d7,d8,d2,b0,c0,c5,c6,c7],0x104f000020000020000001990002000000000),
([j6,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,j7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l8,d8,a0,b0,c0,c5,c6,c7],0x10000004c000039000000000000000000),
([d7,d8,d3,b0,c0,c5,c6,c7],0x101ad000000000000000000000000000),
([i7,d8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,l9,a0,b0,c0,c5,c6,c7],0x103f000000000001990000000000000000),
([I8,k1,a0,b0,c0,c5,c6,c7],0x100000038000380000000003800000200000),
([J4,k1,a0,b0,c0,c5,c6,c7],0x105000000000050000050000000002000),
([I7,c8,a0,n5,c0,c5,c6,c7],0x10000001e00001e0000000001e000000000),
([d8,c8,a0,n5,c0,c5,c6,c7],0x10000001e00001e0000000001e000000000),
([e0,c8,a0,n5,c0,c5,c6,c7],0x1018000001800000000000180018000000000),
([d5,c8,a0,b0,F0,c5,c6,c7],0x100000000000000000000000200000),
([d7,d5,d2,b0,c0,c5,c6,c7],0x101ae00000000020000002000020790000000),
([d8,j1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,m0,a0,b0,c0,c5,c6,c7],0x1049000000000203c00000000000000000),
([l8,d5,a0,b0,c0,c5,c6,c7],0x10000000005c03a000000000000000000),
([d7,d5,d3,b0,c0,c5,c6,c7],0x103c00000000000000003c0000790000000),
([d7,j8,a0,b0,c0,c5,c6,c7],0x100000000000020000000000000000),
([i8,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,m0,a0,b0,c0,c5,c6,c7],0x1019000006b0004e02002000000004a0019000000),
([j0,d5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l9,d5,a0,b0,c0,c5,c6,c7],0x1019000006b0004e000000001900000000000),
([k1,d5,a0,b0,c0,c5,c6,c7],0x1000000380003800000000200000000000),
([I5,k5,a0,b0,c0,c5,c6,c7],0x10000000000001e000001e00000000000),
([d8,k5,a0,b0,c0,c5,c6,c7],0x10000000000001e000001e00000000000),
([J7,k5,a0,b0,c0,c5,c6,c7],0x10180000000000018000001800000000000),
([j5,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d9,d2,b0,c0,c5,c6,c7],0x100000000000000002000000000000),
([l8,c8,d2,b0,c0,c5,c6,c7],0x104f0000000000000004b000000000000),
([d7,c8,f9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,e0,d2,b0,c0,c5,c6,c7],0x104b00004b0000000000002002019900004b0000),
([i8,c8,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([P4,k2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,k2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J1,k2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,a3s,b0,c0,c5,c6,c7],0x1060000000001e0000000001e00060001e000),
([d6,c8,a4m,b0,c0,c5,c6,c7],0x1000000000000000007d00000000000),
([e0,c8,a5j,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([I2,c8,m8,b0,c0,c5,c6,c7],0x105b00000000005b000005b000000000000),
([d7,c8,m8,b0,c0,c5,c6,c7],0x105b0000000000000005b000000000000),
([d6,c8,m8,b0,c0,c5,c6,c7],0x102f0000000000000002f000000000000),
([i9,d6,a0,b0,c0,c5,c6,c7],0x100000010000000000000000000000),
([d8,j9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j7,d6,a0,b0,c0,c5,c6,c7],0x100000010000000000000000000000),
([l9,d6,a0,b0,c0,c5,c6,c7],0x106000004c000039000000000000000000),
([m0,d6,a0,b0,c0,c5,c6,c7],0x1010000000019e03a000000000000000000),
([d5,k0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j8,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k2,d6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,B8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,B8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,F4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J0,c8,a0,b0,n7,c5,c6,c7],0x10000000002e02e00000000002e000100000),
([d5,c8,a0,b0,n7,c5,c6,c7],0x10000000002e000000000002e000100000),
([d9,c8,a0,b0,n7,c5,c6,c7],0x10502b0000000500280280000500280050280002801000),
([I9,k8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,k8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([R4,k8,a0,b0,c0,c5,c6,c7],0x1050000000000000005000000000000),
([M9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a2M,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a2N,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a2Q,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a2R,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,u3,c0,c5,c6,c7],0x10000000000000000000000000000),
([l8,d9,a0,b0,c0,c5,c6,c7],0x104900000000003c00000000000000000),
([d7,d9,d3,b0,c0,c5,c6,c7],0x103c0280020001af00000000020003c000003c0000),
([d7,j2,a0,b0,c0,c5,c6,c7],0x100000000000020000000000000000),
([i8,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([P4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I2,k9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,k9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l8,c8,d3,b0,c0,c5,c6,c7],0x106d00000000000000003c00000000000),
([a2U,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l8,e0,a0,b0,c0,c5,c6,c7],0x103f000000000004b0000000000000000),
([a2V,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,F3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,c8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,e0,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,E9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I3,c8,n0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,n0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a32,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,E8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I3,l0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,l0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I4,c8,o8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,o8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a30,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I4,l6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,l6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I6,k3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,k3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,c8,u5,b0,c0,c5,c6,c7],0x10000001e00001e0000000001e000000000),
([N3,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3m,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3n,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I5,c8,a0,b0,c0,c5,c6,c7],0x10000000000001e000001e00000000000),
([R9,k3,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([j0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l9,d9,a0,b0,c0,c5,c6,c7],0x10600000000601905d03b000000019000000000),
([P9,k6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,k6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3p,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3v,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,F3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I7,l4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,l4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3r,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([P9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3y,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I7,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([I8,c8,a0,b0,c0,c5,c6,c7],0x100000038000380000000003800000200000),
([k1,d9,a0,b0,c0,c5,c6,c7],0x105000000000050000000020005000000),
([J4,c8,a0,b0,c0,c5,c6,c7],0x105000000000050000050000000002000),
([e0,c8,u5,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([a3T,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j1,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N5,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a3Z,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,u8,c0,c5,c6,c7],0x100000000000000000000000100000),
([I9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,a3W,b0,c0,c5,c6,c7],0x1010000000000000000000000100000),
([m0,e0,a0,b0,c0,c5,c6,c7],0x101000001000019019f03b000000001900000000),
([a3V,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,c8,u7,b0,c0,c5,c6,c7],0x10000000002e02e00000000002e00000000),
([Q4,k7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,k7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d5,E8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J0,l5,a0,b0,c0,c5,c6,c7],0x10000000002e02e00000000002e000200000),
([d5,l5,a0,b0,c0,c5,c6,c7],0x10000000002e02e0000000000000200000),
([j8,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Q4,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a43,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J0,c8,a0,b0,c0,c5,c6,c7],0x10000000002e02e00000000002e000200000),
([k5,e0,a0,b0,c0,c5,c6,c7],0x10180000000000018000000000001800000),
([J7,c8,a0,b0,c0,c5,c6,c7],0x10180000000000018000001800000000000),
([d6,c8,a0,u3,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,j2,a0,b0,c0,c5,c6,c7],0x100000010000000000000000000000),
([k0,d9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J1,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B8,d9,a0,b0,c0,c5,c6,c7],0x101000000000000000000000000000),
([k8,d9,a0,b0,c0,c5,c6,c7],0x1050000000000000000000005000000),
([J8,k6,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([J2,k9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,k9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,F3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,c8,a4o,b0,c0,c5,c6,c7],0x100000000000000006c000000000000),
([d6,c8,n0,b0,c0,c5,c6,c7],0x10000000002f02f00000000002f00000000),
([j9,e0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([N6,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a4x,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,E8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J3,l0,a0,b0,c0,c5,c6,c7],0x10000000002f02f00000000002f00000000),
([d6,l0,a0,b0,c0,c5,c6,c7],0x10000000002f02f000000000000000000),
([d6,c8,o8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k0,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a4w,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J3,c8,a0,b0,c0,c5,c6,c7],0x10000000002f02f00000000002f00000000),
([Q9,l6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d6,l6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([Q9,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a4U,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([B8,e0,a0,b0,c0,c5,c6,c7],0x101000000000000000000000000000),
([a5m,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,u8,c0,c5,c6,c7],0x10500000000002802800005002800502800001000),
([R4,c8,a0,b0,c0,c5,c6,c7],0x1050000000000000005000000000000),
([k3,e0,a0,b0,c0,c5,c6,c7],0x101800000000000000000000001800000),
([R9,c8,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([d9,c8,a4R,b0,c0,c5,c6,c7],0x10500000000000000050000000002000),
([J9,l4,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([d9,c8,u7,b0,c0,c5,c6,c7],0x1050000000000000005000000000000),
([J5,k7,a0,b0,c0,c5,c6,c7],0x1050000000000000005000000000000),
([d9,k7,a0,b0,c0,c5,c6,c7],0x105000000000000000000000000000),
([d9,E8,a0,b0,c0,c5,c6,c7],0x105000000000000000000000000000),
([J6,l5,a0,b0,c0,c5,c6,c7],0x10500000000500280280000500280050280002802000),
([d9,l5,a0,b0,c0,c5,c6,c7],0x105000000005002802800000000500000200028),
([j2,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J5,c8,a0,b0,c0,c5,c6,c7],0x1050000000000000005000000000000),
([a4X,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([J6,c8,a0,b0,c0,c5,c6,c7],0x10500000000500280280000500280050280002802000),
([k6,e0,a0,b0,c0,c5,c6,c7],0x1018000000000000000000000000000),
([J8,c8,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([F3,e0,a0,b0,c0,c5,c6,c7],0x1018000000000000000000000000000),
([a5r,c8,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l4,e0,a0,b0,c0,c5,c6,c7],0x1018000000000000000000000000000),
([J9,c8,a0,b0,c0,c5,c6,c7],0x101800000000000000001800000000000),
([c8,a5G,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5H,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5I,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,p4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,Q5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z3,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z4,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,R5,h7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,h7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5L,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5M,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e6,F4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a5J,e6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5N,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,p5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,R5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a5R,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a5O,e6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,Q0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,N9,d2,b0,c0,c5,c6,c7],0x101d0000000000000000000001d000000),
([c8,Q1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a3D,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,a0,b0,F0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a65,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z5,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a66,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a63,e7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z6,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a67,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,S0,h9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,h9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e7,E9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,p6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,S0,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a6c,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a68,e7,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,Q6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,O1,d3,b0,c0,c5,c6,c7],0x101c00000000000000000000001c00000),
([c8,a48,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,f9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z9,d2,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,S4,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,R6,h7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,h7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,B0,h7,b0,c0,c5,c6,c7],0x101c000000000001c000000000001c00000),
([c8,K2,m8,b0,c0,c5,c6,c7],0x103d00000000003d00000000000000000),
([c8,e3,m8,b0,c0,c5,c6,c7],0x103d000000000000000000000000000),
([c8,e3,F4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,a0,u3,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,z8,d3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a6n,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k2,e3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,R6,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,K2,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a6p,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,S1,h9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,h9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,E9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,K3,n0,b0,c0,c5,c6,c7],0x10000000003d03d000000000000000000),
([c8,e3,n0,b0,c0,c5,c6,c7],0x10000000003d03d000000000000000000),
([k9,e3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,S1,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a6o,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,K3,a0,b0,c0,c5,c6,c7],0x10000000003d03d000000000000000000),
([c8,S5,o8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,e3,o8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l0,e3,a0,b0,c0,c5,c6,c7],0x10000000003d03d000000000000000000),
([c8,S5,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l6,e3,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a6C,d2,a0,b0,c0,c5,c6,c7],0x101d0000200000201d0001db00000000000000),
([a6S,d3,a0,b0,c0,c5,c6,c7],0x101c000000000001c0000000000000000),
([c8,B1,h9,b0,c0,c5,c6,c7],0x101d000020000001d000188000000001d000000),
([c8,d2,h9,b0,c0,c5,c6,c7],0x101d00002000000000000000001d000000),
([c8,d2,E9,b0,c0,c5,c6,c7],0x101d0000200000000000000000000000),
([c8,f9,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,B1,a0,b0,c0,c5,c6,c7],0x101d000020000001d000188000000001d000000),
([c8,a6J,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a6G,d2,a0,b0,c0,c5,c6,c7],0x101d00000000001d00000000000000000),
([c8,h7,d3,b0,c0,c5,c6,c7],0x101c00000000000000000000001c00000),
([c8,B0,a0,b0,c0,c5,c6,c7],0x101c000000000001c000000000001c00000),
([c8,F4,d3,b0,c0,c5,c6,c7],0x101c000000000000000000000000000),
([c8,a71,a0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a6W,d3,a0,b0,c0,c5,c6,c7],0x101c000000000001c0000000000000000),
([c8,a0,a37,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,P5,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,P6,b0,c0,c5,c6,c7],0x101a000000000000000000000000000),
([c8,a0,S9,l7,c0,c5,c6,c7],0x10000000000000000000000000000),
([p4,a0,B9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([e6,a0,B9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([e7,a0,B9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3Y,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a4q,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([p5,a0,C0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([e6,a0,C0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d2,a0,C0,b0,c0,c5,c6,c7],0x1040000000000000004000000000000),
([c8,a0,a4S,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j5,a0,H6,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a5k,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3u,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([i9,c8,x3,b0,c0,c5,c6,c7],0x10000000000000000000000019a00000),
([d8,c8,x3,b0,c0,c5,c6,c7],0x100000000000000000200000019a00000),
([d5,c8,x3,b0,c0,c5,c6,c7],0x10000003800038000000000380000020380000),
([c8,a0,G9,b0,c0,c5,c6,c7],0x100000000002000020000019a0000002000),
([c8,a0,a3w,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,P7,b0,c0,c5,c6,c7],0x1010000000002000000000000000000),
([c8,a0,P8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a4r,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a4T,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([j6,a0,O9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a5l,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([p6,a0,C1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([e7,a0,C1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d3,a0,C1,b0,c0,c5,c6,c7],0x10400000000000000004000000007a000),
([c8,a0,a40,b0,c0,c5,c6,c7],0x1000000000000000000000000000079),
([c8,a0,H0,b0,c0,c5,c6,c7],0x10000000000002000000000000000079),
([c8,a0,a3e,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,i3,b0,c0,n4,c6,c7],0x10000000000000000000000000000),
([k2,a0,a7j,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a4s,b0,c0,c5,c6,c7],0x1000000000000000000000007d00000),
([c8,a0,a4t,b0,c0,c5,c6,c7],0x100000000000000000000006c000000),
([c8,a0,A6,b0,c0,c5,c6,c7],0x1000001001a0189000007000707000001f01f070001f07),
([d7,d2,x7,b0,c0,c5,c6,c7],0x104b00000000004b00000000000000000),
([i7,a0,x7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a5n,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([f9,a0,r9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d2,a0,r9,b0,c0,c5,c6,c7],0x10400002000000000004000198000000000),
([d3,a0,r9,b0,c0,c5,c6,c7],0x1040000000000000000400000000000),
([c8,a0,a4V,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3f,b0,c0,c5,c6,c7],0x107c000000000000000000000000000),
([c8,m8,a7K,b0,c0,c5,c6,c7],0x107c00000000007c00000000000000000),
([k9,a0,a7I,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3h,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d3,x8,b0,c0,c5,c6,c7],0x103c000000000003c0000000000000000),
([i8,a0,x8,b0,c0,c5,c6,c7],0x10580000000000058000005800000000000),
([c8,a0,i3,u3,c0,c5,c6,c7],0x10000000000000000000000000000),
([k2,a0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,m8,i3,b0,c0,c5,c6,c7],0x107c00000000007c00000000000000000),
([c8,a0,a3g,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3i,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,n0,a8f,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l0,a0,a8d,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k9,a0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,n0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a3j,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,o8,a8K,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l6,a0,a8I,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l0,a0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,o8,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l6,a0,i3,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7c,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g0,e4,c0,c5,c6,c7],0x1000000000000000030030000003030300),
([c8,a0,a7d,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g0,b0,c0,c5,c6,c7],0x10000000000000000001b0000003030300),
([c8,a0,A9,b0,c0,c5,c6,c7],0x100000201b0001b0000000000000001b0000),
([c8,a0,a6q,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7f,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a78,a0,c9,b0,c0,c5,c6,c7],0x100000201b001db01b0001db01b0000200000000000),
([a7e,a0,c9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,B9,c9,b0,c0,c5,c6,c7],0x100000000000000000000000000018c0),
([c8,x3,c9,b0,c0,c5,c6,c7],0x100000201b0019a01b00019a01b000000000001b0000),
([c8,a0,e4,b0,u6,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,A8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,Q7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,m6,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,K1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,A3,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g8,e8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,E4,e8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,O5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,F5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7o,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,p7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a57,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7t,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a7n,a0,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h7,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a7q,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a7p,a0,d1,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,R0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g8,e4,c0,c5,c6,c7],0x101a000000000000000000000000000),
([c8,a0,R1,b0,c0,c5,c6,c7],0x101a000000000000000000000000000),
([c8,a0,a6s,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,E4,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a6t,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,l7,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,S9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,K4,n5,c0,c5,c6,c7],0x10000000000000000000000000000),
([a7B,a0,e8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a7D,a0,e8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,R7,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,S6,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,F5,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7O,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,n5,e4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,K4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k5,a0,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h7,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k3,a0,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,u5,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([k6,a0,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([l4,a0,e4,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,C0,e8,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,e5,c5,d4,c7],0x1000000000000000040040000100101000),
([c8,a0,b0,A4,c0,c5,d4,c7],0x10000000000000000000000000000),
([c8,a0,b0,G8,c0,c5,c6,c7],0x1000000000000000002000000200000),
([c8,a0,b0,a2Y,c0,c5,c6,c7],0x10000000000000000000000000000),
([i7,c8,a0,w9,c0,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,w9,c0,c5,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,w9,c0,c5,c6,c7],0x105000000000050000050000005000000),
([c8,d2,a0,w9,c0,c5,c6,c7],0x101d00000000001d000000000001d000000),
([c8,a0,b0,a2Z,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,e5,c5,c6,c7],0x10000000000000000020000000018b000),
([c8,a0,b0,A7,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,Q2,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,i0,c7],0x10000000000000000000000000000),
([c8,a0,b0,S2,c0,c5,i0,c7],0x100000000000000000200000000018b00),
([c8,a0,b0,e5,c0,c5,i0,c7],0x100000000000000000200000000018b00),
([a0,g0,b0,s0,c0,c5,c6,c7],0x100000000030300000300000000030000),
([a0,c9,b0,s0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,d1,b0,s0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a4u,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,a0,c9,v5,c0,c5,c6,c7],0x10000020390003900003000000000000000),
([c8,a0,b0,a4W,c0,c5,c6,c7],0x10000000000000000000000000004a0),
([i9,a0,b0,v5,c0,c5,c6,c7],0x1000000100010004a01000000000000000),
([c8,a0,b0,a5o,c0,c5,c6,c7],0x100000000000000000000000006f000),
([c8,a0,b0,a3E,c0,c5,c6,c7],0x1000000000000000007b00000000000),
([c8,a0,m6,a6i,c0,c5,c6,c7],0x1000000000000000007b00000000000),
([c8,a0,b0,a41,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a42,c0,c5,c6,c7],0x10000000000000000000000000000),
([k5,a0,b0,a6g,c0,c5,c6,c7],0x1000000000000000007b00000000000),
([c8,a0,b0,Q3,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,p7,b0,C2,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,d1,b0,C2,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,e8,b0,C2,c0,c5,c6,c7],0x10000000000000000000000000000),
([d8,a0,d1,x9,c0,c5,c6,c7],0x10000004e00004e0000300000000000000),
([c8,a0,b0,H2,c0,c5,c6,c7],0x10601da0000000020000000000006000004a0),
([j0,a0,b0,x9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a5p,c0,c5,c6,c7],0x10000000000000000000000002b0000),
([c8,a0,b0,a3F,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a4v,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a3N,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,l7,a84,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,i4,u6,c5,c6,c7],0x10000000000000000000000000000),
([k3,a0,b0,a82,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,m6,i4,c0,c5,c6,c7],0x1000000000000000007b00000000000),
([j7,a0,b0,P0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a5q,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a3G,c0,c5,c6,c7],0x10000000000000000000000000000),
([k6,a0,b0,a6N,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a3O,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,l7,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a3P,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,n5,a8p,c0,c5,c6,c7],0x10000000000000000000000000000),
([l4,a0,b0,a8n,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,n5,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([k5,a0,b0,i4,c0,c5,c6,c7],0x1000000000000000007b00000000000),
([k3,a0,b0,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,u5,b0,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([k6,a0,b0,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([l4,a0,b0,i4,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,k4,e5,c5,c6,c7],0x1000000000000000003e000000002000),
([c8,a0,b0,K0,c0,c5,c6,c7],0x1000000000000000003e000000000200),
([c8,a0,b0,S7,c0,c5,o0,c7],0x10000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,o0,c7],0x10000000000000000000000000000),
([c8,a0,b0,a47,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,g0,b0,G1,c0,c5,c6,c7],0x10000000001b0000000000000003030030),
([c8,c9,b0,G1,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6H,c0,c5,c6,c7],0x100000000000000000000000000200),
([c8,a0,b0,a6X,c0,c5,c6,c7],0x100000000000000000007a000000000),
([c8,a0,f8,a4b,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6a,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6b,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6I,c0,c5,c6,c7],0x101a01eb000000000000001a000000000000),
([c8,a0,b0,a6Y,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,f9,a0,F8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d2,a0,F8,c0,c5,c6,c7],0x101d000020000001d00000000000000000),
([c8,a0,f8,q0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a51,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6Z,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,a53,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a62,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,q0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,e5,c0,c5,F2,c7],0x100000000000000000000000000200),
([c8,a0,b0,d0,e5,f3,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,A5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,e5,c5,c6,c7],0x1010000000000000020000000000000),
([c8,a0,b0,E5,e5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,e5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,a80,c7],0x10018d00000000000000000000000000),
([c8,a0,b0,d0,e9,f3,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,O8,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,F1,c6,c7],0x10000000000000000000000000000),
([c8,a0,v3,d0,c0,c5,c6,c7],0x100000000000000030000000000000),
([c8,a0,b0,a7W,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,O7,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,d0,F0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,p8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a5z,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a7P,c0,c5,c6,c7],0x10000000000000000000000000000),
([a7V,a0,b0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a7Z,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,h9,b0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a7Y,b0,d0,c0,c5,c6,c7],0x1000018d000000000000000000000000),
([a7X,a0,b0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,b0,s0,d0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,R2,c0,c5,c6,c7],0x1010000000000000200000000000000),
([c8,a0,b0,g9,e9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,R3,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6w,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,E5,e9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,a6x,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,S8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,K5,c0,c5,n8,c7],0x100000000000000003e03e000000000100),
([c8,a0,b0,e5,c0,c5,n8,c7],0x100000000000000003e0000000000100),
([c8,a0,g8,e5,c0,c5,c6,c7],0x1010000000000000200000000000000),
([c8,a0,b0,e5,F0,c5,c6,c7],0x1000000000000000002000000000200),
([c8,a0,b0,K5,n7,c5,c6,c7],0x100000000000000003e03e000000000100),
([c8,a0,b0,e5,n7,c5,c6,c7],0x100000000000000003e03e000000000100),
([c8,a0,b0,S2,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,S7,c0,c5,c6,c7],0x10000000000000000000000000000),
([k1,a0,b0,e5,c0,c5,c6,c7],0x1000000000000000003e000000000200),
([c8,a0,b0,a7R,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,K5,c0,c5,c6,c7],0x100000000000000003e03e000000000200),
([k8,a0,b0,e5,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,u8,e5,c0,c5,c6,c7],0x100000000000000003e03e000000000100),
([c8,h9,b0,e5,c0,c5,c6,c7],0x100000000000000000200000000018b00),
([c8,u7,b0,e5,c0,c5,c6,c7],0x10000000000000000000000000000),
([k7,a0,b0,e5,c0,c5,c6,c7],0x10000000000000000000000000000),
([l5,a0,b0,e5,c0,c5,c6,c7],0x100000000000000003e03e000000000200),
([c8,a0,g8,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a8b,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([a88,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([a8a,a0,b0,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([a0,C1,b0,e9,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a31,c5,c6,c7],0x10000000000000000000000000000),
([i8,c8,a0,b0,x2,c5,c6,c7],0x10000000000000000000000000000),
([d7,c8,a0,b0,x2,c5,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,b0,x2,c5,c6,c7],0x10180000000000018000001800000000000),
([c8,d3,a0,b0,x2,c5,c6,c7],0x101c000000000001c000000000001c00000),
([c8,a0,b0,c0,a33,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a3x,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a3z,c5,c6,c7],0x10000000000000000000000000000),
([k1,a0,b0,c0,a5W,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,f3,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,Q8,c5,c6,c7],0x10000000000000000000000000000),
([d5,a0,b0,d0,v7,c5,c6,c7],0x100000000000006b06b030000000000000),
([c8,a0,b0,c0,a4Y,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,H3,c5,c6,c7],0x101001cf002000000000000000000102b006f00),
([j1,a0,b0,c0,v7,c5,c6,c7],0x10000000000000000000000000000),
([a0,b0,p8,c0,C3,c5,c6,c7],0x10000000000000000000000000000),
([a0,b0,d0,c0,C3,c5,c6,c7],0x10000000000018d00000000000000000),
([a0,b0,e9,c0,C3,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a49,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4e,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,a7y,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4y,c5,c6,c7],0x100000000000000000000000200000),
([c8,a0,b0,k4,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,o0,c7],0x10000000000000000000000000000),
([k8,a0,b0,c0,a7w,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,i5,c5,n8,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4Z,c5,c6,c7],0x10000000000000000000000000000),
([j8,a0,b0,c0,P1,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4a,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4f,c5,c6,c7],0x10000000000000000000000000000),
([k7,a0,b0,c0,a73,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a4j,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,n7,a8z,c5,c6,c7],0x10000000000000000000000000000),
([k1,a0,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([l5,a0,b0,c0,a8x,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,n7,i5,c5,c6,c7],0x10000000000000000000000000000),
([k8,a0,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,u8,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,u7,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([k7,a0,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([l5,a0,b0,c0,i5,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a5Q,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a5S,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a6K,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a70,c5,c6,c7],0x100000007a0000002900290002b0000000000),
([c8,f9,a0,b0,F9,c5,c6,c7],0x10000000000000000000000000000),
([c8,d3,a0,b0,F9,c5,c6,c7],0x101c000000000001c0000000000000000),
([c8,a0,b0,f7,o9,c5,c6,c7],0x1000000000000000007b00000000000),
([c8,a0,b0,c0,o9,c5,i0,c7],0x100000000000000000200000000000),
([c8,a0,b0,c0,a6L,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a5t,c5,c6,c7],0x1000000000000000006900000000000),
([c8,a0,b0,c0,a6k,c5,c6,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,a5w,c5,c6,c7],0x10000000000000000018800000000000),
([c8,h9,b0,c0,o9,c5,c6,c7],0x10000000000000000018800000000000),
([c8,a0,b0,c0,a4z,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a6r,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a7F,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,a4F,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a7u,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g8,c0,a4A,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,q1,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a7G,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,g8,c0,q1,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,S3,c5,i0,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,i0,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,c5,F2,c7],0x10000000000000000000000000000),
([c8,a0,b0,a8k,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,f2,F1,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,p9,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,S3,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a7T,c5,c6,c7],0x10000000000000000000000000000),
([a8j,a0,b0,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a8m,b0,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([a8l,a0,b0,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([a0,b0,C2,c0,f2,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,R8,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,F6,f3,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,a86,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,c0,f3,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,a8u,c0,f3,c5,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,c0,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([a8t,a0,b0,c0,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([c8,a8w,b0,c0,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([a8v,a0,b0,c0,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([a0,b0,c0,C3,f3,c5,c6,c7],0x1002b00000000000000000000000000),
([j1,c8,a0,b0,c0,c5,c6,x5],0x10000000000000000000000000000),
([d5,c8,a0,b0,c0,c5,c6,x5],0x10000000002e02e00000000002e0000002e00),
([d6,c8,a0,b0,c0,c5,c6,x5],0x10000000000000000000000000000),
([c8,a0,b0,d0,c0,c5,c6,x5],0x10000000000000000000000000000),
([c8,a0,b0,c0,m7,c5,c6,j4],0x106900000000000000006900000000000),
([c8,a0,g0,b0,c0,c5,c6,G3],0x100000000000000000030000003030300),
([c8,a0,b0,d0,c0,c5,c6,G3],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,f5],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,s4],0x10000000000000000000000000000),
([c8,a0,b0,c0,m7,c5,c6,f5],0x10000000000000000000000000000),
([c8,a0,g5,b0,c0,c5,c6,s7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a34,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a35,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a3A,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a3B,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a44,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a45,c6,c7],0x10000000000000000000000000000),
([j2,c8,a0,b0,c0,x6,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,b0,c0,x6,c6,c7],0x10100000280002800280280000101cf02801cf02028000280201da0280),
([e0,c8,a0,b0,c0,x6,c6,c7],0x1010000000000000000100000000000),
([k2,a0,b0,c0,c5,a7k,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,O3,d4,c7],0x1000005e00001001a0000070000001f01f0070007),
([c8,a0,b0,c0,c5,a4K,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o5,i6,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a5s,c6,c7],0x1000000000000000000000001ea00000),
([j9,a0,b0,c0,c5,P2,c6,c7],0x10000000000000000000000000000),
([a0,b0,c0,p9,c5,C4,c6,c7],0x10000000000000000000000000000),
([a0,b0,c0,f2,c5,C4,c6,c7],0x10000000000000000000000000000),
([a0,b0,c0,f3,c5,C4,c6,c7],0x100002b000000000000000000000000),
([c8,a0,b0,c0,c5,a4D,c6,c7],0x1068000000000000000000000000000),
([c8,a0,b0,c0,m9,a7M,c6,c7],0x106806800000000000000000000000000),
([c8,a0,b0,c0,c5,a4I,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a50,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i6,u4,c7],0x10000000000000000000000000000),
([k9,a0,b0,c0,c5,a7J,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,m9,i6,c6,c7],0x106806800000000000000000000000000),
([k0,a0,b0,c0,c5,P3,c6,c7],0x100002b000000000000000000000000),
([c8,a0,b0,c0,c5,a4E,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a4J,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,n4,a8h,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,t9,c5,i6,c6,c7],0x106806800000000000000000000000000),
([l0,a0,b0,c0,c5,a8e,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,n4,i6,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a4L,c6,c7],0x10000000000000000000000000000),
([k2,a0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([l6,a0,b0,c0,c5,a8J,c6,c7],0x10000000000000000000000000000),
([c8,m8,b0,c0,c5,i6,c6,c7],0x106806800000000000000000000000000),
([c8,a0,u3,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([k9,a0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([c8,n0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([l0,a0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([c8,o8,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([l6,a0,b0,c0,c5,i6,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a5T,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a5U,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6d,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6e,c6,c7],0x10000000000000000000000000000),
([c8,f9,a0,b0,c0,G0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,E6,d4,c7],0x1000005e0000001a0000070000001000000),
([c8,a0,b0,c0,c5,a6A,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,o5,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a52,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a72,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6u,c6,c7],0x1078000000000000000000000000000),
([c8,a0,b0,c0,m9,a7N,c6,c7],0x107807800000000000000000000000000),
([c8,a0,b0,c0,c5,a6y,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,i0,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6M,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,a54,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,f4,u4,c7],0x10000000000000000000000000000),
([c8,m8,b0,c0,c5,a7L,c6,c7],0x107807800000000000000000000000000),
([c8,a0,b0,c0,m9,f4,c6,c7],0x107807800000000000000000000000000),
([c8,a0,b0,c0,c5,a5u,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6v,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6z,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,n4,a8i,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,t9,c5,f4,c6,c7],0x107807800000000000000000000000000),
([c8,h9,b0,c0,c5,a5x,c6,c7],0x10000000000000000000000000000),
([c8,n0,b0,c0,c5,a8g,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,n4,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a6B,c6,c7],0x10000000000000000000000000000),
([c8,o8,b0,c0,c5,a8L,c6,c7],0x10000000000000000000000000000),
([k2,a0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,m8,b0,c0,c5,f4,c6,c7],0x107807800000000000000000000000000),
([c8,a0,u3,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([k9,a0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,n0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([l0,a0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,o8,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([l6,a0,b0,c0,c5,f4,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a7g,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a7h,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,a4c,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,p0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a58,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a7A,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a7H,c6,c7],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,p0,c6,c7],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,p0,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,a3I,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,q2,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a8c,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,q2,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,q2,i0,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a5A,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,a7Q,c6,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,q2,c6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,c5,d4,c6,c7],0x100000070010001a018e0000707000001f01f01f070007),
([c8,a0,g8,c0,c5,d4,c6,c7],0x100000070010001a01a0000707000001f01f01f070007),
([c8,a0,b0,a8H,c5,d4,c6,c7],0x100005e00000000000070707000010104d0000),
([c8,a0,a8G,c0,c5,d4,c6,c7],0x1000005e0000000000070707000010104d0000),
([c8,v4,b0,c0,c5,d4,c6,c7],0x100001004d018801000601ac00000000001010101f010601f),
([c8,a8F,b0,c0,c5,d4,c6,c7],0x1000000000000000070700700010100000),
([a8D,a0,b0,c0,c5,d4,c6,c7],0x100000000000000007070000010100000),
([a8E,a0,b0,c0,c5,d4,c6,c7],0x1000000000000000070707000010104d07000),
([a0,r9,b0,c0,c5,d4,c6,c7],0x100001004d0198010001a01ec00001f01f01f0000404000001f),
([c8,a0,b0,c0,x6,d4,c6,c7],0x10000707001cf0100701a01da0070070707000010101070007),
([a0,b0,c0,c5,C4,d4,c6,c7],0x100001f01f00005e000000000000040400000),
([c8,a0,b0,c0,G0,d4,c6,c7],0x1000070700010001a01ed000070700700010100000),
([c8,a0,b0,c0,c5,c6,n6,a8s],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a36,c7],0x10000000000000000000000000000),
([j0,c8,a0,b0,c0,c5,x4,c7],0x10000000000000000000000000000),
([d8,c8,a0,b0,c0,c5,x4,c7],0x10000000000000000000000000000),
([d6,c8,a0,b0,c0,c5,x4,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,c0,c5,x4,c7],0x10000000000000000000000000000),
([c8,a0,b0,m5,c0,c5,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a3C,c7],0x10000000000000000000000000000),
([k1,a0,b0,c0,c5,c6,a5X,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a46,c7],0x10000000000000000000000000000),
([c8,a0,b0,r0,c0,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,H1,c7],0x104d004d000000010001e9060004d000006c104d07d104d010604d),
([k8,a0,b0,c0,c5,c6,a7x,c7],0x10000000000000000000000000000),
([d9,a0,b0,c0,c5,d4,y0,c7],0x101f00010107d069000060000049049000000000100),
([j2,a0,b0,c0,c5,c6,y0,c7],0x100000000000000000000000004d000),
([c8,a0,b0,k4,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a56,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,o0,a76,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a59,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a5a,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,n8,a8B,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,o0,j3,c7],0x10000000000000000000000000000),
([k7,a0,b0,c0,c5,c6,a74,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,n8,j3,c7],0x10000000000000000000000000000),
([l5,a0,b0,c0,c5,c6,a8y,c7],0x10000000000000000000000000000),
([k1,a0,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,n7,c5,c6,j3,c7],0x10000000000000000000000000000),
([k8,a0,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,u8,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,u7,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([k7,a0,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([l5,a0,b0,c0,c5,c6,j3,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,s2],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,f5],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,h8,s6],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a5V,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a6f,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,c6,s1,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,c6,s1,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a5v,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,a5D,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a6P,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,s1,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,c6,a5y,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,c6,s1,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n9,j4],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n9,f5],0x10000000000000000000000000000),
([c8,a0,g0,b0,c0,c5,G2,c7],0x100000000000000000030000003030300),
([c8,a0,d1,b0,c0,c5,G2,c7],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,s3,c7],0x10000000000018900000000000000000),
([c8,a0,g4,b0,c0,c5,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,m5,c0,c5,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,t8,c5,c7,j4],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,c7,a3a],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,c7,f5],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,c7,s4],0x10000000000000000000000000000),
([c8,a0,b0,c0,t8,c5,c7,f5],0x10000000000000000000000000000),
([c8,a0,g4,b0,c0,c5,c7,s7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a7i,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a7v,c7],0x1000000000004a00000000000000000),
([c8,a0,g8,c0,c5,c6,a4B,c7],0x1001a00000000000000000000000000),
([c8,a0,b0,g9,c5,c6,s3,c7],0x10018e00000000000000000000000000),
([c8,a0,g8,c0,c5,c6,s3,c7],0x1006800000000000000000000000000),
([c8,a0,b0,f7,c5,c6,a3J,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,c6,a3M,c7],0x10000000000000000000000000000),
([c8,a0,b0,k4,c5,c6,a5Z,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,r0,c0,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a81,c7],0x100005e000000000000400400000200000),
([c8,a0,b0,g9,c5,c6,a4G,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,c5,c6,a7z,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a5B,c7],0x10000000000000000000000000000),
([c8,a0,b0,k4,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a75,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a7S,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,a5E,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,o0,a77,c7],0x10000000000000000000000000000),
([c8,a0,b0,g9,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,o6,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a87,c7],0x100002b000000000000000000000000),
([c8,a0,b0,c0,c5,i0,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,o0,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,n8,a8C,c7],0x10000000000000000000000000000),
([c8,a0,g8,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,n8,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,n7,c5,c6,a8A,c7],0x10000000000000000000000000000),
([k1,a0,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,n7,c5,c6,f6,c7],0x10000000000000000000000000000),
([k8,a0,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,u8,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,u7,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([k7,a0,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([l5,a0,b0,c0,c5,c6,f6,c7],0x10000000000000000000000000000),
([c8,a0,b0,g6,c0,c6,s5,c7],0x10000000000000000000000000000),
([c8,a0,b0,f7,c5,c6,s5,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a5C,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,a7U,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,a5F,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,i0,s5,c7],0x10000000000000000000000000000),
([c8,h9,b0,c0,c5,c6,s5,c7],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n6,j4],0x10000000000000000000000000000),
([c8,a0,b0,c0,t7,c6,c7,j4],0x10000000000000000000000000000),
([k5,a0,b0,c0,c5,c6,c7,a6h],0x100690000000000000000690000000000),
([k3,a0,b0,c0,c5,c6,c7,a83],0x10000000000000000000000000000),
([k6,a0,b0,c0,c5,c6,c7,a6O],0x10000000000000000000000000000),
([c8,a0,m6,c0,c5,c6,c7,j4],0x100690000000000000000690000000000),
([l4,a0,b0,c0,c5,c6,c7,a8o],0x10000000000000000000000000000),
([c8,a0,l7,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([c8,a0,b0,u6,c5,c6,c7,j4],0x10000000000000000000000000000),
([c8,a0,n5,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([k5,a0,b0,c0,c5,c6,c7,j4],0x100690000000000000000690000000000),
([k3,a0,b0,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([c8,u5,b0,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([k6,a0,b0,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([l4,a0,b0,c0,c5,c6,c7,j4],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,c6,c7,s2],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,c6,c7,a55],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,c6,c7,s2],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,c6,c7,s2],0x10000000000000000000000000000),
([c8,a0,b0,c0,c5,c6,n6,f5],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,b0,c0,t7,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,c6,c7,a4d],0x10000000000000000000000000000),
([c8,a0,m6,c0,c5,c6,c7,a6j],0x10000000000000000000000000000),
([c8,a0,g8,c0,c5,c6,c7,a4C],0x10000000000000000000000000000),
([c8,a0,l7,c0,c5,c6,c7,a85],0x10000000000000000000000000000),
([c8,a0,b0,g9,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,m6,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,n5,c0,c5,c6,c7,a8q],0x10000000000000000000000000000),
([c8,a0,g8,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,l7,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,b0,u6,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,n5,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([k5,a0,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([k3,a0,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,u5,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([k6,a0,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([l4,a0,b0,c0,c5,c6,c7,f5],0x10000000000000000000000000000),
([c8,a0,b0,c0,g7,c6,c7,a4i],0x1000002b00000000000000000000000),
([c8,a0,b0,c0,g7,c6,c7,s6],0x10000000000000000000000000000),
([c8,a0,b0,g9,c5,c6,c7,a4H],0x10000000000000000000000000000),
([c8,a0,b0,g9,c5,c6,c7,s4],0x10000000000000000000000000000),
([c8,a0,g8,c0,c5,c6,c7,s4],0x10000000000000000000000000000),
([c8,a0,f8,c0,c5,c6,c7,s6],0x10000000000000000000000000000),
([c8,h7,b0,c0,c5,c6,c7,s6],0x1000002b00000000000000000000000),
([c8,a0,b0,g9,c5,c6,c7,s7],0x10000000000000000000000000000),
([c8,a0,g8,c0,c5,c6,c7,s7],0x10000000000000000000000000000),
([d9,e0,c8,d3,a0,b0,c0,c5,c6],0x100000005a00000000000000000000000000000),
([e0,c8,d2,d3,a0,b0,c0,c5,c6],0x100000000000000000000003b00000000000000),
([d9,c8,d3,a0,e4,b0,c0,c5,c6],0x1000000000005a0000000000000005d01af000000000),
([e0,c8,d3,a0,b0,e5,c0,c5,c6],0x1000000000005a0000000000000019f00000000000),
([d7,e0,c8,a0,b0,c0,c5,d4,c6],0x1000000000004f0000000000000000000000000),
([e0,c8,e3,a0,b0,c0,c5,d4,c6],0x1000000000004f000000000000000003f00000000),
([e0,c8,d2,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000004b000000000),
([d7,c8,d3,a0,b0,c0,c5,d4,c6],0x1000000000000000000000049000007000000000),
([d8,c8,d3,a0,b0,c0,c5,d4,c6],0x100000000000000000000001be000001ad001c00000700),
([d5,c8,d3,a0,b0,c0,c5,d4,c6],0x10000000000000000000000000003c001a90000000),
([d6,c8,d3,a0,b0,c0,c5,d4,c6],0x10000000000000000000000490000000000006d00),
([d9,c8,d3,a0,b0,c0,c5,d4,c6],0x100000000000000000000001c000003c000000000),
([e0,c8,d3,a0,b0,c0,c5,d4,c6],0x100000000000000000000000000001f00000001f0),
([c8,d3,a0,x8,b0,c0,c5,d4,c6],0x10000000000007000000000000000000000003c058),
([d7,c8,a0,e4,b0,c0,c5,d4,c6],0x100000000000000004f0000001b8000003f000000000),
([c8,d3,a0,b0,c0,c5,d4,c6,y0],0x100000000000000000000001c0000000049000000),
([d9,e0,c8,d2,a0,b0,c0,c5,c7],0x100000005a00000000000000000000000000000),
([d9,c8,d2,d3,a0,b0,c0,c5,c7],0x100000000000000000000003b00000000000000),
([d9,c8,d2,a0,e4,b0,c0,c5,c7],0x1000000000005a0000000000000003b0000000000),
([e0,c8,d2,a0,b0,e5,c0,c5,c7],0x1000000000005a000000000000003b004b000000000),
([d5,d6,c8,a0,d1,b0,c0,c6,c7],0x1000000590003000000000000000000000000000),
([d5,c8,e3,a0,d1,b0,c0,c6,c7],0x100000059000300000000000000001ba0005c00000000),
([d6,c8,a0,c9,d1,b0,c0,c6,c7],0x100000000000000030000000003a000000000000),
([d8,d6,c8,a0,b0,d0,c0,c6,c7],0x10000000006e0300000000000000000000000000),
([d8,c8,e3,a0,b0,d0,c0,c6,c7],0x10000000006e03000000000000001bb00004c00000000),
([d6,c8,a0,c9,b0,d0,c0,c6,c7],0x10000000000000030000000000003901000000000),
([d7,c8,a0,d1,b0,d0,c0,c6,c7],0x10000000000000000000000006a005f0000000000),
([d8,c8,a0,d1,b0,d0,c0,c6,c7],0x10000000000000000000000006a000000000000),
([d5,c8,a0,d1,b0,d0,c0,c6,c7],0x1000000000000000000000000005f00000001000),
([d6,c8,a0,d1,b0,d0,c0,c6,c7],0x10000000000000030000000000000000000000),
([d9,c8,a0,d1,b0,d0,c0,c6,c7],0x1000000000000000000000000005f000001ab001000),
([e0,c8,a0,d1,b0,d0,c0,c6,c7],0x10000000000000000000000006a00000000019d000),
([d6,c8,a0,e4,b0,d0,c0,c6,c7],0x10000000006e03000000000000000004c000000000),
([c8,a0,d1,b0,x9,d0,c0,c6,c7],0x100000000000000000000000000000000004e00),
([d6,c8,a0,d1,b0,e5,c0,c6,c7],0x10000000005900002a00000000000019e00000000000),
([c8,a0,d1,b0,d0,c0,v7,c6,c7],0x1000000000000000000000000000000006b0000),
([d5,d6,c8,a0,c9,b0,c5,c6,c7],0x1000000590003000000000000000000000000000),
([d5,c8,e3,a0,c9,b0,c5,c6,c7],0x100000059000300000000000000000003a00000000),
([d5,c8,a0,c9,d1,b0,c5,c6,c7],0x100000000000000030000000003a000000000000),
([d8,d5,c8,a0,b0,d0,c5,c6,c7],0x10000000005f0300000000000000000000000000),
([d7,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000000000000000039000006e00000),
([d8,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000000000000004c000000000000),
([d5,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000030000000000000000000000),
([d6,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000000000000001b00390000000000),
([d9,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000000000000001cc001bf000001b00000),
([e0,c8,a0,c9,b0,d0,c5,c6,c7],0x10000000000000000000000004c00000000019c000),
([d5,c8,a0,d1,b0,d0,c5,c6,c7],0x10000000000000030000000000004e0000000000),
([d5,c8,a0,e4,b0,d0,c5,c6,c7],0x10000000006a03000000000000000006b000000000),
([c8,a0,c9,b0,v5,d0,c5,c6,c7],0x1000000000000000000000000000000000039010),
([d7,d9,c8,a0,b0,c0,c5,d4,c7],0x1000000000006d0000000000000000000000000),
([d9,c8,e3,a0,b0,c0,c5,d4,c7],0x1000000000006d000000000000000004900000000),
([d7,c8,d2,a0,b0,c0,c5,d4,c7],0x100000000000000000000003f000007000000000),
([d8,c8,d2,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000004f0019b0000000),
([d5,c8,d2,a0,b0,c0,c5,d4,c7],0x100000000000000000000001c9000001ae001d00000700),
([d6,c8,d2,a0,b0,c0,c5,d4,c7],0x100000000000000000000003f0000000000004f00),
([d9,c8,d2,a0,b0,c0,c5,d4,c7],0x100000000000000000000000000001f00000001f0),
([e0,c8,d2,a0,b0,c0,c5,d4,c7],0x100000000000000000000001d000004b000000000),
([d9,c8,d3,a0,b0,c0,c5,d4,c7],0x10000000000000000000000000003c000000000),
([c8,d2,a0,x7,b0,c0,c5,d4,c7],0x10000000000007000000000000000000000004b0),
([d8,d6,c8,a0,c9,c0,c5,c6,c7],0x10000006e0003000000000000000000000000000),
([d8,c8,e3,a0,c9,c0,c5,c6,c7],0x10000006e000300000000000000000003900000000),
([d6,c8,a0,c9,b0,e5,c5,c6,c7],0x10000000005900002a0000000000003a01bc0000000000),
([d8,d5,c8,a0,d1,c0,c5,c6,c7],0x10000005f0000300000000000000000000000000),
([d7,c8,a0,c9,d1,c0,c5,c6,c7],0x100000000000000000000000003a0000005900000),
([d8,c8,a0,c9,d1,c0,c5,c6,c7],0x10000000000000003000000000000000000000),
([d5,c8,a0,c9,d1,c0,c5,c6,c7],0x10000000000000000000000005c000000000000),
([d6,c8,a0,c9,d1,c0,c5,c6,c7],0x10000000000000000000000001b03a00000000000),
([d9,c8,a0,c9,d1,c0,c5,c6,c7],0x100000000000000000000000059000000001aa0000),
([e0,c8,a0,c9,d1,c0,c5,c6,c7],0x10000000000000000000000001ce01ca0000001b00000),
([d7,e0,c8,d2,b0,c0,c5,c6,c7],0x104f00000000000000000000000000000000000),
([d8,d5,d6,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,d9,c8,d3,b0,c0,c5,c6,c7],0x106d00000000000000000000000000000000000),
([d7,d9,e0,a0,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([e0,c8,e3,d2,b0,c0,c5,c6,c7],0x104f00000000000000000000001d8000004b00000000),
([d8,d5,e3,a0,b0,c0,c5,c6,c7],0x10000001bb0001ba000000000000000000000000000),
([d9,c8,e3,d3,b0,c0,c5,c6,c7],0x106d0000000000000000000005d0000003c00000000),
([d9,e0,e3,a0,b0,c0,c5,c6,c7],0x1000000000005d01d8000000000000000000000000),
([d7,c8,d2,d3,b0,c0,c5,c6,c7],0x1000000000000000000000000000000000000),
([d7,e0,d2,a0,b0,c0,c5,c6,c7],0x103f00000000000000000000000000000000000),
([d8,c8,d2,d3,b0,c0,c5,c6,c7],0x1000000000000000000000003b0000005a0000000),
([d5,c8,d2,d3,b0,c0,c5,c6,c7],0x100000000000000000000005a0000000201a8000000),
([d6,c8,d2,d3,b0,c0,c5,c6,c7],0x100000000000000000000001cd01cb0000001d01c000000),
([d9,c8,d2,d3,b0,c0,c5,c6,c7],0x100000000000000000000005d01c00000020000000),
([e0,c8,d2,d3,b0,c0,c5,c6,c7],0x100000000000000000000001d03b0000000000000),
([l9,c8,d2,a0,b0,c0,c5,c6,c7],0x1019b00000000005a0000000000003b0000199000000000),
([d5,e0,d2,a0,b0,c0,c5,c6,c7],0x101c900000000005a00000000000000000003b000000),
([d6,e0,d2,a0,b0,c0,c5,c6,c7],0x103f00000000001cd0000000000000000006c000004b00),
([d9,e0,d2,a0,b0,c0,c5,c6,c7],0x1000000000005d0000000000000000000000000),
([d7,d9,d3,a0,b0,c0,c5,c6,c7],0x104900000000000000000000000000000000000),
([d8,d9,d3,a0,b0,c0,c5,c6,c7],0x101be000000000003b000000000000000005d0000000),
([m0,c8,d3,a0,b0,c0,c5,c6,c7],0x101a9000000000001a8000000000019f000003c000000000),
([d6,d9,d3,a0,b0,c0,c5,c6,c7],0x1049000000000001cb0000000000000000007d00003c00),
([d9,e0,d3,a0,b0,c0,c5,c6,c7],0x10000000000003b000000000000000000000000),
([c8,d3,a0,v0,b0,c0,c5,c6,c7],0x100000000000400000000007e000000005d0000003c058),
([c8,d2,a0,u9,b0,c0,c5,c6,c7],0x10000000000004000000000580000000003b000004b0),
([c8,d2,d3,x7,b0,c0,c5,c6,c7],0x10000000000000000000001c0000000003b000000),
([c8,d2,d3,x8,b0,c0,c5,c6,c7],0x10000000000000000000000000001d005d000000580),
([d6,c8,a0,c9,e4,c0,c5,c6,c7],0x10000006e000000030000000000001c80390000000000),
([d8,d6,a0,c9,b0,c0,c5,c6,c7],0x10000004c00000002a00000000000000000000000),
([d5,d6,a0,c9,b0,c0,c5,c6,c7],0x10000000005c0000300000000000000000000000),
([l8,c8,a0,c9,b0,c0,c5,c6,c7],0x10000006e00059000030000000000003a0390000000000),
([d6,d9,a0,c9,b0,c0,c5,c6,c7],0x10000001cc0005900002a0000000000003a00000000000),
([d6,e0,a0,c9,b0,c0,c5,c6,c7],0x10000004c0001ce00003000000000002b00390000000000),
([d5,c8,a0,d1,e4,c0,c5,c6,c7],0x10000006a00000000300000000005c004e0000000000),
([d7,d5,a0,d1,b0,c0,c5,c6,c7],0x10000006a00003a00003000000000000000005c00000),
([d8,d5,a0,d1,b0,c0,c5,c6,c7],0x10000006a000000002a0000000000000000000000),
([d5,d6,a0,d1,b0,c0,c5,c6,c7],0x100000000003a000030000000000000000000000),
([m0,c8,a0,d1,b0,c0,c5,c6,c7],0x10000001ab00001aa00002a000000000019e004e0000000000),
([d5,e0,a0,d1,b0,c0,c5,c6,c7],0x10000006a00001ca000030000000000004e0000000000),
([d7,c8,d2,e4,b0,c0,c5,c6,c7],0x104f00000000000000000000000000199000000000),
([d5,d6,a0,e4,b0,c0,c5,c6,c7],0x10000000005c01c800000000000000000000000000),
([d7,d9,a0,e4,b0,c0,c5,c6,c7],0x101b80000000000000001af00000000000000000000),
([d7,c8,a0,b0,e5,c0,c5,d4,c7],0x100000000000000006d0000001b90000490000000000),
([c8,a0,d1,b0,v2,c0,c5,c6,c7],0x100000000000000029000030000000000005c0004e00),
([c8,a0,c9,b0,v1,c0,c5,c6,c7],0x10000000000000000003000000000000003a0039010),
([c8,a0,c9,d1,v5,c0,c5,c6,c7],0x1000000000000000000000000000000003a00010),
([c8,a0,c9,d1,x9,c0,c5,c6,c7],0x1000000000000000000001b000000000005c00000),
([d8,c8,a0,b0,d0,e5,c5,c6,c7],0x100000000000005f002a0000000001bd06b00000000000),
([d8,c8,a0,c9,d0,c0,c5,c6,c7],0x1000000000000000300000000039000000000000),
([d8,c8,a0,d1,d0,c0,c5,c6,c7],0x1000000000000000300000000004e00000000000),
([d7,d8,a0,b0,d0,c0,c5,c6,c7],0x100000000000005f0390300000000000000004c00000),
([d8,d5,a0,b0,d0,c0,c5,c6,c7],0x100000000000005f003000000000000000000000),
([d8,d6,a0,b0,d0,c0,c5,c6,c7],0x1000000000000003903000000000000000000000),
([d8,d9,a0,b0,d0,c0,c5,c6,c7],0x100000000000005f01bf02a00000000006b00000000000),
([l9,c8,a0,b0,d0,c0,c5,c6,c7],0x1000000000000019d019c030000000004c06b00000000000),
([c8,a0,v3,b0,d0,c0,c5,c6,c7],0x100000000000000030000290000000000004c06b0000),
([d8,c8,a0,d1,e5,c0,c5,c6,c7],0x10000005f000000002a0000000000004e0000000000),
([d8,d6,a0,b0,e5,c0,c5,c6,c7],0x10000001bd000000001bc0000000000000000000000),
([d7,c8,d3,b0,e5,c0,c5,c6,c7],0x106d00000000000000000000000003c0000000000),
([d7,e0,a0,b0,e5,c0,c5,c6,c7],0x101b900000000000000004b0000000000000000000),
([c8,a0,c9,b0,d0,v7,c5,c6,c7],0x100000000000000000001b0000000000004c00000),
([d7,d8,a0,b0,c0,c5,d4,c6,c7],0x100000000000000001ad04f000003f00000000000000),
([d7,d5,a0,b0,c0,c5,d4,c6,c7],0x100000000000000003c01ae00000049000007900000000),
([d7,c8,d2,b0,c0,c5,d4,c6,c7],0x100000000000000000000004b002000000000000),
([d7,d9,a0,b0,c0,c5,d4,c6,c7],0x100000000000000003c00000000000000000000),
([l8,c8,a0,b0,c0,c5,d4,c6,c7],0x100000000000000006d04f000003f04900000000100000),
([d7,c8,d3,b0,c0,c5,d4,c6,c7],0x1000000000000000000000003c0000000000000),
([d7,e0,a0,b0,c0,c5,d4,c6,c7],0x1000000000000000004b0000000000000000000),
([c8,v4,a0,b0,c0,c5,d4,c6,c7],0x100000000000000000000005807e0000003f049000001f01f),
([c8,d2,a0,b0,c0,c5,d4,y0,c7],0x1000000000000000000000001d0000003f0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D7 : List StD := ([
([d9,e0,d2,d3,b0,c0,c5],0x100000000000003b00003b0000),
([j2,c8,d2,d3,b0,c0,c5],0x1000000000000000000000),
([d9,e0,f9,a0,b0,c0,c5],0x1000000000000000000000),
([e0,d3,a0,v0,b0,c0,c5],0x100000000005d00000000000),
([d9,d2,a0,u9,b0,c0,c5],0x100000000003b00000000000),
([c8,d2,d3,A3,b0,c0,c5],0x1000000000000000000000),
([c8,a0,g4,b0,a8P,c0,c5],0x1000000000000000000000),
([c8,a0,b0,m5,a9H,c0,c5],0x1000000000000000000000),
([c8,d2,d3,b0,A5,c0,c5],0x1000000000000000000000),
([c8,a0,g5,b0,c0,a8T,c5],0x1000000000000000000000),
([c8,a0,b0,c0,m7,a9L,c5],0x10000000000002000000000),
([c8,e3,d3,d1,e4,c0,c6],0x10000030000000000000000),
([c8,e3,d3,b0,d0,e9,c6],0x10000000002b000000000000),
([c8,e3,d2,d1,e8,c0,c7],0x1000000000000000000000),
([c8,e3,d2,b0,d0,e5,c7],0x10000002c000000000000000),
([c8,a0,g4,b0,a8O,c0,c7],0x1000000018900000000000000),
([c8,a0,b0,t0,c0,g7,c6],0x1000000000000000000000),
([c8,a0,b0,m5,c0,g7,c7],0x1000000000000000000000),
([c8,a0,b0,g6,c0,m7,c6],0x10000000000018a0000000000),
([c8,a0,b0,g6,c0,t8,c7],0x1000000000000000000000),
([c8,a0,g5,b0,c0,a8S,c6],0x1000000000000000000000),
([c8,a0,g5,b0,c0,o5,c6],0x1000000000000000000000),
([c8,e7,d3,c9,e4,c5,c6],0x1000000000000000000000),
([c8,a0,b0,f7,a8Z,c5,c6],0x10000000000020000000000),
([c8,a0,d1,e4,c0,f2,d4],0x10000000000000000000600),
([c8,a0,g5,b0,c0,m9,c6],0x100000001a00000000000000),
([c8,a0,c9,e4,e5,c5,d4],0x1000000000002d00000001901900),
([d7,e0,d2,b0,c0,c5,d4],0x1000000000000003f0004b0000),
([i8,c8,d2,b0,c0,c5,d4],0x1000000000000000000000),
([d7,d9,d3,b0,c0,c5,d4],0x100000000000003c00003c0000),
([i8,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([i7,c8,d3,b0,c0,c5,d4],0x1000000000000000000000),
([i7,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([l9,d9,a0,b0,c0,c5,d4],0x100000601900000001900000000),
([m0,e0,a0,b0,c0,c5,d4],0x100010001900000000190000000),
([k0,d9,a0,b0,c0,c5,d4],0x1000000000000000000000),
([j9,e0,a0,b0,c0,c5,d4],0x1000000000000000000000),
([c8,z4,d2,b0,c0,c5,d4],0x1000000000000000000000),
([c8,z6,d3,b0,c0,c5,d4],0x1000000000000000000000),
([c8,z9,d2,b0,c0,c5,d4],0x1000000000000000000000),
([c8,z8,d3,b0,c0,c5,d4],0x1000000000000000000000),
([c8,a0,g5,a8R,c0,c5,c6],0x1000000000000000000000),
([c8,a0,g5,b0,c0,c5,u4],0x1000000000000000000000),
([c8,a0,g5,b0,t9,c5,c6],0x10000000100000000000000),
([d7,l9,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,j8,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,e0,f9,b0,c0,c5,c6],0x1000000000000000000000),
([j6,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([d7,j2,d3,b0,c0,c5,c6],0x1000000000000000000000),
([l8,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([i7,e0,d3,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,a8V,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,g5,b0,c0,n4,c6],0x1000000000000000000000),
([k2,a0,a9R,b0,c0,c5,c6],0x1000000000000000000000),
([d7,d2,u9,b0,c0,c5,c6],0x100000004b00000000000000),
([i7,a0,u9,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,a8U,b0,c0,c5,c6],0x1000000000000000000000),
([c8,m8,a9W,b0,c0,c5,c6],0x100000001a00000000000000),
([k9,a0,a9U,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,g5,u3,c0,c5,c6],0x1000000000000000000000),
([k2,a0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([c8,m8,g5,b0,c0,c5,c6],0x100000001a00000000000000),
([k9,a0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([c8,n0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([l0,a0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([c8,o8,g5,b0,c0,c5,c6],0x1000000000000000000000),
([l6,a0,g5,b0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,d0,e5,f3,d4],0x1000000000000000000000),
([c8,a0,f8,a98,c0,c5,c6],0x1000000000000000000000),
([c8,a0,f8,t0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,a9n,c0,c5,c6],0x1000000000000000000000),
([c8,h7,b0,a9q,c0,c5,c6],0x1000000000000000000000),
([c8,h7,b0,t0,c0,c5,c6],0x1000000000000000000000),
([c8,a0,b0,f7,m7,c5,c6],0x1000000000007b0000000000),
([c8,a0,b0,c0,m7,c5,i0],0x10000000000020000000000),
([c8,h9,b0,c0,m7,c5,c6],0x1000000000001880000000000),
([c8,a0,g4,b0,c0,o5,c7],0x1000000000000000000000),
([e0,v4,b0,c0,c5,d4,c6],0x10006c010001ac00003f00000000060),
([c8,a0,b0,m5,c0,c5,h8],0x1000000000000000000000),
([k1,a0,b0,c0,c5,c6,a9F],0x1000000000000000000000),
([c8,a0,b0,r0,c0,c6,h8],0x1000000000000000000000),
([k8,a0,b0,c0,c5,c6,a9T],0x1000000000000000000000),
([c8,a0,b0,k4,c5,c6,h8],0x1000000000000000000000),
([c8,a0,b0,o6,c5,c6,h8],0x1000000000000000000000),
([c8,a0,b0,c0,c5,o0,h8],0x1000000000000000000000),
([c8,a0,b0,c0,c5,n8,h8],0x1000000000000000000000),
([c8,a0,b0,a9u,c5,c6,h8],0x1000000000000000000000),
([k1,a0,b0,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a0,a9t,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a0,b0,n7,c5,c6,h8],0x1000000000000000000000),
([k8,a0,b0,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a9s,b0,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a0,u8,c0,c5,c6,h8],0x1000000000000000000000),
([c8,u7,b0,c0,c5,c6,h8],0x1000000000000000000000),
([k7,a0,b0,c0,c5,c6,h8],0x1000000000000000000000),
([l5,a0,b0,c0,c5,c6,h8],0x1000000000000000000000),
([c8,a0,b0,g6,c0,c6,n9],0x1000000000000000000000),
([c8,a0,b0,f7,c5,c6,n9],0x1000000000000000000000),
([c8,a0,b0,c0,c5,i0,n9],0x1000000000000000000000),
([c8,h9,b0,c0,c5,c6,n9],0x1000000000000000000000),
([c8,a0,g4,b0,c0,c5,u2],0x1000000000000000000000),
([c8,a0,g4,b0,a8N,c5,c7],0x1000000018900000000000000),
([c8,a0,b0,f7,a8Y,c5,c7],0x1000000000000000000000),
([c8,a0,g4,b0,c0,m9,c7],0x1000000018900000000000000),
([c8,e6,d2,c9,e5,c5,c7],0x1000000000000000000000),
([c8,a0,g4,b0,t9,c5,c7],0x1000000018900000000000000),
([d7,j7,d2,b0,c0,c5,c7],0x1000000000000000000000),
([d7,m0,d2,b0,c0,c5,c7],0x10000002000000000000000),
([j5,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([l8,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([d7,d9,f9,b0,c0,c5,c7],0x1000000000000000000000),
([d7,j2,d2,b0,c0,c5,c7],0x1000000000000000000000),
([i8,d9,d2,b0,c0,c5,c7],0x1000000000000000000000),
([c8,a0,a94,b0,c0,c5,c7],0x100000000000000000000079),
([c8,a0,g4,b0,c0,n4,c7],0x1000000000000000000000),
([k2,a0,a9Q,b0,c0,c5,c7],0x1000000000000000000000),
([d7,d3,v0,b0,c0,c5,c7],0x100000003c00000000000000),
([i8,a0,v0,b0,c0,c5,c7],0x1000000018f0000000018f000000),
([c8,a0,g4,u3,c0,c5,c7],0x1000000000000000000000),
([k2,a0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([c8,m8,g4,b0,c0,c5,c7],0x1000000018900000000000000),
([c8,a0,a8Q,b0,c0,c5,c7],0x1000000000000000000000),
([c8,n0,b02,b0,c0,c5,c7],0x1000000000000000000000),
([l0,a0,b00,b0,c0,c5,c7],0x1000000000000000000000),
([k9,a0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([c8,n0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([l0,a0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([c8,o8,g4,b0,c0,c5,c7],0x1000000000000000000000),
([l6,a0,g4,b0,c0,c5,c7],0x1000000000000000000000),
([c8,a0,f8,a97,c0,c5,c7],0x1000000000000000000000),
([c8,a0,f8,m5,c0,c5,c7],0x1000000000000000000000),
([c8,h7,b0,m5,c0,c5,c7],0x1000000000000000000000),
([c8,a0,b0,f7,t8,c5,c7],0x1000000000000000000000),
([c8,a0,b0,c0,a9w,c5,c7],0x1000000000000000000000),
([c8,h9,b0,c0,a9z,c5,c7],0x1000000000000000000000),
([c8,h9,b0,c0,t8,c5,c7],0x1000000000000000000000),
([c8,a0,g8,c0,c5,c6,a9g],0x1000000000000000000000),
([c8,a0,b0,g9,c5,c6,u2],0x1000000000000000000000),
([c8,a0,g8,c0,c5,c6,u2],0x1000000000000000000000),
([c8,a0,b0,g6,c0,c6,a93],0x1000000000000000000000),
([d5,d6,a0,c9,d1,c6,c7],0x10000000000000003a003a0000),
([j1,c8,a0,c9,d1,c6,c7],0x1000000000000000000000),
([c8,z5,a0,c9,d1,c6,c7],0x1000000000000000000000),
([d5,d6,a0,g0,b0,c6,c7],0x1003003030000030000303002a00300),
([d6,a0,d1,b0,v2,c6,c7],0x10000005c0003000000000000),
([d5,a0,c9,b0,v1,c6,c7],0x10000018a03a00030000000020000),
([c8,a0,b0,g6,c0,c6,n6],0x1000000000000000000000),
([c8,a0,b0,k4,a9G,c6,c7],0x1000000000000000000000),
([c8,a0,b0,f7,a8X,c6,c7],0x1000000000000000000000),
([d8,d6,a0,c9,d0,c6,c7],0x10000000000000003903900000),
([j0,c8,a0,c9,d0,c6,c7],0x1000000000000000000000),
([c8,z3,a0,c9,d0,c6,c7],0x1000000000000000000000),
([c8,a0,c9,d1,A4,c6,c7],0x1000000000000000000000),
([d8,d5,a0,d1,d0,c6,c7],0x10000000000005f00006a00000),
([i9,c8,a0,d1,d0,c6,c7],0x1000000000000000000000),
([c8,a0,A0,d1,d0,c6,c7],0x1000000000000000000000),
([c8,a0,c9,A2,d0,c6,c7],0x1000000000000000000000),
([c8,a0,A1,d1,d0,c6,c7],0x1000000000000000000000),
([l8,d5,a0,b0,d0,c6,c7],0x10000003000000000000000),
([j0,d5,a0,b0,d0,c6,c7],0x1000000000000000000000),
([i9,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([m0,d6,a0,b0,d0,c6,c7],0x101000002a000000000000000),
([d5,k0,a0,b0,d0,c6,c7],0x1000000000000000000000),
([j8,d6,a0,b0,d0,c6,c7],0x1000000000000000000000),
([d8,d6,a0,g0,c0,c6,c7],0x10002a0303000003000030303000300),
([l8,d8,a0,d1,c0,c6,c7],0x10000003000000000000000),
([d8,j1,a0,d1,c0,c6,c7],0x1000000000000000000000),
([i9,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([d8,j9,a0,d1,c0,c6,c7],0x1000000000000000000000),
([j7,d6,a0,d1,c0,c6,c7],0x1000000000000000000000),
([l9,d6,a0,d1,c0,c6,c7],0x106000003000000000000000),
([c8,a0,b0,a8M,c0,c6,c7],0x1000000000000000000000),
([d8,a0,c9,v1,c0,c6,c7],0x10002000390000300000000000),
([i9,a0,b0,v1,c0,c6,c7],0x10000001004a00100000000000),
([c8,a0,b0,a8W,c0,c6,c7],0x1000000000000000000000),
([c8,a0,m6,a9K,c0,c6,c7],0x100000000000018a000000000),
([k5,a0,b0,a9I,c0,c6,c7],0x100000000000018a000000000),
([c8,a0,b0,g6,a92,c6,c7],0x1000000000000000000000),
([c8,a0,b0,g6,u6,c6,c7],0x1000000000000000000000),
([c8,a0,m6,g6,c0,c6,c7],0x100000000000018a000000000),
([k6,a0,b0,a9N,c0,c6,c7],0x1000000000000000000000),
([c8,a0,l7,g6,c0,c6,c7],0x1000000000000000000000),
([c8,a0,n5,g6,c0,c6,c7],0x1000000000000000000000),
([k5,a0,b0,g6,c0,c6,c7],0x100000000000018a000000000),
([c8,a91,b0,g6,c0,c6,c7],0x1000000000000000000000),
([k3,a0,b0,g6,c0,c6,c7],0x1000000000000000000000),
([c8,u5,b0,g6,c0,c6,c7],0x1000000000000000000000),
([k6,a0,b0,g6,c0,c6,c7],0x1000000000000000000000),
([l4,a0,b0,g6,c0,c6,c7],0x1000000000000000000000),
([c8,a0,b0,a95,c0,c6,c7],0x1000000000000000000000),
([c8,a0,f8,a96,c0,c6,c7],0x1000000000000000000000),
([c8,a0,f8,r0,c0,c6,c7],0x1000000000000000000000),
([c8,h7,b0,a9p,c0,c6,c7],0x1000000000000000000000),
([c8,h7,b0,r0,c0,c6,c7],0x1000000000000000000000),
([d6,a0,v3,d0,c0,c6,c7],0x10000000004c0300000000000),
([c8,a0,b0,f7,c5,c6,n6],0x1000000000000000000000),
([c8,a0,b0,c0,c5,i0,n6],0x1000000000000000000000),
([c8,b07,b0,c0,c5,c6,n6],0x1000000000000000000000),
([c8,h9,b0,c0,c5,c6,n6],0x1000000000000000000000),
([k1,a0,b0,c0,a9E,c6,c7],0x1000000000000000000000),
([c8,a0,b0,k4,g7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,o6,g7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,g7,o0,c7],0x1000000000000000000000),
([c8,a0,b0,c0,g7,a9c,c7],0x1000000000000000000000),
([c8,a0,b0,c0,g7,n8,c7],0x1000000000000000000000),
([k7,a0,b0,c0,a9P,c6,c7],0x1000000000000000000000),
([k1,a0,b0,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,n7,g7,c6,c7],0x1000000000000000000000),
([k8,a0,b0,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a0,a9b,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a0,u8,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a9a,b0,c0,g7,c6,c7],0x1000000000000000000000),
([c8,u7,b0,c0,g7,c6,c7],0x1000000000000000000000),
([k7,a0,b0,c0,g7,c6,c7],0x1000000000000000000000),
([l5,a0,b0,c0,g7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,f7,t7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,c0,t7,i0,c7],0x1000000000000000000000),
([c8,h9,b0,c0,a9y,c6,c7],0x1000000000000000000000),
([c8,h9,b0,c0,t7,c6,c7],0x1000000000000000000000),
([c8,a0,b0,g9,o5,c6,c7],0x1000000000000000000000),
([c8,a0,g8,c0,o5,c6,c7],0x1000000000000000000000),
([d8,d5,a0,g0,c5,c6,c7],0x100003030000303002a003003000300),
([j6,d8,a0,c9,c5,c6,c7],0x1000000000000000000000),
([d8,j1,a0,c9,c5,c6,c7],0x1000000000000000000000),
([j5,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([d8,m0,a0,c9,c5,c6,c7],0x1019000002a0020000004a001900000),
([j0,d5,a0,c9,c5,c6,c7],0x1000000000000000000000),
([l9,d5,a0,c9,c5,c6,c7],0x101900000300000019000000000),
([d8,a0,d1,v2,c5,c6,c7],0x10000004e0000300000000000),
([c8,a0,b0,a9m,c5,c6,c7],0x101000000000000000100004a0),
([j0,a0,b0,v2,c5,c6,c7],0x1000000000000000000000),
([c8,a0,m6,f7,c5,c6,c7],0x10000000000007b000000000),
([k6,a0,b0,a9M,c5,c6,c7],0x1000000000000000000000),
([c8,a0,l7,f7,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,a90,c5,c6,c7],0x1000000000000000000000),
([c8,a0,n5,b06,c5,c6,c7],0x1000000000000000000000),
([l4,a0,b0,b04,c5,c6,c7],0x1000000000000000000000),
([c8,a0,n5,f7,c5,c6,c7],0x1000000000000000000000),
([k5,a0,b0,f7,c5,c6,c7],0x10000000000007b000000000),
([k3,a0,b0,f7,c5,c6,c7],0x1000000000000000000000),
([c8,u5,b0,f7,c5,c6,c7],0x1000000000000000000000),
([k6,a0,b0,f7,c5,c6,c7],0x1000000000000000000000),
([l4,a0,b0,f7,c5,c6,c7],0x1000000000000000000000),
([c8,a0,f8,k4,c5,c6,c7],0x1000000000000000000000),
([c8,h7,b0,a9o,c5,c6,c7],0x1000000000000000000000),
([c8,h7,b0,k4,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0,a9X,m9,c6,c7],0x1018e00000000000000000000),
([c8,a0,b0,g9,m9,c6,c7],0x1018e00000000000000000000),
([d5,a0,v3,d0,c5,c6,c7],0x10000000006b0300000000000),
([c8,a0,g8,c0,m9,c6,c7],0x106800000000000000000000),
([c8,a0,b0,g9,c5,a9l,c7],0x1000000000000000000000),
([c8,a0,b0,g9,c5,u4,c7],0x1000000000000000000000),
([c8,a0,b0,a9i,c5,c6,c7],0x1018e00000000000000000000),
([c8,a0,b0,g9,n4,c6,c7],0x1000000000000000000000),
([k9,a0,b0,a9V,c5,c6,c7],0x1000000000000000000000),
([k2,a0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,m8,b0,g9,c5,c6,c7],0x1018e00000000000000000000),
([c8,a0,a9k,g9,c5,c6,c7],0x1000000000000000000000),
([c8,a0,u3,g9,c5,c6,c7],0x1000000000000000000000),
([k9,a0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,a9j,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,n0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([l6,a0,b0,b0d,c5,c6,c7],0x1000000000000000000000),
([l0,a0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,o8,b0,g9,c5,c6,c7],0x1000000000000000000000),
([l6,a0,b0,g9,c5,c6,c7],0x1000000000000000000000),
([c8,a0,f8,o6,c5,c6,c7],0x1000000000000000000000),
([c8,h7,b0,o6,c5,c6,c7],0x1000000000000000000000),
([d9,v4,b0,c0,c5,d4,c7],0x100107d0188000600004900000000100),
([c8,a0,m6,c0,c5,i0,c7],0x10000000000002000000000),
([k5,a0,b0,c0,c5,a9J,c7],0x10000000000002000000000),
([c8,a0,l7,c0,c5,i0,c7],0x1000000000000000000000),
([c8,a0,b0,a9D,c5,i0,c7],0x1000000000000000000000),
([c8,a0,b0,u6,c5,i0,c7],0x1000000000000000000000),
([k3,a0,b0,c0,c5,a9Z,c7],0x1000000000000000000000),
([c8,a0,a9C,c0,c5,i0,c7],0x1000000000000000000000),
([c8,a0,n5,c0,c5,i0,c7],0x1000000000000000000000),
([k5,a0,b0,c0,c5,i0,c7],0x10000000000002000000000),
([k3,a0,b0,c0,c5,i0,c7],0x1000000000000000000000),
([c8,a9B,b0,c0,c5,i0,c7],0x1000000000000000000000),
([c8,u5,b0,c0,c5,i0,c7],0x1000000000000000000000),
([k6,a0,b0,c0,c5,i0,c7],0x1000000000000000000000),
([l4,a0,b0,c0,c5,i0,c7],0x1000000000000000000000),
([c8,a0,f8,c0,c5,o0,c7],0x1000000000000000000000),
([c8,h7,b0,c0,c5,o0,c7],0x1000000000000000000000),
([j1,a0,v3,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,a9v,c0,c5,c6,c7],0x1010000000000000000102b06f00),
([c8,a0,f8,c0,c5,n8,c7],0x1000000000000000000000),
([k1,a0,f8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,b0a,n7,c5,c6,c7],0x1000000000000000000000),
([c8,a0,f8,n7,c5,c6,c7],0x1000000000000000000000),
([k8,a0,f8,c0,c5,c6,c7],0x1000000000000000000000),
([k7,a0,a9O,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a0,a99,c0,c5,c6,c7],0x1000000000000000000000),
([l5,a0,b08,c0,c5,c6,c7],0x1000000000000000000000),
([c8,u7,f8,c0,c5,c6,c7],0x1000000000000000000000),
([k7,a0,f8,c0,c5,c6,c7],0x1000000000000000000000),
([l5,a0,f8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,h9,a9x,c0,c5,c6,c7],0x1000000000000188000000000),
([c8,h9,m6,c0,c5,c6,c7],0x1000000000000188000000000),
([c8,a0,g8,c0,c5,u4,c7],0x1000000000000000000000),
([c8,a0,g8,a9f,c5,c6,c7],0x10100000000000000000000),
([c8,a0,g8,t9,c5,c6,c7],0x106800000000000000000000),
([c8,a0,b03,c0,n4,c6,c7],0x1000000000000000000000),
([c8,a0,g8,c0,n4,c6,c7],0x1000000000000000000000),
([k2,a0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a9e,g8,c0,c5,c6,c7],0x101a00000000000000000000),
([c8,m8,g8,c0,c5,c6,c7],0x106800000000000000000000),
([c8,a0,a9h,c0,c5,c6,c7],0x1000000000000000000000),
([k9,a0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([l0,a0,b01,c0,c5,c6,c7],0x1000000000000000000000),
([c8,n0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([l0,a0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([l6,a0,b0c,c0,c5,c6,c7],0x1000000000000000000000),
([c8,o8,g8,c0,c5,c6,c7],0x1000000000000000000000),
([l6,a0,g8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,b0b,b0,c0,c5,n8,c7],0x1000000000000000000000),
([c8,h7,b0,c0,c5,n8,c7],0x1000000000000000000000),
([c8,h9,l7,c0,c5,c6,c7],0x1000000000000000000000),
([c8,h9,b0,u6,c5,c6,c7],0x1000000000000000000000),
([k1,h7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,h9,n5,c0,c5,c6,c7],0x1000000000000000000000),
([k5,h9,b0,c0,c5,c6,c7],0x1000000000000188000000000),
([c8,h7,b0,n7,c5,c6,c7],0x1000000000000000000000),
([k8,a9S,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k8,h7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a9d,b0,c0,c5,c6,c7],0x100000000000000006c07d0000),
([j2,v4,b0,c0,c5,c6,c7],0x10000000000000000004d000),
([c8,h7,u8,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a9r,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k7,h7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l5,b09,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l5,h7,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k3,a9Y,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k3,h9,b0,c0,c5,c6,c7],0x1000000000000000000000),
([c8,a9A,b0,c0,c5,c6,c7],0x1000000000000000000000),
([k6,h9,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l4,b05,b0,c0,c5,c6,c7],0x1000000000000000000000),
([l4,h9,b0,c0,c5,c6,c7],0x1000000000000000000000),
([a0,x7,w9,c0,c5,c6,c7],0x1000000000000000000000),
([x3,b0,v5,c0,c5,c6,c7],0x10000001d90001d90004a01d900000000),
([b0,s0,G1,c0,c5,c6,c7],0x1000000000000000000000),
([a0,r9,F8,c0,c5,c6,c7],0x1000000000000000000000),
([a0,x8,b0,x2,c5,c6,c7],0x1019800000000000198000001980000),
([a0,r9,b0,F9,c5,c6,c7],0x1000000000000000000000),
([c8,a0,F8,F9,c5,c6,c7],0x1000000000000000000000),
([a0,b0,c0,v7,c5,c6,x5],0x1000000000000000000000),
([a0,b0,s0,c0,c5,c6,G3],0x1000000000000000000000),
([c8,b0,G1,c0,c5,c6,G3],0x1000000000000000000000),
([a0,r9,b0,c0,G0,c6,c7],0x1000000000000000000000),
([c8,a0,F8,c0,G0,c6,c7],0x1000000000000000000000),
([c8,a0,b0,F9,G0,c6,c7],0x1000000000000000000000),
([a0,b0,x9,c0,c5,x4,c7],0x1000000000000000000000),
([a0,b0,c0,x6,c6,y0,c7],0x100000000004d00004d0000000),
([a0,b0,s0,c0,c5,G2,c7],0x1000000000000000000000),
([c8,b0,G1,c0,c5,G2,c7],0x1000000000000000000000),
([c8,a0,b0,c0,c5,G2,G3],0x1000000000000000000000),
([c8,d3,a0,A6,v0,b0,c0,c5],0x10000000000000000000000000003c018f),
([c8,d2,a0,A6,u9,b0,c0,c5],0x100000001dd000000000000000000004b0),
([d7,d9,e0,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([d9,e0,e3,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([d7,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([d8,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([d5,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([d6,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([d9,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([e0,c8,d2,d3,b0,c0,c5,d4],0x10000000000000000000000000000),
([d9,e0,d2,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([d9,e0,d3,a0,b0,c0,c5,d4],0x10000000000000000000000000000),
([c8,d3,a0,v0,b0,c0,c5,d4],0x10000000000000007e0000000000003c058),
([c8,d2,a0,u9,b0,c0,c5,d4],0x1000000000000000580000000000004b0),
([c8,d2,d3,x7,b0,c0,c5,d4],0x100000007000000001c0000000000000),
([c8,d2,d3,x8,b0,c0,c5,d4],0x10000000700000000000001d0000000580),
([d7,d9,e0,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([d7,e0,d2,d3,b0,c0,c5,c6],0x10000000000000000000000000000),
([c8,d2,B0,u9,b0,c0,c5,c6],0x100000000000000000000003b000000),
([c8,d2,d3,u9,b0,c0,c5,c6],0x1000000040000000000000003b000000),
([d7,e0,d3,b0,e5,c0,c5,c6],0x10000000000000000000000000000),
([d7,e0,d3,b0,c0,c5,d4,c6],0x10000000000000000000000000000),
([c8,B0,v4,b0,c0,c5,d4,c6],0x1000000000000000000018800049000000),
([c8,v4,d3,b0,c0,c5,d4,c6],0x100000000000000007e0000003c000000),
([c8,a0,H0,b0,c0,c5,d4,c6],0x1000000000000000000000000000079),
([c8,d3,a0,b0,c0,c5,c6,H1],0x1000000000000000000000007d00000),
([c8,d2,d3,b0,c0,c5,d4,y0],0x1000000000001c000001d000000000000),
([d7,d9,e0,d2,b0,c0,c5,c7],0x10000000000000000000000000000),
([d7,d9,d2,d3,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,B1,d3,v0,b0,c0,c5,c7],0x100000000000000000001890005d0000018f0),
([c8,d2,d3,v0,b0,c0,c5,c7],0x1000000040000000000000003b00000580),
([d7,d9,d2,e4,b0,c0,c5,c7],0x10000000000000000000000000000),
([c8,a0,d1,b0,A7,v2,c6,c7],0x1000018e00000000000000000000004e00),
([c8,a0,c9,b0,A7,v1,c6,c7],0x100001de000000000000000000000039010),
([d7,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([d8,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([d5,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([d6,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([d9,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([e0,c8,a0,c9,d1,d0,c6,c7],0x10000000000000000000000000000),
([d8,d5,d6,a0,b0,d0,c6,c7],0x100000030000000000000000000000),
([d5,d6,a0,c9,b0,d0,c6,c7],0x100000000030000000000000000000),
([d5,d6,a0,d1,b0,d0,c6,c7],0x100000000030000000000000000000),
([d5,d6,a0,e4,b0,d0,c6,c7],0x100000030000000000000000000000),
([c8,a0,d1,b0,v2,d0,c6,c7],0x100000000002900000000000000004e00),
([c8,a0,c9,b0,v1,d0,c6,c7],0x10000000000000000000000000039010),
([c8,a0,c9,d1,v5,d0,c6,c7],0x100000000000000000000000000010),
([c8,a0,c9,d1,x9,d0,c6,c7],0x1000000000000001b00000000000000),
([d8,d5,d6,a0,d1,c0,c6,c7],0x100000030000000000000000000000),
([d8,d6,a0,c9,d1,c0,c6,c7],0x100000000003000000000000000000),
([c8,a0,c9,A8,v1,c0,c6,c7],0x10000000018a00000000000000003a00010),
([c8,a0,c9,d1,v1,c0,c6,c7],0x10000000000000000000000003a00010),
([c8,a0,A8,v3,d0,c0,c6,c7],0x10000000000000000000000006b0000),
([d8,d6,a0,d1,d0,c0,c6,c7],0x100000000003000000000000000000),
([c8,a0,v3,d1,d0,c0,c6,c7],0x1000000000000029000000000004e0000),
([c8,a0,b0,H2,d0,c0,c6,c7],0x10000000000000000000000000004a0),
([d8,d6,a0,d1,e5,c0,c6,c7],0x10000000002a0000000000000000000),
([c8,a0,c9,d1,d0,v7,c6,c7],0x100000000000001b000000000000000),
([c8,a0,d1,b0,c0,H3,c6,c7],0x100000000000000000000000006f000),
([d8,d5,d6,a0,c9,c5,c6,c7],0x100000030000000000000000000000),
([d8,d5,e3,a0,c9,c5,c6,c7],0x100000030000000000000000000000),
([d8,d5,a0,c9,d1,c5,c6,c7],0x100000000003000000000000000000),
([c8,a0,A9,d1,v2,c5,c6,c7],0x10000000000000000000000005c0000),
([c8,a0,c9,d1,v2,c5,c6,c7],0x10000000000000000000000003a0000),
([d8,d5,a0,c9,d0,c5,c6,c7],0x100000000003000000000000000000),
([c8,a0,A9,v3,d0,c5,c6,c7],0x10000000000000000000001df0004c0000),
([c8,a0,c9,v3,d0,c5,c6,c7],0x1000000000000000000000000390000),
([c8,a0,b0,G8,d0,c5,c6,c7],0x10000000000000000000000000000),
([d7,d9,d2,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([c8,B1,v4,b0,c0,c5,d4,c7],0x1000000000000000000001ac003f000000),
([c8,d2,v4,b0,c0,c5,d4,c7],0x10000000000058000000000004b000000),
([c8,a0,G9,b0,c0,c5,d4,c7],0x10000000000000000000000000000),
([c8,d3,G9,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,d2,H0,b0,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,d1,G8,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,H2,c0,c5,c6,c7],0x10000000000000000000000000000),
([c8,a0,c9,b0,H3,c5,c6,c7],0x10000000000000000000000002b0000),
([c8,d2,a0,b0,c0,c5,H1,c7],0x100000000000000000000006c000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D6 : List StD := ([
([a0,u9,w9,c0,c5,c6],0x1000000000000000),
([a0,v0,b0,x2,c5,c7],0x1000000018f0000000018f),
([x3,b0,v1,c0,c6,c7],0x10000001004a00100000),
([a0,v3,c0,c5,c6,x5],0x1000000000000000),
([v4,b0,c0,x6,c6,c7],0x10000004d0004d000000),
([a0,b0,v2,c5,x4,c7],0x1000000000000000),
([c8,d2,B0,A6,b0,c0,c5],0x100001dd00000000000000000),
([c8,B1,d3,A6,b0,c0,c5],0x1000000000000018900000004f0),
([c8,B1,B0,b0,c0,c5,d4],0x1000000000188000001ac0000000),
([c8,d3,G9,b0,c0,c5,d4],0x1000000000000000000000),
([c8,d2,H0,b0,c0,c5,d4],0x1000000000000000000000),
([c8,d2,d3,b0,c0,c5,H1],0x1000000000000000000000),
([c8,a0,c9,A8,A7,c6,c7],0x1001de00018a00000000000000010),
([c8,a0,A9,d1,A7,c6,c7],0x10018e0000000000000000000),
([c8,a0,A9,A8,d0,c6,c7],0x10000000000000001df000000),
([c8,a0,d1,G8,d0,c6,c7],0x1000000000000000000000),
([c8,a0,c9,H2,d0,c6,c7],0x1000000000000000000000),
([c8,a0,c9,d1,H3,c6,c7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D5 : List StD := []
theorem b6_I5 : LevelN false b6_T 5 b6_D5 := by intro s h; cases h
theorem b6_C6x0:lv false b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN false b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_C7x0:lv false b6_T b6_t 6 b6_D6 b6_D7 0:=lF (by decide +kernel)
theorem b6_C7x1:lv false b6_T b6_t 6 b6_D6 b6_D7 1:=lF (by decide +kernel)
theorem b6_C7x2:lv false b6_T b6_t 6 b6_D6 b6_D7 2:=lF (by decide +kernel)
theorem b6_C7x3:lv false b6_T b6_t 6 b6_D6 b6_D7 3:=lF (by decide +kernel)
theorem b6_C7x4:lv false b6_T b6_t 6 b6_D6 b6_D7 4:=lF (by decide +kernel)
theorem b6_C7x5:lv false b6_T b6_t 6 b6_D6 b6_D7 5:=lF (by decide +kernel)
theorem b6_C7x6:lv false b6_T b6_t 6 b6_D6 b6_D7 6:=lF (by decide +kernel)
theorem b6_C7x7:lv false b6_T b6_t 6 b6_D6 b6_D7 7:=lF (by decide +kernel)
theorem b6_C7x8:lv false b6_T b6_t 6 b6_D6 b6_D7 8:=lF (by decide +kernel)
theorem b6_C7x9:lv false b6_T b6_t 6 b6_D6 b6_D7 9:=lF (by decide +kernel)
theorem b6_C7x10:lv false b6_T b6_t 6 b6_D6 b6_D7 10:=lF (by decide +kernel)
theorem b6_C7x11:lv false b6_T b6_t 6 b6_D6 b6_D7 11:=lF (by decide +kernel)
theorem b6_C7x12:lv false b6_T b6_t 6 b6_D6 b6_D7 12:=lF (by decide +kernel)
theorem b6_C7x13:lv false b6_T b6_t 6 b6_D6 b6_D7 13:=lF (by decide +kernel)
theorem b6_C7x14:lv false b6_T b6_t 6 b6_D6 b6_D7 14:=lF (by decide +kernel)
theorem b6_C7x15:lv false b6_T b6_t 6 b6_D6 b6_D7 15:=lF (by decide +kernel)
theorem b6_C7x16:lv false b6_T b6_t 6 b6_D6 b6_D7 16:=lF (by decide +kernel)
theorem b6_C7x17:lv false b6_T b6_t 6 b6_D6 b6_D7 17:=lF (by decide +kernel)
theorem b6_C7x18:lv false b6_T b6_t 6 b6_D6 b6_D7 18:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I7 : LevelN false b6_T 7 b6_D7 := levelStep b6_B b6_W b6_I6 (chunks 24 b6_D7 19 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C7x0
  · exact b6_C7x1
  · exact b6_C7x2
  · exact b6_C7x3
  · exact b6_C7x4
  · exact b6_C7x5
  · exact b6_C7x6
  · exact b6_C7x7
  · exact b6_C7x8
  · exact b6_C7x9
  · exact b6_C7x10
  · exact b6_C7x11
  · exact b6_C7x12
  · exact b6_C7x13
  · exact b6_C7x14
  · exact b6_C7x15
  · exact b6_C7x16
  · exact b6_C7x17
  · exact b6_C7x18
  ))
theorem b6_C8x0:lv false b6_T b6_t 7 b6_D7 b6_D8 0:=lF (by decide +kernel)
theorem b6_C8x1:lv false b6_T b6_t 7 b6_D7 b6_D8 1:=lF (by decide +kernel)
theorem b6_C8x2:lv false b6_T b6_t 7 b6_D7 b6_D8 2:=lF (by decide +kernel)
theorem b6_C8x3:lv false b6_T b6_t 7 b6_D7 b6_D8 3:=lF (by decide +kernel)
theorem b6_C8x4:lv false b6_T b6_t 7 b6_D7 b6_D8 4:=lF (by decide +kernel)
theorem b6_C8x5:lv false b6_T b6_t 7 b6_D7 b6_D8 5:=lF (by decide +kernel)
theorem b6_C8x6:lv false b6_T b6_t 7 b6_D7 b6_D8 6:=lF (by decide +kernel)
theorem b6_C8x7:lv false b6_T b6_t 7 b6_D7 b6_D8 7:=lF (by decide +kernel)
theorem b6_C8x8:lv false b6_T b6_t 7 b6_D7 b6_D8 8:=lF (by decide +kernel)
theorem b6_C8x9:lv false b6_T b6_t 7 b6_D7 b6_D8 9:=lF (by decide +kernel)
theorem b6_C8x10:lv false b6_T b6_t 7 b6_D7 b6_D8 10:=lF (by decide +kernel)
theorem b6_C8x11:lv false b6_T b6_t 7 b6_D7 b6_D8 11:=lF (by decide +kernel)
theorem b6_C8x12:lv false b6_T b6_t 7 b6_D7 b6_D8 12:=lF (by decide +kernel)
theorem b6_C8x13:lv false b6_T b6_t 7 b6_D7 b6_D8 13:=lF (by decide +kernel)
theorem b6_C8x14:lv false b6_T b6_t 7 b6_D7 b6_D8 14:=lF (by decide +kernel)
theorem b6_C8x15:lv false b6_T b6_t 7 b6_D7 b6_D8 15:=lF (by decide +kernel)
theorem b6_C8x16:lv false b6_T b6_t 7 b6_D7 b6_D8 16:=lF (by decide +kernel)
theorem b6_C8x17:lv false b6_T b6_t 7 b6_D7 b6_D8 17:=lF (by decide +kernel)
theorem b6_C8x18:lv false b6_T b6_t 7 b6_D7 b6_D8 18:=lF (by decide +kernel)
theorem b6_C8x19:lv false b6_T b6_t 7 b6_D7 b6_D8 19:=lF (by decide +kernel)
theorem b6_C8x20:lv false b6_T b6_t 7 b6_D7 b6_D8 20:=lF (by decide +kernel)
theorem b6_C8x21:lv false b6_T b6_t 7 b6_D7 b6_D8 21:=lF (by decide +kernel)
theorem b6_C8x22:lv false b6_T b6_t 7 b6_D7 b6_D8 22:=lF (by decide +kernel)
theorem b6_C8x23:lv false b6_T b6_t 7 b6_D7 b6_D8 23:=lF (by decide +kernel)
theorem b6_C8x24:lv false b6_T b6_t 7 b6_D7 b6_D8 24:=lF (by decide +kernel)
theorem b6_C8x25:lv false b6_T b6_t 7 b6_D7 b6_D8 25:=lF (by decide +kernel)
theorem b6_C8x26:lv false b6_T b6_t 7 b6_D7 b6_D8 26:=lF (by decide +kernel)
theorem b6_C8x27:lv false b6_T b6_t 7 b6_D7 b6_D8 27:=lF (by decide +kernel)
theorem b6_C8x28:lv false b6_T b6_t 7 b6_D7 b6_D8 28:=lF (by decide +kernel)
theorem b6_C8x29:lv false b6_T b6_t 7 b6_D7 b6_D8 29:=lF (by decide +kernel)
theorem b6_C8x30:lv false b6_T b6_t 7 b6_D7 b6_D8 30:=lF (by decide +kernel)
theorem b6_C8x31:lv false b6_T b6_t 7 b6_D7 b6_D8 31:=lF (by decide +kernel)
theorem b6_C8x32:lv false b6_T b6_t 7 b6_D7 b6_D8 32:=lF (by decide +kernel)
theorem b6_C8x33:lv false b6_T b6_t 7 b6_D7 b6_D8 33:=lF (by decide +kernel)
theorem b6_C8x34:lv false b6_T b6_t 7 b6_D7 b6_D8 34:=lF (by decide +kernel)
theorem b6_C8x35:lv false b6_T b6_t 7 b6_D7 b6_D8 35:=lF (by decide +kernel)
theorem b6_C8x36:lv false b6_T b6_t 7 b6_D7 b6_D8 36:=lF (by decide +kernel)
theorem b6_C8x37:lv false b6_T b6_t 7 b6_D7 b6_D8 37:=lF (by decide +kernel)
theorem b6_C8x38:lv false b6_T b6_t 7 b6_D7 b6_D8 38:=lF (by decide +kernel)
theorem b6_C8x39:lv false b6_T b6_t 7 b6_D7 b6_D8 39:=lF (by decide +kernel)
theorem b6_C8x40:lv false b6_T b6_t 7 b6_D7 b6_D8 40:=lF (by decide +kernel)
theorem b6_C8x41:lv false b6_T b6_t 7 b6_D7 b6_D8 41:=lF (by decide +kernel)
theorem b6_C8x42:lv false b6_T b6_t 7 b6_D7 b6_D8 42:=lF (by decide +kernel)
theorem b6_C8x43:lv false b6_T b6_t 7 b6_D7 b6_D8 43:=lF (by decide +kernel)
theorem b6_C8x44:lv false b6_T b6_t 7 b6_D7 b6_D8 44:=lF (by decide +kernel)
theorem b6_C8x45:lv false b6_T b6_t 7 b6_D7 b6_D8 45:=lF (by decide +kernel)
theorem b6_C8x46:lv false b6_T b6_t 7 b6_D7 b6_D8 46:=lF (by decide +kernel)
theorem b6_C8x47:lv false b6_T b6_t 7 b6_D7 b6_D8 47:=lF (by decide +kernel)
theorem b6_C8x48:lv false b6_T b6_t 7 b6_D7 b6_D8 48:=lF (by decide +kernel)
theorem b6_C8x49:lv false b6_T b6_t 7 b6_D7 b6_D8 49:=lF (by decide +kernel)
theorem b6_C8x50:lv false b6_T b6_t 7 b6_D7 b6_D8 50:=lF (by decide +kernel)
theorem b6_C8x51:lv false b6_T b6_t 7 b6_D7 b6_D8 51:=lF (by decide +kernel)
theorem b6_C8x52:lv false b6_T b6_t 7 b6_D7 b6_D8 52:=lF (by decide +kernel)
theorem b6_C8x53:lv false b6_T b6_t 7 b6_D7 b6_D8 53:=lF (by decide +kernel)
theorem b6_C8x54:lv false b6_T b6_t 7 b6_D7 b6_D8 54:=lF (by decide +kernel)
theorem b6_C8x55:lv false b6_T b6_t 7 b6_D7 b6_D8 55:=lF (by decide +kernel)
theorem b6_C8x56:lv false b6_T b6_t 7 b6_D7 b6_D8 56:=lF (by decide +kernel)
theorem b6_C8x57:lv false b6_T b6_t 7 b6_D7 b6_D8 57:=lF (by decide +kernel)
theorem b6_C8x58:lv false b6_T b6_t 7 b6_D7 b6_D8 58:=lF (by decide +kernel)
theorem b6_C8x59:lv false b6_T b6_t 7 b6_D7 b6_D8 59:=lF (by decide +kernel)
theorem b6_C8x60:lv false b6_T b6_t 7 b6_D7 b6_D8 60:=lF (by decide +kernel)
theorem b6_C8x61:lv false b6_T b6_t 7 b6_D7 b6_D8 61:=lF (by decide +kernel)
theorem b6_C8x62:lv false b6_T b6_t 7 b6_D7 b6_D8 62:=lF (by decide +kernel)
theorem b6_C8x63:lv false b6_T b6_t 7 b6_D7 b6_D8 63:=lF (by decide +kernel)
theorem b6_C8x64:lv false b6_T b6_t 7 b6_D7 b6_D8 64:=lF (by decide +kernel)
theorem b6_C8x65:lv false b6_T b6_t 7 b6_D7 b6_D8 65:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I8 : LevelN false b6_T 8 b6_D8 := levelStep b6_B b6_W b6_I7 (chunks 24 b6_D8 66 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C8x0
  · exact b6_C8x1
  · exact b6_C8x2
  · exact b6_C8x3
  · exact b6_C8x4
  · exact b6_C8x5
  · exact b6_C8x6
  · exact b6_C8x7
  · exact b6_C8x8
  · exact b6_C8x9
  · exact b6_C8x10
  · exact b6_C8x11
  · exact b6_C8x12
  · exact b6_C8x13
  · exact b6_C8x14
  · exact b6_C8x15
  · exact b6_C8x16
  · exact b6_C8x17
  · exact b6_C8x18
  · exact b6_C8x19
  · exact b6_C8x20
  · exact b6_C8x21
  · exact b6_C8x22
  · exact b6_C8x23
  · exact b6_C8x24
  · exact b6_C8x25
  · exact b6_C8x26
  · exact b6_C8x27
  · exact b6_C8x28
  · exact b6_C8x29
  · exact b6_C8x30
  · exact b6_C8x31
  · exact b6_C8x32
  · exact b6_C8x33
  · exact b6_C8x34
  · exact b6_C8x35
  · exact b6_C8x36
  · exact b6_C8x37
  · exact b6_C8x38
  · exact b6_C8x39
  · exact b6_C8x40
  · exact b6_C8x41
  · exact b6_C8x42
  · exact b6_C8x43
  · exact b6_C8x44
  · exact b6_C8x45
  · exact b6_C8x46
  · exact b6_C8x47
  · exact b6_C8x48
  · exact b6_C8x49
  · exact b6_C8x50
  · exact b6_C8x51
  · exact b6_C8x52
  · exact b6_C8x53
  · exact b6_C8x54
  · exact b6_C8x55
  · exact b6_C8x56
  · exact b6_C8x57
  · exact b6_C8x58
  · exact b6_C8x59
  · exact b6_C8x60
  · exact b6_C8x61
  · exact b6_C8x62
  · exact b6_C8x63
  · exact b6_C8x64
  · exact b6_C8x65
  ))
theorem b6_C9x0:lv false b6_T b6_t 8 b6_D8 b6_D9 0:=lF (by decide +kernel)
theorem b6_C9x1:lv false b6_T b6_t 8 b6_D8 b6_D9 1:=lF (by decide +kernel)
theorem b6_C9x2:lv false b6_T b6_t 8 b6_D8 b6_D9 2:=lF (by decide +kernel)
theorem b6_C9x3:lv false b6_T b6_t 8 b6_D8 b6_D9 3:=lF (by decide +kernel)
theorem b6_C9x4:lv false b6_T b6_t 8 b6_D8 b6_D9 4:=lF (by decide +kernel)
theorem b6_C9x5:lv false b6_T b6_t 8 b6_D8 b6_D9 5:=lF (by decide +kernel)
theorem b6_C9x6:lv false b6_T b6_t 8 b6_D8 b6_D9 6:=lF (by decide +kernel)
theorem b6_C9x7:lv false b6_T b6_t 8 b6_D8 b6_D9 7:=lF (by decide +kernel)
theorem b6_C9x8:lv false b6_T b6_t 8 b6_D8 b6_D9 8:=lF (by decide +kernel)
theorem b6_C9x9:lv false b6_T b6_t 8 b6_D8 b6_D9 9:=lF (by decide +kernel)
theorem b6_C9x10:lv false b6_T b6_t 8 b6_D8 b6_D9 10:=lF (by decide +kernel)
theorem b6_C9x11:lv false b6_T b6_t 8 b6_D8 b6_D9 11:=lF (by decide +kernel)
theorem b6_C9x12:lv false b6_T b6_t 8 b6_D8 b6_D9 12:=lF (by decide +kernel)
theorem b6_C9x13:lv false b6_T b6_t 8 b6_D8 b6_D9 13:=lF (by decide +kernel)
theorem b6_C9x14:lv false b6_T b6_t 8 b6_D8 b6_D9 14:=lF (by decide +kernel)
theorem b6_C9x15:lv false b6_T b6_t 8 b6_D8 b6_D9 15:=lF (by decide +kernel)
theorem b6_C9x16:lv false b6_T b6_t 8 b6_D8 b6_D9 16:=lF (by decide +kernel)
theorem b6_C9x17:lv false b6_T b6_t 8 b6_D8 b6_D9 17:=lF (by decide +kernel)
theorem b6_C9x18:lv false b6_T b6_t 8 b6_D8 b6_D9 18:=lF (by decide +kernel)
theorem b6_C9x19:lv false b6_T b6_t 8 b6_D8 b6_D9 19:=lF (by decide +kernel)
theorem b6_C9x20:lv false b6_T b6_t 8 b6_D8 b6_D9 20:=lF (by decide +kernel)
theorem b6_C9x21:lv false b6_T b6_t 8 b6_D8 b6_D9 21:=lF (by decide +kernel)
theorem b6_C9x22:lv false b6_T b6_t 8 b6_D8 b6_D9 22:=lF (by decide +kernel)
theorem b6_C9x23:lv false b6_T b6_t 8 b6_D8 b6_D9 23:=lF (by decide +kernel)
theorem b6_C9x24:lv false b6_T b6_t 8 b6_D8 b6_D9 24:=lF (by decide +kernel)
theorem b6_C9x25:lv false b6_T b6_t 8 b6_D8 b6_D9 25:=lF (by decide +kernel)
theorem b6_C9x26:lv false b6_T b6_t 8 b6_D8 b6_D9 26:=lF (by decide +kernel)
theorem b6_C9x27:lv false b6_T b6_t 8 b6_D8 b6_D9 27:=lF (by decide +kernel)
theorem b6_C9x28:lv false b6_T b6_t 8 b6_D8 b6_D9 28:=lF (by decide +kernel)
theorem b6_C9x29:lv false b6_T b6_t 8 b6_D8 b6_D9 29:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I9 : LevelN false b6_T 9 b6_D9 := levelStep b6_B b6_W b6_I8 (chunks 24 b6_D9 30 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C9x0
  · exact b6_C9x1
  · exact b6_C9x2
  · exact b6_C9x3
  · exact b6_C9x4
  · exact b6_C9x5
  · exact b6_C9x6
  · exact b6_C9x7
  · exact b6_C9x8
  · exact b6_C9x9
  · exact b6_C9x10
  · exact b6_C9x11
  · exact b6_C9x12
  · exact b6_C9x13
  · exact b6_C9x14
  · exact b6_C9x15
  · exact b6_C9x16
  · exact b6_C9x17
  · exact b6_C9x18
  · exact b6_C9x19
  · exact b6_C9x20
  · exact b6_C9x21
  · exact b6_C9x22
  · exact b6_C9x23
  · exact b6_C9x24
  · exact b6_C9x25
  · exact b6_C9x26
  · exact b6_C9x27
  · exact b6_C9x28
  · exact b6_C9x29
  ))
theorem b6_C10x0:lv false b6_T b6_t 9 b6_D9 b6_D10 0:=lF (by decide +kernel)
theorem b6_C10x1:lv false b6_T b6_t 9 b6_D9 b6_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I10 : LevelN false b6_T 10 b6_D10 := levelStep b6_B b6_W b6_I9 (chunks 24 b6_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C10x0
  · exact b6_C10x1
  ))
theorem b6_C11x0:lv false b6_T b6_t 10 b6_D10 b6_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I11 : LevelN false b6_T 11 b6_D11 := levelStep b6_B b6_W b6_I10 (chunks 24 b6_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C11x0
  ))
theorem b6_L : LowN false b6_R b6_T 12 := lowSearch b6_B b6_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b6_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b6_T
theorem graph_proper : proper graph := (baseOK_ok b6_B).prop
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
  have b := baseOK_ok b6_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b6_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b6_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (336029486382582664392028293429819604992 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [14, 5]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [16, 17]⟩]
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
  exact excludes b6_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b5_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109358__k12

theorem PEqualNP.Outside.V_meta_109358__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336029486382582664392028293429819604992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336029486382582664392028293429819604992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109358__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109358__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109358__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109358__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
