import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_106128__k12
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
  bif Nat.blt i 936 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 938 then (match t.seps[i-936]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 982 then (match t.kws[i-938]? with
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
  | i::l,c => bif Nat.blt i 936 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 938 then (match t.seps[i-936]? with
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
    cases h1 : Nat.blt i 936
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 938
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-936]? with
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
      cases h1 : Nat.blt i 936
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 938
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 982
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-938]? with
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
          cases hg : t.seps[i-936]? with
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
    (fun i _ ih c => bi (Nat.blt i 936)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 938)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 936))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 936)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 938)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 936))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 936 = i - 936 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-936]? <;> rfl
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
  bi (Nat.blt i 982) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 982
  · have g : ¬ i < 982 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 936 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 938 = false := by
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

def c0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c6:=0xcccccccccccccccccccccccccccccccc
def c7:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def a0:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def a0w:=oA c6 c0
def e7:=oO c6 c0
def K9:=oA c7 c0
def G4:=oO c7 c0
def G5:=oD c7 c0
def l8:=oA c7 c6
def f7:=oO c7 c6
def G6:=oD c7 c6
def L0:=oA c5 c0
def d6:=oO c5 c0
def O4:=oD c5 c0
def e8:=oD c0 c5
def p4:=oA c5 c6
def k0:=oO c5 c6
def O6:=oD c5 c6
def e3:=oA c5 c7
def k2:=oO c5 c7
def G7:=oD c5 c7
def r7:=oD c7 c5
def L1:=oA b0 c0
def j6:=oO b0 c0
def O5:=oD b0 c0
def L2:=oA b0 c6
def c9:=oO b0 c6
def O7:=oD b0 c6
def e9:=oD c6 b0
def f5:=oA b0 c7
def e6:=oO b0 c7
def C2:=oD b0 c7
def q2:=oD c7 b0
def f8:=oA b0 c5
def d5:=oO b0 c5
def g9:=oD b0 c5
def g7:=oD c5 b0
def p3:=oA a0 c0
def x5:=oO a0 c0
def A0:=oD a0 c0
def a0x:=oA a0 c6
def i0:=oO a0 c6
def A1:=oD a0 c6
def l5:=oA a0 c7
def d0:=oO a0 c7
def G8:=oD a0 c7
def d9:=oD c7 a0
def e4:=oA a0 c5
def d3:=oO a0 c5
def k5:=oD a0 c5
def n6:=oD c5 a0
def g0:=oA a0 b0
def d1:=oO a0 b0
def k6:=oD a0 b0
def n7:=oD b0 a0
def i8:=oO c8 c6
def q7:=oA c8 c7
def i5:=oO c8 c7
def q8:=oA c8 c5
def d7:=oO c8 c5
def k8:=oA c8 b0
def d2:=oO c8 b0
def l9:=oA c8 a0
def d4:=oO c8 a0
def G9:=oA e7 c7
def O8:=oD e7 c7
def v1:=oO e7 c5
def r9:=oO e7 b0
def a0y:=oA e7 a0
def I4:=oO K9 c5
def a0D:=oA G4 e7
def a0E:=oO l8 c5
def s4:=oO l8 b0
def v2:=oO l8 a0
def E6:=oA f7 c5
def M3:=oA f7 b0
def q9:=oO f7 b0
def M4:=oA f7 a0
def v3:=oO f7 a0
def a1a:=oA f7 c8
def a1b:=oO f7 c8
def l6:=oA d6 c7
def C3:=oD d6 c7
def C4:=oA d6 b0
def w0:=oO d6 b0
def p5:=oD d6 b0
def a0z:=oA d6 a0
def a0F:=oA d6 e7
def H6:=oA d6 G4
def Q2:=oD d6 G5
def O9:=oO O4 b0
def s7:=oO p4 b0
def y6:=oO p4 a0
def a0U:=oO p4 l8
def D0:=oO k0 b0
def a1e:=oA k0 f7
def Q3:=oD k0 G6
def P5:=oO O6 c0
def P6:=oO O6 c7
def P7:=oD c7 O6
def P8:=oO O6 b0
def s3:=oO e3 b0
def f6:=oO e3 a0
def s0:=oO e3 c8
def a0V:=oO k2 b0
def a0W:=oD k2 b0
def Q1:=oD k2 a0
def Q4:=oO G7 a0
def a0X:=oO r7 b0
def R1:=oD r7 b0
def D4:=oD r7 a0
def a0A:=oO L1 c6
def a0B:=oO L1 c5
def a0Y:=oO L1 K9
def a0C:=oA j6 a0
def a0G:=oA j6 e7
def a0M:=oA j6 G4
def Q6:=oD j6 G5
def I1:=oA j6 d6
def P0:=oO O5 c6
def P1:=oO O5 c7
def P2:=oD c7 O5
def P3:=oO O5 c5
def R2:=oD d6 O5
def C9:=oO O5 O4
def a0H:=oO L2 c5
def a0I:=oO L2 a0
def h7:=oA c9 c7
def C6:=oD c9 c7
def j4:=oA c9 c5
def p6:=oD c9 c5
def p7:=oA c9 a0
def w9:=oO c9 a0
def y7:=oA c9 c8
def A8:=oO c9 c8
def p9:=oA c9 f7
def Q7:=oD c9 G6
def n5:=oA c9 k0
def R3:=oD c9 O6
def T3:=oD c9 e3
def P9:=oO O7 c5
def z9:=oO O7 O6
def I6:=oO e9 e8
def a19:=oD k2 e9
def u2:=oO f5 c5
def j7:=oO f5 a0
def p8:=oO f5 c8
def a0Q:=oO f5 d6
def S2:=oD d6 f5
def f2:=oO f5 e3
def A7:=oA e6 c5
def a0Z:=oD e6 c5
def a1f:=oA e6 a0
def r0:=oO e6 a0
def Q5:=oD e6 a0
def a1g:=oA e6 c8
def B0:=oO e6 c8
def a18:=oD e6 e8
def v9:=oA e6 k2
def Q8:=oO C2 a0
def o6:=oO C2 G7
def a17:=oO q2 c5
def D6:=oD q2 a0
def Q9:=oO q2 r7
def a1i:=oA f8 a0
def i3:=oO f8 a0
def R0:=oD a0 f8
def a1j:=oA f8 c8
def i7:=oO f8 c8
def t0:=oA d5 a0
def f9:=oO d5 a0
def i6:=oD d5 a0
def D1:=oD a0 d5
def u5:=oO g9 a0
def q3:=oD g9 a0
def u4:=oO g7 a0
def q1:=oD g7 a0
def o8:=oO p3 c6
def w8:=oO p3 c7
def j3:=oO p3 c5
def k4:=oO p3 b0
def a0L:=oO p3 a0w
def A2:=oO p3 K9
def L5:=oO p3 L0
def k7:=oO p3 L1
def M0:=oO p3 c9
def E3:=oO p3 d5
def H0:=oD x5 c5
def H1:=oD x5 b0
def a0J:=oA x5 e7
def I2:=oA x5 d6
def I3:=oA x5 j6
def S3:=oA x5 d5
def S4:=oD x5 d5
def S5:=oD x5 g7
def P4:=oO A0 c7
def C5:=oD c7 A0
def x6:=oO A0 c5
def H2:=oO A0 b0
def H7:=oO A0 G5
def R6:=oD d6 A0
def j2:=oO A0 O5
def S8:=oO A0 d5
def T1:=oD d5 A0
def T2:=oO A0 g7
def a0K:=oO a0x c7
def L3:=oO a0x c5
def L4:=oO a0x b0
def q0:=oO a0x l8
def j5:=oO a0x p4
def A6:=oA i0 c5
def H3:=oD i0 c5
def a1c:=oA i0 b0
def H4:=oD i0 b0
def a1d:=oA i0 c8
def E7:=oO i0 c8
def a1h:=oA i0 f7
def D2:=oA i0 k0
def m8:=oA i0 c9
def T4:=oA i0 d5
def T5:=oD i0 d5
def T6:=oD i0 g9
def Q0:=oO A1 c7
def C7:=oD c7 A1
def H5:=oO A1 c5
def x7:=oO A1 b0
def H8:=oO A1 G6
def j1:=oO A1 O6
def S0:=oD c9 A1
def T8:=oO A1 d5
def U2:=oD d5 A1
def U3:=oO A1 g9
def C8:=oO l5 c5
def u3:=oO l5 b0
def x2:=oO l5 c8
def D3:=oO l5 e3
def y0:=oO l5 f5
def V0:=oO l5 d5
def V4:=oD d5 l5
def d8:=oA d0 c5
def i9:=oA d0 b0
def s1:=oA d0 c8
def B1:=oO d0 c8
def a0N:=oA d0 e7
def u6:=oA d0 d6
def n8:=oA d0 k2
def R7:=oD d0 G7
def s5:=oA d0 c9
def m9:=oA d0 e6
def S1:=oD d0 C2
def N4:=oA d0 f8
def y2:=oA d0 d5
def W3:=oD d5 d0
def V3:=oD d0 l5
def x8:=oO d9 c5
def H9:=oD c5 d9
def x9:=oO d9 b0
def I0:=oD b0 d9
def D5:=oO d9 e3
def R4:=oO d9 r7
def D7:=oO d9 f5
def R8:=oO d9 q2
def V7:=oO d9 f8
def J6:=oD d9 f8
def J5:=oA d9 d5
def w5:=oD d5 d9
def g6:=oO e4 b0
def R5:=oD b0 e4
def a1k:=oA e4 c8
def f4:=oO e4 c8
def a1x:=oA e4 c9
def e0:=oO e4 f8
def J7:=oO e4 g9
def m7:=oA d3 b0
def g5:=oD d3 b0
def l7:=oA d3 c9
def X1:=oD d3 c9
def X0:=oA d3 e9
def q5:=oD d3 e9
def J2:=oO d3 f5
def J4:=oD d3 f5
def k3:=oA d3 d5
def w4:=oD d3 g9
def W6:=oD d3 g7
def o9:=oD d3 e4
def w2:=oO k5 b0
def U9:=oO k5 f5
def w3:=oD d5 k5
def g4:=oO k5 g9
def w1:=oO n6 b0
def R9:=oO n6 g7
def a1n:=oA g0 c8
def e5:=oO g0 c8
def J8:=oO g0 g7
def W9:=oO g0 n6
def F0:=oA d1 c8
def n9:=oO d1 c8
def n0:=oA d1 d6
def X6:=oD d1 d6
def X5:=oA d1 e8
def q4:=oD d1 e8
def D9:=oO d1 e3
def J1:=oD d1 e3
def W8:=oD d1 g9
def X4:=oD d1 k5
def p0:=oD d1 g0
def U6:=oO k6 e3
def A9:=oA i8 c5
def M5:=oA i8 b0
def E8:=oA i8 a0
def s8:=oA i8 f7
def a1l:=oA i8 k0
def k9:=oA i8 c9
def m5:=oA i8 i0
def a2d:=oO i8 g0
def j8:=oO q7 b0
def j9:=oO q7 a0
def a2r:=oO q7 e3
def v6:=oO q7 c9
def f3:=oO q7 f5
def F1:=oO q7 l5
def F3:=oO q7 d1
def y8:=oA i5 c5
def y9:=oA i5 b0
def E9:=oA i5 a0
def a1m:=oA i5 k2
def m0:=oA i5 e6
def l0:=oA i5 d0
def a2e:=oO i5 g0
def a1U:=oA i5 d1
def v4:=oO q8 b0
def v5:=oO q8 a0
def z1:=oO q8 f8
def z3:=oO q8 e4
def a2a:=oO q8 g0
def a29:=oO q8 d1
def z0:=oA d7 d5
def h9:=oA d7 d0
def z2:=oA d7 d3
def O0:=oO d7 g0
def x4:=oA d7 d1
def g8:=oO k8 a0
def C0:=oO k8 d0
def a28:=oO k8 e4
def o0:=oO k8 g0
def t7:=oA d2 a0
def a1I:=oO d2 e3
def N0:=oA d2 c9
def a1Q:=oO d2 l5
def j0:=oA d2 d0
def N8:=oO d2 e4
def h8:=oA d2 d1
def a1K:=oO l9 e3
def B5:=oO l9 c9
def a1M:=oO l9 f5
def a23:=oO l9 f8
def l4:=oA d4 c6
def a1J:=oO d4 e3
def m6:=oA d4 c9
def a1L:=oO d4 f5
def N6:=oO d4 f8
def X9:=oD d5 G9
def a0O:=oA v1 i0
def L6:=oA v1 d3
def a0P:=oA r9 i0
def L7:=oA r9 d1
def M2:=oO I4 p3
def a0R:=oO a0D a0x
def y1:=oO a0E f5
def a0S:=oO a0E a0x
def a1o:=oO E6 b0
def a1p:=oO E6 a0
def a1q:=oO E6 c8
def a1v:=oO E6 f8
def F2:=oO E6 e4
def a1r:=oO M3 a0
def a1s:=oO M3 c8
def a1R:=oO M3 g0
def a1w:=oA q9 a0
def z4:=oA q9 d0
def a1t:=oA q9 d1
def a1P:=oA q9 i8
def B4:=oA q9 i5
def M6:=oA q9 d2
def a1u:=oO M4 c8
def x3:=oA v3 c9
def v8:=oA v3 i8
def a1C:=oA v3 i5
def M7:=oA v3 d4
def a1V:=oA a1b c9
def a1G:=oA a1b d0
def D8:=oO l6 b0
def I5:=oD b0 l6
def V9:=oO l6 f5
def J9:=oA w0 x5
def L9:=oA w0 d3
def L8:=oA w0 d1
def Y2:=oA p5 d0
def r8:=oO s7 a0x
def E4:=oO s7 e4
def a1D:=oO s7 q8
def M8:=oO y6 f8
def a1E:=oO y6 q8
def W0:=oA D0 c7
def K0:=oA D0 i0
def u9:=oO P8 A1
def J0:=oD s3 a0
def B7:=oO s3 e4
def a1S:=oO s3 q8
def U4:=oD f6 c6
def U5:=oD f6 b0
def Z3:=oA f6 c9
def q6:=oO f6 f5
def M1:=oO f6 f8
def a2t:=oA f6 d1
def a1T:=oO f6 q8
def a1N:=oO s0 f8
def o5:=oO s0 e4
def V1:=oA a0W d3
def A3:=oD a0W k5
def V8:=oA Q1 e6
def J3:=oA Q1 d5
def E0:=oO Q4 C2
def W2:=oO R1 d9
def w6:=oO D4 q2
def V6:=oD d5 D4
def A4:=oO D4 g9
def E5:=oO a0A p3
def s6:=oO a0B p3
def v0:=oO P3 A0
def u7:=oO C9 A0
def a1F:=oO a0I k8
def I8:=oD c5 h7
def N1:=oO h7 q7
def M9:=oO j4 c8
def B3:=oO j4 e4
def a1y:=oO j4 q8
def Z4:=oA p6 d0
def B2:=oO p7 c8
def a1z:=oO p7 l9
def I9:=oD w9 g7
def F4:=oA w9 i8
def N2:=oA w9 d2
def s2:=oA w9 d4
def Y6:=oA w9 v1
def a2n:=oO y7 d0
def C1:=oA A8 f7
def F6:=oA A8 i0
def a1H:=oA A8 d1
def a2x:=oA A8 v3
def a1Y:=oA n5 i0
def a20:=oA n5 i8
def u8:=oO z9 A1
def Z2:=oD d3 I6
def Y8:=oD d1 I6
def U7:=oD j7 c0
def v7:=oA j7 c5
def U8:=oD j7 c5
def Y0:=oA j7 d6
def i4:=oO j7 q7
def a2p:=oA j7 d7
def a1W:=oO j7 k8
def a2C:=oA p8 e6
def a2q:=oA p8 d0
def t8:=oO p8 g0
def k1:=oO f2 l5
def W4:=oO f2 d9
def a08:=oO f2 k5
def X7:=oD f2 k5
def a09:=oO f2 k6
def X2:=oD f2 k6
def B6:=oO A7 e4
def V2:=oA a0Z d1
def a1O:=oO a1f c8
def F5:=oA r0 i5
def n4:=oA r0 d2
def N3:=oA r0 d4
def Y1:=oA r0 w0
def F7:=oA B0 d0
def a1X:=oA B0 d1
def a1Z:=oA v9 d0
def a21:=oA v9 i5
def E2:=oO o6 G8
def w7:=oO D6 r7
def V5:=oD d5 D6
def N5:=oO a1i c8
def a2f:=oO a1i q8
def a27:=oO a1i k8
def A5:=oA i3 d5
def O1:=oO i3 q8
def N7:=oA i3 d4
def a2h:=oO a1j e4
def a22:=oA i7 c7
def a2s:=oA i7 d0
def r5:=oO i7 e4
def K8:=oD Q9 t0
def E1:=oA f9 c0
def y3:=oA f9 c6
def a0e:=oD f9 e4
def a0j:=oD f9 g0
def a0r:=oD f9 I6
def a05:=oD f9 o6
def a0a:=oD f9 t0
def W7:=oD u5 c0
def Y4:=oA u5 d6
def K4:=oD u5 k5
def K3:=oD u5 R0
def y5:=oD u5 t0
def W5:=oD u4 c6
def Z6:=oA u4 c9
def K5:=oD u4 k6
def K7:=oD u4 R0
def y4:=oD u4 t0
def U0:=oD k7 e9
def X3:=oD k7 g7
def a0l:=oD f9 k7
def a0m:=oO k7 q1
def S6:=oO H0 b0
def I7:=oO H1 c5
def S7:=oA x6 c6
def S9:=oD x6 b0
def T0:=oD H2 c5
def a06:=oA H7 f9
def a03:=oO j2 e3
def a0b:=oO j2 g7
def t9:=oO L4 y7
def X8:=oD j5 g9
def a0f:=oD f9 j5
def a0g:=oO j5 q3
def a1A:=oO A6 c8
def a1B:=oO a1c c8
def T7:=oO H4 c5
def z6:=oA E7 c9
def a24:=oA D2 i8
def a2b:=oA m8 i8
def T9:=oD H5 b0
def U1:=oD x7 c5
def a07:=oA H8 f9
def a04:=oO j1 f5
def a0c:=oO j1 g9
def z5:=oO y0 q7
def a2k:=oA y0 d2
def a2i:=oA d8 i5
def B8:=oO d8 q8
def a2j:=oA i9 i5
def a2v:=oA i9 d7
def B9:=oO i9 k8
def G1:=oO s1 c9
def F8:=oA B1 e6
def a2o:=oA B1 q9
def z8:=oA B1 i7
def a25:=oA n8 i5
def a0T:=oO s5 c0
def K1:=oO s5 c5
def a2c:=oA m9 i5
def Z5:=oD c9 H9
def Y3:=oD d6 I0
def O2:=oO g6 q8
def N9:=oA g6 d2
def a0d:=oA R5 d3
def a2l:=oO a1k f8
def a26:=oA f4 c6
def F9:=oA f4 c9
def a2m:=oA f4 A8
def O3:=oO f4 N4
def Z9:=oD c9 e0
def a0k:=oD e0 g0
def s9:=oO e0 q8
def a0o:=oD f9 e0
def Y5:=oD d6 m7
def a0i:=oD f9 m7
def Z7:=oO l7 c0
def Z8:=oD c0 l7
def a0p:=oD d6 l7
def a02:=oO X1 f8
def a00:=oO q5 c7
def a01:=oD c7 q5
def K6:=oO w4 n7
def K2:=oO W6 i6
def Y9:=oD w2 e8
def a2g:=oA n9 c6
def r6:=oA n9 d8
def Y7:=oD c6 n0
def a0q:=oD c9 n0
def Z0:=oO q4 c7
def Z1:=oD c7 q4
def a2y:=oO k9 a1i
def G2:=oO j9 N4
def a2B:=oA a2r n9
def a2z:=oO m0 a1i
def a2u:=oO h9 c6
def a2w:=oO h9 b0
def a2G:=oA h9 n9
def G3:=oO N0 a1x
def a2D:=oA j0 q9
def a2F:=oA a1J j7
def a0h:=oA u9 c0
def G0:=oA o5 c6
def a0n:=oA v0 c6
def a2A:=oA r5 c6
def a2E:=oO a2v c6
def a0s:=oD c7 a0d
def a0u:=oD c7 a0k
def a0v:=oA K6 c7
def a0t:=oA K2 c7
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
([c0,c6,c7],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xfffcf800fffcf800fffcf800fffcf800
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x11111111,4,[2, 3, 4]),(0x22222222,4,[2, 3, 4]),(0xa0a0a0a,4,[1, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc0000000000000000000000000000000000000304f8000304f8000304f8000304f800000000000000000000000000000000000030780000307800003078000030780000000000000000000000000000000000000c1800000c1800000c1800000c18000000000000000000000000000000000000040800000408000004080000040800))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,982]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([c0,c6,c7,c5,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([g7,c0,c6,c7,c5,b0],0x1000000000000000),
([g9,c0,c6,c7,c5,b0],0x1000000000000000),
([c0,c6,c7,f8,c5,b0],0x1000000000000000),
([c0,c6,c7,c5,b0,d5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([g7,g9,c0,c6,c7],0x10000000000),
([o6,c0,c6,c5,b0],0x10000000000),
([z9,c0,c7,c5,b0],0x10000000000),
([c0,c6,c5,v9,b0],0x10000000000),
([c0,c7,c5,n5,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D3 : List StD := []
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := by intro s h; cases h
theorem b1_C4x0:lv true b1_T b1_t 3 b1_D3 b1_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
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
def b2_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b2_B b0_B b0_L (by decide +kernel)
def b2_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D4 : List StD := ([
([c0,c6,c7,c5],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xfee0fee0fee0fee0fee0fee0fee0fee0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x1e001e001e001e001e001e001e001e000000000000000000000000000000000010e010e010e010e010e010e010e010e000000000000000000000000000000000046004600460046004600460046004600000000000000000000000000000000002200220022002200220022002200220))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D4 : List StD := ([
([c0,c6,c7,c5],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
def b4_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([c0,c6,c7,c5],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b5_B b0_B b0_L (by decide +kernel)
def b5_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D4 : List StD := ([
([c0,c6,c7,c5],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_L : LowN true b5_R b5_T 5 := lowSearch b5_B b5_I4 (by decide +kernel)
def b6_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D3 : List StD := ([
([c0,c6,c7,c5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D2 : List StD := []
theorem b6_I2 : LevelN true b6_T 2 b6_D2 := by intro s h; cases h
theorem b6_C3x0:lv true b6_T b6_t 2 b6_D2 b6_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := levelStep b6_B b6_W b6_I2 (chunks 24 b6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C3x0
  ))
theorem b6_L : LowN true b6_R b6_T 4 := lowSearch b6_B b6_I3 (by decide +kernel)
def b7_T : Nat := 0xffffffeeffa0c000ffffffeeffa0c000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,1,33)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x5555555555555555,7,[2, 1, 4, 3, 5]) := mkSlice (w:=0) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0x3333333333333333,7,[2, 0, 3, 4, 5]) := mkSlice (w:=0) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0x101010101010101,4,[3, 4, 5]) := mkSlice (w:=0) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S3 : SliceN true b7_R b7_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S4 : SliceN true b7_R b7_T (0x5050505050505050,5,[1, 4, 3, 5]) := mkSlice (w:=4) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S5 : SliceN true b7_R b7_T (0x555500005555,5,[2, 1, 3, 5]) := mkSlice (w:=0) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S6 : SliceN true b7_R b7_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S7 : SliceN true b7_R b7_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S8 : SliceN true b7_R b7_T (0x33003300330033,5,[2, 0, 4, 5]) := mkSlice (w:=0) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S9 : SliceN true b7_R b7_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S10 : SliceN true b7_R b7_T (0xf000f000f000f0,5,[1, 0, 4, 5]) := mkSlice (w:=4) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S11 : SliceN true b7_R b7_T (0xf0f00000f0f0,5,[0, 1, 3, 5]) := mkSlice (w:=4) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S12 : SliceN true b7_R b7_T (0xf0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0x5555555555555555,7,[2, 1, 4, 3, 5]),(0x3333333333333333,7,[2, 0, 3, 4, 5]),(0x101010101010101,4,[3, 4, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x5050505050505050,5,[1, 4, 3, 5]),(0x555500005555,5,[2, 1, 3, 5]),(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x3030303030303030,5,[0, 3, 4, 5]),(0x33003300330033,5,[2, 0, 4, 5]),(0xcccccccc,5,[0, 2, 4, 3]),(0xf000f000f000f0,5,[1, 0, 4, 5]),(0xf0f00000f0f0,5,[0, 1, 3, 5]),(0xf0f0f0f0,4,[0, 1, 3, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,b7_S3,b7_S4,b7_S5,b7_S6,b7_S7,b7_S8,b7_S9,b7_S10,b7_S11,b7_S12,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(3,[]),(5,[]),(8,[]),(10,[]),(9,[]),(4,[]),(11,[]),(0,[]),(1,[]),(7,[]),(0,[(1,3,4)]),(0,[(2,3,4)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(5,[(0,0,1)]),(8,[(0,0,1)]),(6,[(2,0,3)]),(5,[(0,0,2)]),(10,[(1,0,2)]),(11,[(1,0,2)]),(6,[(1,0,3)]),(3,[(1,0,3)]),(7,[(1,0,1)]),(3,[(2,0,3)]),(3,[(1,1,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(9,[(2,0,3)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(0,[(3,3,4)]),(8,[(0,0,2)]),(8,[(1,0,3)]),(8,[(2,0,3)]),(1,[(3,3,4)]),(12,[]),(6,[(0,0,2)]),(0,[(1,3,4),(3,1,5)]),(10,[(3,0,3)]),(0,[(1,3,4),(3,2,5)]),(9,[(0,0,2)]),(1,[(1,3,4),(3,1,5)]),(11,[(3,0,3)]),(1,[(1,3,4),(3,2,5)]),(3,[(2,1,3)]),(6,[(3,0,2)]),(9,[(1,0,3)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(0,[(0,3,4),(1,3,4)]),(1,[(0,3,4),(1,3,4)]),(5,[(1,0,3),(0,2,4)]),(9,[(1,0,3),(0,2,4)]),(8,[(1,0,3),(0,2,4)]),(6,[(1,0,3),(0,2,4)]),(0,[(0,3,4),(1,2,5),(1,3,4)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(1,[(0,3,4),(1,2,5),(1,3,4)]),(1,[(0,3,4),(1,3,4),(3,5,6)])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(8,0),(0,23),(0,14),(0,12),(12,0)],0x1000000fff00000010000000000000000000000000000000000000000000011004f3a0c00000011004f3a0c0000000000000000000000000000000000000044006cfa0c00000044006cfa0c0000000000000000000000000000000000008802f8eff80000008802f8eff8000000000000000000000000000000000000000000011004000ff000000110040000000000000000000000000000000000000005f3fee00000000005f3fee00000000000000000000000000000000000000000011004e3fa000000011004e3fa0000000000000000000000000000000000000000011005f20c000000011005f20c000000000000000000000000000000000000000010005a0c0000000010005a0c00000000000000000000000000000000000000000440120c000000000440120c000000000000000000000000000000000000000002200a040000000002200a04000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,982]
def b7_P : List Nat := [37,26,27,22,18,29,20,23,12,14,25,24,48,21,38,42,49,40,19,28,31,35,44,32,36,33,58,60,30,46,39,43,50,57,59,41,47,45,51,52,15,13,53,54,55,56,16,17,34]
noncomputable def b7_D9 : List StD := ([
([c0,c6,c7,c5,b0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D8 : List StD := ([
([d9,c0,c6,c5,b0,a0],0x1000000000000000),
([e9,c0,c7,c5,b0,a0],0x1000000000000000),
([e8,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c5,b0,a0,d0],0x1000000000000000),
([c0,c7,c5,b0,c9,a0],0x1000000000000000),
([c6,c7,c5,d6,b0,a0],0x1000000000000000),
([d9,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([n6,c0,c6,c7,c5,b0,a0],0x10000000000005a000000000),
([n7,c0,c6,c7,c5,b0,a0],0x100000000059000000000000),
([q2,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g7,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([k6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([r7,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g9,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([k5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([G7,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([C2,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([G8,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([G6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([O6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([O7,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([A1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([G5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([O4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([O5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([A0,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,e7,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,e3,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,f5,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,l5,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,G4,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,f7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,f8,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,e4,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,k0,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,k2,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,g0,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,j6,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,c9,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,e6,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,x5],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,i0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,d0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,d3],0x100000000000000001900190190190),
([c0,c6,c7,c5,b0,a0,d1],0x1000000000001a001a01a01a000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D7 : List StD := ([
([n7,k6,c0,c6,c7,c5],0x1000000000000000),
([n6,k5,c0,c6,c7,b0],0x1000000000000000),
([g7,g9,c0,c6,c7,a0],0x1000000000000000),
([d9,G8,c0,c6,c5,b0],0x1000000000000000),
([q2,C2,c0,c6,c5,a0],0x1000000000000000),
([d9,e9,c0,c5,b0,a0],0x1002e02e000000000000),
([d9,e8,c6,c5,b0,a0],0x102d002d000000000000),
([R0,c0,c6,c7,c5,b0],0x1000000000000000),
([R5,c0,c6,c7,c5,a0],0x1000000000000000),
([R9,c0,c6,c7,b0,a0],0x1000000000000000),
([e9,e8,c7,c5,b0,a0],0x1000000000000000),
([d9,c0,c6,c5,b0,a0],0x1000000000000000),
([d9,c0,c6,c5,b0,d0],0x1000000000000000),
([R8,c0,c6,c5,b0,a0],0x1000000000000000),
([R4,c0,c6,c5,b0,a0],0x1000000000000000),
([Q9,c0,c6,c5,b0,a0],0x1000000000000000),
([O8,c0,c6,c5,b0,a0],0x1000000000000000),
([C3,c0,c6,c5,b0,a0],0x1000000000000000),
([C6,c0,c6,c5,b0,a0],0x1000000000000000),
([o6,c0,c6,c5,b0,a0],0x1000000000000000),
([C5,c0,c6,c5,b0,a0],0x10002d000000000000),
([P2,c0,c6,c5,b0,a0],0x1000000000000000),
([c0,C7,c6,c5,b0,a0],0x10002e000000000000),
([c0,P7,c6,c5,b0,a0],0x1000000000000000),
([n7,c0,c7,c5,c9,a0],0x1000000000000000),
([H8,c0,c7,c5,b0,a0],0x1000000000000000),
([j1,c0,c7,c5,b0,a0],0x1000002a02a000000000),
([n6,c6,c7,d6,b0,a0],0x1000000000000000),
([c0,c6,G9,c5,b0,a0],0x10005f68000000000000),
([d9,c0,c5,b0,c9,a0],0x10000000001b01b00000),
([e9,c0,c5,b0,a0,d0],0x10000069000500500000),
([C6,c0,c5,b0,c9,a0],0x1000000000000000),
([H7,c6,c7,c5,b0,a0],0x1000000000000000),
([j2,c6,c7,c5,b0,a0],0x1000002f02f000000000),
([H8,c0,c5,b0,a0,d0],0x1000000000000000),
([d9,c6,c5,d6,b0,a0],0x1000000001b001b00000),
([e8,c6,c5,b0,a0,d0],0x10003d00000606000000),
([C3,c6,c5,d6,b0,a0],0x1000000000000000),
([c0,c6,D5,c5,b0,a0],0x1000000000000000),
([c0,c6,l6,c5,b0,a0],0x10002b000000000000),
([c0,c6,D7,c5,b0,a0],0x1000000000000000),
([c0,c6,h7,c5,b0,a0],0x10003a000000000000),
([c0,c6,f2,c5,b0,a0],0x1000000000000000),
([R6,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,S0,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,c5,g0,d1],0x1000000000000000),
([c0,c6,c7,e4,b0,d3],0x1000000000000000),
([c0,c6,l5,c5,b0,d0],0x1000000000000000),
([c0,c6,c7,c5,b0,i3],0x1000000000000000),
([R2,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,S1,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,c5,g6,a0],0x1000000000000000),
([c0,c6,R7,c5,b0,a0],0x1000000000000000),
([c0,R3,c7,c5,b0,a0],0x1000000000000000),
([Q2,c6,c7,c5,b0,a0],0x1000000000000000),
([Q6,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,Q3,c7,c5,b0,a0],0x1000000000000000),
([c0,Q7,c7,c5,b0,a0],0x1000000000000000),
([P5,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,P6,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,b0,k3,a0],0x1000000000000000),
([c0,c6,Q0,c5,b0,a0],0x1000000000000000),
([c0,c6,P1,c5,b0,a0],0x1000000000000000),
([c0,c6,P4,c5,b0,a0],0x1000000000000000),
([c0,P0,c7,c5,b0,a0],0x1000000000000000),
([H7,c6,c5,b0,a0,d0],0x1000000000000000),
([e9,c7,c5,d6,b0,a0],0x10505000001e01e01e000000),
([e8,c7,c5,b0,c9,a0],0x106000600070700700000),
([c0,c6,c5,v9,b0,a0],0x1000000000000000),
([c0,c6,c5,n8,b0,a0],0x1000000000000000),
([c0,c6,c5,b0,m9,a0],0x1000000000000000),
([c0,q0,c5,b0,a0,d0],0x1000000000000000),
([A2,c6,c5,b0,a0,d0],0x1000000000000000),
([c0,c6,c5,b0,a0,d0],0x1000000000000000),
([c0,c7,p9,c5,b0,a0],0x1000000000000000),
([c6,c7,H6,c5,b0,a0],0x1000000000000000),
([c0,c7,c5,n5,b0,a0],0x1000000000000000),
([c0,c7,c5,D2,b0,a0],0x1000000000000000),
([c0,h7,c5,b0,c9,a0],0x1000000000000000),
([c0,c7,c5,b0,m8,a0],0x1000000000000000),
([c0,c7,c5,b0,c9,a0],0x1000000000000000),
([c0,c7,c5,c9,a0,d1],0x1000000000003000303),
([c6,l6,c5,d6,b0,a0],0x1000000000000000),
([c6,c7,c5,I1,b0,a0],0x1000000000000000),
([c6,c7,c5,I2,b0,a0],0x1000000000000000),
([c6,c7,c5,d6,b0,a0],0x1000000000000000),
([c6,c7,c5,b0,I3,a0],0x1000000000000000),
([c6,c7,d6,b0,a0,d3],0x1000000000002002002),
([c0,c5,b0,c9,a0,d0],0x1000000000000000183d),
([c6,c5,d6,b0,a0,d0],0x100000000000001e181c00),
([c7,c5,d6,b0,c9,a0],0x10040000040000740071e007),
([d9,n6,c0,c6,c5,b0,a0],0x1000002e000000000000010001),
([d9,n7,c0,c6,c5,b0,a0],0x10000000002d00000000100001),
([d9,g7,c0,c6,c5,b0,a0],0x1000002e00000000000000001),
([d9,g9,c0,c6,c5,b0,a0],0x10000000002d0000000000001),
([d9,G7,c0,c6,c5,b0,a0],0x10000000000010000000000),
([d9,C2,c0,c6,c5,b0,a0],0x10000000000010000000000),
([e9,k6,c0,c7,c5,b0,a0],0x10000000005000000039000039039),
([e9,k5,c0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,A0,c0,c7,c5,b0,a0],0x1000000000000000000000),
([k6,e8,c6,c7,c5,b0,a0],0x1000000000000000000000),
([e8,k5,c6,c7,c5,b0,a0],0x10000000060000000038000038038),
([e8,A1,c6,c7,c5,b0,a0],0x1000000000000000000000),
([Q1,c0,c6,c7,c5,b0,a0],0x100001000000000000000100),
([Q5,c0,c6,c7,c5,b0,a0],0x100001000000000000000100),
([i6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([p5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([H1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([H4,c0,c6,c7,c5,b0,a0],0x1000000003903900000000000390),
([g5,c0,c6,c7,c5,b0,a0],0x10000000000004c000000000),
([k6,c0,c6,c7,c5,b0,d3],0x1000000000000000000000),
([n7,c0,c6,c7,c5,d5,a0],0x1000000000000000000000),
([p6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([H0,c0,c6,c7,c5,b0,a0],0x1000000000000380380000000038),
([H3,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g4,c0,c6,c7,c5,b0,a0],0x10000000004e000000000000),
([k5,c0,c6,c7,c5,b0,d1],0x1000000000000000000000),
([g9,c0,c6,c7,c5,a0,d1],0x1000000000000000000000),
([n6,c0,c6,c7,b0,d5,a0],0x1000000000000000000000),
([g7,c0,c6,c7,b0,a0,d3],0x1000000000000000000000),
([d9,c0,c6,f8,c5,b0,a0],0x10000000000000000000100),
([d9,c0,c6,H9,c5,b0,a0],0x1001001000000000000010000),
([d9,c0,c6,c5,x8,b0,a0],0x10010101000000000000010000),
([d9,c0,c6,c5,k2,b0,a0],0x10010000000000000000000),
([d9,c0,c6,c5,I0,b0,a0],0x1010100000000000000000100),
([d9,c0,c6,c5,b0,x9,a0],0x10101000100000000000000100),
([d9,c0,c6,c5,b0,e6,a0],0x10100000000000000000000),
([d9,c0,c6,c5,b0,d5,a0],0x10000000000000000010000),
([d9,c0,c6,c5,b0,a0,d0],0x1000000000000000000000),
([d9,c0,c6,c5,b0,a0,d3],0x100000000000000001000100),
([d9,c0,c6,c5,b0,a0,d1],0x100000000000000001001000),
([o6,c0,c6,c5,b0,d5,a0],0x10100000000000000000000),
([e9,c0,c7,c5,d6,b0,a0],0x1005005000500000000000000),
([d9,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([n6,c0,c7,c5,b0,c9,a0],0x10000000000000040000000),
([g7,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([e9,c0,c7,c5,b0,d5,a0],0x1000000000000000000000),
([e9,c0,c7,c5,b0,a0,x5],0x10000000050000000000000),
([e9,c0,c7,c5,b0,a0,d3],0x10000000000000050000000),
([e9,c0,c7,c5,b0,a0,d1],0x100000000000000001a01a00001a),
([r7,c0,c7,c5,b0,c9,a0],0x1000000000000007007070000),
([p6,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([j1,c0,c7,c5,b0,a0,d3],0x100000002a00003f00020000000),
([d9,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([n7,c6,c7,c5,d6,b0,a0],0x10000000000002c000000000),
([q2,c6,c7,c5,d6,b0,a0],0x10000000000001e00001e001e000),
([p5,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([g9,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([e8,c6,c7,c5,b0,c9,a0],0x1060600000600000000000000),
([e8,c6,c7,c5,b0,d5,a0],0x1000000000000000000000),
([e8,c6,c7,c5,b0,a0,i0],0x10000000060000000000000),
([e8,c6,c7,c5,b0,a0,d3],0x1000000000000000019019000019),
([e8,c6,c7,c5,b0,a0,d1],0x10000000000000600000000),
([j2,c6,c7,c5,b0,a0,d1],0x100000002f00004800300000000),
([c0,c6,c7,c5,x8,b0,a0],0x100010100000000000000000),
([c0,c6,c7,c5,w3,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,w4,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,P9,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,H5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,P3,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,x6,b0,a0],0x100000000000000000190190190190),
([c0,c6,c7,c5,u2,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,C8,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,x9,a0],0x100100010000000000000000),
([c0,c6,c7,c5,b0,w1,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,w2,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,P8,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,x7,a0],0x10000000000001a01a01a01a000000),
([c0,c6,c7,c5,b0,O9,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,H2,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,s3,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,u3,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,k3,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,g6,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,u4],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,u5],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,Q4],0x100000001010000000000000),
([c0,c6,c7,c5,b0,a0,Q8],0x100000001010000000000000),
([c0,c6,c7,c5,b0,a0,f6],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,j7],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,i3],0x1000000000000000000000),
([c0,j5,c7,c5,b0,a0,d3],0x100000000000000001f0001f00),
([c0,c6,c7,c5,b0,a0,d3],0x1000000000000000000000),
([k7,c6,c7,c5,b0,a0,d1],0x10000000000028002800000000),
([c0,c6,c7,c5,b0,a0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,f9],0x1000000000000000000000),
([c0,c6,c7,c5,b0,d3,d1],0x1000000000000000000000),
([c0,c6,c7,c5,d5,a0,d1],0x1000000000000000000000),
([c0,c6,c7,b0,d5,a0,d3],0x1000000000000000000000),
([c0,e3,c7,c5,b0,c9,a0],0x1000000000000000000000),
([c0,h7,c7,c5,b0,c9,a0],0x1000000000000000000000),
([c6,l6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c6,f5,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,c6,c5,b0,d5,a0,d0],0x1000000000000000000000),
([c0,c6,c5,b0,a0,d0,d3],0x1000000000000000000000),
([c0,c6,c5,b0,a0,d0,d1],0x1000000000000000000000),
([c0,c7,j4,c5,b0,c9,a0],0x1000000000000000000000),
([c6,c7,c5,C4,d6,b0,a0],0x1000000000000000000000),
([c0,c7,c5,b0,c9,d5,a0],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,d3],0x10000000000000000000020),
([c0,c7,c5,b0,c9,a0,d1],0x1000000000000000000000),
([c6,c7,c5,d6,b0,d5,a0],0x1000000000000000000000),
([c6,c7,c5,d6,b0,a0,d3],0x1000000000000000000000),
([c6,c7,c5,d6,b0,a0,d1],0x10000000000000000003000),
([n6,n7,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([g7,k6,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([k6,r7,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([q2,k5,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([g9,k5,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([g9,A1,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([g7,A0,c0,c6,c7,c5,b0,a0],0x10000000000000000000000000000),
([k6,c0,c6,e3,c7,c5,b0,a0],0x10000000000000000000000000000),
([k5,c0,c6,f5,c7,c5,b0,a0],0x10000000000000000000000000000),
([d9,c0,c6,c7,c5,b0,d5,a0],0x100000000000000000000000100000),
([i6,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([R1,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([D1,c0,c6,c7,c5,b0,d5,a0],0x100000000100000000000000000000),
([k6,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([D4,c0,c6,c7,c5,b0,a0,d3],0x100000000000000000000000001000),
([q3,c0,c6,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([d9,c0,c6,c7,c5,b0,a0,d3],0x100000000000000000000000001000),
([n7,c0,c6,c7,c5,b0,a0,d3],0x1000000000005900000000000000000),
([D6,c0,c6,c7,c5,b0,a0,d1],0x100000000000000000000000010000),
([q1,c0,c6,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([d9,c0,c6,c7,c5,b0,a0,d1],0x100000000000000000000000010000),
([n6,c0,c6,c7,c5,b0,a0,d1],0x100000000000000005a000000000000),
([q2,c0,c6,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([g7,c0,c6,c7,c5,b0,a0,x5],0x10000000000000000000000000000),
([g7,c0,c6,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([g5,c0,c6,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([r7,c0,c6,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([k5,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([g9,c0,c6,c7,c5,b0,a0,i0],0x10000000000000000000000000000),
([g9,c0,c6,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([g4,c0,c6,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([G6,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([z9,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([A1,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([G5,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([C9,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([A0,c0,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([c0,c6,e7,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([c0,c6,e3,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([c0,c6,f5,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([c0,c6,f2,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([c0,c6,l5,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([c0,c6,D3,c7,c5,b0,a0,d3],0x10000000000000000000000000000),
([c0,c6,y0,c7,c5,b0,a0,d1],0x10000000000000000000000000000),
([c0,c6,c7,e0,c5,b0,a0,d1],0x1000000000000000000001a00000000),
([c0,c6,c7,c5,d6,b0,d5,a0],0x10000000000000000000000000000),
([c0,c6,c7,c5,m7,b0,a0,d3],0x1000000000000000000000000019000),
([c0,c6,c7,c5,b0,c9,d5,a0],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,t0,d5,a0],0x100000000000010000000000000000),
([c0,c6,c7,c5,b0,d5,w0,a0],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,D0,a0],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,x5],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,i0],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,d3],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,d1],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,f9],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d3,d1],0x1000000000000000001a0000019000000),
([c0,c6,c7,c5,b0,a0,d3,f9],0x1000000000000000000000019000000),
([c0,c6,c7,c5,b0,a0,d1,f9],0x100000000000000001a000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([p0,c0,c6,c7,c5],0x10000000000),
([o9,c0,c6,c7,b0],0x10000000000),
([V3,c0,c6,c5,b0],0x10000000000),
([c0,c6,c7,g6,d3],0x10000000000),
([c0,c6,c7,k3,d1],0x10000000000),
([I6,c7,c5,b0,a0],0x10000000000),
([A2,q0,c5,b0,a0],0x10000000000),
([c0,c5,b0,s5,a0],0x10000070001829001829),
([c6,c5,u6,b0,a0],0x10001e00000181c0181c0),
([d9,g7,g9,c0,c6,a0],0x1000000000000000),
([p0,c0,c6,c7,c5,d1],0x1000000000000000),
([o9,c0,c6,c7,b0,d3],0x1000000000000000),
([d9,e9,c5,d6,b0,a0],0x10000500001b000500500),
([e8,j1,c7,c5,b0,a0],0x100006000000000003f),
([d9,e8,c5,b0,c9,a0],0x1006000000001b02906000),
([e9,e8,c5,b0,a0,d0],0x10000000490005049003d00),
([V8,c0,c6,c5,b0,a0],0x1000000000000000),
([J6,c0,c6,c5,b0,i3],0x1000000000000000),
([d9,c0,c6,c5,b0,i3],0x1000000000000000),
([e9,C3,c5,d6,b0,a0],0x10000500050000001c001c),
([e8,C6,c5,b0,c9,a0],0x100600000600000290007),
([e9,j2,c7,c5,b0,a0],0x1000050000000000048),
([p6,c0,h7,c5,b0,a0],0x1000000000000000),
([p5,c6,l6,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,c5,k3,d1],0x1000000000000000),
([c0,c6,c7,b0,g6,d3],0x1000000000000000),
([c0,c6,c7,d5,d3,d1],0x1000000000000000),
([e9,l6,c5,d6,b0,a0],0x1005005000500000000),
([n7,c7,c5,d6,c9,a0],0x10000402c00402c02c00402c02c00),
([e8,h7,c5,b0,c9,a0],0x1060600000600000000),
([e8,c7,c5,c9,a0,d1],0x100060060006060000030),
([n6,c7,d6,b0,c9,a0],0x100400003e0403e003e0403e0040),
([e9,c7,d6,b0,a0,d3],0x100050050005005000200),
([c0,c6,V7,c5,b0,a0],0x1000000000000000),
([d9,c5,d6,b0,c9,a0],0x100400001b0401b000701b001b0),
([e9,c5,d6,b0,a0,d0],0x1000051c000050001c001801c0),
([e8,c5,b0,c9,a0,d0],0x10029600060000002900290018),
([j1,c7,d6,b0,a0,d3],0x10004d02020004d0020002002),
([c0,c6,c5,b0,w5,a0],0x10010010000100001000),
([c0,c6,c5,b0,y2,a0],0x1000000000000000),
([c0,c6,c5,b0,a0,E0],0x1000000000000000),
([c0,c6,c5,b0,a0,q6],0x1000000000000000),
([j2,c7,c5,c9,a0,d1],0x10030300400040300000303),
([c0,c7,c5,b0,q5,a0],0x1000000000000000),
([c0,c7,c5,b0,u9,a0],0x1000000000000000),
([c0,f2,c5,b0,c9,a0],0x10000003a000000000),
([c0,c7,c5,b0,l7,a0],0x10000000000000020),
([c0,c7,c5,c9,s3,a0],0x1000000000000000),
([k7,c7,c5,c9,a0,d1],0x100028002800290280280030000),
([c0,c7,c5,c9,d3,d1],0x10000000000000040),
([c6,c7,c5,q4,b0,a0],0x1000000000000000),
([c6,c7,c5,v0,b0,a0],0x1000000000000000),
([c6,f2,c5,d6,b0,a0],0x1000002b0000000000),
([c6,c7,c5,n0,b0,a0],0x10000000000003000),
([c6,c7,d6,u2,b0,a0],0x1000000000000000),
([j5,c7,d6,b0,a0,d3],0x10001f001f001c01f001f020000),
([c6,c7,d6,b0,d3,d1],0x100000000000001d00),
([c7,c5,d6,c9,a0,d1],0x10003030000403000403030),
([c7,d6,b0,c9,a0,d3],0x10020004000200200402002),
([c5,d6,b0,c9,a0,d0],0x10470187000401c018700018004018003d),
([i6,D1,c0,c6,c7,c5,b0],0x1000000000000000000000),
([i6,k6,c0,c6,c7,c5,b0],0x1000000000000000000000),
([q3,g5,c0,c6,c7,c5,a0],0x1000000000000000000000),
([n7,g5,c0,c6,c7,c5,a0],0x1000000000000000000000),
([q2,g5,c0,c6,c7,c5,a0],0x1000000000000000000000),
([g7,H1,c0,c6,c7,c5,a0],0x1000000000000000000000),
([i6,k5,c0,c6,c7,c5,b0],0x1000000000000000000000),
([g5,g9,c0,c6,c7,c5,a0],0x1000000000000000000000),
([g9,k5,c0,c6,c7,c5,d1],0x1000000000000000000000),
([g7,k6,c0,c6,c7,b0,d3],0x1000000000000000000000),
([n6,n7,c0,c6,c7,d5,a0],0x1000000000000000000000),
([q1,g4,c0,c6,c7,b0,a0],0x1000000000000000000000),
([n6,g4,c0,c6,c7,b0,a0],0x1000000000000000000000),
([g7,g4,c0,c6,c7,b0,a0],0x1000000000000000000000),
([r7,g4,c0,c6,c7,b0,a0],0x1000000000000000000000),
([g9,H3,c0,c6,c7,b0,a0],0x1000000000000000000000),
([W3,i6,c0,c6,c5,b0,a0],0x1000000000000000000000),
([J5,i6,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,i6,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,A3,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,g5,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,n7,c0,c6,c5,d5,a0],0x10000000000000000010000),
([d9,A4,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,g4,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,g9,c0,c6,c5,a0,d1],0x1000000000000000000000),
([i6,o6,c0,c6,c5,b0,a0],0x1000000000000000000000),
([d9,n6,c0,c6,b0,d5,a0],0x10000000000000000010000),
([d9,g7,c0,c6,b0,a0,d3],0x1000000000000000000000),
([o6,z9,c0,c6,c5,b0,a0],0x1000000000000000000000),
([o6,C9,c0,c6,c5,b0,a0],0x1000000000000000000000),
([g5,c0,c6,f5,c7,c5,a0],0x1000000000000000000000),
([g7,C5,c0,c6,c5,b0,a0],0x10002d000000000000000000),
([g4,c0,c6,e3,c7,b0,a0],0x1000000000000000000000),
([g9,c0,C7,c6,c5,b0,a0],0x10002e000000000000000000),
([i6,e9,c0,c7,c5,b0,a0],0x1000000000000000000000),
([X1,g5,c0,c7,c5,b0,a0],0x1000000000000000000000),
([X0,g5,c0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,g5,c0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,k6,c0,c7,c5,b0,d3],0x10000000005000000000000),
([e9,H0,c0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,g4,c0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,k5,c0,c7,c5,b0,d1],0x1000000000000000000000),
([g7,p6,c0,c7,b0,c9,a0],0x1000000000000000000000),
([D4,j1,c0,c7,c5,b0,a0],0x1000000000000000000000),
([q3,j1,c0,c7,c5,b0,a0],0x1000000000000000000000),
([q2,j1,c0,c7,c5,b0,a0],0x1000002a0000000000000000),
([g5,j1,c0,c7,c5,b0,a0],0x1000000000000000000000),
([g9,j1,c0,c7,c5,b0,a0],0x1000000000000000000000),
([p5,g9,c6,c7,c5,d6,a0],0x1000000000000000000000),
([g7,j1,c0,c7,b0,a0,d3],0x10000000000000000000020),
([i6,e8,c6,c7,c5,b0,a0],0x1000000000000000000000),
([H4,e8,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g5,e8,c6,c7,c5,b0,a0],0x1000000000000000000000),
([k6,e8,c6,c7,c5,b0,d3],0x1000000000000000000000),
([X6,g4,c6,c7,c5,b0,a0],0x1000000000000000000000),
([X5,g4,c6,c7,c5,b0,a0],0x1000000000000000000000),
([e8,g4,c6,c7,c5,b0,a0],0x1000000000000000000000),
([e8,k5,c6,c7,c5,b0,d1],0x10000000060000000000000),
([d9,g7,c0,c5,b0,c9,a0],0x10000000000000001b000000),
([d9,e9,c0,c5,b0,d5,a0],0x1000000000000000000000),
([d9,e9,c0,c5,b0,a0,d3],0x10000000000500000000000),
([d9,e9,c0,c5,b0,a0,d1],0x10000000500000000000000),
([D6,j2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([q1,j2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g7,j2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([r7,j2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g4,j2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g9,j2,c6,c7,c5,a0,d1],0x10000000000000000000030),
([d9,g9,c6,c5,d6,b0,a0],0x10000000000000001b000000),
([d9,e8,c6,c5,b0,d5,a0],0x1000000000000000000000),
([d9,e8,c6,c5,b0,a0,d3],0x10000000600000000000000),
([d9,e8,c6,c5,b0,a0,d1],0x10000000006000000000000),
([g9,c0,c6,D5,c5,b0,a0],0x1000000000000000000000),
([g7,c0,c6,D7,c5,b0,a0],0x1000000000000000000000),
([i6,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([D1,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([q3,c0,j5,c7,c5,b0,a0],0x1000000000000000000000),
([q1,k7,c6,c7,c5,b0,a0],0x1000000000000000000000),
([J3,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([J0,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([i6,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([n7,c0,c6,c7,c5,w1,a0],0x1000000000000000000000),
([n6,c0,c6,c7,w3,b0,a0],0x1000000000000000000000),
([S4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([T5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([q1,c0,c6,c7,c5,g0,d1],0x1000000000000000000000),
([q3,c0,c6,c7,e4,b0,d3],0x1000000000000000000000),
([i6,c0,c6,c7,c5,b0,d3],0x1000000000000000000000),
([i6,c0,c6,c7,c5,b0,d1],0x1000000000000000000000),
([i6,c0,c6,c7,c5,b0,f9],0x1000000000000000000000),
([k6,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([A3,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([T9,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([S9,c0,c6,c7,c5,b0,a0],0x10000000000004c000000000),
([V1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g5,c0,j5,c7,c5,b0,a0],0x1000000000000000000000),
([U5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g5,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([k6,c0,c6,c7,c5,b0,u4],0x1000000000000000000000),
([g5,c0,c6,c7,e4,b0,d3],0x1000000000000000000000),
([k6,c0,c6,c7,c5,b0,f6],0x1000000000000000000000),
([k6,c0,j5,c7,c5,b0,d3],0x100000000000001f00000000),
([g7,c0,c6,c7,w4,b0,a0],0x1000000000000000000000),
([n7,c0,c6,f2,c5,d5,a0],0x1000000000000000000000),
([i6,c0,c6,c7,c5,d5,d1],0x1000000000000000000000),
([p5,c0,c6,c7,c5,d5,a0],0x1000000000000000000000),
([g5,c0,c6,c7,c5,d5,a0],0x1000000000000000000000),
([g5,c0,c6,c7,c5,a0,d1],0x1000000000004c0000000000),
([g5,c0,c6,c7,c5,a0,f9],0x1000000000000000000000),
([g5,c0,c6,c7,c5,d3,d1],0x1000000000000000000000),
([k5,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([A4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([U1,c0,c6,c7,c5,b0,a0],0x10000000004e000000000000),
([T0,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([V2,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([U8,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g4,k7,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([k5,c0,c6,c7,c5,b0,u5],0x1000000000000000000000),
([g4,c0,c6,c7,c5,g0,d1],0x1000000000000000000000),
([k5,c0,c6,c7,c5,b0,j7],0x1000000000000000000000),
([k5,k7,c6,c7,c5,b0,d1],0x100000000280000000000000),
([g9,c0,c6,c7,c5,w2,a0],0x1000000000000000000000),
([g9,c0,c6,c7,c5,x7,a0],0x1000000000000000000000),
([k5,c0,c6,c7,c5,d5,d1],0x1000000000000000000000),
([g9,c0,c6,c7,c5,d3,d1],0x1000000000000000000000),
([V4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([J4,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([J1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([g7,c0,c6,c7,x6,b0,a0],0x1000000000000000000000),
([z9,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([U3,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([n6,c0,c6,f2,b0,d5,a0],0x1000000000000000000000),
([i6,c0,c6,c7,b0,d5,d3],0x1000000000000000000000),
([k6,c0,c6,c7,b0,d5,d3],0x1000000000000000000000),
([g7,c0,c6,c7,b0,d3,d1],0x1000000000000000000000),
([n7,c0,c6,c7,d5,a0,d3],0x1000000000000000000000),
([n6,c0,c6,c7,d5,a0,d1],0x1000000000000000000000),
([g5,c0,c6,c7,d5,a0,d3],0x1000000000000000000000),
([p6,c0,c6,c7,b0,d5,a0],0x1000000000000000000000),
([g4,c0,c6,c7,b0,d5,a0],0x1000000000000000000000),
([g4,c0,c6,c7,b0,a0,d3],0x1000000000000000000000),
([g4,c0,c6,c7,b0,a0,f9],0x1000000000000000000000),
([g4,c0,c6,c7,b0,d3,d1],0x1000000000000000000000),
([g4,c0,c6,c7,d5,a0,d1],0x1000000000000000000000),
([C9,c0,c6,f2,c5,b0,a0],0x1000000000000000000000),
([T2,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([T1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([e9,p5,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,U2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([e8,p6,c7,c5,b0,c9,a0],0x1000000000000000000000),
([p6,c0,h7,c7,c5,b0,a0],0x1000000000000000000000),
([j1,c0,f5,c7,c5,b0,a0],0x1000000000000000000000),
([j1,c0,D3,c7,c5,b0,a0],0x1000000000000000000000),
([d9,c0,c6,c5,w3,b0,a0],0x1000000000000000000000),
([p5,c6,l6,c7,c5,b0,a0],0x1000000000000000000000),
([e8,j1,c7,c5,b0,a0,d3],0x10000000000000000000200),
([d9,c0,c6,c5,b0,w1,a0],0x1000000000000000000000),
([d9,c0,c6,c5,b0,V6,a0],0x10000000000000000010000),
([d9,c0,c6,c5,b0,V5,a0],0x100000000000000000101000),
([J5,c0,c6,c5,b0,d5,a0],0x10000000000000000010000),
([d9,c0,c6,c5,b0,d5,a0],0x10000000000000000010000),
([W2,c0,c6,c5,b0,d5,a0],0x10000000000000000010000),
([d9,c0,c6,c5,b0,a0,u4],0x1000000000000000000000),
([d9,c0,c6,c5,b0,a0,u5],0x1000000000000000000000),
([i6,c0,c6,c5,b0,a0,d0],0x1000000000000000000000),
([J6,c0,c6,c5,b0,a0,i3],0x1000000000000000000000),
([d9,c0,j5,c5,b0,a0,d3],0x1000000000000001f0000000),
([d9,c0,c6,c5,b0,a0,i3],0x1000000000000000000000),
([d9,k7,c6,c5,b0,a0,d1],0x100000000028000000000000),
([d9,c0,c6,c5,b0,a0,f9],0x1000000000000000000000),
([d9,c0,c6,c5,b0,d3,d1],0x1000000000000000000000),
([w6,c0,c6,c5,b0,a0,d3],0x1000000000000000000000),
([g5,c0,c6,c5,b0,a0,d0],0x1000000000000000000000),
([d9,c0,c6,c5,d5,a0,d1],0x10000000000000000001000),
([w7,c0,c6,c5,b0,a0,d1],0x1000000000000000000000),
([g4,c0,c6,c5,b0,a0,d0],0x1000000000000000000000),
([o6,c0,c6,c5,b0,w0,a0],0x1000000000000000000000),
([o6,c0,c6,c5,b0,D0,a0],0x1000000000000000000000),
([o6,c0,c6,c5,b0,a0,f9],0x1000000000000000000000),
([E2,c0,c6,c5,b0,a0,f9],0x1000000000000000000000),
([o6,c0,c6,c5,d5,a0,d1],0x1000000000000000000000),
([d9,c0,c6,b0,d5,a0,d3],0x10000000000000000001000),
([o6,c0,c6,b0,d5,a0,d3],0x10001000000000000000000),
([j2,c6,e3,c7,c5,b0,a0],0x1000000000000000000000),
([j2,c6,y0,c7,c5,b0,a0],0x1000000000000000000000),
([e9,j2,c7,c5,b0,a0,d1],0x10000000000000000003000),
([c0,c6,U6,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,U9,c5,b0,a0],0x1000000000000000000000),
([C5,c0,c6,c5,b0,d5,a0],0x10000000000000000010000),
([c0,C7,c6,c5,b0,d5,a0],0x10000000000001000000000),
([e9,c0,c7,c5,w4,b0,a0],0x10000000000000050000000),
([e9,c0,c7,c5,x6,b0,a0],0x1000000000000000000000),
([e9,c0,c7,c5,b0,w2,a0],0x1000000000000000000000),
([g7,c0,h7,c5,b0,c9,a0],0x1000000000000000000000),
([i6,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([g5,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([e9,c0,f2,c5,b0,d5,a0],0x1000000000000000000000),
([e9,c0,c7,c5,b0,a0,f9],0x1000000000000000000000),
([e9,c0,c7,c5,b0,d3,d1],0x1000000000000000000000),
([D6,c0,c7,c5,c9,a0,d1],0x10000000000000000000003),
([q1,c0,c7,c5,c9,a0,d1],0x10000000000000000000003),
([g7,c0,c7,c5,c9,a0,d1],0x10000000000000000000003),
([e9,c0,c7,c5,d5,a0,d1],0x1000000000000000000000),
([g4,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([r7,c0,c7,c5,c9,a0,d1],0x1000000000000000000000),
([g4,c0,c7,c5,c9,a0,d1],0x10000000000000000000003),
([I8,c0,h7,c5,b0,c9,a0],0x1000000000000000000000),
([T3,c0,c7,c5,b0,c9,a0],0x1000000000000000000000),
([e8,c6,c7,c5,w4,b0,a0],0x1000000000000000000000),
([n6,c0,c7,b0,c9,d5,a0],0x1000000000000000000000),
([g7,c0,c7,b0,c9,a0,d3],0x10000000000000000000002),
([e9,c0,c7,b0,d5,a0,d3],0x1000000000000000000000),
([p6,c0,c7,b0,c9,d5,a0],0x1000000000000000000000),
([j1,c0,c7,c5,m7,b0,a0],0x10000000002a00003f00000000),
([j1,c0,c7,c5,b0,d5,a0],0x1000000002a0000000000000),
([u8,c0,c7,c5,b0,d5,a0],0x1000000000000000000000),
([W5,c0,c7,c5,b0,a0,u4],0x1000000000000000000000),
([U4,c0,c7,c5,b0,a0,f6],0x1000000000000000000000),
([j1,c0,c7,c5,b0,a0,f9],0x100000002a00003f0000000000),
([u8,c0,c7,c5,b0,a0,f9],0x1000000000000000000000),
([j1,c0,c7,c5,b0,d3,d1],0x1000000000000000000000),
([g9,c6,l6,c5,d6,b0,a0],0x1000000000000000000000),
([i6,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([g5,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([n7,c6,c7,c5,d6,d5,a0],0x1000000000000000000000),
([p5,c6,c7,c5,d6,d5,a0],0x1000000000000000000000),
([g4,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([g9,c6,c7,c5,d6,a0,d1],0x10000000000000000000003),
([j1,c0,c7,b0,d5,a0,d3],0x1000000000000000000000),
([I5,c6,l6,c5,d6,b0,a0],0x1000000000000000000000),
([S2,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([e8,c6,c7,c5,b0,w2,a0],0x10000000000000600000000),
([e8,c6,c7,c5,b0,x7,a0],0x1000000000000000000000),
([e8,c6,f2,c5,b0,d5,a0],0x1000000000000000000000),
([e8,c6,c7,c5,b0,a0,f9],0x1000000000000000000000),
([e8,c6,c7,c5,b0,d3,d1],0x1000000000000000000000),
([e8,c6,c7,c5,d5,a0,d1],0x1000000000000000000000),
([j2,c6,c7,e0,c5,b0,a0],0x100000000002f0000480000000),
([D4,c6,c7,d6,b0,a0,d3],0x10000000000000000000002),
([q3,c6,c7,d6,b0,a0,d3],0x10000000000000000000002),
([q2,c6,c7,d6,b0,a0,d3],0x1000000000000000000000),
([g5,c6,c7,d6,b0,a0,d3],0x10000000000000000000002),
([g9,c6,c7,d6,b0,a0,d3],0x10000000000000000000002),
([d9,c0,H9,c5,b0,c9,a0],0x10000000000000001b000000),
([d9,c0,c5,x8,b0,c9,a0],0x1000000000000000000000),
([c0,c6,G9,c5,b0,d5,a0],0x1000000000000000000000),
([e8,c6,c7,b0,d5,a0,d3],0x1000000000000000000000),
([d9,c0,c5,b0,x9,c9,a0],0x1000000000000000000000),
([d9,c0,c5,b0,c9,d5,a0],0x1000000000000000000000),
([e9,c0,c5,b0,a0,d0,d3],0x10000000000000005000000),
([c0,c6,X7,c5,w3,b0,a0],0x1000000000000000000000),
([j2,c6,c7,c5,b0,d5,a0],0x1000000002f0000000000000),
([u7,c6,c7,c5,b0,d5,a0],0x1000000000000000000000),
([W7,c6,c7,c5,b0,a0,u5],0x1000000000000000000000),
([U7,c6,c7,c5,b0,a0,j7],0x1000000000000000000000),
([j2,c6,c7,c5,b0,a0,f9],0x100000002f0000480000000000),
([u7,c6,c7,c5,b0,a0,f9],0x1000000000000000000000),
([j2,c6,c7,c5,b0,d3,d1],0x1000000000000000000000),
([j2,c6,c7,c5,d5,a0,d1],0x1000000000000000000000),
([c0,X8,c7,c5,w4,b0,a0],0x100000000000000000001f00),
([k7,c6,c7,e0,c5,b0,a0],0x100000000000000280000000),
([c0,c6,c7,e0,c5,g0,d1],0x100000000000000580000000),
([c0,c6,c7,c5,X4,b0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,T6,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,I7,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,T7,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,W8,a0,d1],0x1000000000000000000000),
([d9,c6,c5,x8,d6,b0,a0],0x1000000000000000000000),
([c0,S7,c7,c5,x6,b0,a0],0x1000000000000000000000),
([d9,c6,c5,d6,I0,b0,a0],0x100000000000001b00000000),
([d9,c6,c5,d6,b0,x9,a0],0x1000000000000000000000),
([d9,c6,c5,d6,b0,d5,a0],0x1000000000000000000000),
([e8,c6,c5,b0,a0,d0,d1],0x10000000000000060000000),
([c0,c6,D5,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,l6,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,X2,c5,b0,w1,a0],0x1000000000000000000000),
([c0,j5,c7,c5,m7,b0,a0],0x10000000000000000001f000),
([c0,c6,c7,e4,m7,b0,d3],0x10000000000000000004f000),
([c0,c6,c7,c5,W9,b0,d3],0x1000000000000000000000),
([X3,c6,c7,c5,b0,w2,a0],0x100000000000002800000000),
([c0,c6,c7,c5,b0,S5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,S6,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,I9,a0],0x1000000000000000000000),
([U0,c6,c7,c5,b0,x7,a0],0x1000000000000000000000),
([c0,c6,D7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,h7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,t0,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,W4,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,V9,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,W0,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,S3,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,T4,a0],0x1000000000000000000000),
([c0,c6,k1,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,t0,f9],0x1000000000000000000000),
([c0,c6,c7,w4,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,T8,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,S8,a0],0x1000000000000000000000),
([c0,c6,c7,c5,w2,d5,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,w0,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,D0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,V0,a0],0x1000000000000000000000),
([c0,c6,f2,c5,b0,a0,d3],0x1000000000000000000000),
([c0,c6,f2,c5,b0,a0,d1],0x1000000000000000000000),
([c0,c6,f2,c5,b0,a0,f9],0x10000000100000000000000),
([c0,c6,k1,c5,b0,a0,d3],0x1000000000000000000000),
([c0,c6,c7,w3,b0,a0,d3],0x1000000000000000000000),
([c0,c6,c7,c5,b0,u5,d3],0x1000000000000000000000),
([c0,c6,c7,c5,m7,a0,f9],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,J2],0x1000000000000000000000),
([c0,c6,k1,c5,b0,a0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,w1,a0,d1],0x1000000000000000000000),
([c0,j5,c7,c5,b0,a0,f9],0x100000000000000001f00000),
([c0,c6,c7,c5,b0,u4,d1],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,D9],0x1000000000000000000000),
([c0,c6,c7,e0,b0,a0,f9],0x1000000000000000000000),
([k7,c6,c7,c5,b0,a0,f9],0x100000000000280000000000),
([c0,c6,k1,c5,b0,a0,f9],0x1000000000000000000000),
([c0,y3,c7,c5,b0,a0,f9],0x1000000000000000000000),
([E1,c6,c7,c5,b0,a0,f9],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,f9],0x1000000000000000000000),
([c0,c6,c7,c5,g0,d1,f9],0x100000000000580000000000),
([c0,c6,c7,e4,b0,d3,f9],0x100000000000000004f00000),
([c0,c6,c7,c5,b0,j7,d3],0x1000000000000000000000),
([c0,c6,c7,c5,b0,f6,d1],0x1000000000000000000000),
([c0,c6,c7,c5,m7,d3,d1],0x1000000000000000000000),
([c0,j5,c7,c5,b0,d3,d1],0x1000000000000000000000),
([c0,c6,c7,e0,b0,d3,d1],0x1000000000000000000000),
([k7,c6,c7,c5,b0,d3,d1],0x1000000000000000000000),
([c0,c6,c7,c5,b0,d3,d1],0x1000000000000000000000),
([c0,c6,c7,c5,x7,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,H2,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,u3,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,s3,a0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,J8,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,t0,d5,d1],0x1000000000000000000000),
([c0,c6,f2,c5,d5,a0,d1],0x1000000000000000000000),
([c0,c6,c7,e0,d5,a0,d1],0x1000000000000000000000),
([k7,c6,c7,c5,d5,a0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,d5,a0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,d5,d3,d1],0x1000000000000000000000),
([c0,c6,c7,H5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,x6,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,C8,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,u2,b0,a0,d3],0x1000000000000000000000),
([c0,c6,c7,b0,W6,a0,d3],0x1000000000000000000000),
([c0,c6,c7,b0,J7,d5,a0],0x1000000000000000000000),
([c0,c6,c7,b0,t0,d5,d3],0x10000000010000000000000),
([c0,c6,f2,b0,d5,a0,d3],0x1000000000000000000000),
([c0,c6,c7,m7,d5,a0,d3],0x1000000000000000000000),
([c0,j5,c7,b0,d5,a0,d3],0x1000000000000000000000),
([c0,c6,c7,b0,d5,a0,d3],0x1000000000000000000000),
([c0,c6,c7,b0,d5,d3,d1],0x1000000000000000000000),
([c0,c6,c7,d5,a0,d3,d1],0x1000000000000000000000),
([d9,c7,c5,d6,b0,c9,a0],0x10000000000070000000000),
([e9,c7,c5,d6,b0,a0,d1],0x10000000000000000003000),
([e8,c7,c5,b0,c9,a0,d3],0x10000000000000000000020),
([c0,e3,c7,c5,c9,a0,d1],0x10000000000000000000003),
([c0,y0,c7,c5,c9,a0,d1],0x1000000000000000000000),
([j1,c7,c5,d6,b0,a0,d3],0x1000000000000000000000),
([c0,c6,c5,b0,w5,d5,a0],0x1000000000000000000000),
([c0,c6,c5,b0,y2,d5,a0],0x1000000000000000000000),
([c0,c6,c5,b0,d5,a0,E0],0x100101000000000000000000),
([c0,c6,c5,b0,d5,a0,q6],0x1000000000000000000000),
([c0,j5,c5,b0,a0,d0,d3],0x1000000000000000000001f0),
([k7,c6,c5,b0,a0,d0,d1],0x100000000000000280000000),
([c0,c6,c5,b0,a0,d0,f9],0x1000000000000000000000),
([c0,c6,c5,b0,d0,d3,d1],0x1000000000000000000000),
([c0,c6,c5,d5,a0,d0,d1],0x1000000000000000000000),
([c6,f5,c7,d6,b0,a0,d3],0x10000000000000000000002),
([c6,D3,c7,d6,b0,a0,d3],0x1000000000000000000000),
([c0,c6,b0,d5,a0,d0,d3],0x1000000000000000000000),
([j2,c7,c5,b0,c9,a0,d1],0x1000000000000000000000),
([c0,c7,c5,x8,b0,c9,a0],0x1000000000000000000000),
([c0,c7,e0,c5,c9,a0,d1],0x10000000000000000000030),
([c6,c7,c5,w3,d6,b0,a0],0x1000000000000000000000),
([c6,l6,c5,I4,d6,b0,a0],0x1000000000000000000000),
([c0,h7,c5,y1,b0,c9,a0],0x10000003a000000000000000),
([c0,c7,c5,y1,b0,c9,a0],0x1000000000000000000000),
([c6,c7,c5,C4,d6,d5,a0],0x1000000000000000000000),
([c0,c7,c5,b0,w1,c9,a0],0x1000000000000000000000),
([c0,h7,c5,b0,s4,c9,a0],0x1000000000000000000000),
([c0,c7,c5,b0,q5,a0,d3],0x1000000000000000000000),
([c0,c7,c5,b0,u9,a0,d3],0x1000000000000000000000),
([c0,c7,j4,b0,c9,d5,a0],0x1000000000000000000000),
([c0,h7,c5,b0,c9,d5,a0],0x10000000000007000000000),
([c0,f2,c5,b0,c9,d5,a0],0x1000003a0000000000000000),
([c0,c7,c5,b0,c9,a0,u4],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,f6],0x1000000000000000000000),
([c0,c7,c5,b0,l7,a0,d3],0x1000000000000000000000),
([c0,c7,c5,b0,r8,a0,d3],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,f9],0x1000000000000000000000),
([c0,c7,c5,b0,c9,d3,d1],0x1000000000000000000000),
([c0,c7,c5,b0,d5,K0,a0],0x10000000000000100000000),
([c0,c7,c5,c9,d5,a0,d1],0x1000000000000000000000),
([c0,c7,c5,c9,a0,d1,f9],0x100001a000000000000300000),
([c0,c7,b0,c9,d5,a0,d3],0x1000000000000000000000),
([c6,c7,c5,q4,b0,a0,d1],0x1000000000000000000000),
([c6,c7,c5,v0,b0,a0,d1],0x1000000000000000000000),
([c6,l6,c5,d6,b0,D8,a0],0x1000000002b0000000000000),
([c6,c7,c5,d6,b0,x9,a0],0x1000000000000000000000),
([c6,l6,c5,d6,b0,d5,a0],0x10000000000001e000000000),
([c6,c7,c5,d6,b0,D8,a0],0x1000000000000000000000),
([c6,f2,c5,d6,b0,d5,a0],0x1000000002b0000000000000),
([c6,c7,c5,d6,b0,a0,u5],0x1000000000000000000000),
([c6,c7,c5,d6,b0,a0,j7],0x1000000000000000000000),
([c6,c7,c5,n0,b0,a0,d1],0x1000000000000000000000),
([c6,c7,c5,s6,b0,a0,d1],0x1000000000000000000000),
([c6,c7,c5,d6,b0,a0,f9],0x1000000000000000000000),
([c6,c7,c5,d6,b0,d3,d1],0x1000000000000000000000),
([c6,c7,c5,d6,d5,a0,d1],0x1000000000000000000000),
([c6,c7,c5,b0,d5,J9,a0],0x10000000000000100000000),
([c6,c7,d6,m7,b0,a0,d3],0x10000000000000000000200),
([c6,c7,d6,b0,d5,a0,d3],0x1000000000000000000000),
([c6,c7,d6,b0,a0,d3,f9],0x1000000019000000000200000),
([c7,c5,d6,b0,c9,d5,a0],0x10000000000000000070000),
([c7,c5,d6,b0,c9,a0,d3],0x1000000000000000000000),
([c7,c5,d6,b0,c9,a0,d1],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([e9,c5,u6,b0,a0],0x10000500001800),
([e8,c5,b0,s5,a0],0x10060000000018),
([I6,c5,b0,a0,d0],0x1000000049000),
([c7,c5,n0,c9,a0],0x10300304030040300),
([c7,d6,b0,l7,a0],0x1001d002020201d0002),
([c7,d6,c9,d3,d1],0x10001d04000001d04),
([c5,d6,b0,s5,a0],0x1001d00001801d00029),
([c5,u6,b0,c9,a0],0x100401c0000401800),
([q3,g5,c0,c6,c7,e4],0x1000000000000000),
([i6,g5,c0,c6,c7,c5],0x1000000000000000),
([q1,p0,c0,c6,c7,c5],0x1000000000000000),
([y5,p0,c0,c6,c7,c5],0x1000000000000000),
([a0k,p0,c0,c6,c7,c5],0x100000000000003c00),
([p0,g4,c0,c6,c7,c5],0x1000000000000000),
([q1,g4,c0,c6,c7,g0],0x1000000000000000),
([i6,g4,c0,c6,c7,b0],0x1000000000000000),
([q3,o9,c0,c6,c7,b0],0x1000000000000000),
([y4,o9,c0,c6,c7,b0],0x1000000000000000),
([g5,o9,c0,c6,c7,b0],0x1000000000000000),
([g5,g4,c0,c6,c7,a0],0x1000000000000000),
([a0d,o9,c0,c6,c7,b0],0x1000000000000003b0),
([g7,p6,c0,h7,b0,a0],0x1000000000000000),
([q1,g4,c0,c7,c9,a0],0x1000000000000000),
([g7,g4,c0,c7,c9,a0],0x1000000000000000),
([p6,I8,c0,h7,b0,a0],0x1000000000000000),
([p5,g9,c6,l6,c5,a0],0x1000000000000000),
([p5,I5,c6,l6,c5,a0],0x1000000000000000),
([d9,A3,c0,c5,c9,a0],0x1000000000000000),
([d9,Z5,c0,c5,b0,a0],0x1000000000000000),
([p0,c0,c6,c7,K7,c5],0x1000000000000000),
([p0,c0,c6,c7,e0,c5],0x1000003c0000000000),
([p0,c0,c6,c7,c5,K6],0x100003c00000000000),
([w6,j1,c0,c5,b0,a0],0x1000000000000000),
([o6,u8,c0,c5,b0,a0],0x1000000000000000),
([E2,u8,c0,c5,b0,a0],0x1000000000000000),
([d9,Y3,c6,c5,b0,a0],0x1000000000000000),
([d9,A4,c6,d6,b0,a0],0x1000000000000000),
([a0a,c0,c6,c7,c5,b0],0x1000000000000000),
([o9,c0,c6,c7,K3,b0],0x1000000000000000),
([y5,c0,c6,c7,c5,d1],0x1000000000000000),
([g5,c0,c6,f2,c5,a0],0x1000000000000000),
([g5,k7,c6,c7,c5,a0],0x1000000000000000),
([g5,c0,c6,k1,c5,a0],0x1000000000000000),
([g5,E1,c6,c7,c5,a0],0x1000000000000000),
([a0i,c0,c6,c7,c5,a0],0x1000000000000000),
([a0j,c0,c6,c7,c5,d1],0x1000000000000000),
([p0,c0,c6,c7,c5,f9],0x100003c00000000000),
([g7,c0,c6,c7,I7,a0],0x1000000000000000),
([y4,c0,c6,c7,b0,d3],0x1000000000000000),
([o9,c0,c6,c7,m7,b0],0x1000000003b0000000),
([o9,c0,c6,c7,b0,K2],0x100000003b00000000),
([q3,c0,c6,c7,g6,d3],0x1000000000000000),
([q1,c0,c6,c7,k3,d1],0x1000000000000000),
([y4,c0,c6,c7,g6,d3],0x1000000000000000),
([y5,c0,c6,c7,k3,d1],0x1000000000000000),
([g5,c0,c6,c7,g6,d3],0x1000000000000000),
([g4,c0,c6,f2,b0,a0],0x1000000000000000),
([g4,c0,j5,c7,b0,a0],0x1000000000000000),
([g4,c0,c6,k1,b0,a0],0x1000000000000000),
([g4,c0,y3,c7,b0,a0],0x1000000000000000),
([a0o,c0,c6,c7,b0,a0],0x1000000000000000),
([a0e,c0,c6,c7,b0,d3],0x1000000000000000),
([o9,c0,c6,c7,b0,f9],0x100000003b00000000),
([g9,c0,c6,c7,I9,a0],0x1000000000000000),
([g4,c0,c6,c7,k3,d1],0x1000000000000000),
([w7,j2,c6,c5,b0,a0],0x1000000000000000),
([o6,u7,c6,c5,b0,a0],0x1000000000000000),
([E2,u7,c6,c5,b0,a0],0x1000000000000000),
([e9,p5,l6,c5,b0,a0],0x1000000000000000),
([e8,p6,h7,c5,b0,a0],0x1000000000000000),
([i6,c0,c6,c5,b0,E0],0x1000000000000000),
([i6,c0,c6,c5,b0,q6],0x1000000000000000),
([w6,c0,c6,e4,b0,d3],0x1000000000000000),
([w7,c0,c6,c5,g0,d1],0x1000000000000000),
([d9,c0,c6,d5,d3,d1],0x1000000000000000),
([X9,c0,c6,c5,b0,a0],0x1000000000000000),
([o6,c0,c6,d5,d3,d1],0x1000000000000000),
([k6,c0,c7,c5,b0,q5],0x1000000000000000),
([g5,c0,c7,c5,u9,a0],0x1000000000000000),
([q1,k7,c7,c5,c9,a0],0x1000000000000000),
([J0,c0,c7,c5,c9,a0],0x1000000000000000),
([i6,c0,c7,c5,c9,d1],0x1000000000000000),
([A3,c0,c7,c5,c9,a0],0x1000000000000000),
([g5,c0,c7,c5,r8,a0],0x1000000000000000),
([Z9,c0,c7,c5,a0,d1],0x1000000000000000),
([J1,c0,c7,c5,c9,a0],0x1000000000000000),
([p6,c0,h7,y1,b0,a0],0x10003a000000000000),
([g7,c0,c7,b0,l7,a0],0x10000000000000002),
([g7,c0,c7,c9,d3,d1],0x10000000000000004),
([e9,c0,c7,d5,d3,d1],0x1000000000000000),
([p6,c0,h7,b0,d5,a0],0x1000000000000000),
([g4,c0,c7,c9,d3,d1],0x10000000000000004),
([k5,c6,c7,c5,q4,b0],0x1000000000000000),
([j1,c0,f2,c5,b0,a0],0x1000000000000000),
([u8,c0,f2,c5,b0,a0],0x1000000000000000),
([j1,c0,k1,c5,b0,a0],0x1000000000000000),
([u8,c0,k1,c5,b0,a0],0x1000000000000000),
([u8,E1,c7,c5,b0,a0],0x1000000000000000),
([a0f,c0,c7,c5,b0,a0],0x1000000000000000),
([j1,c0,c7,c5,m7,d1],0x1000000000000000),
([a0c,c0,c7,c5,b0,a0],0x1000000000000000),
([g9,c6,c7,c5,n0,a0],0x10000000000000003),
([j1,c0,c7,d5,d3,d1],0x1000000000000000),
([p5,c6,l6,c5,D8,a0],0x10002b000000000000),
([p5,c6,l6,c5,d5,a0],0x1000001e0000000000),
([g4,c6,c7,v0,b0,a0],0x1000000000000000),
([q3,j5,c7,d6,b0,a0],0x1000000000000000),
([J3,c6,c7,d6,b0,a0],0x1000000000000000),
([i6,c6,c7,d6,b0,d3],0x1000000000000000),
([g5,c6,c7,d6,d3,d1],0x10000000000000001d),
([A4,c6,c7,d6,b0,a0],0x1000000000000000),
([g4,c6,c7,s6,b0,a0],0x1000000000000000),
([g9,c6,c7,d6,d3,d1],0x10000000000000001d),
([Y5,c6,c7,b0,a0,d3],0x1000000000000000),
([e8,c6,c7,d5,d3,d1],0x1000000000000000),
([J4,c6,c7,d6,b0,a0],0x1000000000000000),
([d9,c0,c5,b0,q5,a0],0x1000000000000000),
([a01,c0,c5,b0,q5,a0],0x1000000000000000),
([e9,c0,c5,b0,w5,a0],0x1000000000000000),
([Z4,c0,c5,b0,s5,a0],0x1000000000000000),
([w7,c0,c5,c9,a0,d1],0x1000000000000000),
([j2,c6,f2,c5,b0,a0],0x1000000000000000),
([u7,c6,f2,c5,b0,a0],0x1000000000000000),
([j2,c6,k1,c5,b0,a0],0x1000000000000000),
([u7,c6,k1,c5,b0,a0],0x1000000000000000),
([u7,y3,c7,c5,b0,a0],0x1000000000000000),
([a0l,c6,c7,c5,b0,a0],0x1000000000000000),
([j2,c6,c7,e0,b0,d3],0x1000000000000000),
([a0b,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,c5,K6,d1],0x1000000000000000),
([a07,c0,c5,b0,a0,q6],0x1000000000000000),
([j2,c6,c7,d5,d3,d1],0x1000000000000000),
([d9,c6,c5,q4,b0,a0],0x1000000000000000),
([Z1,c6,c5,q4,b0,a0],0x1000000000000000),
([Y2,c6,c5,u6,b0,a0],0x10001e000000000000),
([e8,c6,c5,b0,w5,a0],0x1000000000000000),
([w6,c6,d6,b0,a0,d3],0x1000000000000000),
([c0,c6,k1,c5,m7,a0],0x1000000000000000),
([c0,c6,k1,e0,b0,a0],0x1000000000000000),
([a0m,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,a0g,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,a05,c5,b0,a0],0x1000000000000000),
([c0,c6,k1,c5,g0,d1],0x1000000000000000),
([c0,c6,c7,c5,K5,d1],0x1000000000000000),
([c0,c6,k1,e4,b0,d3],0x1000000000000000),
([c0,c6,c7,K4,b0,d3],0x1000000000000000),
([c0,c6,a09,c5,b0,a0],0x1000000000000000),
([c0,c6,f2,c5,J8,a0],0x1000000000000000),
([c0,c6,f2,c5,t0,d1],0x1000000000000000),
([c0,c6,c7,c5,A5,d1],0x1000000000000000),
([c0,c6,c7,e0,k3,d1],0x10000000004b000000),
([c0,c6,a08,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,b0,K2,d3],0x1000000000000000),
([c0,c6,f2,b0,J7,a0],0x1000000000000000),
([c0,c6,f2,b0,t0,d3],0x1000000000000000),
([c0,c6,c7,b0,A5,d3],0x1000000000000000),
([c0,c6,c7,m7,g6,d3],0x100000000000004a00),
([c0,c6,c7,A5,g6,d3],0x100000000000004a00),
([c0,c6,c7,A5,k3,d1],0x10000000004b000000),
([c0,c6,f2,d5,d3,d1],0x1000000000000000),
([c0,j5,c7,d5,d3,d1],0x1000000000000000),
([k7,c6,c7,d5,d3,d1],0x1000000000000000),
([c0,c6,c7,d5,d3,d1],0x1000000000000000),
([c0,c6,c7,g6,d3,f9],0x1000000000004a0000),
([c0,c6,c7,k3,d1,f9],0x100000004b00000000),
([a06,c6,c5,b0,a0,q6],0x1000000000000000),
([e9,c7,c5,v0,b0,a0],0x1000000000000000),
([e9,c7,c5,n0,b0,a0],0x10000000000003000),
([Y7,c7,c5,n0,b0,a0],0x10000000000005c000),
([Z8,c7,c5,b0,l7,a0],0x1000000000000005e0),
([e8,c7,c5,b0,u9,a0],0x1000000000000000),
([e8,c7,c5,b0,l7,a0],0x10000000000000020),
([e8,c7,c5,c9,d3,d1],0x10000000000000040),
([e9,c7,d6,b0,d3,d1],0x100000000000001d00),
([c0,c7,a04,c5,b0,a0],0x1000000000000000),
([j1,c7,d6,b0,d3,d1],0x100000000000001d00),
([c0,c6,c5,b0,t0,q6],0x1000000000000000),
([c0,c6,c5,y2,a0,d1],0x1000000000000000),
([c0,c6,b0,y2,a0,d3],0x1000000000000000),
([c0,c6,d5,d0,d3,d1],0x1000000000000000),
([j2,c7,c5,c9,d3,d1],0x10000000000000040),
([c6,c7,a03,c5,b0,a0],0x1000000000000000),
([c0,c7,a02,c5,b0,a0],0x1000000000000000),
([k7,c7,e0,c5,c9,a0],0x1000000000029000030),
([c0,c7,c5,Z2,b0,a0],0x1000000000000000),
([a0h,c7,c5,b0,u9,a0],0x1000000000000000),
([c0,c7,c5,m7,u9,a0],0x1000000000000000),
([c0,c7,c5,b0,q5,d1],0x1000000000000000),
([c0,c7,c5,b0,Z6,a0],0x1000000000000000),
([c0,c7,c5,b0,Z3,a0],0x1000000000000000),
([c0,c7,c5,m7,r8,a0],0x1000000000000000),
([c0,c7,c5,b0,l7,d1],0x1000000000000000),
([c0,f2,c5,b0,K0,a0],0x1000000000000000),
([c0,f2,c5,c9,a0,d1],0x1000000000000000),
([c0,k1,c5,c9,a0,d1],0x1000000000000000),
([c0,c7,c5,c9,u4,d1],0x1000000000000000),
([c0,c7,c5,c9,a0,D9],0x1000000000000000),
([c0,c7,c5,c9,f6,d1],0x1000000000000000),
([c0,c7,c5,l7,d3,d1],0x1000000000000000),
([c0,c7,e0,c9,d3,d1],0x10000000000000040),
([k7,c7,c5,c9,d3,d1],0x1000000000000000),
([c0,c7,c5,r8,d3,d1],0x1000000000000000),
([c0,c7,b0,q5,d5,a0],0x1000000000000000),
([c0,c7,b0,l7,d5,a0],0x1000000000000000),
([c0,c7,c9,d5,d3,d1],0x1000000000000000),
([a0n,c7,c5,v0,b0,a0],0x1000000000000000),
([c6,c7,c5,Y9,b0,a0],0x1000000000000000),
([c6,c7,c5,Y8,b0,a0],0x1000000000000000),
([c6,c7,e0,v0,b0,a0],0x1000000000000000),
([c6,c7,c5,q4,b0,d3],0x1000000000000000),
([c6,c7,c5,q4,d5,a0],0x1000000000000000),
([c6,c7,c5,Y4,b0,a0],0x1000000000000000),
([c6,c7,c5,Y0,b0,a0],0x1000000000000000),
([c6,c7,e0,s6,b0,a0],0x1000000000000000),
([c6,c7,c5,n0,b0,d3],0x1000000000000000),
([c6,c7,c5,n0,d5,a0],0x1000000000000000),
([c6,f2,c5,b0,J9,a0],0x1000000000000000),
([j5,c7,d6,m7,b0,a0],0x10000000001c0000200),
([c6,f2,d6,b0,a0,d3],0x1000000000000000),
([c6,k1,d6,b0,a0,d3],0x1000000000000000),
([c6,c7,d6,b0,u5,d3],0x1000000000000000),
([c6,c7,d6,b0,a0,J2],0x1000000000000000),
([c6,c7,d6,b0,j7,d3],0x1000000000000000),
([c6,c7,d6,m7,d3,d1],0x100000000000001d00),
([j5,c7,d6,b0,d3,d1],0x1000000000000000),
([c6,c7,n0,b0,d3,d1],0x1000000000000000),
([c6,c7,s6,b0,d3,d1],0x1000000000000000),
([c6,c7,d6,d5,d3,d1],0x1000000000000000),
([c0,c5,b0,q5,a00,a0],0x1000000000000000),
([c0,c5,b0,q5,a0,d0],0x1000000000000000),
([c0,c5,b0,c9,w5,a0],0x1000000000000000),
([c0,c5,b0,s5,K1,a0],0x1000005d0000000000),
([c0,c5,b0,c9,a0,q6],0x1000000000000000),
([c6,c5,q4,Z0,b0,a0],0x1000000000000000),
([c6,c5,q4,b0,a0,d0],0x1000000000000000),
([c6,c5,d6,b0,w5,a0],0x1000000000000000),
([c6,c5,u6,b0,Y1,a0],0x1000000005b0000000),
([c6,c5,d6,b0,a0,q6],0x1000000000000000),
([c7,c5,q4,c9,a0,d1],0x1000000000000000),
([c7,c5,v0,c9,a0,d1],0x1000000000000000),
([c7,c5,n0,Y6,b0,a0],0x10003000000000000),
([f2,c5,d6,b0,c9,a0],0x10000000002b000000),
([c7,c5,d6,b0,l7,a0],0x1000000000000000),
([c7,c5,n0,b0,c9,a0],0x1000000000000000),
([c7,c5,n0,c9,a0,d1],0x1000000000000000),
([c7,c5,s6,c9,a0,d1],0x10000300000000000),
([c7,c5,d6,c9,d3,d1],0x1000000000000000),
([c7,c5,b0,l7,Z7,a0],0x10000000020000000),
([c7,d6,b0,q5,a0,d3],0x1000000000000000),
([c7,d6,b0,u9,a0,d3],0x1000000000000000),
([c7,d6,b0,l7,a0,d3],0x1000000000000000),
([c7,d6,b0,r8,a0,d3],0x10020000000000000),
([c7,d6,b0,c9,d3,d1],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([q3,y4,c0,c6,c7],0x10000000000),
([q1,y5,c0,c6,c7],0x10000000000),
([p0,w7,c0,c6,c5],0x10000000000),
([w6,o9,c0,c6,b0],0x10000000000),
([p0,c0,c6,a0v,c5],0x10000000000),
([y5,c0,c6,c7,K7],0x10000000000),
([y4,c0,c6,c7,K3],0x10000000000),
([p0,c0,c6,a0u,c5],0x10000000000),
([g5,c0,c6,c7,K4],0x10000000000),
([p0,c0,c6,k1,c5],0x10000000000),
([o9,c0,c6,a0s,b0],0x10000000000),
([o9,c0,c6,a0t,b0],0x10000000000),
([g4,c0,c6,c7,K5],0x10000000000),
([o9,c0,c6,k1,b0],0x10000000000),
([K8,c0,c6,g6,d3],0x10000000000),
([K8,c0,c6,k3,d1],0x10000000000),
([w6,c0,c6,g6,d3],0x10000000000),
([w7,c0,c6,k3,d1],0x10000000000),
([c0,c6,k1,g6,d3],0x10000000000),
([c0,c6,k1,k3,d1],0x10000000000),
([a0q,c7,c5,n0,a0],0x10000000000),
([a0p,c7,b0,l7,a0],0x10000000000),
([c0,c7,q5,d5,d1],0x10000000000),
([c0,c7,l7,d5,d1],0x10000000000),
([c6,c7,q4,d5,d3],0x10000000000),
([c6,c7,n0,d5,d3],0x10000000000),
([c7,c5,a0r,b0,a0],0x10000000000),
([c7,e0,s6,c9,a0],0x1000000000029),
([c7,c5,n0,c9,d3],0x10000000000),
([c7,d6,m7,r8,a0],0x10000000001c0),
([c7,d6,b0,l7,d1],0x10000000000),
([c7,d6,l7,d3,d1],0x10000000000),
([c7,n0,c9,d3,d1],0x10000000000),
([c7,d6,r8,d3,d1],0x10000000000),
([c7,s6,c9,d3,d1],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
theorem b7_C4x1:lv true b7_T b7_t 3 b7_D3 b7_D4 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  · exact b7_C4x1
  ))
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
theorem b7_C5x1:lv true b7_T b7_t 4 b7_D4 b7_D5 1:=lF (by decide +kernel)
theorem b7_C5x2:lv true b7_T b7_t 4 b7_D4 b7_D5 2:=lF (by decide +kernel)
theorem b7_C5x3:lv true b7_T b7_t 4 b7_D4 b7_D5 3:=lF (by decide +kernel)
theorem b7_C5x4:lv true b7_T b7_t 4 b7_D4 b7_D5 4:=lF (by decide +kernel)
theorem b7_C5x5:lv true b7_T b7_t 4 b7_D4 b7_D5 5:=lF (by decide +kernel)
theorem b7_C5x6:lv true b7_T b7_t 4 b7_D4 b7_D5 6:=lF (by decide +kernel)
theorem b7_C5x7:lv true b7_T b7_t 4 b7_D4 b7_D5 7:=lF (by decide +kernel)
theorem b7_C5x8:lv true b7_T b7_t 4 b7_D4 b7_D5 8:=lF (by decide +kernel)
theorem b7_C5x9:lv true b7_T b7_t 4 b7_D4 b7_D5 9:=lF (by decide +kernel)
theorem b7_C5x10:lv true b7_T b7_t 4 b7_D4 b7_D5 10:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 11 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  · exact b7_C5x1
  · exact b7_C5x2
  · exact b7_C5x3
  · exact b7_C5x4
  · exact b7_C5x5
  · exact b7_C5x6
  · exact b7_C5x7
  · exact b7_C5x8
  · exact b7_C5x9
  · exact b7_C5x10
  ))
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
theorem b7_C6x1:lv true b7_T b7_t 5 b7_D5 b7_D6 1:=lF (by decide +kernel)
theorem b7_C6x2:lv true b7_T b7_t 5 b7_D5 b7_D6 2:=lF (by decide +kernel)
theorem b7_C6x3:lv true b7_T b7_t 5 b7_D5 b7_D6 3:=lF (by decide +kernel)
theorem b7_C6x4:lv true b7_T b7_t 5 b7_D5 b7_D6 4:=lF (by decide +kernel)
theorem b7_C6x5:lv true b7_T b7_t 5 b7_D5 b7_D6 5:=lF (by decide +kernel)
theorem b7_C6x6:lv true b7_T b7_t 5 b7_D5 b7_D6 6:=lF (by decide +kernel)
theorem b7_C6x7:lv true b7_T b7_t 5 b7_D5 b7_D6 7:=lF (by decide +kernel)
theorem b7_C6x8:lv true b7_T b7_t 5 b7_D5 b7_D6 8:=lF (by decide +kernel)
theorem b7_C6x9:lv true b7_T b7_t 5 b7_D5 b7_D6 9:=lF (by decide +kernel)
theorem b7_C6x10:lv true b7_T b7_t 5 b7_D5 b7_D6 10:=lF (by decide +kernel)
theorem b7_C6x11:lv true b7_T b7_t 5 b7_D5 b7_D6 11:=lF (by decide +kernel)
theorem b7_C6x12:lv true b7_T b7_t 5 b7_D5 b7_D6 12:=lF (by decide +kernel)
theorem b7_C6x13:lv true b7_T b7_t 5 b7_D5 b7_D6 13:=lF (by decide +kernel)
theorem b7_C6x14:lv true b7_T b7_t 5 b7_D5 b7_D6 14:=lF (by decide +kernel)
theorem b7_C6x15:lv true b7_T b7_t 5 b7_D5 b7_D6 15:=lF (by decide +kernel)
theorem b7_C6x16:lv true b7_T b7_t 5 b7_D5 b7_D6 16:=lF (by decide +kernel)
theorem b7_C6x17:lv true b7_T b7_t 5 b7_D5 b7_D6 17:=lF (by decide +kernel)
theorem b7_C6x18:lv true b7_T b7_t 5 b7_D5 b7_D6 18:=lF (by decide +kernel)
theorem b7_C6x19:lv true b7_T b7_t 5 b7_D5 b7_D6 19:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 20 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  · exact b7_C6x1
  · exact b7_C6x2
  · exact b7_C6x3
  · exact b7_C6x4
  · exact b7_C6x5
  · exact b7_C6x6
  · exact b7_C6x7
  · exact b7_C6x8
  · exact b7_C6x9
  · exact b7_C6x10
  · exact b7_C6x11
  · exact b7_C6x12
  · exact b7_C6x13
  · exact b7_C6x14
  · exact b7_C6x15
  · exact b7_C6x16
  · exact b7_C6x17
  · exact b7_C6x18
  · exact b7_C6x19
  ))
theorem b7_C7x0:lv true b7_T b7_t 6 b7_D6 b7_D7 0:=lF (by decide +kernel)
theorem b7_C7x1:lv true b7_T b7_t 6 b7_D6 b7_D7 1:=lF (by decide +kernel)
theorem b7_C7x2:lv true b7_T b7_t 6 b7_D6 b7_D7 2:=lF (by decide +kernel)
theorem b7_C7x3:lv true b7_T b7_t 6 b7_D6 b7_D7 3:=lF (by decide +kernel)
theorem b7_C7x4:lv true b7_T b7_t 6 b7_D6 b7_D7 4:=lF (by decide +kernel)
theorem b7_C7x5:lv true b7_T b7_t 6 b7_D6 b7_D7 5:=lF (by decide +kernel)
theorem b7_C7x6:lv true b7_T b7_t 6 b7_D6 b7_D7 6:=lF (by decide +kernel)
theorem b7_C7x7:lv true b7_T b7_t 6 b7_D6 b7_D7 7:=lF (by decide +kernel)
theorem b7_C7x8:lv true b7_T b7_t 6 b7_D6 b7_D7 8:=lF (by decide +kernel)
theorem b7_C7x9:lv true b7_T b7_t 6 b7_D6 b7_D7 9:=lF (by decide +kernel)
theorem b7_C7x10:lv true b7_T b7_t 6 b7_D6 b7_D7 10:=lF (by decide +kernel)
theorem b7_C7x11:lv true b7_T b7_t 6 b7_D6 b7_D7 11:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 24 b7_D7 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  · exact b7_C7x1
  · exact b7_C7x2
  · exact b7_C7x3
  · exact b7_C7x4
  · exact b7_C7x5
  · exact b7_C7x6
  · exact b7_C7x7
  · exact b7_C7x8
  · exact b7_C7x9
  · exact b7_C7x10
  · exact b7_C7x11
  ))
theorem b7_C8x0:lv true b7_T b7_t 7 b7_D7 b7_D8 0:=lF (by decide +kernel)
theorem b7_C8x1:lv true b7_T b7_t 7 b7_D7 b7_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I8 : LevelN true b7_T 8 b7_D8 := levelStep b7_B b7_W b7_I7 (chunks 24 b7_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C8x0
  · exact b7_C8x1
  ))
theorem b7_C9x0:lv true b7_T b7_t 8 b7_D8 b7_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I9 : LevelN true b7_T 9 b7_D9 := levelStep b7_B b7_W b7_I8 (chunks 24 b7_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C9x0
  ))
theorem b7_L : LowN true b7_R b7_T 10 := lowSearch b7_B b7_I9 (by decide +kernel)
def b8_T : Nat := 0xfffffffffffffcfcffffee00f0000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b8_E : List (Nat × Nat × Nat) := [(0,40,41),(1,40,42),(2,24,28),(3,20,28),(4,12,28),(5,9,41),(6,2,66)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x55555555555555555555555555555555,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0x55555555555555555555555555555555,10,[1, 2, 3, 4, 5, 6])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x11ff0ffffcfc00000000000000000000000000000000000000000000000000000303000010fc0fffee000000000000000000000000000000000000000000000000000303000011ff0e00f00000000000000000000000000000000000000000000000000300000011ee00f000000000000000000000000000000000000000000000000000303000010e00f0000000000000000000000000000000000000000000000000000c0c00004600300000000000000000000000000000000000000000000000000004040000220010000000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D10 : List StD := ([
([c0,c6,c7,c5,b0,a0,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D9 : List StD := []
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := by intro s h; cases h
theorem b8_C10x0:lv true b8_T b8_t 9 b8_D9 b8_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I10 : LevelN true b8_T 10 b8_D10 := levelStep b8_B b8_W b8_I9 (chunks 24 b8_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C10x0
  ))
theorem b8_L : LowN true b8_R b8_T 11 := lowSearch b8_B b8_I10 (by decide +kernel)
def b9_T : Nat := 0xffffffeefff0c000ffffffeefff0c000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,32,33),(1,12,14),(2,10,14),(3,6,14),(4,4,20),(5,1,33)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN false b9_R b9_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b9_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b9_S1 : SliceN false b9_R b9_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S2 : SliceN false b9_R b9_T (0x1111111111111111,5,[2, 3, 5, 4]) := mkSlice (w:=0) b9_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b9_S3 : SliceN false b9_R b9_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b9_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b9_S4 : SliceN false b9_R b9_T (0x505050505050505,5,[1, 3, 4, 5]) := mkSlice (w:=0) b9_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b9_S5 : SliceN false b9_R b9_T (0x5050505050505050,5,[1, 3, 5, 4]) := mkSlice (w:=4) b9_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b9_S6 : SliceN false b9_R b9_T (0x55005500550055,4,[1, 2, 4, 5]) := mkSlice (w:=0) b9_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b9_S7 : SliceN false b9_R b9_T (0x555500005555,5,[2, 1, 3, 5]) := mkSlice (w:=0) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S8 : SliceN false b9_R b9_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S9 : SliceN false b9_R b9_T (0x303030303030303,5,[0, 3, 4, 5]) := mkSlice (w:=0) b9_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b9_S10 : SliceN false b9_R b9_T (0x33003300330033,4,[0, 2, 4, 5]) := mkSlice (w:=0) b9_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b9_S11 : SliceN false b9_R b9_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b9_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b9_S12 : SliceN false b9_R b9_T (0xf0f00000f0f0,5,[0, 1, 3, 5]) := mkSlice (w:=4) b9_B b5_B (lower_down b5_L) (by decide +kernel)
def b9_Z : List SliceD := [(0x4444444444444444,5,[2, 3, 4, 5]),(0x55555555,5,[1, 2, 3, 4]),(0x1111111111111111,5,[2, 3, 5, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x505050505050505,5,[1, 3, 4, 5]),(0x5050505050505050,5,[1, 3, 5, 4]),(0x55005500550055,4,[1, 2, 4, 5]),(0x555500005555,5,[2, 1, 3, 5]),(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x303030303030303,5,[0, 3, 4, 5]),(0x33003300330033,4,[0, 2, 4, 5]),(0x44444444,4,[2, 3, 4]),(0xf0f00000f0f0,5,[0, 1, 3, 5])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN false b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,b9_S4,b9_S5,b9_S6,b9_S7,b9_S8,b9_S9,b9_S10,b9_S11,b9_S12,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(11,[]),(7,[]),(4,[]),(2,[]),(3,[]),(8,[]),(12,[]),(5,[]),(9,[]),(6,[]),(10,[]),(12,[(1,0,1)]),(9,[(1,0,1)]),(9,[(1,0,2)]),(9,[(0,0,3)]),(12,[(1,0,2)]),(4,[(1,0,2)]),(5,[(1,0,3)]),(7,[(1,0,3)]),(5,[(1,1,3)]),(5,[(1,2,3)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(9,[(0,0,3),(1,1,4)]),(9,[(0,0,3),(1,2,4)]),(3,[(1,1,3)]),(8,[(0,0,1)]),(3,[(1,2,3)]),(12,[(0,0,3),(1,1,4)]),(3,[(1,0,3)])]
def b9_t : Tabs := (b9_C.map (mkCut false b9_Z),[],[(20,11,19,14,13,24),(48,7,36,20,19,33),(34,13,36,14,7,33),(34,13,36,14,11,33),(14,19,11,20,7,24),(14,36,13,34,7,40),(48,11,36,24,19,40),(24,7,19,14,13,20),(48,13,36,20,19,40),(48,7,36,20,19,34),(48,11,36,24,19,34),(40,19,36,24,11,33),(34,13,36,14,7,40),(34,13,36,14,11,40),(24,36,19,40,11,20),(14,36,13,34,7,20),(14,36,7,40,13,20),(14,19,7,24,13,33),(14,19,11,20,13,33),(33,11,19,14,7,24),(20,13,36,14,7,33),(33,11,19,14,13,24)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(16,0),(0,7),(0,14),(0,22),(0,5),(0,26),(0,23),(0,13),(0,11),(0,15),(0,20),(0,3),(0,27),(0,29)],0x2001e7eee00000002001e7eee000000000000000000000000000000000000000880079eef8000000880079eef800000000000000000000000000000000000000000000880070c000000000880070c00000000000000000000000000000000000011000e2fff00000011000e2fff0000000000000000000000000000000000000000880069ff08000000880069ff08000000000000000000000000000000000000000880079f0c0000000880079f0c0000000000000000000000000000000000000022000e7f0c00000022000e7f0c000000000000000000000000000000000000880078eff8000000880078eff8000000000000000000000000000000000000044003ceefc00000044003ceefc000000000000000000000000000000000000000000022001e0c0000000022001e0c00000000000000000000000000000000000044003ceffc00000044003ceffc000000000000000000000000000000000000000044002cff0c00000044002cff0c00000000000000000000000000000000000000008800790c000000008800790c000000000000000000000000000000000000000001000003fff000000100000000000000000000000000000000000000000000f3fee00000000000f3fee00000000000000000000000000000000000000000011000e3ff000000011000e3ff0000000000000000000000000000000000000000011000f30c000000011000f30c000000000000000000000000000000000000000010000f0c0000000010000f0c00000000000000000000000000000000000000000440030c000000000440030c0000000000000000000000000000000000000000022001040000000002200104000))
theorem b9_W : TabsP false b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,2,938,3,4,5,6,7,8,9,10,982]
def b9_P : List Nat := [941,11,940,17,13,12,939,949,945,944,22,18,14,946,942,951,28,957,20,948,959,19,21,952,31,29,23,24,954,955,956,947,958,943,26,15,950,953,25,27,30,16]
noncomputable def b9_D9 : List StD := ([
([c0,c6,c7,c5,b0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D8 : List StD := ([
([p3,c6,c7,c5,b0,a0],0x1000000000000000),
([c6,e7,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c5,b0,a0,d0],0x1000000000000000),
([c0,c7,c5,b0,c9,a0],0x1000000000000000),
([c6,c7,c5,d6,b0,a0],0x1000000000000000),
([c6,c7,c5,b0,j6,a0],0x1000000000000000),
([a0w,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([K9,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([L0,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([L1,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([p3,c0,c6,c7,c5,b0,a0],0x1000000000000000000000),
([c0,l8,c6,c7,c5,b0,a0],0x1000000000000000000000),
([c0,p4,c6,c7,c5,b0,a0],0x10002000000000000000000),
([c0,L2,c6,c7,c5,b0,a0],0x1000000000000000000000),
([c0,a0x,c6,c7,c5,b0,a0],0x10006000000000000000000),
([c0,c6,e7,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,e3,c7,c5,b0,a0],0x1002103000000000000000000),
([c0,c6,f5,c7,c5,b0,a0],0x10010000000000000000000),
([c0,c6,l5,c7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,G4,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,f7,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,f8,c5,b0,a0],0x1001000000000700600000000),
([c0,c6,c7,e4,c5,b0,a0],0x1000200000307000000000000),
([c0,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,k0,b0,a0],0x1000006000700700000000000),
([c0,c6,c7,c5,k2,b0,a0],0x1000010000000700070000000),
([c0,c6,c7,c5,g0,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,j6,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,c9,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,e6,a0],0x1000010000000700070000000),
([c0,c6,c7,c5,b0,d5,a0],0x100000000300300000000000),
([c0,c6,c7,c5,b0,a0,x5],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,i0],0x1000000700070700000000000),
([c0,c6,c7,c5,b0,a0,d0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,d3],0x100100001010010100000000000),
([c0,c6,c7,c5,b0,a0,d1],0x100000004a00001f0000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D7 : List StD := ([
([c6,c7,c5,k4,a0],0x10000000000),
([c6,c7,j3,b0,a0],0x10000000000),
([o8,c7,c5,b0,a0],0x10000000000),
([c0,c6,h7,c5,b0,a0],0x1000000000000000),
([c0,c6,f2,c5,b0,a0],0x1000000000000000),
([c0,q0,c7,c5,b0,a0],0x1000000000000000),
([a0L,c6,c7,c5,b0,a0],0x1000000000000000),
([A2,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,j5,c7,c5,b0,a0],0x10006000000000000),
([L5,c6,c7,c5,b0,a0],0x1000000000000000),
([k7,c6,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c7,c5,b0,j7],0x10010000000000000),
([c0,c6,c7,c5,b0,i3],0x1001000007006000000),
([p3,c6,c7,c5,k4,a0],0x1000000000000000),
([c0,c6,c7,c5,k4,a0],0x1000000000000000),
([c0,c6,c7,c5,L4,a0],0x10006000000000000),
([c0,c6,c7,c5,g6,a0],0x1000200307000000000),
([p3,c6,c7,j3,b0,a0],0x1000000000000000),
([c0,c6,c7,j3,b0,a0],0x1000000000000000),
([c0,c6,c7,L3,b0,a0],0x10006000000000000),
([c0,c6,c7,u2,b0,a0],0x10010000000000000),
([c0,c6,c7,b0,k3,a0],0x1000000000000000),
([p3,c6,w8,c5,b0,a0],0x1000000000000000),
([c0,c6,w8,c5,b0,a0],0x1000000000000000),
([c0,a0A,c7,c5,b0,a0],0x1000000000000000),
([p3,o8,c7,c5,b0,a0],0x1000000000000000),
([c0,o8,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,a0K,c5,b0,a0],0x1000000000000000),
([l8,e7,c7,c5,b0,a0],0x10006000000000000),
([c6,a0D,c7,c5,b0,a0],0x10006000000000000),
([p4,e7,c7,c5,b0,a0],0x10002000000000000),
([c6,a0F,c7,c5,b0,a0],0x10002000000000000),
([c6,a0G,c7,c5,b0,a0],0x1000000000000000),
([c6,a0y,c7,c5,b0,a0],0x10001e005a1901a000000000),
([c6,a0J,c7,c5,b0,a0],0x10006000000000000),
([c6,o8,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c5,v9,b0,a0],0x1000010007000600000),
([c0,c6,c5,n8,b0,a0],0x1000000000000000),
([c0,c6,c5,b0,m9,a0],0x1000000000000000),
([p3,c6,c5,b0,a0,d0],0x10000002b000000000),
([c0,q0,c5,b0,a0,d0],0x100000000190000000),
([A2,c6,c5,b0,a0,d0],0x1000000000000000),
([c0,c6,c5,b0,d0,d1],0x1000030001f00000000),
([c0,c7,p9,c5,b0,a0],0x1000000000000000),
([c6,c7,H6,c5,b0,a0],0x10002000000000000),
([c6,c7,a0M,c5,b0,a0],0x1000000000000000),
([c0,c7,c5,n5,b0,a0],0x1000000000000000),
([c0,c7,c5,D2,b0,a0],0x1000002000300700000),
([c0,h7,c5,b0,c9,a0],0x100000000018000000),
([c0,c7,c5,b0,m8,a0],0x1000000000000000),
([p3,c7,c5,b0,c9,a0],0x100000000001c2e00000),
([c0,c7,c5,c9,a0,d1],0x100000004a00000000),
([c6,c7,c5,I1,b0,a0],0x1000000000000000),
([c6,c7,c5,a0z,b0,a0],0x10000020002c19004800000),
([c6,c7,c5,I2,b0,a0],0x1000002000300700000),
([c6,c7,c5,j3,b0,a0],0x1000000000000000),
([c6,e7,c5,b0,a0,d0],0x100500005000000000),
([c6,c7,c5,v1,b0,a0],0x100000600071d00700000),
([c6,c7,c5,b0,a0C,a0],0x100000000004d00000),
([c6,c7,c5,b0,I3,a0],0x1000000000000000),
([c6,c7,c5,b0,k4,a0],0x100002800000000000),
([c6,c7,c5,b0,r9,a0],0x10000000005054c00000),
([c6,c7,c5,b0,w0,a0],0x100000000040300000),
([c6,c7,c5,j6,a0,d1],0x100000004a0000000019),
([c6,c7,d6,b0,a0,d3],0x100100000100100000019),
([c0,c5,b0,c9,a0,d0],0x1000000000000000),
([e7,c7,c5,b0,c9,a0],0x100000000050500000),
([e7,c7,c5,b0,a0,i0],0x1000000700070700000),
([c6,c5,d6,b0,a0,d0],0x100400000300400190000),
([c6,c5,b0,j6,a0,d0],0x1000000000000000),
([c7,c5,d6,b0,c9,a0],0x1001f000001003004004003),
([c7,c5,b0,j6,c9,a0],0x10000000100000000),
([c7,c5,b0,c9,r9,a0],0x10000000000000050518),
([c0,l8,c6,c5,k2,b0,a0],0x100000000006000000000600),
([c0,l8,c6,c5,b0,a0,d0],0x100000000000000000001900),
([c0,p4,c6,c5,b0,a0,d0],0x1000000000000000000000),
([c0,q0,c6,c5,b0,a0,d0],0x100000000000000000001900),
([c0,c6,c7,j4,c5,b0,a0],0x1000000000000000000000),
([c0,c6,c7,A7,c5,b0,a0],0x100200000000000600000202006),
([c0,c6,c7,A6,c5,b0,a0],0x100020000007000000000000),
([c0,c6,c7,d8,c5,b0,a0],0x10010000000000000000202006),
([c0,c6,c7,e0,c5,b0,a0],0x1001030202003002020030202002030202006),
([c0,l8,c7,c5,k0,b0,a0],0x10000000000600000000000),
([K9,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,l8,c7,c5,b0,c9,a0],0x10000000000000030000000),
([c0,c6,c7,c5,I4,b0,a0],0x1000000000000000000000),
([L0,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([L1,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,a0B,b0,a0],0x1000000000000000000000),
([p3,c6,c7,c5,j3,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,j3,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,a0E,b0,a0],0x10000000000003000000000),
([c0,p4,c7,c5,k0,b0,a0],0x10000020000000000000000),
([c0,c6,c7,c5,a0H,b0,a0],0x1000000000000000000000),
([c0,c6,c7,c5,L3,b0,a0],0x10000060000000000000000),
([c0,c6,e3,c5,k2,b0,a0],0x100002000000000000000200),
([c0,c6,e3,c5,b0,a0,d0],0x1000000003800000000000300),
([l8,c6,c7,c5,d6,b0,a0],0x10000190001900060000001900000),
([c0,c6,c7,c5,u2,b0,a0],0x10010010000000000000030300),
([c0,c6,c7,c5,C8,b0,a0],0x1000000000000000000000),
([c0,p4,c7,c5,b0,c9,a0],0x100000000000001800000000),
([c0,c6,c7,c5,b0,s4,a0],0x10700002000000000000180000),
([c0,c6,c7,c5,b0,s7,a0],0x101a00000200000018018000018018000),
([c0,c6,c7,c5,b0,L4,a0],0x100000206000000000000000),
([c0,c6,c7,c5,b0,s3,a0],0x101e0000000000000000300300),
([c0,c6,c7,c5,b0,u3,a0],0x10000020000000000000000),
([c0,c6,f2,c5,b0,d5,a0],0x100000000003000300000000),
([c0,c6,c7,c5,b0,k3,a0],0x1000000000000000000000),
([p3,c6,c7,c5,b0,d5,a0],0x100000000002f00000000000),
([c0,c6,c7,c5,b0,g6,a0],0x1000002020003000000000000),
([c0,c6,c7,c5,b0,a0,v2],0x1007002000000000000001901900),
([c0,c6,c7,c5,b0,a0,y6],0x1001a0000000000000000000),
([c0,c6,c7,c5,b0,a0,a0I],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,f6],0x1001e00000380380000000000000),
([c0,c6,c7,c5,b0,a0,j7],0x100001010000000000000000),
([p3,c6,c7,c5,b0,a0,d3],0x10002800000000000000028000),
([c0,c6,c7,c5,b0,a0,i3],0x1000020100000007000000000),
([c0,j5,c7,c5,b0,a0,d3],0x10010100001000000100000000),
([L5,c6,c7,c5,b0,a0,d3],0x10001000000000000000000),
([p3,c6,c7,c5,b0,a0,d1],0x1000020280001b0000000000000),
([k7,c6,c7,c5,b0,a0,d1],0x1000020280001b0000000000000),
([c0,c6,c7,c5,b0,a0,f9],0x10000000000000100000000),
([c0,c6,c7,c5,b0,d3,d1],0x10100010010000001010002801010100),
([c0,c6,c7,c5,d5,a0,d1],0x100004e00000000000000000),
([p4,c6,c7,c5,d6,b0,a0],0x1000002000001d00000000000),
([L2,c6,c7,c5,d6,b0,a0],0x1000000000000000000000),
([l8,c6,c7,c5,b0,j6,a0],0x10019000000000000001900000),
([c0,c6,c7,b0,d5,a0,d3],0x100000100000000010000000),
([p4,c6,c7,c5,b0,j6,a0],0x100000000000000000018000),
([c6,e7,c7,f8,c5,b0,a0],0x10000000500001e00600070020060),
([c0,e3,c7,c5,b0,c9,a0],0x100000000000000001c01800300),
([c0,h7,c7,c5,b0,c9,a0],0x10000000000000030000000),
([c6,e3,c7,c5,d6,b0,a0],0x1002030102003000200300000301d000),
([c6,l6,c7,c5,d6,b0,a0],0x100000000002003000000000),
([c6,f5,c7,c5,d6,b0,a0],0x1002c00100040000000300001d000),
([c0,c6,d8,c5,b0,a0,d0],0x10000000038000000000003030),
([c6,e7,c7,c5,k2,b0,a0],0x10000050000001a05007007050000),
([c6,e7,c7,c5,b0,e6,a0],0x10000060000001900507007005000),
([c6,e7,c7,c5,b0,d5,a0],0x10000000000500000000000),
([c6,e7,c7,c5,b0,a0,d0],0x100050600000000000000000),
([c6,e7,c7,c5,b0,a0,d3],0x1000000000000000000000),
([c6,e7,c7,c5,b0,a0,d1],0x100006000050001f0000000000),
([c6,e3,c7,c5,b0,j6,a0],0x104d000030000000000004c0000),
([c0,c6,c5,b0,d5,a0,d0],0x1000000000000000000000),
([c0,c6,c5,b0,a0,d0,d3],0x103800000000000000000000),
([c0,c6,c5,b0,a0,d0,d1],0x10000000300000000000000),
([c0,c7,j4,c5,b0,c9,a0],0x100000000018000000000000),
([c6,c7,f8,c5,d6,b0,a0],0x1002001000000040002000060200),
([c6,c7,c5,C4,d6,b0,a0],0x1000000000000000000000),
([c0,c7,c5,b0,c9,d5,a0],0x10100180000100000300000300030),
([c0,c7,c5,b0,c9,a0,d3],0x100001010000010000000001010),
([c0,c7,c5,b0,c9,a0,d1],0x100000001010000000000001f0),
([c6,c7,c5,d6,k2,b0,a0],0x1000048040010400000020200400701d06),
([c6,c7,c5,d6,b0,e6,a0],0x100001902040102000000000040700),
([c6,c7,c5,d6,b0,d5,a0],0x100000000000000040003000),
([c6,c7,c5,d6,b0,a0,d0],0x10004000020000004003000400019),
([c6,c7,c5,d6,b0,a0,d3],0x10001000000100000010001000),
([c6,c7,c5,d6,b0,a0,d1],0x100001f000201000040000001f000),
([c6,c7,c5,b0,j6,d5,a0],0x1000000000000000000000),
([c6,c7,c5,b0,j6,a0,d3],0x100000100000000000000100),
([c6,c7,c5,b0,j6,a0,d1],0x100000003010000000000000),
([c6,c7,c5,b0,d5,w0,a0],0x1000000000000030040000300),
([c0,l8,c6,c7,c5,b0,d5,a0],0x10000000000000000000000000000),
([c0,l8,c6,c7,c5,b0,a0,d3],0x1000000000000000000000000019000),
([c0,l8,c6,c7,c5,b0,a0,d1],0x10000000000000000700000000190000),
([c0,p4,c6,c7,c5,b0,a0,d1],0x1000020000000000001a000000000000),
([c0,c6,e3,c7,c5,b0,a0,d1],0x10000200000001e00000000000000000),
([c0,c6,c7,e0,c5,b0,a0,d1],0x1000010104e000000300000000002000000),
([c0,c6,c7,c5,b0,c9,d5,a0],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d5,a0,d1],0x1000000030100000000000000000000),
([c0,c6,c7,c5,b0,a0,d0,d3],0x100000000100000000000000000000),
([c0,c6,c7,c5,b0,a0,d3,d1],0x10000000100000000000000000280000),
([c0,c6,c7,c5,b0,a0,d1,f9],0x100000000100000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D6 : List StD := ([
([c6,c7,c5,k4,a0],0x10000000000),
([c6,c7,c5,L7,a0],0x10001e004b1901a0000),
([c6,c7,c5,L8,a0],0x10002002c190480000),
([c6,c7,j3,b0,a0],0x10000000000),
([c6,c7,j3,k4,a0],0x10000000000),
([c6,c7,L6,b0,a0],0x10001e00194f01a0000),
([c6,c7,b0,L9,a0],0x100000300000),
([c0,c5,b0,s5,a0],0x1000001800000),
([c0,c5,c9,d0,d1],0x1000032d000000),
([c6,w8,c5,k4,a0],0x10000000000),
([e7,h7,c5,b0,a0],0x100050000000),
([o8,c7,c5,b0,a0],0x10000000000),
([E5,c7,c5,b0,a0],0x10000000000),
([o8,c7,c5,k4,a0],0x10000000000),
([c6,w8,j3,b0,a0],0x10000000000),
([o8,c7,j3,b0,a0],0x10000000000),
([c6,c5,k4,a0,d0],0x10000002b0000),
([c6,c5,j6,d0,d1],0x100003000000),
([c6,j3,b0,a0,d0],0x10000002b0000),
([o8,w8,c5,b0,a0],0x10000000000),
([o8,c5,b0,a0,d0],0x10000002b0000),
([c7,c5,a0O,b0,a0],0x10000020001a7007),
([h7,c5,b0,r9,a0],0x100000050001801c),
([c7,c5,b0,a0P,a0],0x100000000001859),
([c7,c5,b0,M0,a0],0x100000000001c2e),
([c7,c5,k4,c9,a0],0x100000000001c2e),
([c7,c5,k4,M0,a0],0x100000000001c2e),
([c7,j3,b0,c9,a0],0x100000000001c2e),
([c0,c6,c7,d5,d3,d1],0x1000000000000000),
([c6,e7,c7,c5,b0,i3],0x1000050001e006007002060),
([c0,c6,c5,b0,y2,a0],0x1000000000000000),
([c0,j5,c5,b0,a0,d0],0x1000000000000000),
([c0,c6,c5,b0,a0,q6],0x1000000000000000),
([c0,c6,c5,b0,y6,d0],0x10001a000000000000),
([p3,c6,c5,b0,d0,d1],0x10001b000001b000002b030),
([k7,c6,c5,b0,d0,d1],0x10001b000001b000002b030),
([c0,c6,c5,d5,d0,d1],0x10000300000000000),
([c0,f2,c5,b0,c9,a0],0x1000000000001c0180030),
([c0,c7,c5,b0,l7,a0],0x1000000000000000),
([c0,c7,c5,b0,r8,a0],0x100000060000001801010),
([c0,c7,c5,c9,s3,a0],0x101e00000000001c03018030),
([c0,c7,c5,c9,d3,d1],0x100001000000000010),
([l8,e7,c5,k2,b0,a0],0x10005005003b05006005000),
([l8,e7,c5,b0,a0,d0],0x1005050000000000500),
([l8,c7,c5,v1,b0,a0],0x1000000001d00600000),
([l8,c7,c5,b0,r9,a0],0x10000000001c05000500),
([c6,c7,A7,d6,b0,a0],0x10020401900004000040600),
([c6,f2,c5,d6,b0,a0],0x100000400000003000),
([c6,c7,c5,u6,b0,a0],0x1000400000400004000),
([c6,c7,c5,j3,b0,a0],0x1000000000000000),
([q0,c7,c5,d6,b0,a0],0x10002902900001d00004000),
([c6,c7,c5,M2,b0,a0],0x1000000000000000),
([j5,c7,c5,d6,b0,a0],0x1000006000001d001000),
([c6,c7,c5,n0,b0,a0],0x10000000000001f0200),
([c6,c7,c5,s6,b0,a0],0x1000000000000000),
([c6,c7,c5,d6,b0,j7],0x1002c00100040000001d00),
([c6,c7,c5,d6,b0,i3],0x1002001000400020006020),
([c6,c7,c5,j3,k4,a0],0x1000000000000000),
([c6,e7,c5,v9,b0,a0],0x100000001e00060700020),
([p4,e7,c5,b0,a0,d0],0x100000003c00000000),
([c6,a0N,c5,b0,a0,d0],0x1005050000005000003c0),
([q0,a0R,c5,b0,a0,d0],0x1005050000002902900290500),
([q0,e7,c5,b0,a0,d0],0x1005050000000000500),
([c6,e7,c5,b0,d0,d1],0x1000500001f0500005000),
([p4,c7,c5,v1,b0,a0],0x1000002000001d00000),
([c6,c7,c5,L6,b0,a0],0x1000001e000001a00000),
([p4,c7,c5,b0,r9,a0],0x100000000000001800),
([c6,f2,c5,b0,j6,a0],0x1000000000000000),
([j5,c7,c5,b0,j6,a0],0x10000000000000100),
([c6,c7,c5,b0,L7,a0],0x10000001e000194b000000),
([c6,f2,c5,b0,w0,a0],0x1000000400003000300),
([c6,c7,c5,b0,L9,a0],0x10000000000300000),
([c6,c7,c5,b0,L8,a0],0x100000020002c19000000),
([c6,c7,c5,b0,E3,a0],0x100000000002f00000),
([c6,c7,c5,k4,d5,a0],0x100000000002f00000),
([c6,c7,c5,k4,E3,a0],0x100000000002f00000),
([c6,c7,c5,k4,a0,d3],0x100028000000000000),
([c6,c7,c5,k4,a0,d1],0x1000020280001b0000000),
([c6,c7,c5,j6,d3,d1],0x1002800100000000000),
([c6,e3,d6,k2,b0,a0],0x100040204000400004001d0),
([c6,c7,d6,u2,b0,a0],0x1001002c000400000001d0),
([c6,c7,j3,b0,d5,a0],0x1000000000000000),
([c6,c7,j3,b0,E3,a0],0x100000000002f00000),
([c6,c7,j3,b0,a0,d3],0x10001000000000000),
([j5,c7,d6,b0,a0,d3],0x10010100001000000100),
([c6,c7,j3,b0,a0,d1],0x100002010001b0000000),
([c6,c7,d6,b0,d3,d1],0x1010001f01000000010100),
([e7,c7,j4,c5,b0,a0],0x1000000000000000),
([e7,c7,A6,c5,b0,a0],0x100020000007000000),
([c6,c7,u2,a0Q,b0,a0],0x1002c00100040000001d00),
([c6,w8,c5,j3,b0,a0],0x1000000000000000),
([o8,c7,c5,j3,b0,a0],0x1000000000000000),
([e7,c7,c5,b0,s4,a0],0x10703d000200500050050500),
([e7,c7,c5,b0,s7,a0],0x101a0000020000001801800),
([o8,c7,c5,b0,d5,a0],0x100000000002f00000),
([e7,c7,c5,b0,a0,v2],0x100703e0200000000000),
([e7,c7,c5,b0,a0,y6],0x1001a03f000000000000),
([o8,c7,c5,b0,a0,d3],0x100028000000000000),
([o8,c7,c5,b0,a0,d1],0x1000020280001b0000000),
([E5,c7,c5,b0,a0,d1],0x1000020280001b0000000),
([h7,c7,c5,b0,r9,a0],0x1000000000501c5000501c0),
([c6,c5,d6,v9,b0,a0],0x10000200010000000602),
([c6,c5,u6,b0,a0,d0],0x10040400040000000400),
([q0,c5,d6,b0,a0,d0],0x1004040002900290000040290),
([c6,c5,j3,b0,a0,d0],0x100030000002b000000),
([c6,c5,M2,b0,a0,d0],0x10004000000000000),
([c6,c5,d6,b0,d0,d1],0x10400401f04000000040400),
([c6,c5,b0,k4,a0,d0],0x10002b002b000002b00000),
([c7,j4,c5,b0,r9,a0],0x1000000000180000001c),
([c7,c5,j3,b0,c9,a0],0x10000000000000001c2e),
([c7,c5,d6,c9,a0,d1],0x100001f0000100004000),
([c7,c5,j6,c9,a0,d1],0x1000000001003a00000),
([c7,d6,b0,c9,a0,d3],0x1000001000005800000),
([c5,d6,b0,c9,a0,d0],0x10040004004000400000),
([c0,p4,c6,c5,b0,d0,d1],0x1000000000001a002a00000000),
([c0,c6,h7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,b0,E4,a0],0x10000002000000000000000),
([c0,c6,f2,c5,b0,a0,d1],0x10000300000000000000000),
([c0,q0,c7,c5,b0,a0,d3],0x100000000000000000002900),
([c0,c6,c7,c5,b0,a0,M1],0x100000000000000000001900),
([c0,j5,c7,c5,b0,a0,d1],0x10000600000000000000000),
([c0,c6,k1,c5,b0,a0,d1],0x10000300000000000000000),
([c0,y3,c7,c5,b0,a0,d1],0x10000600000000000000000),
([c0,c6,c7,c5,b0,v2,d3],0x100000000000000000001900),
([c0,c6,c7,c5,b0,v2,d1],0x1000000000000000000190003e),
([c0,c6,c7,c5,b0,y6,d1],0x10000000000000000000003f),
([c0,c6,c7,c5,b0,f6,d1],0x100000000000004900000000),
([c0,c6,c7,c5,s4,d5,a0],0x1000000000000000000000),
([c0,c6,c7,c5,s4,a0,d1],0x10000000000000000000003d),
([c0,c6,c7,c5,s7,a0,d1],0x10000200002a0000000000000),
([c0,c6,c7,c5,s3,a0,d1],0x1000000000000000000000),
([c0,e3,c7,c5,c9,a0,d1],0x1000000000001e0490000000003a),
([l8,e7,c7,c5,b0,d5,a0],0x10000000000500000000000),
([l8,e7,c7,c5,b0,a0,d3],0x1000000000000000000000),
([l8,e7,c7,c5,b0,a0,d1],0x100000000500000000703e03d000),
([p4,e7,c7,c5,b0,a0,d1],0x1000020000000000001a03f0000),
([c6,e7,c7,c5,b0,a0,i3],0x100000000500001e0000070000),
([c6,e7,c7,c5,b0,d3,d1],0x1000000000000000000000),
([c6,e3,c7,c5,j6,a0,d1],0x1000000000000000000000),
([c0,q0,c5,a0S,b0,a0,d0],0x100000000000000000002900),
([c0,c6,c5,k2,b0,a0,v2],0x10000000200000000000000),
([c0,c6,c5,k2,b0,a0,f6],0x1000000000000000000000),
([c0,c6,c5,b0,s7,a0,d0],0x1001801a002a0000000000000000),
([c0,c6,d8,b0,a0,d0,d3],0x1000000000000000000000),
([c0,q0,c5,b0,a0,d0,d3],0x100000000000000000000290),
([c0,c6,c5,b0,d0,d3,d1],0x1000000000000000000000),
([c0,c6,c5,b0,d0,d1,f9],0x1000000000000002d0000000),
([c0,c7,e0,c5,c9,a0,d1],0x1000010100000003000000003a0),
([c0,c7,c5,k0,b0,s4,a0],0x10000000020000000000000),
([c0,c7,c5,k0,b0,s7,a0],0x10000000002000000000000),
([c0,h7,c5,y1,b0,c9,a0],0x1000000000000000000000),
([c0,c7,j4,b0,c9,d5,a0],0x1000000000000000000000),
([c0,h7,c5,b0,c9,d5,a0],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,f6],0x10018001e0490000000000000000),
([c0,c7,c5,c9,d5,a0,d1],0x1000000030100000000003a000),
([c0,c7,c5,c9,a0,d1,f9],0x1000000001000002d00000000),
([c6,e7,d8,c5,b0,a0,d0],0x1000000000000000000000),
([c6,c7,e0,c5,j6,a0,d1],0x1002000100000003000000000),
([c6,c7,c5,d6,b0,s4,a0],0x10000000020000000000000),
([c6,c7,c5,d6,b0,s7,a0],0x10000000002000000000000),
([c6,c7,c5,d6,b0,a0,f6],0x10000020000000000000000),
([c6,c7,c5,d6,b0,a0,j7],0x1000002c0010100004000000000),
([c6,c7,c5,d6,b0,a0,i3],0x10000202000100004000000000),
([c6,c7,c5,j3,b0,a0,d1],0x10000200020100003000000000),
([c6,c7,c5,s6,b0,a0,d1],0x1000000020100003000000000),
([c6,c7,c5,b0,j6,a0,f6],0x1000000000000000000000),
([e7,c7,c5,b0,c9,d5,a0],0x1000000000000000000000),
([c7,c5,b0,c9,r9,d5,a0],0x10000018000000000000180000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([c6,c5,k4,d0,d1],0x10001b000001b00),
([c6,j3,b0,d0,d1],0x10001b000001b00),
([e7,c5,b0,y6,d0],0x10001a00003c000),
([o8,c5,b0,d0,d1],0x10001b000001b00),
([E5,c5,b0,d0,d1],0x10001b000001b00),
([c7,d6,b0,l7,a0],0x10000000000),
([c7,d6,c9,d3,d1],0x100001f000000),
([c5,d6,b0,s5,a0],0x10000039040000),
([c5,d6,c9,d0,d1],0x1000401f0400000),
([c5,b0,s5,a0T,a0],0x100000390003900),
([c0,j5,c5,b0,d0,d1],0x10000000002a000000),
([c0,c6,c5,b0,q6,d1],0x10000000002d000000),
([c0,y3,c5,b0,d0,d1],0x10000000002a000000),
([c0,f2,c5,c9,a0,d1],0x10000300002d0000000),
([c0,c7,c5,r8,a0,d1],0x10000600002a0000000),
([c0,k1,c5,c9,a0,d1],0x10000300002d0000000),
([p4,e7,c5,b0,d0,d1],0x1000000000001a002a00),
([c6,c7,c5,j6,f6,d1],0x1000000000000000),
([c0,c5,b0,s5,K1,a0],0x10000000001800039000),
([c0,c5,b0,c9,a0,q6],0x100180002d0000000000),
([c0,c5,b0,r8,a0,d0],0x100180002a0000000000),
([e7,h7,c5,b0,d5,a0],0x10000005000000000),
([e7,c7,c5,b0,E4,a0],0x10000002000000000),
([e7,c7,c5,b0,v2,d3],0x1000000000000000),
([e7,c7,c5,s4,d5,a0],0x10000000000500000),
([e7,c7,c5,s7,a0,d1],0x10000200002a0000000),
([c6,d6,k2,b0,a0,f6],0x10000000020003b0000),
([e7,c5,k2,b0,a0,v2],0x100000002000003b000),
([e7,c5,b0,s7,a0,d0],0x1001801a002a0000000000),
([c7,c5,v1,b0,s4,a0],0x1000000002000001d00),
([c7,c5,v1,b0,s7,a0],0x100000000020001d000),
([h7,c5,y1,b0,r9,a0],0x100000050000000001c),
([h7,c5,b0,r9,d5,a0],0x100000000005001c000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D4 : List StD := []
theorem b9_I4 : LevelN false b9_T 4 b9_D4 := by intro s h; cases h
theorem b9_C5x0:lv false b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
theorem b9_C5x1:lv false b9_T b9_t 4 b9_D4 b9_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN false b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  · exact b9_C5x1
  ))
theorem b9_C6x0:lv false b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
theorem b9_C6x1:lv false b9_T b9_t 5 b9_D5 b9_D6 1:=lF (by decide +kernel)
theorem b9_C6x2:lv false b9_T b9_t 5 b9_D5 b9_D6 2:=lF (by decide +kernel)
theorem b9_C6x3:lv false b9_T b9_t 5 b9_D5 b9_D6 3:=lF (by decide +kernel)
theorem b9_C6x4:lv false b9_T b9_t 5 b9_D5 b9_D6 4:=lF (by decide +kernel)
theorem b9_C6x5:lv false b9_T b9_t 5 b9_D5 b9_D6 5:=lF (by decide +kernel)
theorem b9_C6x6:lv false b9_T b9_t 5 b9_D5 b9_D6 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN false b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  · exact b9_C6x1
  · exact b9_C6x2
  · exact b9_C6x3
  · exact b9_C6x4
  · exact b9_C6x5
  · exact b9_C6x6
  ))
theorem b9_C7x0:lv false b9_T b9_t 6 b9_D6 b9_D7 0:=lF (by decide +kernel)
theorem b9_C7x1:lv false b9_T b9_t 6 b9_D6 b9_D7 1:=lF (by decide +kernel)
theorem b9_C7x2:lv false b9_T b9_t 6 b9_D6 b9_D7 2:=lF (by decide +kernel)
theorem b9_C7x3:lv false b9_T b9_t 6 b9_D6 b9_D7 3:=lF (by decide +kernel)
theorem b9_C7x4:lv false b9_T b9_t 6 b9_D6 b9_D7 4:=lF (by decide +kernel)
theorem b9_C7x5:lv false b9_T b9_t 6 b9_D6 b9_D7 5:=lF (by decide +kernel)
theorem b9_C7x6:lv false b9_T b9_t 6 b9_D6 b9_D7 6:=lF (by decide +kernel)
theorem b9_C7x7:lv false b9_T b9_t 6 b9_D6 b9_D7 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN false b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 24 b9_D7 8 (by omega) (by decide +kernel) (by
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
  ))
theorem b9_C8x0:lv false b9_T b9_t 7 b9_D7 b9_D8 0:=lF (by decide +kernel)
theorem b9_C8x1:lv false b9_T b9_t 7 b9_D7 b9_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I8 : LevelN false b9_T 8 b9_D8 := levelStep b9_B b9_W b9_I7 (chunks 24 b9_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C8x0
  · exact b9_C8x1
  ))
theorem b9_C9x0:lv false b9_T b9_t 8 b9_D8 b9_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I9 : LevelN false b9_T 9 b9_D9 := levelStep b9_B b9_W b9_I8 (chunks 24 b9_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C9x0
  ))
theorem b9_L : LowN false b9_R b9_T 10 := lowSearch b9_B b9_I9 (by decide +kernel)
def b10_T : Nat := 0xfffafc80fffafc80fffafc80fffafc80
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S1 : SliceN true b10_R b10_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b10_B b2_B b2_L (by decide +kernel)
theorem b10_S2 : SliceN true b10_R b10_T (0xf0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) b10_B b6_B b6_L (by decide +kernel)
theorem b10_S3 : SliceN true b10_R b10_T (0xff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S4 : SliceN true b10_R b10_T (0xffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) b10_B b4_B b4_L (by decide +kernel)
theorem b10_S5 : SliceN true b10_R b10_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S6 : SliceN true b10_R b10_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
theorem b10_S7 : SliceN true b10_R b10_T (0xcc00cc,4,[0, 2, 4]) := mkSlice (w:=2) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccc,5,[0, 2, 4, 3]),(0xf0f0f0f,4,[0, 1, 3, 4]),(0xff00ff,5,[1, 0, 2, 4]),(0xffff,5,[0, 1, 2, 3]),(0x11111111,4,[2, 3, 4]),(0xaaaa,4,[1, 2, 3]),(0xcc00cc,4,[0, 2, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(2,[]),(4,[]),(7,[]),(6,[]),(0,[]),(1,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37a0000037a0000037a0000037a00000000000000000000000000000000000005027c0005027c0005027c0005027c0000000000000000000000000000000000005034800050348000503480005034800000000000000000000000000000000000100c8000100c8000100c8000100c8000000000000000000000000000000000000a0480000a0480000a0480000a0480))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,3,4,5,6,7,982]
def b10_P : List Nat := []
noncomputable def b10_D7 : List StD := ([
([c0,c6,c7,c5,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([e9,c0,c7,c5,b0],0x10000000000),
([e8,c6,c7,c5,b0],0x10000000000),
([c0,c7,c5,b0,c9],0x10000000000),
([c6,c7,c5,d6,b0],0x10000000000),
([q2,c0,c6,c7,c5,b0],0x1000000000000000),
([r7,c0,c6,c7,c5,b0],0x1000000000000000),
([c0,c6,c7,c5,k2,b0],0x1000000000000000),
([c0,c6,c7,c5,b0,e6],0x1000000000000000),
([c0,c6,c7,c5,b0,d5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([e9,r7,c0,c7,c5,b0],0x1000000000000000),
([q2,e8,c6,c7,c5,b0],0x1000000000000000),
([a0W,c0,c6,c7,c5,b0],0x1000000000000000),
([a0Z,c0,c6,c7,c5,b0],0x1000000000000000),
([o6,c0,c6,c7,c5,b0],0x1000000000000000),
([q2,c0,c6,c5,k2,b0],0x1000000000000000),
([r7,c0,c6,c5,b0,e6],0x1000000000000000),
([e9,c0,c7,c5,k2,b0],0x1000000000000000),
([e8,c6,c7,c5,b0,e6],0x1000000000000000),
([c0,c6,c7,c5,a17,b0],0x1000000000000000),
([c0,a0U,c7,c5,k2,b0],0x1000000000000000),
([c0,c6,c7,c5,b0,a0X],0x1000000000000000),
([a0Y,c6,c7,c5,b0,e6],0x1000000000000000),
([c0,c6,c7,c5,b0,a0V],0x1000000000000000),
([c0,c6,c7,c5,e6,d5],0x1000000000000000),
([c0,c6,c7,k2,b0,d5],0x1000000000000000),
([c0,c6,c5,k2,b0,e6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D4 : List StD := ([
([c0,c6,k2,e6,d5],0x10000000000),
([c0,c7,c5,a19,b0],0x10000000000),
([c6,c7,c5,a18,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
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
theorem b10_C7x0:lv true b10_T b10_t 6 b10_D6 b10_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 24 b10_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  ))
theorem b10_L : LowN true b10_R b10_T 8 := lowSearch b10_B b10_I7 (by decide +kernel)
def b11_T : Nat := 0xfffffff0ff88c000fffffff0ff88c000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19),(5,4,36)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b11_B b10_B b10_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 5, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x773ff00000000000773ff00000000000000000000000000000000000000000000f00703f880000000f00703f8800000000000000000000000000000000000000000f007708c00000000f007708c00000000000000000000000000000000000000000f00700c000000000f00700c00000000000000000000000000000000000000000300188c000000000300188c0000000000000000000000000000000000000000010008840000000001000884000))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0]
noncomputable def b11_D8 : List StD := ([
([c0,c6,c7,c5,b0,a0],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D7 : List StD := []
theorem b11_I7 : LevelN true b11_T 7 b11_D7 := by intro s h; cases h
theorem b11_C8x0:lv true b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN true b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_L : LowN true b11_R b11_T 9 := lowSearch b11_B b11_I8 (by decide +kernel)
def b12_T : Nat := 0xffffffeefffcf000ffffffeefffcf000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,32,33),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,1,33)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0x1111111111111111,5,[2, 5, 3, 4]) := mkSlice (w:=0) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0x505050505050505,5,[1, 3, 4, 5]) := mkSlice (w:=0) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0x55005500550055,5,[2, 1, 5, 4]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0x555500005555,4,[1, 2, 3, 5]) := mkSlice (w:=0) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0x303030303030303,5,[0, 3, 4, 5]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b12_S8 : SliceN false b12_R b12_T (0x33003300330033,4,[0, 2, 4, 5]) := mkSlice (w:=0) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S9 : SliceN false b12_R b12_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S10 : SliceN false b12_R b12_T (0xf000f000f000f,5,[0, 1, 4, 5]) := mkSlice (w:=0) b12_B b5_B (lower_down b5_L) (by decide +kernel)
def b12_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4]),(0x1111111111111111,5,[2, 5, 3, 4]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x505050505050505,5,[1, 3, 4, 5]),(0x55005500550055,5,[2, 1, 5, 4]),(0x555500005555,4,[1, 2, 3, 5]),(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x303030303030303,5,[0, 3, 4, 5]),(0x33003300330033,4,[0, 2, 4, 5]),(0x11111111,4,[2, 3, 4]),(0xf000f000f000f,5,[0, 1, 4, 5])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(6,[]),(9,[]),(10,[]),(6,[(1,0,2)]),(7,[]),(3,[]),(5,[]),(8,[]),(10,[(1,0,1)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[],[(34,17,36,18,7,33),(18,36,17,34,11,20),(20,11,17,12,7,18),(18,36,17,34,7,20),(24,7,17,12,11,18),(12,17,11,20,36,18),(34,17,36,18,11,20),(33,11,17,12,7,18)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x30fee0000000000030fee0000000000000000000000000000000000000000001100020ffc0000001100020ffc00000000000000000000000000000000000000001100030cf00000001100030cf00000000000000000000000000000000000000001000030f000000001000030f0000000000000000000000000000000000000000044000c300000000044000c30000000000000000000000000000000000000000022000410000000002200041000))
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,1,2,3,4,5,6,7,8,9,938,939,982]
def b12_P : List Nat := [940,11,945,10,943,944,941,12,942]
noncomputable def b12_D8 : List StD := ([
([c0,c6,c7,c5,b0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D7 : List StD := ([
([p3,c6,c7,c5,b0,a0],0x1000000000000000),
([c6,e7,c7,c5,b0,a0],0x1000000000000000),
([c0,c6,c5,b0,a0,d0],0x1007190000000000000),
([c0,c7,c5,k0,b0,a0],0x1001012000000000000),
([c6,c7,c5,d6,b0,a0],0x1000000000000000),
([c6,c7,c5,b0,j6,a0],0x1000000000000000),
([c0,c6,c7,c5,k0,b0,a0],0x1000140000000001000000000),
([c0,c6,c7,c5,b0,c9,a0],0x100000100000000010000000),
([c0,c6,c7,c5,b0,e6,a0],0x10000000700000000000000),
([c0,c6,c7,c5,b0,d5,a0],0x10000000000001000000000),
([c0,c6,c7,c5,b0,a0,d0],0x10000000007000000000000),
([c0,c6,c7,c5,b0,a0,d3],0x1000000000000000000000),
([c0,c6,c7,c5,b0,a0,d1],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D6 : List StD := ([
([c6,c7,c5,k4,a0],0x10000000000),
([c6,c7,j3,b0,a0],0x10000000000),
([o8,c7,c5,b0,a0],0x10000000000),
([c0,c6,c5,b0,d0,d3],0x10000006000000000),
([c0,c6,c5,b0,d0,d1],0x1000190003000000000),
([c0,c7,k0,b0,d5,a0],0x10000002000000000),
([c0,c7,k0,b0,a0,d3],0x10005000000000000),
([c6,c7,c5,b0,k4,a0],0x1000000000000000),
([c0,c5,k0,b0,a0,d0],0x1000000000000000),
([e7,c7,c5,k0,b0,a0],0x10004000000000000),
([c7,c5,k0,v1,b0,a0],0x1000002000000000180),
([c7,c5,k0,b0,j6,a0],0x1000000000000000),
([c0,c6,c7,c5,b0,d0,d1],0x1000000000000000000000),
([c0,c6,c7,c5,b0,d3,d1],0x10000000000000050000000),
([c0,c6,c7,c5,d5,a0,d1],0x10000000030000000000000),
([c0,c6,c7,k0,b0,d5,a0],0x10000004000000000000000),
([c0,c6,c7,b0,d5,a0,d3],0x10000000060000000000000),
([c6,e7,c7,c5,b0,d5,a0],0x1000000000000000000000),
([c0,c6,c5,b0,d5,a0,d0],0x100000300060000000000000),
([c0,c7,c5,k0,b0,a0,d1],0x100002000050000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D5 : List StD := ([
([c0,k0,b0,d0,d3],0x10000000000),
([c0,c6,c7,d5,d3,d1],0x1000000000000000),
([c0,c7,k0,d5,a0,d1],0x100002000030000000),
([c0,c5,k0,b0,d0,d1],0x10000000003000000),
([c0,k0,b0,d5,a0,d0],0x10000030000000000),
([e7,c7,k0,b0,d5,a0],0x10000004000000000),
([c7,k0,v1,b0,d5,a0],0x1000000000200018000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN false b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv false b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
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
def b13_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,5,[1, 2, 4, 3]) := mkSlice (w:=0) b13_B b5_B b5_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,5,[1, 2, 4, 3])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa0000000000000000000000000000000000000502fc000502fc000502fc000502fc000000000000000000000000000000000000503c0000503c0000503c0000503c000000000000000000000000000000000000100c0000100c0000100c0000100c0000000000000000000000000000000000000a0400000a0400000a0400000a0400))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D5 : List StD := ([
([c0,c6,c7,c5,b0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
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
def b14_T : Nat := 0xfffac000fffac000fffac000fffac000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b14_B b4_B b4_L (by decide +kernel)
def b14_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ffa00003ffa00003ffa00003ffa000000000000000000000000000000000000053ac000053ac000053ac000053ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a4000))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([c0,c6,c7,c5,b0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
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
def b15_T : Nat := 0xfff8f000fff8f000fff8f000fff8f000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b15_B b0_B b0_L (by decide +kernel)
def b15_Z : List SliceD := [(0x11111111,4,[2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xff800000ff800000ff800000ff80000000000000000000000000000000000000708f0000708f0000708f0000708f000000000000000000000000000000000000070f0000070f0000070f0000070f00000000000000000000000000000000000001830000018300000183000001830000000000000000000000000000000000000081000000810000008100000081000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c0,c6,c7,c5,b0],0x100001010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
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
def b16_T : Nat := 0xfff0c800fff0c800fff0c800fff0c800
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b16_B b4_B b4_L (by decide +kernel)
def b16_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000f30c8000f30c8000f30c8000f30c8000000000000000000000000000000000000f0480000f0480000f0480000f04800000000000000000000000000000000000030c8000030c8000030c8000030c8000000000000000000000000000000000000104800001048000010480000104800))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := [0]
noncomputable def b16_D5 : List StD := ([
([c0,c6,c7,c5,b0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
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
def b17_T : Nat := 0xfff0e000fff0e000fff0e000fff0e000
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,4,20)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b17_B b4_B b4_L (by decide +kernel)
def b17_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1ff000001ff000001ff000001ff00000000000000000000000000000000000000f10e0000f10e0000f10e0000f10e0000000000000000000000000000000000000f0e00000f0e00000f0e00000f0e00000000000000000000000000000000000003060000030600000306000003060000000000000000000000000000000000000102000001020000010200000102000))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([c0,c6,c7,c5,b0],0x100001010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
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
def b18_T : Nat := 0xfffffffffffffcfcffffee00f0000000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b18_E : List (Nat × Nat × Nat) := [(0,40,41),(1,40,42),(2,24,28),(3,20,28),(4,12,28),(5,9,41),(6,2,66)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN false b18_R b18_T (0x55555555555555555555555555555555,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b18_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b18_S1 : SliceN false b18_R b18_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=1) b18_B b9_B b9_L (by decide +kernel)
theorem b18_S2 : SliceN false b18_R b18_T (0x33333333333333333333333333333333,9,[0, 3, 2, 4, 5, 6]) := mkSlice (w:=0) b18_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b18_S3 : SliceN false b18_R b18_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[0, 1, 2, 4, 6, 5]) := mkSlice (w:=8) b18_B b12_B b12_L (by decide +kernel)
theorem b18_S4 : SliceN false b18_R b18_T (0x11111111111111111111111111111111,7,[3, 2, 5, 4, 6]) := mkSlice (w:=0) b18_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b18_S5 : SliceN false b18_R b18_T (0x5050505050505050505050505050505,7,[3, 1, 4, 5, 6]) := mkSlice (w:=0) b18_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b18_S6 : SliceN false b18_R b18_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,6,[1, 3, 4, 5, 6]) := mkSlice (w:=1) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S7 : SliceN false b18_R b18_T (0x20202020202020202020202020202020,5,[3, 4, 5, 6]) := mkSlice (w:=5) b18_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b18_S8 : SliceN false b18_R b18_T (0x5555000055550000555500005555,6,[2, 3, 1, 5, 6]) := mkSlice (w:=0) b18_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b18_S9 : SliceN false b18_R b18_T (0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]) := mkSlice (w:=1) b18_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b18_S10 : SliceN false b18_R b18_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b18_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b18_S11 : SliceN false b18_R b18_T (0x3030303030303030303030303030303,6,[0, 3, 4, 6, 5]) := mkSlice (w:=0) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S12 : SliceN false b18_R b18_T (0x40404040404040404040404040404040,5,[3, 4, 5, 6]) := mkSlice (w:=6) b18_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b18_S13 : SliceN false b18_R b18_T (0x110011001100110011001100110011,5,[2, 4, 5, 6]) := mkSlice (w:=0) b18_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b18_S14 : SliceN false b18_R b18_T (0x111111110000000011111111,5,[3, 2, 4, 6]) := mkSlice (w:=0) b18_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b18_S15 : SliceN false b18_R b18_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b18_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b18_S16 : SliceN false b18_R b18_T (0x50005000500050005000500050005,5,[1, 4, 5, 6]) := mkSlice (w:=0) b18_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b18_S17 : SliceN false b18_R b18_T (0xf0f00000f0f00000f0f00000f0f,6,[0, 3, 1, 5, 6]) := mkSlice (w:=0) b18_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b18_S18 : SliceN false b18_R b18_T (0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 5, 4]) := mkSlice (w:=4) b18_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b18_S19 : SliceN false b18_R b18_T (0xff000000ff000000ff000000ff00,6,[0, 2, 1, 6, 5]) := mkSlice (w:=8) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S20 : SliceN false b18_R b18_T (0x550055000000000055005500,5,[1, 2, 4, 6]) := mkSlice (w:=8) b18_B b5_B (lower_down b5_L) (by decide +kernel)
def b18_Z : List SliceD := [(0x55555555555555555555555555555555,10,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 3, 4, 5, 6]),(0x33333333333333333333333333333333,9,[0, 3, 2, 4, 5, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[0, 1, 2, 4, 6, 5]),(0x11111111111111111111111111111111,7,[3, 2, 5, 4, 6]),(0x5050505050505050505050505050505,7,[3, 1, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,6,[1, 3, 4, 5, 6]),(0x20202020202020202020202020202020,5,[3, 4, 5, 6]),(0x5555000055550000555500005555,6,[2, 3, 1, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,6,[1, 3, 2, 4, 6]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x3030303030303030303030303030303,6,[0, 3, 4, 6, 5]),(0x40404040404040404040404040404040,5,[3, 4, 5, 6]),(0x110011001100110011001100110011,5,[2, 4, 5, 6]),(0x111111110000000011111111,5,[3, 2, 4, 6]),(0x4444444444444444,5,[2, 3, 4, 5]),(0x50005000500050005000500050005,5,[1, 4, 5, 6]),(0xf0f00000f0f00000f0f00000f0f,6,[0, 3, 1, 5, 6]),(0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 5, 4]),(0xff000000ff000000ff000000ff00,6,[0, 2, 1, 6, 5]),(0x550055000000000055005500,5,[1, 2, 4, 6])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN false b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,b18_S8,b18_S9,b18_S10,b18_S11,b18_S12,b18_S13,b18_S14,b18_S15,b18_S16,b18_S17,b18_S18,b18_S19,b18_S20,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(10,[]),(18,[]),(15,[]),(7,[]),(8,[]),(9,[]),(13,[]),(17,[]),(1,[]),(0,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(5,[]),(11,[]),(3,[(1,1,2)]),(1,[(1,0,3)]),(0,[(1,0,3)]),(3,[(1,1,3)]),(1,[(1,0,4)]),(0,[(1,0,4)]),(14,[]),(3,[(1,1,5)]),(0,[(1,0,5)]),(1,[(1,0,5)]),(3,[(1,1,4)]),(1,[(0,1,2)]),(1,[(0,1,3)]),(19,[]),(16,[]),(1,[(1,1,3)]),(0,[(1,1,3)]),(3,[(1,2,3)]),(1,[(0,1,4)]),(20,[]),(1,[(1,1,4)]),(0,[(1,1,4)]),(2,[(1,2,4)]),(3,[(1,2,5)]),(1,[(0,1,5)]),(3,[(0,2,4)]),(1,[(1,1,5)]),(0,[(1,1,5)]),(3,[(1,2,4)]),(1,[(0,2,3)]),(0,[(0,2,3)]),(1,[(0,2,4)]),(0,[(0,2,4)]),(1,[(0,2,5)]),(0,[(0,2,5)]),(1,[(1,2,5)]),(0,[(1,2,5)]),(2,[(1,1,5)]),(1,[(0,3,4)]),(0,[(0,3,4)]),(1,[(1,3,4)]),(0,[(1,3,4)]),(2,[(1,3,4)]),(3,[(1,3,5)]),(1,[(0,3,5)]),(0,[(0,3,5)]),(1,[(1,3,5)]),(0,[(1,3,5)]),(2,[(1,3,5)]),(3,[(1,3,4)]),(1,[(0,4,5)]),(0,[(0,4,5)]),(1,[(1,4,5)]),(0,[(1,4,5)]),(2,[(1,4,5)]),(3,[(1,4,5)]),(1,[(1,0,1),(1,0,3)]),(3,[(1,1,2),(1,1,3)]),(1,[(1,0,1),(1,0,5)]),(3,[(1,1,2),(1,1,4)]),(1,[(1,0,1),(0,1,2)]),(1,[(1,0,1),(0,1,3)]),(19,[(1,1,2)]),(1,[(1,0,1),(1,1,4)]),(3,[(1,1,2),(1,2,5)]),(1,[(1,0,1),(1,1,5)]),(3,[(1,1,2),(1,2,4)]),(0,[(1,0,1),(0,2,6)]),(1,[(1,0,1),(0,2,6)]),(1,[(1,0,1),(0,3,6)]),(1,[(1,0,1),(1,3,6)]),(3,[(1,1,2),(1,3,6)]),(1,[(1,0,1),(1,4,6)]),(3,[(1,1,2),(1,5,6)]),(1,[(1,0,1),(0,5,6)]),(3,[(1,1,2),(0,4,6)]),(1,[(1,0,1),(0,2,3)]),(1,[(1,0,1),(0,2,4)]),(1,[(1,0,1),(1,2,5)]),(1,[(1,0,1),(0,3,4)]),(1,[(1,0,1),(1,3,4)]),(0,[(1,0,1),(1,3,4)]),(1,[(1,0,1),(1,3,5)]),(1,[(1,0,1),(1,4,5)]),(1,[(1,0,3),(1,0,4)]),(3,[(1,1,3),(1,1,5)]),(1,[(1,0,3),(1,0,5)]),(3,[(1,1,3),(1,1,4)]),(1,[(1,0,3),(0,1,2)]),(1,[(1,0,3),(0,1,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(1,1,4)]),(3,[(1,1,3),(1,2,5)]),(15,[(1,0,3)]),(1,[(1,0,3),(0,2,3)]),(1,[(1,0,3),(0,2,6)]),(0,[(1,0,3),(0,2,6)]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(1,2,5)]),(5,[(1,0,4)]),(12,[(1,0,3)]),(1,[(1,0,3),(0,3,4)]),(1,[(1,0,3),(1,3,4)]),(0,[(1,0,3),(1,3,4)]),(3,[(1,1,3),(1,3,5)]),(1,[(1,0,3),(1,3,5)]),(12,[(1,1,3)]),(1,[(1,0,3),(0,4,6)]),(1,[(1,0,3),(1,4,6)]),(3,[(1,1,3),(1,5,6)]),(1,[(1,0,3),(0,5,6)]),(3,[(1,1,3),(0,4,6)]),(1,[(1,0,3),(1,5,6)]),(3,[(1,1,3),(1,4,6)]),(1,[(1,0,3),(1,4,5)]),(5,[(1,1,2)]),(1,[(1,0,3),(1,1,3)]),(1,[(1,0,3),(0,1,6)]),(1,[(1,0,3),(1,1,6)]),(3,[(1,1,3),(1,2,6)]),(16,[(1,0,1)]),(0,[(1,0,3),(1,1,4)]),(3,[(1,1,3),(0,2,4)]),(1,[(1,0,3),(1,1,5)]),(0,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(1,2,5)]),(0,[(1,0,3),(1,3,5)]),(3,[(1,1,3),(1,3,4)]),(0,[(1,0,3),(0,4,6)]),(20,[(1,0,2)]),(1,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(1,4,5)]),(3,[(1,1,3),(1,4,5)]),(1,[(1,0,4),(1,0,5)]),(3,[(1,1,5),(1,1,4)]),(1,[(1,0,4),(0,1,2)]),(1,[(1,0,4),(0,1,3)]),(1,[(1,0,4),(1,1,4)]),(1,[(1,0,4),(0,2,3)]),(1,[(1,0,4),(0,2,6)]),(1,[(1,0,4),(1,2,5)]),(1,[(1,0,4),(1,3,4)]),(1,[(1,0,4),(0,3,6)]),(1,[(1,0,4),(1,3,5)]),(1,[(1,0,4),(1,4,5)]),(12,[(1,2,3)]),(3,[(1,1,5),(1,4,5)]),(1,[(1,0,4),(0,5,6)]),(3,[(1,1,5),(0,4,6)]),(1,[(1,0,4),(1,5,6)]),(1,[(1,0,5),(0,1,2)]),(1,[(1,0,5),(1,1,4)]),(3,[(1,1,4),(1,2,5)]),(1,[(1,0,5),(0,2,3)]),(1,[(1,0,5),(0,2,4)]),(1,[(1,0,5),(0,3,4)]),(0,[(1,0,5),(1,3,4)]),(3,[(1,1,4),(1,4,5)]),(1,[(0,1,2),(1,0,6)]),(1,[(0,1,2),(1,3,6)]),(1,[(0,1,2),(1,4,6)]),(1,[(0,1,2),(1,5,6)]),(1,[(0,1,2),(1,1,3)]),(1,[(0,1,2),(1,1,4)]),(1,[(0,1,2),(0,2,4)]),(1,[(0,1,2),(1,3,4)]),(1,[(0,1,2),(1,3,5)]),(5,[(1,2,4)]),(1,[(0,1,2),(0,4,5)]),(1,[(0,1,2),(1,4,5)]),(5,[(1,3,4)]),(1,[(0,1,3),(1,0,6)]),(1,[(0,1,3),(1,4,6)]),(1,[(0,1,3),(1,5,6)]),(1,[(0,1,3),(1,1,3)]),(1,[(0,1,3),(1,1,4)]),(1,[(0,1,3),(1,2,5)]),(1,[(0,1,3),(1,4,5)]),(1,[(1,1,3),(0,2,6)]),(1,[(1,1,3),(0,2,4)]),(1,[(1,1,3),(1,2,5)]),(0,[(1,1,3),(1,2,5)]),(0,[(1,1,3),(1,3,5)]),(1,[(1,1,3),(1,3,5)]),(3,[(1,2,3),(1,3,4)]),(3,[(1,2,3),(0,4,6)]),(1,[(1,1,3),(1,4,5)]),(1,[(0,1,4),(1,0,6)]),(1,[(0,1,4),(1,3,6)]),(1,[(0,1,4),(1,5,6)]),(1,[(0,1,4),(1,2,5)]),(1,[(1,1,4),(0,1,5)]),(3,[(1,2,5),(0,2,4)]),(1,[(1,1,4),(0,2,3)]),(0,[(1,1,4),(0,2,6)]),(1,[(1,1,4),(0,2,6)]),(1,[(1,1,4),(1,2,5)]),(0,[(1,1,4),(1,2,5)]),(2,[(1,2,4),(1,1,5)]),(1,[(1,1,4),(1,3,4)]),(1,[(1,1,4),(0,3,6)]),(1,[(1,1,4),(1,3,5)]),(0,[(1,1,4),(1,3,5)]),(2,[(1,2,4),(1,3,5)]),(1,[(1,1,4),(1,4,5)]),(0,[(1,1,4),(1,4,5)]),(7,[(1,2,3)]),(2,[(1,2,4),(1,4,5)]),(3,[(1,2,5),(0,4,6)]),(1,[(1,1,4),(1,0,6)]),(3,[(1,2,5),(1,1,6)]),(0,[(1,1,4),(0,2,3)]),(13,[(1,0,2)]),(1,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(1,3,4)]),(3,[(1,2,5),(1,3,5)]),(0,[(1,1,4),(0,3,6)]),(1,[(1,1,4),(0,3,5)]),(0,[(1,1,4),(0,3,5)]),(10,[(1,0,3)]),(3,[(1,2,5),(1,3,4)]),(3,[(1,2,5),(1,4,5)]),(1,[(1,1,4),(0,5,6)]),(0,[(1,1,4),(0,5,6)]),(1,[(0,1,5),(1,0,6)]),(3,[(0,2,4),(1,1,6)]),(1,[(0,1,5),(1,3,6)]),(3,[(0,2,4),(1,3,6)]),(1,[(0,1,5),(1,4,6)]),(3,[(0,2,4),(1,5,6)]),(3,[(0,2,4),(1,2,4)]),(17,[(1,1,4)]),(5,[(1,2,3)]),(1,[(1,1,5),(0,2,3)]),(1,[(1,1,5),(0,2,4)]),(1,[(1,1,5),(1,2,5)]),(0,[(1,1,5),(1,2,5)]),(1,[(1,1,5),(0,2,6)]),(1,[(1,1,5),(0,3,4)]),(0,[(1,1,5),(1,3,5)]),(1,[(1,1,5),(0,3,6)]),(1,[(1,1,5),(1,4,5)]),(1,[(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,0,6)]),(1,[(0,2,3),(1,4,6)]),(0,[(0,2,3),(1,4,6)]),(1,[(0,2,3),(1,5,6)]),(0,[(0,2,3),(1,5,6)]),(1,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(1,3,4)]),(1,[(0,2,3),(1,3,5)]),(1,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(1,4,5)]),(1,[(0,2,4),(1,0,6)]),(0,[(0,2,4),(1,1,6)]),(1,[(0,2,4),(1,1,6)]),(0,[(0,2,4),(1,3,6)]),(1,[(0,2,4),(1,3,6)]),(0,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(0,3,5)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(1,3,5)]),(1,[(0,2,5),(1,3,6)]),(0,[(0,2,5),(1,3,6)]),(1,[(0,2,5),(1,4,6)]),(0,[(0,2,5),(1,4,6)]),(1,[(0,2,5),(0,3,4)]),(1,[(1,2,5),(0,3,4)]),(14,[(1,0,3)]),(1,[(1,2,5),(1,3,4)]),(0,[(1,2,5),(1,3,4)]),(1,[(1,2,5),(1,3,5)]),(0,[(1,2,5),(1,3,5)]),(1,[(1,2,5),(1,4,5)]),(0,[(1,2,5),(1,4,5)]),(1,[(0,3,4),(1,0,6)]),(0,[(0,3,4),(1,0,6)]),(1,[(0,3,4),(1,1,6)]),(0,[(0,3,4),(1,1,6)]),(1,[(0,3,4),(1,2,6)]),(1,[(0,3,4),(1,5,6)]),(0,[(0,3,4),(1,5,6)]),(1,[(0,3,4),(1,3,5)]),(1,[(1,3,4),(1,0,6)]),(0,[(1,3,4),(1,0,6)]),(1,[(1,3,4),(0,2,6)]),(0,[(1,3,4),(0,2,6)]),(0,[(1,3,4),(1,3,5)]),(1,[(1,3,4),(1,3,5)]),(3,[(1,3,5),(1,3,4)]),(1,[(1,3,4),(1,4,5)]),(0,[(1,3,4),(1,4,5)]),(3,[(1,3,5),(1,4,5)]),(0,[(1,3,4),(1,5,6)]),(1,[(1,3,4),(1,5,6)]),(3,[(1,3,5),(1,4,6)]),(1,[(0,3,5),(1,0,6)]),(0,[(0,3,5),(1,0,6)]),(1,[(0,3,5),(1,1,6)]),(0,[(0,3,5),(1,1,6)]),(1,[(0,3,5),(1,2,6)]),(1,[(0,3,5),(1,4,6)]),(0,[(0,3,5),(1,4,6)]),(1,[(1,3,5),(1,0,6)]),(3,[(1,3,4),(1,1,6)]),(6,[]),(3,[(1,3,4),(0,2,6)]),(1,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(1,1,6)]),(1,[(1,3,5),(0,2,6)]),(0,[(1,3,5),(0,2,6)]),(1,[(1,3,5),(1,4,5)]),(0,[(1,3,5),(1,4,5)]),(2,[(1,3,5),(1,4,5)]),(3,[(1,3,4),(1,4,5)]),(1,[(1,3,5),(0,4,6)]),(0,[(1,3,5),(0,4,6)]),(0,[(1,3,5),(1,4,6)]),(1,[(1,3,5),(1,4,6)]),(3,[(1,3,4),(1,5,6)]),(1,[(0,4,5),(1,0,6)]),(0,[(0,4,5),(1,0,6)]),(1,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(1,1,6)]),(1,[(0,4,5),(1,2,6)]),(1,[(0,4,5),(1,3,6)]),(0,[(0,4,5),(1,3,6)]),(0,[(1,4,5),(0,0,6)]),(1,[(1,4,5),(0,0,6)]),(3,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(1,1,6)]),(1,[(1,4,5),(0,2,6)]),(1,[(1,4,5),(0,3,6)]),(2,[(1,4,5),(0,3,6)]),(1,[(1,4,5),(1,3,6)]),(0,[(1,4,5),(1,3,6)]),(15,[(0,0,1)]),(20,[(1,0,1)]),(9,[(1,0,2)]),(1,[(1,0,1),(1,0,5),(0,1,2)]),(1,[(1,0,1),(0,1,2),(1,4,7)]),(1,[(1,0,1),(0,1,2),(1,5,7)]),(1,[(1,0,1),(0,1,2),(1,3,6)]),(13,[(1,0,1)]),(1,[(1,0,1),(0,1,2),(1,4,6)]),(1,[(1,0,1),(0,1,2),(1,3,4)]),(1,[(1,0,1),(0,1,2),(1,3,5)]),(1,[(1,0,1),(0,1,2),(1,4,5)]),(1,[(1,0,1),(0,1,3),(1,4,7)]),(1,[(1,0,1),(0,1,3),(1,5,7)]),(1,[(1,0,1),(0,1,3),(1,3,6)]),(1,[(1,0,1),(0,1,3),(1,4,6)]),(1,[(1,0,1),(0,1,3),(1,2,5)]),(1,[(1,0,1),(0,1,3),(1,4,5)]),(1,[(1,0,1),(1,1,4),(0,2,7)]),(14,[(0,0,1)]),(1,[(1,0,1),(1,1,4),(0,3,7)]),(1,[(1,0,1),(1,1,5),(0,3,7)]),(1,[(1,0,1),(0,2,6),(1,4,7)]),(1,[(1,0,1),(0,5,6),(1,3,7)]),(3,[(1,1,2),(0,4,6),(1,3,7)]),(1,[(1,0,1),(0,5,6),(1,4,7)]),(3,[(1,1,2),(0,4,6),(1,5,7)]),(1,[(1,0,1),(0,3,4),(1,5,7)]),(1,[(1,0,1),(1,3,4),(0,2,7)]),(1,[(1,0,1),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,0,4),(0,2,6)]),(1,[(1,0,3),(0,1,2),(1,4,7)]),(1,[(1,0,3),(0,1,3),(1,4,7)]),(1,[(1,0,3),(1,1,4),(0,2,6)]),(1,[(1,0,3),(1,1,4),(1,2,5)]),(1,[(1,0,3),(1,1,4),(1,3,5)]),(1,[(1,0,3),(1,1,4),(1,4,5)]),(1,[(1,0,3),(0,2,3),(1,5,7)]),(1,[(1,0,3),(0,2,6),(1,4,7)]),(1,[(1,0,3),(0,2,6),(1,5,7)]),(1,[(1,0,3),(0,2,4),(1,3,7)]),(1,[(1,0,3),(0,2,4),(1,5,7)]),(1,[(1,0,3),(0,3,4),(1,5,7)]),(1,[(1,0,3),(1,3,4),(0,2,7)]),(14,[(0,0,2)]),(1,[(1,0,3),(1,3,5),(0,1,7)]),(3,[(1,1,3),(1,3,4),(0,2,7)]),(15,[(0,0,2)]),(1,[(1,0,3),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,4,6),(0,2,7)]),(1,[(1,0,3),(0,5,6),(1,1,7)]),(3,[(1,1,3),(0,4,6),(1,2,7)]),(1,[(1,0,3),(0,5,6),(1,4,7)]),(3,[(1,1,3),(0,4,6),(1,5,7)]),(1,[(1,0,3),(1,4,5),(0,6,7)]),(1,[(1,0,3),(0,1,2),(1,5,7)]),(1,[(1,0,3),(0,1,2),(1,1,6)]),(1,[(1,0,3),(0,1,2),(1,1,4)]),(1,[(1,0,3),(0,1,2),(0,2,4)]),(1,[(1,0,3),(0,1,2),(1,3,5)]),(5,[(1,1,2),(1,2,4)]),(1,[(1,0,3),(0,1,3),(1,1,6)]),(1,[(1,0,3),(0,1,3),(1,1,4)]),(1,[(1,0,3),(1,1,6),(0,2,6)]),(1,[(1,0,3),(1,1,6),(0,4,6)]),(9,[(1,0,3)]),(1,[(1,0,3),(1,1,4),(0,2,7)]),(18,[(1,1,4)]),(1,[(1,0,3),(1,1,4),(0,3,7)]),(1,[(1,0,3),(1,1,4),(0,2,3)]),(0,[(1,0,3),(1,1,4),(1,2,5)]),(1,[(1,0,3),(1,1,4),(1,3,4)]),(0,[(1,0,3),(1,1,4),(1,3,5)]),(3,[(1,1,3),(1,2,5),(1,3,4)]),(1,[(1,0,3),(1,1,4),(0,5,6)]),(0,[(1,0,3),(1,1,4),(1,4,5)]),(3,[(1,1,3),(1,2,5),(1,4,5)]),(1,[(1,0,3),(1,1,4),(0,5,7)]),(3,[(1,1,3),(0,2,4),(1,3,7)]),(3,[(1,1,3),(0,2,4),(1,6,7)]),(1,[(1,0,3),(1,1,5),(0,2,7)]),(1,[(1,0,3),(0,2,3),(1,4,7)]),(1,[(1,0,3),(0,2,3),(0,2,4)]),(1,[(1,0,3),(0,2,3),(1,3,5)]),(1,[(1,0,3),(0,2,6),(0,2,4)]),(1,[(1,0,3),(0,2,6),(1,3,5)]),(1,[(1,0,3),(0,2,6),(1,4,6)]),(1,[(1,0,3),(0,2,6),(0,5,6)]),(1,[(1,0,3),(0,2,4),(1,1,7)]),(0,[(1,0,3),(0,2,4),(1,3,7)]),(0,[(1,0,3),(0,2,4),(1,5,7)]),(0,[(1,0,3),(0,2,4),(1,3,5)]),(1,[(1,0,3),(0,2,4),(1,3,5)]),(1,[(1,0,3),(0,2,5),(1,3,7)]),(1,[(1,0,3),(1,2,5),(1,3,5)]),(1,[(1,0,3),(1,2,5),(0,4,6)]),(1,[(1,0,3),(1,2,5),(1,4,5)]),(1,[(1,0,3),(0,3,4),(1,1,7)]),(1,[(1,0,3),(0,3,4),(1,3,5)]),(0,[(1,0,3),(1,3,4),(0,2,7)]),(0,[(1,0,3),(1,3,4),(1,3,5)]),(0,[(1,0,3),(1,3,5),(0,1,7)]),(1,[(1,0,3),(1,3,5),(0,2,7)]),(0,[(1,0,3),(1,3,5),(0,4,7)]),(0,[(1,0,3),(1,3,5),(0,2,7)]),(1,[(1,0,3),(1,3,5),(0,4,6)]),(1,[(1,0,3),(1,3,5),(0,6,7)]),(3,[(1,1,3),(1,3,4),(0,6,7)]),(3,[(1,1,3),(1,3,4),(1,4,5)]),(0,[(1,0,3),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,3,5),(0,4,7)]),(0,[(1,0,3),(1,3,5),(1,4,7)]),(3,[(1,1,3),(1,3,4),(1,5,7)]),(1,[(1,0,3),(0,4,6),(1,1,7)]),(1,[(1,0,3),(0,4,6),(1,5,7)]),(1,[(1,0,3),(0,4,6),(0,5,6)]),(3,[(1,1,3),(1,4,6),(0,2,7)]),(1,[(1,0,3),(1,5,6),(0,2,7)]),(1,[(1,0,3),(0,4,5),(1,1,7)]),(1,[(1,0,3),(0,4,5),(1,3,7)]),(1,[(1,0,3),(0,4,5),(1,6,7)]),(1,[(1,0,3),(1,4,5),(0,2,7)]),(0,[(1,0,3),(1,4,5),(0,6,7)]),(3,[(1,1,3),(1,4,5),(0,6,7)]),(1,[(1,0,4),(1,1,4),(1,2,5)]),(1,[(1,0,4),(1,1,4),(1,4,5)]),(1,[(1,0,4),(0,2,3),(1,5,7)]),(1,[(1,0,4),(0,2,3),(1,4,5)]),(1,[(1,0,4),(0,2,6),(1,3,7)]),(1,[(1,0,4),(1,3,4),(0,2,7)]),(1,[(1,0,4),(1,3,5),(0,1,7)]),(1,[(1,0,4),(1,3,5),(1,4,5)]),(1,[(1,0,4),(1,4,5),(0,3,7)]),(1,[(1,0,4),(0,5,6),(1,1,7)]),(3,[(1,1,5),(0,4,6),(1,2,7)]),(1,[(1,0,4),(0,5,6),(1,3,7)]),(3,[(1,1,5),(0,4,6),(1,3,7)]),(3,[(1,1,4),(1,2,5),(1,4,5)]),(1,[(1,0,5),(0,2,4),(1,5,7)]),(1,[(1,0,5),(0,3,4),(1,5,7)]),(1,[(0,1,2),(1,3,6),(1,1,4)]),(1,[(0,1,2),(1,4,6),(1,1,3)]),(9,[(0,1,2)]),(1,[(0,1,2),(1,4,6),(0,2,4)]),(1,[(0,1,2),(1,4,6),(0,2,7)]),(1,[(0,1,2),(1,4,6),(1,3,4)]),(1,[(0,1,2),(1,4,6),(1,4,5)]),(1,[(0,1,2),(1,4,6),(1,5,7)]),(1,[(0,1,2),(1,5,6),(1,1,3)]),(1,[(0,1,2),(1,5,6),(1,1,4)]),(1,[(0,1,2),(1,5,6),(0,2,4)]),(1,[(0,1,2),(1,5,6),(1,3,5)]),(1,[(0,1,2),(1,5,6),(1,4,5)]),(1,[(0,1,2),(1,1,3),(0,2,4)]),(17,[(0,1,3)]),(1,[(0,1,2),(1,1,3),(1,3,5)]),(1,[(0,1,2),(1,1,4),(1,4,5)]),(10,[(0,0,1)]),(5,[(0,3,4)]),(1,[(0,1,2),(0,2,4),(1,3,7)]),(1,[(0,1,2),(0,2,4),(1,5,7)]),(1,[(0,1,2),(0,4,5),(1,6,7)]),(1,[(0,1,2),(0,4,5),(1,3,7)]),(1,[(0,1,3),(1,0,6),(1,1,4)]),(1,[(0,1,3),(1,4,6),(1,1,3)]),(1,[(0,1,3),(1,4,6),(1,1,4)]),(1,[(0,1,3),(1,4,6),(0,2,7)]),(1,[(0,1,3),(1,4,6),(1,2,5)]),(1,[(0,1,3),(1,4,6),(1,4,5)]),(1,[(0,1,3),(1,4,6),(1,5,7)]),(1,[(0,1,3),(1,5,6),(1,1,4)]),(1,[(0,1,3),(1,5,6),(1,2,5)]),(1,[(0,1,3),(1,5,6),(1,4,5)]),(1,[(0,1,3),(1,1,4),(1,2,5)]),(1,[(0,1,3),(1,1,4),(1,4,5)]),(1,[(0,1,3),(1,2,5),(1,4,5)]),(1,[(1,1,3),(0,2,6),(1,4,7)]),(1,[(1,1,3),(0,2,4),(1,5,7)]),(3,[(1,2,3),(1,3,4),(0,6,7)]),(1,[(1,1,3),(1,3,5),(1,4,5)]),(3,[(1,2,3),(0,4,6),(1,1,7)]),(1,[(0,1,4),(1,5,6),(1,2,5)]),(1,[(1,1,4),(0,1,5),(1,0,7)]),(3,[(1,2,5),(0,2,4),(1,1,7)]),(1,[(1,1,4),(0,1,5),(1,3,7)]),(3,[(1,2,5),(0,2,4),(1,3,7)]),(1,[(1,1,4),(0,1,5),(1,4,7)]),(1,[(1,1,4),(0,1,5),(0,2,6)]),(1,[(1,1,4),(0,2,3),(1,4,7)]),(1,[(1,1,4),(0,2,6),(1,3,7)]),(0,[(1,1,4),(0,2,6),(1,5,7)]),(1,[(1,1,4),(0,2,6),(1,5,7)]),(1,[(1,1,4),(0,2,6),(1,3,4)]),(1,[(1,1,4),(0,2,6),(1,3,5)]),(0,[(1,1,4),(0,2,6),(1,3,5)]),(1,[(1,1,4),(0,2,6),(1,4,5)]),(1,[(1,1,4),(1,2,5),(0,6,7)]),(0,[(1,1,4),(1,2,5),(0,6,7)]),(2,[(1,2,4),(1,1,5),(0,6,7)]),(1,[(1,1,4),(1,3,4),(0,2,7)]),(1,[(1,1,4),(1,3,5),(1,4,5)]),(12,[(1,1,3),(1,2,3)]),(0,[(1,1,4),(1,3,5),(0,6,7)]),(18,[(0,1,3)]),(1,[(1,1,4),(1,4,5),(0,1,7)]),(3,[(1,2,5),(0,4,6),(1,1,7)]),(3,[(1,2,5),(0,4,6),(1,3,7)]),(1,[(1,1,4),(1,0,6),(0,2,6)]),(1,[(1,1,4),(1,0,6),(0,3,6)]),(1,[(1,1,4),(0,2,3),(1,0,7)]),(3,[(1,2,5),(1,1,3)]),(0,[(1,1,4),(0,2,3),(1,4,7)]),(1,[(1,1,4),(0,2,3),(0,6,7)]),(1,[(1,1,4),(0,2,3),(1,5,7)]),(0,[(1,1,4),(0,2,3),(1,5,7)]),(9,[(0,1,3)]),(1,[(1,1,4),(0,2,3),(0,2,6)]),(1,[(1,1,4),(0,2,3),(1,4,5)]),(7,[(1,0,3)]),(0,[(1,1,4),(0,2,6),(1,4,5)]),(1,[(1,1,4),(0,2,6),(0,5,6)]),(0,[(1,1,4),(0,2,6),(0,5,6)]),(1,[(1,1,4),(0,2,6),(0,3,7)]),(1,[(1,1,4),(0,2,6),(1,4,7)]),(1,[(1,1,4),(0,2,5),(1,3,7)]),(1,[(1,1,4),(0,2,5),(1,4,7)]),(0,[(1,1,4),(0,2,5),(1,4,7)]),(1,[(1,1,4),(1,2,5),(1,3,4)]),(1,[(1,1,4),(1,2,5),(0,3,6)]),(1,[(1,1,4),(1,2,5),(1,3,5)]),(0,[(1,1,4),(1,2,5),(1,3,5)]),(1,[(1,1,4),(1,2,5),(1,4,5)]),(0,[(1,1,4),(1,2,5),(1,4,5)]),(0,[(1,1,4),(1,3,4),(0,2,7)]),(1,[(1,1,4),(1,3,4),(0,3,6)]),(1,[(1,1,4),(1,3,4),(1,3,5)]),(0,[(1,1,4),(1,3,4),(1,3,5)]),(3,[(1,2,5),(1,3,5),(1,3,4)]),(1,[(1,1,4),(1,3,4),(1,4,5)]),(1,[(1,1,4),(1,3,4),(1,5,7)]),(1,[(1,1,4),(0,3,6),(1,0,7)]),(1,[(1,1,4),(0,3,6),(1,5,7)]),(0,[(1,1,4),(0,3,6),(1,5,7)]),(1,[(1,1,4),(0,3,6),(1,4,5)]),(0,[(1,1,4),(0,3,6),(0,5,6)]),(1,[(1,1,4),(0,3,5),(1,0,7)]),(1,[(1,1,4),(0,3,5),(1,4,7)]),(0,[(1,1,4),(0,3,5),(1,4,7)]),(1,[(1,1,4),(1,3,5),(0,2,7)]),(0,[(1,1,4),(1,3,5),(1,4,5)]),(3,[(1,2,5),(1,3,4),(1,4,5)]),(2,[(1,2,4),(1,3,5),(1,4,5)]),(1,[(1,1,4),(1,3,5),(0,6,7)]),(3,[(1,2,5),(1,3,4),(0,6,7)]),(0,[(1,1,4),(1,4,5),(0,0,7)]),(1,[(1,1,4),(1,4,5),(0,0,7)]),(1,[(1,1,4),(1,4,5),(0,2,7)]),(1,[(1,1,4),(1,4,5),(0,3,7)]),(3,[(1,2,5),(1,4,5),(0,1,7)]),(1,[(1,1,4),(1,4,5),(1,3,7)]),(1,[(1,1,4),(1,4,5),(0,6,7)]),(1,[(1,1,4),(0,5,6),(1,0,7)]),(1,[(1,1,4),(0,5,6),(1,3,7)]),(0,[(1,1,4),(0,5,6),(1,3,7)]),(3,[(0,2,4),(1,1,6),(1,2,4)]),(3,[(0,2,4),(1,3,6),(1,2,4)]),(3,[(0,2,4),(1,3,6),(1,1,7)]),(1,[(1,1,5),(0,2,3),(1,5,7)]),(1,[(1,1,5),(0,2,6),(1,4,7)]),(1,[(1,1,5),(0,3,4),(1,5,7)]),(1,[(1,1,5),(0,3,6),(1,4,7)]),(1,[(0,2,3),(1,0,6),(1,4,6)]),(1,[(0,2,3),(1,0,6),(1,5,6)]),(1,[(0,2,3),(1,4,6),(0,2,7)]),(1,[(0,2,3),(1,4,6),(1,4,5)]),(1,[(0,2,3),(1,4,6),(1,5,7)]),(1,[(0,2,3),(1,5,6),(0,1,7)]),(1,[(0,2,3),(1,5,6),(0,2,4)]),(1,[(0,2,3),(1,5,6),(1,4,5)]),(1,[(0,2,3),(0,2,4),(1,3,7)]),(1,[(0,2,3),(0,2,4),(1,5,7)]),(1,[(0,2,3),(0,4,5),(1,0,7)]),(1,[(0,2,3),(0,4,5),(1,1,7)]),(1,[(0,2,3),(0,4,5),(1,6,7)]),(1,[(0,2,3),(0,4,5),(1,3,7)]),(1,[(0,2,4),(1,1,6),(1,3,5)]),(0,[(0,2,4),(1,1,6),(1,3,5)]),(1,[(0,2,4),(1,3,6),(0,2,7)]),(1,[(0,2,4),(1,3,6),(1,3,5)]),(0,[(0,2,4),(1,3,6),(1,3,5)]),(1,[(0,2,4),(1,3,6),(1,5,7)]),(0,[(0,2,4),(1,3,6),(1,5,7)]),(1,[(0,2,4),(1,5,6),(0,0,7)]),(1,[(0,2,4),(1,5,6),(0,3,5)]),(1,[(0,2,4),(1,5,6),(1,3,5)]),(3,[(1,4,5),(1,3,4)]),(0,[(0,2,4),(1,5,6),(1,3,5)]),(1,[(0,2,4),(1,5,6),(0,3,7)]),(1,[(0,2,4),(0,3,5),(1,0,7)]),(1,[(0,2,4),(0,3,5),(1,1,7)]),(1,[(0,2,4),(0,3,5),(1,6,7)]),(1,[(0,2,4),(0,3,5),(1,4,7)]),(1,[(0,2,5),(0,3,4),(1,6,7)]),(1,[(0,2,5),(0,3,4),(1,5,7)]),(1,[(1,2,5),(0,3,4),(1,1,7)]),(1,[(1,2,5),(0,3,4),(1,5,7)]),(0,[(1,2,5),(1,3,4),(1,3,5)]),(1,[(1,2,5),(1,3,4),(1,4,5)]),(0,[(1,2,5),(1,3,4),(1,4,5)]),(0,[(1,2,5),(1,3,4),(1,5,7)]),(0,[(1,2,5),(1,3,4),(0,6,7)]),(1,[(1,2,5),(1,3,4),(0,6,7)]),(0,[(1,2,5),(1,3,5),(0,1,7)]),(1,[(1,2,5),(1,3,5),(0,1,7)]),(1,[(1,2,5),(1,3,5),(1,4,5)]),(0,[(1,2,5),(1,3,5),(1,4,5)]),(0,[(1,2,5),(1,4,5),(0,0,7)]),(1,[(1,2,5),(1,4,5),(0,0,7)]),(1,[(1,2,5),(1,4,5),(0,3,7)]),(1,[(0,3,4),(1,5,6),(1,2,7)]),(1,[(0,3,4),(1,5,6),(1,3,5)]),(1,[(0,3,4),(1,5,6),(1,0,7)]),(1,[(0,3,4),(1,5,6),(1,1,7)]),(1,[(0,3,4),(1,5,6),(0,2,7)]),(1,[(1,3,4),(1,0,6),(0,2,6)]),(0,[(1,3,4),(1,0,6),(0,2,6)]),(0,[(1,3,4),(0,2,6),(1,5,7)]),(1,[(1,3,4),(0,2,6),(1,5,7)]),(0,[(1,3,4),(0,2,6),(1,3,5)]),(1,[(1,3,4),(0,2,6),(1,4,5)]),(1,[(1,3,4),(1,3,5),(1,4,5)]),(0,[(1,3,4),(1,3,5),(0,1,7)]),(0,[(1,3,4),(1,3,5),(1,4,5)]),(3,[(1,3,5),(1,3,4),(1,4,5)]),(1,[(1,3,4),(1,5,6),(0,2,7)]),(1,[(0,3,5),(1,4,6),(1,1,7)]),(0,[(0,3,5),(1,4,6),(1,1,7)]),(1,[(0,3,5),(1,4,6),(0,2,7)]),(3,[(1,3,4),(1,1,6),(0,2,7)]),(3,[(1,3,4),(0,2,6),(1,1,7)]),(3,[(1,3,4),(0,2,6),(1,3,7)]),(1,[(1,3,5),(0,1,6),(1,4,7)]),(0,[(1,3,5),(0,1,6),(1,4,7)]),(3,[(1,3,4),(0,2,6),(1,5,7)]),(1,[(1,3,5),(0,1,6),(1,4,5)]),(0,[(1,3,5),(0,1,6),(1,4,5)]),(1,[(1,3,5),(0,1,6),(0,4,6)]),(0,[(1,3,5),(0,1,6),(0,4,6)]),(0,[(1,3,5),(0,1,6),(1,4,6)]),(1,[(1,3,5),(0,2,6),(1,4,7)]),(1,[(1,3,5),(1,4,5),(0,0,7)]),(4,[(1,3,4)]),(1,[(1,3,5),(1,4,5),(0,3,7)]),(0,[(1,3,5),(0,4,6),(1,1,7)]),(0,[(1,3,5),(1,4,6),(0,2,7)]),(1,[(1,3,5),(1,4,6),(0,2,7)]),(1,[(0,4,5),(1,3,6),(1,0,7)]),(1,[(0,4,5),(1,3,6),(0,2,7)]),(1,[(1,4,5),(0,0,6),(1,3,7)]),(4,[]),(1,[(1,4,5),(0,0,6),(0,3,6)]),(1,[(1,4,5),(0,1,6),(1,1,6)]),(1,[(1,4,5),(1,1,6),(0,2,7)]),(1,[(1,4,5),(1,1,6),(0,3,7)]),(1,[(1,4,5),(0,2,6),(1,3,7)]),(3,[(1,4,5),(1,3,6)]),(1,[(1,4,5),(0,3,6),(1,1,7)]),(1,[(1,4,5),(1,3,6),(0,1,7)]),(1,[(1,4,5),(1,3,6),(0,2,7)]),(1,[(1,0,1),(0,1,2),(1,4,7),(1,3,6)]),(1,[(1,0,1),(0,1,2),(1,4,7),(1,3,4)]),(1,[(1,0,1),(0,1,3),(1,5,7),(1,2,5)]),(1,[(1,0,3),(1,1,4),(1,2,5),(0,7,8)]),(15,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(1,1,4),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,1,4),(1,3,5),(0,7,8)]),(1,[(1,0,3),(0,1,2),(1,4,7),(1,1,6)]),(1,[(1,0,3),(0,1,2),(1,4,7),(0,2,4)]),(1,[(1,0,3),(0,1,2),(1,5,7),(1,3,5)]),(1,[(1,0,3),(0,1,2),(0,2,4),(1,3,8)]),(1,[(1,0,3),(0,1,2),(0,2,4),(1,5,8)]),(1,[(1,0,3),(0,1,3),(1,4,7),(1,1,6)]),(1,[(1,0,3),(0,1,3),(1,4,7),(0,2,8)]),(1,[(1,0,3),(1,1,4),(0,2,7),(1,3,5)]),(1,[(1,0,3),(1,1,4),(0,2,3),(1,4,8)]),(3,[(1,1,3),(1,2,5),(1,3,5)]),(1,[(1,0,3),(1,1,4),(0,2,7),(0,5,7)]),(1,[(1,0,3),(1,1,4),(1,2,5),(1,3,5)]),(1,[(1,0,3),(1,1,4),(1,2,5),(1,4,5)]),(0,[(1,0,3),(1,1,4),(1,2,5),(0,7,8)]),(1,[(1,0,3),(1,1,4),(1,3,4),(0,2,8)]),(1,[(1,0,3),(1,1,4),(0,3,7),(1,5,8)]),(0,[(1,0,3),(1,1,4),(1,3,5),(0,7,8)]),(0,[(1,0,3),(1,1,4),(1,3,5),(1,4,5)]),(3,[(1,1,3),(1,2,5),(1,3,4),(1,4,5)]),(3,[(1,1,3),(1,2,5),(1,3,4),(0,7,8)]),(1,[(1,0,3),(1,1,4),(0,5,6),(1,4,8)]),(1,[(1,0,3),(1,1,4),(1,4,5),(0,6,8)]),(0,[(1,0,3),(1,1,4),(1,4,5),(0,6,8)]),(1,[(1,0,3),(1,1,4),(0,5,7),(1,3,8)]),(1,[(1,0,3),(0,2,3),(0,2,4),(1,3,8)]),(1,[(1,0,3),(0,2,3),(0,2,4),(1,5,8)]),(1,[(1,0,3),(0,2,6),(0,2,4),(1,3,8)]),(1,[(1,0,3),(0,2,6),(0,2,4),(1,5,8)]),(1,[(1,0,3),(0,2,6),(0,5,6),(1,1,8)]),(1,[(1,0,3),(0,2,6),(0,5,6),(1,4,8)]),(1,[(1,0,3),(0,2,4),(1,1,7),(1,3,5)]),(1,[(1,0,3),(0,2,4),(1,3,7),(0,2,8)]),(3,[(1,1,3),(1,3,5),(1,4,7)]),(1,[(1,0,3),(0,2,4),(1,3,7),(1,5,8)]),(0,[(1,0,3),(0,2,4),(1,3,7),(1,5,8)]),(1,[(1,0,3),(0,2,4),(1,5,7),(1,3,5)]),(3,[(1,1,3),(1,4,5),(1,3,4)]),(0,[(1,0,3),(0,2,4),(1,5,7),(1,3,5)]),(1,[(1,0,3),(0,2,4),(1,5,7),(0,6,8)]),(0,[(1,0,3),(0,2,4),(1,5,7),(0,6,8)]),(1,[(1,0,3),(1,2,5),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,2,5),(0,4,6),(1,5,8)]),(1,[(1,0,3),(1,2,5),(1,4,5),(0,6,8)]),(1,[(1,0,3),(0,3,4),(1,5,7),(1,3,5)]),(9,[(1,0,3),(0,1,3)]),(0,[(1,0,3),(1,3,4),(0,2,7),(1,5,8)]),(0,[(1,0,3),(1,3,4),(0,2,7),(1,3,5)]),(1,[(1,0,3),(1,3,5),(0,1,7),(1,4,8)]),(1,[(1,0,3),(1,3,5),(1,4,5),(0,6,8)]),(3,[(1,1,3),(1,3,4),(0,2,7),(1,6,8)]),(0,[(1,0,3),(1,3,5),(0,1,7),(1,4,8)]),(3,[(1,1,3),(1,3,4),(0,2,7),(1,5,8)]),(1,[(1,0,3),(1,3,5),(0,1,7),(0,6,7)]),(1,[(1,0,3),(1,3,5),(0,1,7),(1,4,5)]),(0,[(1,0,3),(1,3,5),(0,1,7),(1,4,5)]),(1,[(1,0,3),(1,3,5),(0,1,7),(0,4,7)]),(0,[(1,0,3),(1,3,5),(0,1,7),(0,4,7)]),(1,[(1,0,3),(1,3,5),(0,4,6),(1,5,8)]),(3,[(1,1,3),(1,3,4),(1,4,5),(0,6,8)]),(0,[(1,0,3),(1,3,5),(1,4,7),(0,2,8)]),(1,[(1,0,3),(0,4,6),(1,5,7),(0,6,8)]),(1,[(1,0,3),(0,4,6),(0,5,6),(1,1,8)]),(1,[(1,0,3),(0,4,6),(0,5,6),(1,4,8)]),(1,[(1,0,3),(0,5,6),(1,4,7),(1,1,8)]),(1,[(1,0,3),(0,5,6),(1,4,7),(0,6,8)]),(1,[(1,0,3),(1,4,5),(0,2,7),(1,3,8)]),(3,[(1,1,3),(1,4,5),(1,3,7)]),(0,[(1,0,3),(1,4,5),(0,6,7),(1,1,8)]),(1,[(1,0,3),(1,4,5),(0,6,7),(1,1,8)]),(1,[(1,0,4),(1,1,4),(1,2,5),(0,7,8)]),(1,[(1,0,4),(0,2,3),(1,5,7),(1,4,5)]),(10,[(1,0,3),(0,1,4)]),(1,[(0,1,2),(1,4,6),(1,1,3),(0,2,4)]),(1,[(0,1,2),(1,4,6),(0,2,4),(1,3,8)]),(1,[(0,1,2),(1,4,6),(0,2,4),(1,5,8)]),(1,[(0,1,2),(1,5,6),(1,1,3),(1,3,5)]),(1,[(0,1,2),(1,1,3),(0,2,4),(1,5,8)]),(5,[(0,3,4),(1,1,5)]),(5,[(0,3,4),(1,2,5)]),(1,[(0,1,3),(1,4,6),(1,1,3),(0,2,7)]),(1,[(0,1,3),(1,4,6),(1,1,4),(0,2,7)]),(1,[(0,1,3),(1,4,6),(0,2,7),(1,5,8)]),(1,[(0,1,3),(1,4,6),(1,2,5),(0,7,8)]),(5,[(1,0,4),(0,3,5)]),(1,[(0,1,3),(1,5,6),(1,1,4),(1,2,5)]),(1,[(0,1,3),(1,5,6),(1,1,4),(1,4,5)]),(1,[(0,1,3),(1,1,4),(1,2,5),(0,7,8)]),(1,[(1,1,4),(0,1,5),(1,0,7),(0,2,6)]),(1,[(1,1,4),(0,1,5),(1,3,7),(0,2,6)]),(1,[(1,1,4),(0,1,5),(1,4,7),(0,2,6)]),(1,[(1,1,4),(0,2,6),(1,5,7),(0,1,8)]),(1,[(1,1,4),(0,2,6),(1,5,7),(1,3,5)]),(12,[(1,0,3),(1,1,3)]),(1,[(1,1,4),(0,2,3),(1,0,7),(1,4,7)]),(1,[(1,1,4),(0,2,3),(1,4,7),(0,2,6)]),(1,[(1,1,4),(0,2,3),(1,4,7),(0,2,8)]),(1,[(1,1,4),(0,2,3),(1,4,7),(1,5,8)]),(3,[(1,2,5),(1,3,5),(1,4,7)]),(1,[(1,1,4),(0,2,3),(0,6,7),(1,5,8)]),(1,[(1,1,4),(0,2,3),(1,5,7),(1,4,5)]),(1,[(1,1,4),(0,2,3),(1,5,7),(0,6,8)]),(0,[(1,1,4),(0,2,3),(1,5,7),(0,6,8)]),(0,[(1,1,4),(0,2,6),(1,3,5),(0,6,8)]),(1,[(1,1,4),(0,2,6),(0,5,6),(1,0,8)]),(0,[(1,1,4),(0,2,6),(0,5,6),(1,3,8)]),(1,[(1,1,4),(0,2,6),(0,5,6),(1,3,8)]),(1,[(1,1,4),(0,2,6),(0,3,7),(1,4,8)]),(1,[(1,1,4),(0,2,6),(0,3,7),(1,5,8)]),(18,[(0,1,2)]),(1,[(1,1,4),(0,2,6),(1,5,7),(0,6,8)]),(1,[(1,1,4),(0,2,6),(1,3,5),(1,4,5)]),(1,[(1,1,4),(0,2,6),(1,3,5),(0,6,8)]),(1,[(1,1,4),(0,2,6),(1,4,5),(0,6,8)]),(1,[(1,1,4),(1,2,5),(1,3,4),(0,6,7)]),(1,[(1,1,4),(1,2,5),(1,3,4),(0,7,8)]),(1,[(1,1,4),(1,2,5),(0,3,6),(1,5,8)]),(1,[(1,1,4),(1,2,5),(0,3,6),(0,6,7)]),(0,[(1,1,4),(1,2,5),(1,3,5),(1,4,5)]),(1,[(1,1,4),(1,2,5),(1,3,5),(1,4,5)]),(1,[(1,1,4),(1,2,5),(1,3,5),(0,6,7)]),(0,[(1,1,4),(1,2,5),(1,3,5),(0,6,7)]),(0,[(1,1,4),(1,2,5),(1,3,5),(0,6,8)]),(1,[(1,1,4),(1,2,5),(1,4,5),(0,6,7)]),(0,[(1,1,4),(1,2,5),(1,4,5),(0,6,7)]),(1,[(1,1,4),(1,2,5),(1,4,5),(0,0,8)]),(0,[(1,1,4),(1,2,5),(1,4,5),(0,0,8)]),(1,[(1,1,4),(1,2,5),(1,4,5),(0,3,8)]),(1,[(1,1,4),(1,2,5),(0,6,7),(1,0,8)]),(1,[(1,1,4),(1,2,5),(0,6,7),(0,3,8)]),(1,[(1,1,4),(1,2,5),(0,6,7),(1,3,8)]),(1,[(1,1,4),(1,3,4),(0,2,7),(1,5,8)]),(0,[(1,1,4),(1,3,4),(0,2,7),(1,5,8)]),(1,[(1,1,4),(1,3,4),(0,2,7),(1,4,5)]),(1,[(1,1,4),(1,3,4),(1,3,5),(1,4,5)]),(0,[(1,1,4),(1,3,4),(1,3,5),(0,6,8)]),(1,[(1,1,4),(1,3,4),(1,5,7),(0,2,8)]),(1,[(1,1,4),(0,3,6),(1,5,7),(1,4,5)]),(0,[(1,1,4),(0,3,6),(1,5,7),(0,6,8)]),(0,[(1,1,4),(0,3,6),(0,5,6),(1,3,8)]),(1,[(1,1,4),(1,3,5),(0,2,7),(1,4,8)]),(0,[(1,1,4),(1,3,5),(1,4,5),(0,6,7)]),(1,[(1,1,4),(1,3,5),(1,4,5),(0,3,8)]),(1,[(1,1,4),(1,3,5),(1,4,5),(0,0,8)]),(0,[(1,1,4),(1,3,5),(0,6,7),(1,0,8)]),(0,[(1,1,4),(1,3,5),(0,6,7),(1,3,8)]),(1,[(1,1,4),(1,4,5),(0,0,7),(1,3,8)]),(1,[(1,1,4),(1,4,5),(1,3,7),(0,2,8)]),(1,[(1,1,4),(1,4,5),(1,3,7),(0,6,8)]),(1,[(1,1,4),(0,5,6),(1,3,7),(1,0,8)]),(1,[(0,2,3),(1,5,6),(0,1,7),(1,4,8)]),(1,[(0,2,3),(1,5,6),(0,2,4),(1,5,8)]),(1,[(0,2,4),(1,5,6),(0,0,7),(1,3,8)]),(3,[(1,4,5),(0,1,6),(1,3,7)]),(1,[(0,2,4),(1,5,6),(0,3,5),(1,0,8)]),(1,[(0,2,4),(1,5,6),(0,3,5),(1,1,8)]),(1,[(0,2,4),(1,5,6),(0,3,5),(1,4,8)]),(1,[(0,2,4),(1,5,6),(0,3,7),(1,0,8)]),(1,[(0,2,4),(1,5,6),(0,3,7),(1,1,8)]),(0,[(1,2,5),(1,3,4),(1,3,5),(1,4,5)]),(0,[(1,2,5),(1,3,4),(1,3,5),(0,6,7)]),(1,[(1,2,5),(1,3,5),(0,1,7),(1,4,8)]),(1,[(1,2,5),(1,3,5),(0,1,7),(1,4,5)]),(1,[(1,2,5),(1,4,5),(0,0,7),(1,3,8)]),(4,[(1,0,4)]),(1,[(1,3,4),(0,2,6),(1,5,7),(0,1,8)]),(0,[(1,3,4),(1,3,5),(0,1,7),(1,4,5)]),(6,[(0,1,3)]),(1,[(1,3,5),(0,1,6),(1,4,7),(0,2,8)]),(1,[(1,3,5),(0,1,6),(1,4,7),(1,4,5)]),(1,[(1,3,5),(0,1,6),(1,4,7),(0,4,6)]),(1,[(1,3,5),(1,4,5),(0,0,7),(1,3,8)]),(1,[(1,3,5),(1,4,5),(0,3,7),(1,0,8)]),(1,[(1,3,5),(1,4,5),(0,3,7),(1,1,8)]),(1,[(1,4,5),(0,0,6),(1,3,7),(0,3,6)]),(1,[(1,0,3),(0,1,2),(1,4,7),(0,2,4),(1,3,9)]),(1,[(1,0,3),(0,1,2),(1,4,7),(0,2,4),(1,5,9)]),(1,[(1,0,3),(1,1,4),(0,2,7),(1,5,8),(1,3,5)]),(1,[(1,0,3),(1,1,4),(0,2,7),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,1,4),(0,2,7),(1,3,5),(0,7,9)]),(1,[(1,0,3),(1,1,4),(0,2,7),(0,5,7),(1,3,9)]),(1,[(1,0,3),(1,1,4),(1,2,5),(0,3,7),(1,5,9)]),(1,[(1,0,3),(1,1,4),(1,2,5),(1,3,5),(1,4,5)]),(1,[(1,0,3),(1,1,4),(1,2,5),(1,3,5),(0,7,8)]),(15,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(1,1,4),(0,3,7),(1,5,8),(1,4,5)]),(1,[(1,0,3),(1,1,4),(1,3,5),(1,4,5),(0,6,9)]),(1,[(1,0,3),(1,2,5),(1,3,5),(1,4,5),(0,6,9)]),(1,[(1,0,3),(1,3,5),(0,1,7),(1,4,8),(1,4,5)]),(1,[(1,0,3),(1,3,5),(0,1,7),(1,4,8),(0,4,7)]),(1,[(0,1,2),(1,4,6),(1,1,3),(0,2,4),(1,5,9)]),(1,[(1,1,4),(0,2,6),(0,5,6),(1,3,8),(1,0,9)]),(0,[(1,1,4),(1,2,5),(1,3,5),(1,4,5),(0,6,8)]),(1,[(1,1,4),(1,2,5),(1,3,5),(1,4,5),(0,6,7)]),(1,[(1,1,4),(1,2,5),(0,6,7),(0,3,8),(1,4,9)]),(1,[(1,1,4),(1,2,5),(0,6,7),(0,3,8),(1,5,9)]),(1,[(1,1,4),(1,3,4),(0,2,7),(1,5,8),(0,6,9)]),(1,[(1,1,4),(1,3,5),(1,4,5),(0,0,8),(1,3,9)]),(1,[(1,1,4),(1,3,5),(1,4,5),(0,3,8),(1,0,9)]),(1,[(1,2,5),(1,3,5),(0,1,7),(1,4,8),(1,4,5)]),(1,[(1,3,4),(0,2,6),(1,5,7),(0,1,8),(1,4,9)]),(1,[(1,3,5),(0,1,6),(1,4,7),(0,2,8),(1,5,9)]),(1,[(1,0,3),(1,1,4),(1,2,5),(1,3,5),(1,4,5),(0,7,8)])]
def b18_t : Tabs := (b18_C.map (mkCut false b18_Z),[(80,23),(42,44)],[(41,23,39,28,27,48),(66,44,73,42,39,68),(66,44,73,42,15,68),(96,23,73,48,39,66),(80,15,73,28,23,66),(80,39,73,48,23,66),(28,39,23,41,44,48),(42,73,44,66,15,41),(48,73,39,80,23,41),(48,73,39,80,23,96),(80,44,73,28,23,96),(80,15,73,28,27,66),(68,27,73,28,15,66),(48,15,39,28,23,41),(41,23,39,28,15,48),(28,39,23,41,15,48),(68,27,73,28,23,66),(96,15,73,41,39,68),(28,73,27,68,15,80),(96,23,73,48,39,68),(42,73,44,66,15,96),(66,44,73,42,39,96),(42,73,44,66,27,41),(28,73,27,68,44,80),(66,44,73,42,27,68),(28,73,15,80,27,41),(96,15,73,41,44,66),(28,39,23,41,27,66),(28,73,27,68,44,66),(42,73,44,66,15,80),(42,73,44,66,39,80),(41,23,73,48,39,66),(48,15,44,28,23,41),(42,73,44,66,27,68),(42,73,44,66,23,96),(68,27,73,28,23,80),(96,15,73,41,44,68),(41,23,73,48,39,28),(96,23,73,48,44,28),(80,39,73,48,27,41),(41,27,73,28,15,66),(42,73,44,66,39,68),(68,39,73,48,23,66),(68,39,23,41,44,48)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(32,0),(0,27),(0,14),(16,0),(0,43),(0,45),(0,26),(0,51),(0,39),(0,9),(0,21),(0,24),(0,25),(0,53),(0,29)],0x606000003ce1ffee00e000000000000000000000000000000000000000606000023fe1fcfcffe0000000000000000000000000000000000000000000000000000606000020fe1fee00f0000000000000000000000000000000000000000000000303000010ff0fee00f00000000000000000000000000000000000000000000000606000003fe1ee00f00000000000000000000000000000000000000000000000000604000023ee00f000000000000000000000000000000000000000000181800008fc84ffffee000000000000000000000000000000000000000000181800008ff87cfcfff8000000000000000000000000000000000000000000000000000c0c000044fc3fee00f00000000000000000000000000000000000000000606000023fe0fcffffe000000000000000000000000000000000000000000000181800008ff87cffffe800000000000000000000000000000000000000000000000000000003030000100000000000000000000000000000000000000000000000000000c0c000047fc200f000000000000000000000000000000000000000000000181800008cf87fee00f0000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000011ff0ffffcfc00000000000000000000000000000000000000000000000000000303000010fc0fffee000000000000000000000000000000000000000000000000000303000011ff0e00f00000000000000000000000000000000000000000000000000300000011ee00f000000000000000000000000000000000000000000000000000303000010e00f0000000000000000000000000000000000000000000000000000c0c00004600300000000000000000000000000000000000000000000000000004040000220010000000))
theorem b18_W : TabsP false b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := [0,1,2,3,4,938,5,6,7,939,940,8,982]
def b18_P : List Nat := [954,23,944,30,15,31,945,943,123,110,952,942,36,117,941,40,163,12,950,16,11,20,948,951,423,959,731,66,953,116,238,145,425,955,72,240,230,225,18,9,946,60,137,969,109,71,405,224,188,326,960,556,961,404,805,949,17,122,39,223,185,559,358,147,108,216,500,305,956,63,27,732,65,57,24,512,250,573,393,222,37,69,45,957,327,10,576,962,558,239,246,315,54,212,288,412,406,554,564,560,970,334,355,730,431,132,121,459,555,325,394,335,59,38,58,70,34,213,750,733,265,398,400,403,328,546,244,251,350,702,52,365,79,609,974,589,608,234,392,115,150,214,557,261,699,21,19,29,112,124,300,306,346,778,402,966,516,838,839,548,610,332,28,219,42,321,826,751,466,781,418,812,611,221,131,460,226,211,220,607,663,677,684,685,700,703,114,64,218,46,330,752,900,563,377,567,228,701,78,130,399,401,410,136,424,430,125,170,175,189,547,958,549,551,971,215,263,309,688,690,710,13,245,247,295,333,741,434,411,782,495,967,524,822,691,670,77,178,190,391,426,202,200,552,553,571,579,590,591,612,620,248,312,671,704,111,118,120,144,217,282,307,310,316,322,336,341,743,792,362,370,755,972,766,770,787,789,515,811,825,834,978,616,885,886,902,359,81,385,395,397,432,433,447,448,457,468,471,293,529,542,543,550,569,577,578,594,598,613,615,621,973,652,653,672,686,105,113,119,53,162,191,193,194,233,243,273,275,277,280,284,287,291,297,301,308,311,313,318,337,343,347,353,354,35,41,50,55,61,67,910,753,980,979,921,924,933,744,746,747,754,976,409,769,773,454,481,777,784,788,797,802,803,501,823,832,977,833,836,841,845,561,851,852,853,856,857,861,864,865,875,882,883,894,898,901,904,74,360,963,964,90,936,965,389,390,396,408,417,428,435,441,442,128,449,450,456,461,467,480,482,483,164,497,968,182,528,530,544,583,584,587,593,599,604,605,614,623,631,634,635,636,643,646,648,668,669,673,674,678,679,693,694,708,714,94,106,107,127,138,141,149,153,155,156,171,172,173,179,181,184,201,207,208,235,269,274,276,278,281,289,290,294,302,314,348,22,26,32,33,43,44,48,49,908,912,913,919,920,981,922,785,926,927,928,929,930,735,736,737,740,975,742,748,756,757,758,760,762,763,765,767,768,771,774,775,776,779,780,790,791,793,795,796,798,799,801,807,808,809,815,816,818,819,830,837,844,847,848,849,854,855,862,863,866,867,868,870,871,872,877,878,879,880,881,884,893,895,899,903,709,906,907,76,363,83,381,383,102,407,413,414,416,422,427,429,439,440,443,444,126,445,446,451,452,453,458,463,464,469,472,473,477,479,493,494,496,498,499,503,504,505,509,513,517,518,521,522,523,525,526,527,537,541,545,565,572,575,581,585,588,592,596,597,600,602,617,622,625,627,628,630,632,633,637,638,639,640,641,642,645,647,649,650,654,656,657,658,659,660,661,662,664,667,680,681,683,687,689,692,695,697,705,706,711,712,715,716,725,726,85,88,92,947,93,95,96,98,100,129,937,135,140,143,146,152,157,158,168,169,174,176,177,180,183,187,192,195,197,198,199,205,206,209,210,229,231,236,237,241,242,249,252,253,254,255,256,257,258,259,264,267,268,270,271,272,279,285,286,292,296,298,304,317,319,329,331,338,342,344,349,351,356,14,25,56,62,68,935,909,911,914,915,916,917,918,923,925,931,932,934,727,728,729,734,738,739,745,749,759,761,764,772,783,786,794,800,804,806,810,813,814,817,820,821,824,827,828,829,831,835,840,842,843,846,850,858,859,860,869,873,874,876,887,888,889,890,891,892,896,897,905,361,364,366,367,368,369,371,372,373,374,375,376,378,379,380,382,384,386,387,388,415,419,420,421,436,437,438,455,462,465,470,474,475,476,478,484,485,486,487,488,489,490,491,492,502,506,507,508,510,511,514,519,520,531,532,533,534,535,536,538,539,540,562,566,568,570,574,580,582,586,595,601,603,606,618,619,624,626,629,644,651,655,665,666,675,676,682,696,698,707,713,717,718,719,720,721,722,723,724,73,75,80,82,84,86,87,89,91,97,99,101,103,104,133,134,139,142,148,151,154,159,160,161,165,166,167,186,196,203,204,227,232,260,262,266,283,299,303,320,323,324,339,340,345,352,357,47,51]
noncomputable def b18_D11 : List StD := ([
([c0,c6,c7,c5,b0,a0,c8],0x100002a02a02a00002a02d02d02d02d2a02d05801ae0580581ae058058)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D10 : List StD := ([
([c0,c6,c7,b0,a0,c8,d7],0x1002a002a0002a00002a01bd01bd01bd01bd0588028b028b588028b028b028b),
([c0,c6,c5,b0,a0,d0,c8],0x100000002802802802807b07b07b07b07b2801a901ea01ea01a901ea01a9),
([c0,c7,c5,b0,c9,a0,c8],0x100000002e02e02e02e000002e04f02ab04f04f02ab02ab),
([c0,c6,e3,c7,c5,b0,a0,c8],0x100002a02a02a0505002a0505050000000502d02cb0502cb02a02cb02cb02cb),
([c0,c6,f5,c7,c5,b0,a0,c8],0x100006404604050500505050052a002c02c002c4050502ac0502ac0502ac02ac052ac),
([c0,c6,l5,c7,c5,b0,a0,c8],0x1000061d01d01d050500505005052a002c02002c1d050505b90505b905005b9055b9),
([c0,c6,q7,c7,c5,b0,a0,c8],0x100002cd02cd602cd00050500505052a0000000505ba0505ba05005ba05ba),
([c0,c6,c7,f7,c5,b0,a0,c8],0x1000079079079002c02c02a2c00505050002d002d002d03be01bea03be01bea03be003be),
([c0,c6,c7,f8,c5,b0,a0,c8],0x100002a02a02a000000002a05000002d002fe02fe1f9902fe02a02fe02fe02fe),
([c0,c6,c7,e4,c5,b0,a0,c8],0x100002a02a02a00000600602a0560020002d007dd07de07dd07de01ae587de007dd),
([c0,c6,c7,q8,c5,b0,a0,c8],0x100002a02a02a000000606005000002d005bb01f9a05bb02a05bb005bb),
([c0,c6,c7,c5,g0,b0,a0,c8],0x100000004040402a400005040202002d2024005bc01bec05bc05bc01bec005bc),
([c0,c6,c7,c5,k8,b0,a0,c8],0x100000004040402a400005000002d0005bd01bed05bd05bd01bed005bd),
([c0,c6,c7,c5,b0,c9,a0,c8],0x100000002e02e02a02e00050002d02d002d02d2e02d04f02ab04f04f04f2ab002d4f),
([c0,c6,c7,c5,b0,e6,a0,c8],0x100000001ed01ed02a01ed000000002d00007d907da07da07d907da007d9),
([c0,c6,c7,c5,b0,l9,a0,c8],0x100000001d01d02a1d01d0005000002d00005be01bee05be05be01bee005be),
([c0,c6,c7,c5,b0,a0,i0,c8],0x100000202019b02a2019b2019b00502000002d02d02d002aa07cf07cf02aa02aa7cf002aa),
([c0,c6,c7,c5,b0,a0,d0,c8],0x100000002802a0280280005050528002d00007b01a901ea01ea01a901ea01a901a9),
([c0,c6,c7,c5,b0,a0,d1,c8],0x100000005a05a05a05a0050005a01e901e901e901e901e95a01e9019a01eb01eb019a019a1eb019a019a),
([c0,c6,c7,c5,b0,a0,c8,i8],0x100000002a018f018f018f050000002d000007d807d801beb07d801beb002d),
([c0,c6,c7,c5,b0,a0,c8,i5],0x100000002a01ab01ab01ab0005050502d0000007dc07db07dc07db07dc007db),
([c0,c6,c7,c5,b0,a0,c8,d2],0x100000003c03c03c03c0500003c019901990199019901993c0199018e018e02fc018e018e2fc018e018e),
([c0,c6,c7,c5,b0,a0,c8,d4],0x100000004b04b04b04b0500004b02d5e05e05e05e05e4b05e01ec01aa01ec01aa01aa1ec01aa01aa)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D9 : List StD := ([
([c0,c6,c7,d8,b0,a0,c8],0x1000000001be60600000001ee01be01ee01be001ee),
([c0,c6,c7,e0,b0,a0,c8],0x10002b80000606060600000018c02b8018c02b802b8018c),
([c0,c6,f3,c5,b0,a0,c8],0x1001fd006a606a606a05050506a02c02c006a2c0501ad01fd01ad01fd01ad01ad),
([c0,c6,c7,c5,b0,a0,e5],0x10000404040000402020024002af059f02af059f002af),
([c0,c6,c7,c5,b0,j9,c8],0x100003fc03fc603fc0005050000003c80503c805003c8),
([c0,c6,c7,c5,b0,g8,c8],0x100004040400000000002ce049902ce0499002ce),
([c0,c6,c7,c5,j8,a0,c8],0x100001bb01bb601bb0005050000003bf0503bf05003bf),
([c0,c6,c7,c5,a0,h8,c8],0x100001d01d01d00000000002b902b905ae05ae002b9),
([c0,c6,c5,n8,b0,a0,c8],0x1000000602802802800000007bd058f07bd058f058f07bd),
([c0,c6,c5,b0,m9,a0,c8],0x1000000040400400000059e01bce0059e01bce059e),
([c0,c6,c5,b0,m0,a0,c8],0x100000004040040000005ab01bd9005ab01bd905ab),
([c0,c6,d8,b0,a0,d0,c8],0x100000000000000001ee01be01be01ee01be01ee),
([c0,c6,c5,b0,a0,l0,c8],0x100000001d001d01d0000005ad001bde05ad01bde05ad),
([c0,c6,c5,b0,d0,c8,d4],0x100000004c04c004c04e004e04e04e4c07c01a807c01a807c01a8),
([c0,c6,b0,a0,d0,c8,d7],0x100280028000280001d0280018a018a018a03b8029e03b803b8029e029e),
([c0,c7,p9,c5,b0,a0,c8],0x10000406404002c02d02c0000003aa0503aa0503aa0),
([c0,c7,s8,c5,b0,a0,c8],0x100001ff01ff601ff00000005050058e05058e05058e0),
([c0,c7,c5,n5,b0,a0,c8],0x10000002d02e02e02e00000002a802a81efc02a802a802e0),
([c0,c7,c5,b0,m8,a0,c8],0x10000002d040402040000003c901bcd03c903c901bcd0),
([c0,c7,c5,b0,k9,a0,c8],0x10000002d040400400000049801bd80498049801bd80),
([c0,c7,c5,b0,a0,m5,c8],0x100000001d001d01d00000049b049b01bdd049b01bdd0),
([c0,c7,c5,c9,a0,c8,d2],0x100002d000480480480000004807a07a048b07a048b048b),
([c0,c7,b0,c9,a0,c8,d7],0x1002e002e0002e004002e0000401aee029c029c1aee029c029c029c),
([c0,c5,b0,c9,a0,d0,c8],0x1000000000005d005d005d0189079c079c01890189018979c),
([c0,c6,e3,c7,e4,b0,a0,c8],0x1000000060000000000000006da006da0000),
([c0,c6,f5,c7,b0,a0,c8,d7],0x100000003e03e0040403e03e00040004003e03e058c03e058c0058c058c),
([c0,c6,l5,c7,b0,a0,c8,d7],0x10001d00003e001d001d0003e001d0000003e07ba03e07ba0007ba),
([c0,c6,q7,c7,b0,a0,c8,d7],0x1002cd002cd0019d02cd0003e0000000000000000028b0),
([c0,c6,c7,E6,c5,b0,a0,c8],0x10070079007900000000000000001ad9001ad901ebe000),
([c0,c6,e3,f7,c5,b0,a0,c8],0x1000079007902c02c000000000000003dd003dd00003dd),
([c0,c6,c7,a1e,c5,b0,a0,c8],0x10000000000000000000000001afe00001afe),
([c0,c6,c7,M3,c5,b0,a0,c8],0x1000040000002a00000000005001ebf000058002c),
([c0,c6,f5,f7,c5,b0,a0,c8],0x1000028d0628d028d02c0002c0050050002c002c005038f05038f050038f052c38f),
([c0,c6,c7,p9,c5,b0,a0,c8],0x1000006404000000000002c002c000003aa0058003aa),
([c0,c6,c7,M4,c5,b0,a0,c8],0x100001d0000002a000002d00000000002000),
([c0,c6,c7,a1h,c5,b0,a0,c8],0x100000201d00000000000002c000001b9800001b98),
([c0,c6,c7,a1a,c5,b0,a0,c8],0x10002f001adb1adc0591adb00002a06ab002c02c02d00000500000058001eca),
([c0,c6,c7,s8,c5,b0,a0,c8],0x1000001ff601ff0000000505000000000000580058e),
([c0,c6,c7,f8,e4,b0,a0,c8],0x10010000000006000000000001bbc001bbc0000),
([c0,c6,c7,a1i,c5,b0,a0,c8],0x10000400000000000000000000005800),
([c0,c6,c7,a1j,c5,b0,a0,c8],0x1000000000000000000000000005800),
([c0,c6,c7,j4,c5,b0,a0,c8],0x1018d0102b02e002e0002d000606000004fe002e0602ad002ad04fe05800),
([c0,c6,c7,A7,c5,b0,a0,c8],0x100001ed0000000000000000001eee000000),
([c0,c6,c7,a1k,c5,b0,a0,c8],0x1000000000000000000000000005800),
([c0,c6,c7,A6,c5,b0,a0,c8],0x10010019b019b0002d0000200000000001af9001af9001ae00),
([c0,c6,c7,d8,c5,b0,a0,c8],0x1003ac00280280280028000601be002802800000001ee001ee01be01ae00),
([c0,c6,c7,e0,c5,b0,a0,c8],0x1001005a05a05a005a05a0060005a0000000018c0018c02b801ae00),
([c0,c6,c7,A9,c5,b0,a0,c8],0x10001c0000000000000000006000005800),
([c0,c6,c7,y8,c5,b0,a0,c8],0x1007001ab001ab01ab00006000000000001baf001baf0000),
([c0,c6,c7,z1,c5,b0,a0,c8],0x1001bdb003c003c03c003c006000000000002ff002ff005800),
([c0,c6,c7,z3,c5,b0,a0,c8],0x1001004b04b004b04b0006000000000005af005af001ae00),
([c0,c6,c7,f7,b0,a0,c8,d7],0x1007900790078079001d04079000001bd001bd00000001ade0001ade),
([c0,c6,c7,c5,n5,b0,a0,c8],0x10000000000000000000000002a80580002a8),
([c0,c6,c7,c5,D2,b0,a0,c8],0x10000000000000000000000001bc801ae0001bc8),
([c0,c6,c7,c5,a1l,b0,a0,c8],0x10001c000000000000000000000058000),
([c0,c6,e3,c5,b0,e6,a0,c8],0x100000001ed002a00000000000001b88050001ed001b88),
([c0,c6,e3,c5,b0,a0,d0,c8],0x100000002802a00280002805000000007ae050507ae028007ae),
([c0,c6,c7,c5,v9,b0,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,n8,b0,a0,c8],0x1000000000000060000000000001ae000),
([c0,c6,c7,c5,a1m,b0,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,a1n,b0,a0,c8],0x100000000002a00000000000000058000),
([c0,c6,c7,c5,g0,b0,a0,e5],0x10000000400040000002000202000002af000),
([c0,c6,c7,c5,a1c,b0,a0,c8],0x1000002d0040002a00200000000001ee8000580002),
([c0,c6,c7,c5,i9,b0,a0,c8],0x10000050040002a002fd00000000002fd000580002fd),
([c0,c6,c7,c5,M5,b0,a0,c8],0x100000000002a00000000000000058000),
([c0,c6,c7,c5,y9,b0,a0,c8],0x10000500040002a0000000000001bba000580001bba),
([c0,c6,c7,c5,o0,b0,a0,c8],0x1000000040002a0000001cf2b02b0001cf005b8000580005b8),
([c0,c6,c7,c5,k8,b0,g8,c8],0x1000000000040000000000000002ce000),
([c0,c6,c7,c5,b0,p7,a0,c8],0x100001002d01d002a01d00001801d020002ae20200005800200),
([c0,c6,c7,c5,b0,m8,a0,c8],0x10000000020040000000000200005803c90003c9),
([c0,c6,c7,c5,b0,y7,a0,c8],0x1000004a02d001ac6be02a04a0000000000000058000079b),
([c0,c6,c7,c5,b0,k9,a0,c8],0x10000000041f00400000000000000580000498),
([c0,c6,f5,c5,b0,e6,a0,c8],0x1000000040000000000000001b8b0000001b8b),
([c0,c6,c7,c5,b0,s3,a0,c8],0x100000001ed002a00000000000001aff050001ed001aff),
([c0,c6,c7,c5,b0,a1f,a0,c8],0x100000001d002a00000000000000000200),
([c0,c6,c7,c5,b0,m9,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,u3,a0,c8],0x10000000002a00000000000001b99050005001b99),
([c0,c6,c7,c5,b0,a1g,a0,c8],0x10000005001f1eef02a000000000000000580000),
([c0,c6,c7,c5,b0,m0,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,j8,a0,c8],0x103a0000001bb01bb602a01bb000505000000003bf0505803bf05003bf),
([c0,c6,f5,c5,b0,a0,d0,c8],0x100001b0000000500002850000005058b0505058b05058b058b),
([c0,c6,c7,c5,b0,q9,a0,c8],0x1000000001ada1f001ada0000000000000000001ec8),
([c0,c6,c7,c5,b0,g6,a0,c8],0x10010010005a05a02a006000001f0201f01f001f07be0598059807be0598007be),
([c0,c6,c7,c5,b0,v4,a0,c8],0x100000003c002a000000000000048d01efe048d048d03c0048d),
([c0,c6,c7,c5,b0,E8,a0,c8],0x10000000002a01d000001d0000000005800200),
([c0,c6,c7,c5,b0,E9,a0,c8],0x1005000001d002a00000000000000000200),
([c0,c6,c7,c5,b0,t7,a0,c8],0x100005ac0001d002a001c0000020002020200058005ac00),
([c0,c6,c7,c5,b0,a0,a1d,c8],0x10002d0002002a020591eeb000000000000058000001eea),
([c0,c6,c7,c5,b0,a0,m5,c8],0x1000000000201d180000000000000580000049b),
([c0,c6,l5,c5,b0,a0,d0,c8],0x100001b0001d0000000028000000005000500),
([c0,c6,c7,c5,b0,a0,f6,c8],0x100000002802a002805028028002801c01c01c000503de050503de028003de),
([c0,c6,c7,d8,b0,a0,d0,c8],0x1000000000000000000000001be00000),
([c0,c6,c7,c5,b0,a0,j7,c8],0x1000000002a04005000002c18018018002c0503df050503df050053df),
([c0,c6,c7,c5,b0,a0,s1,c8],0x100050001c002a01c0182e900000000000005800000),
([c0,c6,c7,c5,b0,a0,l0,c8],0x10000000000000000000000000000),
([c0,c6,q7,c5,b0,a0,d0,c8],0x1000000300601b9b601b9b0000028000000000501b9a0501a901b9a),
([c0,c6,c7,c5,b0,a0,j9,c8],0x1000000002a063fc0000050500000003c8050503c805003c8),
([c0,c6,c7,c5,b0,a0,v3,c8],0x100000020006aa20186aa00000000000001ae000001ec9),
([c0,c6,c7,c5,b0,a0,i3,c8],0x1000010005a02a005a0000001801801802b001803b901bbb01bbb03b905a003b9),
([c0,c6,c7,c5,b0,a0,v5,c8],0x1000010004b02a0000000000000059b01bca01bca059b04b0059b),
([c0,c6,c7,e0,b0,a0,d1,c8],0x100000001b8000006000000000018c02b802b8018c02b80018c),
([c0,c6,c7,c5,b0,a0,F0,c8],0x1000000002a0000000000000005800000),
([c0,c6,c7,c5,b0,a0,h8,c8],0x1000000002a001d0000000000002b902b905ae02b905ae002b9),
([c0,c6,c7,c5,b0,a0,g8,c8],0x10000100002a0400000000000002ce0499049902ce0499002ce),
([c0,c6,c7,c5,b0,a0,w9,c8],0x100000020002199f02b000000001e9001e90001ae0039f00039f),
([c0,c6,c7,c5,b0,a0,r0,c8],0x1000000000000000000000001ae00000),
([c0,c6,q7,c5,b0,a0,c8,i5],0x100000006001baa601baa000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,s0],0x1000007001ab01ab001ab01ab05000005903803800007ad0507ad01ab007ad),
([c0,c6,c7,c5,b0,a0,c8,p8],0x10059000004604064040505000000000058a058a05058a050058a),
([c0,c6,c7,c5,b0,a0,c8,x2],0x100000002a01d0000000000000007b90507b905007b9),
([c0,c6,c7,c5,k8,a0,c8,d2],0x10070000070010000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1b],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,i7],0x10076b0703c03c003c03c03c03c057070003c05905900005901f901f901f91efd01f903c01f901f9),
([c0,c6,c7,c5,b0,a0,c8,f4],0x1004b04b06d0004b04b04b04b05905900604b02d590590200059059907bf059907bf0599007bf),
([c0,c6,f3,c5,b0,a0,c8,d2],0x1007000006a6706a0106a000006a02c0000001ad01ad01fd01ad01ad1fd01ad01ad),
([c0,c6,c7,c5,b0,a0,c8,e5],0x10018d018d0707002a7047040407070004018d0218d020024002af02af059f02af059f002af),
([c0,c6,c7,c5,b0,a0,c8,A8],0x10000001c0001f39801f0500000000000580001aea000),
([c0,c6,c7,c5,b0,a0,c8,B0],0x10000000000000000000000000000),
([c0,l4,c7,c5,b0,a0,c8,d4],0x1000000028902890002c00000005e05e005e07ce01bdf07ce01bdf07ce005e),
([c0,c6,c7,c5,b0,a0,c8,E7],0x100000000000000000000001ae0001eec000),
([c0,c6,c7,c5,b0,a0,c8,B1],0x100000000000000002d0000001ae000000),
([c0,c6,c7,c5,b0,a0,c8,n9],0x100000002a01bc0005000002d0000005aa07cd05aa07cd05aa007cd),
([c0,c6,c7,c5,b0,a0,d2,d4],0x1000000001e800003a00001ce01010101ce003ca02ca03ca02ca03ca002ca),
([c0,c6,c7,c5,b0,i0,c8,d4],0x1005e0000018d0006cf02900003805e00005e00000589000589),
([c0,c6,c7,c5,b0,d0,c8,d4],0x1005000000000000004e0002904e04e07c0001a807c07c01a8),
([c0,c6,c7,c5,b0,d1,c8,d4],0x1000000003fd000000000000005a9048f05a9048f05a90048f),
([c0,c6,c7,c5,c9,a0,c8,d2],0x1001001990001001000019003801990019900199019907a0000007a),
([c0,c6,c7,c5,e6,a0,c8,d2],0x10070050007003ea00000000000007b8003eb003eb007b8),
([c0,c6,c7,c5,l9,a0,h8,c8],0x100000000001d0000000000000002b9000),
([c0,c6,c7,c5,a0,d1,c8,d2],0x1000010300103ba010100003000000005a805a8048e048e048e005a8),
([c0,c6,c7,g0,b0,k3,a0,c8],0x10040000000000000020020020000001eff00),
([c0,c6,c7,k8,b0,z0,a0,c8],0x1000000000000000000000000001f8900),
([c0,c6,c7,g0,b0,a0,c8,d7],0x100401d04040042a040004019d01d004040781bf01d040407804059c01d059c059c001d59c),
([c0,c6,c7,k8,b0,a0,c8,d7],0x100000000000400000000000000028b00),
([c0,c6,c7,b0,c9,a0,c8,d7],0x1002e002e001d02e004002e001e03e001bd001bd001bd01bd000028b029c0029c),
([c0,c6,c7,b0,e6,a0,c8,d7],0x100001ed001d000001ed0000401ed0000001b8f001b8f001b8e001b8e),
([c0,c6,c7,b0,l9,a0,z2,c8],0x100000000000000000000000001f8e000),
([c0,c6,c7,b0,l9,a0,c8,d7],0x1000000000001d0000000000000028b000),
([c0,c6,c7,b0,a0,i0,c8,d7],0x10019b0019b00019b00401d019b003e01e001bd0001bd00000588001afa001afa),
([c0,c6,c7,b0,a0,d0,c8,d7],0x100280000000400280001d002800018a1e01e018a03b80058803b8029e029e01e29e),
([c0,c6,c7,b0,a0,d1,c8,d7],0x1005a00030000005a003e0005a0000007ca07c907ca07ca07c9007c9),
([c0,c6,c7,b0,a0,c8,i8,d7],0x1000018f00018f00078018f00000000000028b00000),
([c0,c6,c7,b0,a0,c8,i5,d7],0x101ab00001d00040001ab000001ab0000001bae0001bae01bad001bad),
([c0,c6,c7,b0,a0,c8,d7,d2],0x103c0001d703c0003c00403e03c000003c0000059d01bcc059d01bcc059d0059d),
([c0,c6,c7,b0,a0,c8,d7,d4],0x104b00004b004304b001d303e304b001d001bd04b000007cb07cb04db07cb04db004db),
([c0,e3,c7,c5,b0,c9,a0,c8],0x1003804a00002e000000002e00000004fd01da04fd002e004f),
([c0,f5,c7,c5,b0,c9,a0,c8],0x10004a000040040400000000002e007990079900004f),
([c0,h7,c7,c5,b0,c9,a0,c8],0x100000000000001aeb0000000001ed90000004f),
([c0,l5,c7,c5,b0,c9,a0,c8],0x100020000005b000000000002e0079a01da079a001da004f),
([c0,q7,c7,c5,b0,c9,a0,c8],0x1000000005b1eda0000000000002e000000004f),
([c0,c6,f7,c5,b0,a0,d0,c8],0x1000000230004c820184c8002d00000000000000001ebc),
([c0,c6,f7,c5,b0,a0,c8,i5],0x10000001c0001f198801f02d06ab00000000000000001ebd),
([c0,c6,e4,c5,n8,b0,a0,c8],0x1001006000280000000000000000000058f0),
([c0,c6,f8,c5,b0,a0,d0,c8],0x1018000100028000280000004d1801801802b02804d02ea01b9c01b9c02ea02802ea02ea),
([c0,c6,e4,c5,b0,a0,d0,c8],0x101c0001000280028000000020200202800020002801ea0),
([c0,c6,d8,c5,b0,a0,d0,c8],0x1000000028028028028000280000000001ee01be01be01ee01be01be01ee),
([c0,c6,q8,c5,b0,a0,d0,c8],0x10000000000000000004d1a01a02800001efa01b9d02801a904d1b9d),
([c0,c6,c5,g0,b0,m9,a0,c8],0x100000000000400004020000020000059e00),
([c0,c6,c5,k8,b0,m0,a0,c8],0x10000000000000004000000000005ab00),
([c0,c6,c5,g0,b0,a0,d0,c8],0x101c000100000001d00002802020020020020001a9020),
([c0,c6,c5,i9,b0,a0,d0,c8],0x100001b0001b000000002800000002fd07bb07bb02fd02fd07bb02fd),
([c0,c6,c5,k8,b0,a0,d0,c8],0x1000000000000000280003f1a01a003f0001b9f01b9e01a901b9f01a1b9e),
([c0,c6,c5,b0,c9,a0,d0,c8],0x10023d000001a1b002b005d1a0025d002b07b007b007b07b01890001a9018900189),
([c0,c6,c5,b0,e6,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,e6,a0,c8,i5],0x10000000000000000000000000000),
([c0,c6,c5,b0,l9,a0,l0,c8],0x1000000000000001d000000000005ad000),
([c0,c6,c5,b0,l9,a0,d0,c8],0x10000000000000028000000203f00001a90020),
([c0,c6,c5,b0,a0,i0,d0,c8],0x1000020001b0020201a1d0020201d180000007b07a8001ea007a8007a8),
([c0,c6,c5,b0,a0,s1,d0,c8],0x100000000001c30002801c02e9180000000001a901ba901ba801ba901ba8),
([c0,c6,c5,b0,a0,d0,v3,c8],0x1000000000023000038d201838d000000001ea000001ef9),
([c0,c6,c5,b0,a0,d0,d1,c8],0x100300000100000280029a00303030202b02048c058d058d058d048c058d048c),
([c0,c6,c5,b0,a0,d0,r0,c8],0x1000000000000000000000001ea00000),
([c0,c6,c5,b0,a0,d0,c8,i8],0x10000030001b0023003a8003a820183a800000001a901afc0001afc00),
([c0,c6,c5,b0,a0,d0,c8,i5],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,d0,c8,d2],0x1001b001000001b0101ba101ba0010101b01b02de01b01b02de1ba02cc02cc02eb02eb02cc02eb02cc),
([c0,c6,c5,b0,a0,d0,c8,d4],0x1000000000002804c004c007b4e0304e04e203d04e07c01a807c07c01a807c01a8),
([c0,c6,c5,b0,a0,d0,c8,B1],0x100000000000000007b0000001ea000000),
([c0,c7,f7,c5,b0,c9,a0,c8],0x10000000069e1f06069e00050000050000003be01eba000),
([c0,c7,f7,c5,b0,a0,c8,i8],0x10000001c06001f18fe01f05000000000003be0001ebb000),
([c0,c7,f8,c5,n5,b0,a0,c8],0x100000002e0000000000000002a8000002a80),
([c0,c7,f8,c5,b0,c9,a0,c8],0x1004a02b00002e0002e000000000000488004880004f0),
([c0,c7,j4,c5,b0,c9,a0,c8],0x10002b0102b002e02e02e02e02b02b002e0005b005b0002ad04fe02ad02ad04fe02ad0),
([c0,c7,e4,c5,b0,c9,a0,c8],0x1001ac02b010002e02e000001f0005b001f00002fb079d02fb02fb079d02ab4f79d0),
([c0,c7,q8,c5,b0,c9,a0,c8],0x100000000000000000000000001edb004f0),
([c0,c7,c5,g0,b0,m8,a0,c8],0x10020000000004002004000000000003c900),
([c0,c7,c5,g0,b0,c9,a0,c8],0x1004a02b000000004004002e000000048900489004f00),
([c0,c7,c5,k8,b0,k9,a0,c8],0x100000000000000040000000000049800),
([c0,c7,c5,k8,b0,c9,a0,c8],0x10000000000000002e000000000004f00),
([c0,c7,c5,b0,p7,c9,a0,c8],0x103d0003d000102b002b2d0188018802b02e218802b00200204a04a02ae01aef02ae02ae02ae02ae1aef0),
([c0,c7,c5,b0,y7,c9,a0,c8],0x1000000004a002d006be1ac002e04a0000003800079b04f079b00),
([c0,c7,c5,b0,c9,e6,a0,c8],0x100000000000000000000001ed8000000),
([c0,c7,c5,b0,c9,q9,a0,c8],0x100000000000039c1f00039c00001aeb0000001aec01aec00),
([c0,c7,c5,b0,c9,l9,a0,c8],0x100000000000002e000000000004f001edc00),
([c0,c7,c5,b0,c9,a0,i0,c8],0x1000000000200002198b002b000000002ab002aa01ecd00),
([c0,c7,c5,b0,c9,a0,d0,c8],0x100000001b00000000000000018902ab00018900),
([c0,c7,c5,b0,c9,a0,d1,c8],0x1000002d02b0000002e002b01db00000004ff048a048a04ff04ff048a0),
([c0,c7,c5,b0,c9,a0,w9,c8],0x10000000002b00002b002b000000002ab0039f039f00),
([c0,c7,c5,b0,c9,a0,c8,i8],0x10000000002b00001f1ecf001f00000004f00001ece00),
([c0,c7,c5,b0,c9,a0,c8,i5],0x1000000000000000000000001aed0001aed00),
([c0,c7,c5,b0,c9,a0,c8,d2],0x1007002d00100000487048010104480001b00007a07a048b07a07a048b0),
([c0,c7,c5,b0,c9,a0,c8,A8],0x10000000002b00003981f001f00000004f00001aea00),
([c0,c7,c5,b0,c9,a0,c8,d4],0x100003d003d000002e029d000000000079e02df079e02df02df079e0),
([c0,c7,c5,b0,l9,a0,m5,c8],0x1000000000000001d0000000000049b000),
([c0,c7,c5,b0,a0,i0,c8,i8],0x10000000000200001af820181af800000002aa00001edd00),
([c0,c6,e3,c7,c5,b0,c9,a0,c8],0x10001d0380002e0000000003800000000000004fd002cb000004fd),
([c0,c6,e3,c7,c5,b0,l9,a0,c8],0x10000000002a00000000000000000000002cb000001eed),
([c0,c6,e3,c7,c5,b0,a0,i0,c8],0x100380000019b00019b02c0000038001c0000000000079f00079f000079f),
([c0,c6,e3,c7,c5,b0,a0,d1,c8],0x1000000000000000000000000000001b8900000001b89),
([c0,c6,e3,c7,c5,b0,a0,c8,i8],0x1001d00000018f0018f002c000005901c000000000002cb01afb001afb0000),
([c0,c6,e3,c7,c5,b0,a0,c8,d2],0x100000003c03c00000003c007000000003800007af07af07d003c0007af),
([c0,c6,e3,c7,c5,b0,a0,c8,d4],0x1000000004b000069000000000000380000001b8a0000001b8a),
([c0,c6,f5,c7,c5,b0,c9,a0,c8],0x10001800000060400000000002e000000000002ac00004f0799),
([c0,c6,l5,c7,c5,b0,c9,a0,c8],0x10000000006000000000002e000000000000000079a),
([c0,c6,f5,c7,c5,b0,l9,a0,c8],0x1000000000400000000000000000000002ac00000),
([c0,c6,f5,c7,c5,b0,a0,i0,c8],0x1000000000000000000180019b0000000000000002aa01ede),
([c0,c6,f5,c7,c5,b0,a0,d1,c8],0x100000000600000000000000000000000000019a0),
([c0,c6,f5,c7,c5,b0,a0,c8,i8],0x1000000000000000000180018f0000000002ac0000000),
([c0,c6,f5,c7,c5,b0,a0,c8,d2],0x100000000000001b00000003c0000000002ac00000018e0),
([c0,c6,f5,c7,c5,b0,a0,c8,d4],0x10000000000006900000000002c000000001b8c000001aa01b8c),
([c0,c6,l5,c7,c5,b0,a0,d1,c8],0x100000000600000000000000000000005000000),
([c0,c6,l5,c7,c5,b0,a0,c8,i8],0x10000000000000000000018f0000000000000000),
([c0,c6,l5,c7,c5,b0,a0,c8,d2],0x100000000000001b00000003c000000000007d007d000),
([c0,c6,l5,c7,c5,b0,a0,c8,d4],0x1000000001d000000000000002c000000050000000),
([c0,c6,y0,c7,c5,b0,a0,d1,c8],0x100000000600000000000000000000005000000),
([c0,c6,q7,c7,c5,b0,a0,d1,c8],0x100000000600000300000005a00000000000288002880019a0),
([c0,c6,q7,c7,c5,b0,a0,c8,d2],0x1001c03a00002cd600000000000003c00000000000000018e0),
([c0,c6,q7,c7,c5,b0,a0,c8,d4],0x1000003a002cd600000006906900003a04b0000000000000001aa0),
([c0,c6,f3,c7,c5,b0,a0,c8,d2],0x100703a000066a0000001b00000003c0000000001de007d007d0018e0),
([c0,c6,F1,c7,c5,b0,a0,c8,d4],0x1000000003000000000000002c0000000501be80000001be8),
([c0,c6,c7,f7,f8,c5,b0,a0,c8],0x1000079000590180005901800001f018000001f00000001add00000001add),
([c0,c6,c7,f7,e4,c5,b0,a0,c8],0x10000790790059001f001adc0201f0001f020600001f001f000007980079800000798),
([c0,c6,c7,f7,c5,g0,b0,a0,c8],0x10000000780007902f0200001c02000001c0200020001adf02000200021adf),
([c0,c6,c7,f7,c5,b0,a0,d1,c8],0x10000000000002c0000050300000000000001ae8001ae80001ecb),
([c0,c6,c7,f7,c5,b0,a0,c8,d2],0x1002000007900002c0000705000000000000000000001ecc),
([c0,c6,c7,f7,c5,b0,a0,c8,d4],0x100000007900002c3000000000005e005e005e0000001ae900001ae9),
([c0,c6,c7,q8,c5,g0,b0,a0,c8],0x1000070000002a000000000000000001c001bcb00000001bcb),
([c0,c6,c7,e4,c5,k8,b0,a0,c8],0x1001000000002a0000000000000001f00001bc900000001bc9),
([c0,c6,c7,f8,c5,b0,c9,a0,c8],0x1001f4a02b010002e0002e002b000002b000001f02b000000488004880004f00488),
([c0,c6,c7,j4,c5,b0,c9,a0,c8],0x10001c00000002e002b0000000000000002d00002ad02ad004f002ad),
([c0,c6,c7,e4,c5,b0,c9,a0,c8],0x1001f1ac02010002e02e0000001f000201f00001f0200002d01f02fb002fb02fb00002fb),
([c0,c6,c7,e4,c5,b0,e6,a0,c8],0x1001f00000000000000000000001f000001b8d00000001b8d),
([c0,c6,c7,f8,c5,b0,l9,a0,c8],0x10000000002a007000000000000018000001bbe002fe000001bbe),
([c0,c6,c7,f8,c5,b0,a0,i0,c8],0x105900002b0019b00019b000180000180180000180002b00007a90007a9002aa007a9),
([c0,c6,c7,f8,c5,b0,a0,d0,c8],0x10180000000000000000000050018000001802ea00000002ea),
([c0,c6,c7,f8,c5,b0,a0,i3,c8],0x1000000000000000000000000000003b9000003b900),
([c0,c6,c7,f8,c5,b0,a0,d1,c8],0x10000100000000000000000002b0000001bbd0000019a001bbd),
([c0,c6,c7,f8,c5,b0,a0,c8,i8],0x1001d001f000018f0018f005901800000180000001801f0001f07aa07aa007aa0000),
([c0,c6,c7,f8,c5,b0,a0,c8,i5],0x1000000000000700000000000000001f001bab0000001bab),
([c0,c6,c7,f8,c5,b0,a0,c8,i7],0x100000003c03c0000000000000000000001f901f900001f900),
([c0,c6,c7,f8,c5,b0,a0,c8,d2],0x1000000103c03c0103c003c0100000100001f000100007bc07bc000018e007bc),
([c0,c6,c7,f8,c5,b0,a0,c8,d4],0x1000000004b00000000000000000000001bbf00001aa001bbf),
([c0,c6,c7,e4,c5,b0,g6,a0,c8],0x1002f00100000000000000000000000000000059800),
([c0,c6,c7,q8,c5,b0,v4,a0,c8],0x1000000000000000000000000000000000048d00),
([c0,c6,c7,e4,c5,b0,a0,d0,c8],0x101c0000000028000000060000000200000200000000),
([c0,c6,c7,d8,c5,b0,a0,d0,c8],0x100000000000000000000028000000000000000),
([c0,c6,c7,e4,c5,b0,a0,d1,c8],0x10000100000000000000000002000000000001eb00),
([c0,c6,c7,e4,c5,b0,a0,c8,i8],0x100001f000018f018f00059001f006002000000201f0001f07ab07ab007ab0000),
([c0,c6,c7,e4,c5,b0,a0,c8,i5],0x100000000000059000006000000000001f001bac0000001bac),
([c0,c6,c7,e4,c5,b0,a0,c8,f4],0x100002f01004b04b00000000000006000000000000059900),
([c0,c6,c7,e4,c5,b0,a0,c8,d2],0x10070001010103c03c0101010010061001000101f0001000059a059a07c8059a07c802fc7c80059a),
([c0,c6,c7,e4,c5,b0,a0,c8,d4],0x100000002a04b00004b000000000000200000000001ec00),
([c0,c6,c7,q8,c5,b0,a0,v5,c8],0x1000000000000000000000000000000000059b00),
([c0,c6,c7,e0,c5,b0,a0,d1,c8],0x10000100005a0001b80000000000002b00000018c00002b801eb0018c),
([c0,c6,c7,q8,c5,b0,a0,d1,c8],0x1000000000000000000000000000000000019a00),
([c0,c6,c7,y8,c5,b0,a0,c8,i5],0x1000000000000000000000000000000000000),
([c0,c6,c7,q8,c5,b0,a0,c8,d2],0x100000000000001000600000000000000000018e00),
([c0,c6,c7,q8,c5,b0,a0,c8,d4],0x100000000000000000000000000000000001aa00),
([c0,c6,c7,z1,c5,b0,a0,c8,d2],0x10000070103c03c0103c003c0100067001070001f000100002ff02ff01bdb02ff03c02ff002ff),
([c0,c6,c7,z3,c5,b0,a0,c8,d4],0x100000004b04b00004b00000000000018d0000005af00001ec005af),
([c0,c6,c7,c5,g0,b0,c9,a0,c8],0x1004a0201020000004004002e0020000022b02000020048900489004f0002489),
([c0,c6,c7,c5,g0,b0,a0,d0,c8],0x101c000000000000002800000000200000200000000),
([c0,c6,c7,c5,i9,b0,a0,d0,c8],0x10000000000000000000050000000000000000),
([c0,c6,c7,c5,g0,b0,a0,d1,c8],0x100001000000000005a0000000020020000000019a000),
([c0,c6,c7,c5,g0,b0,a0,c8,i8],0x100001c0002018d0001c07800018f2000200200020202b02001c07ac07ac0207ac0202002),
([c0,c6,c7,c5,g0,b0,a0,c8,i5],0x100000000700000001ab000000020000001c001bb80000001bb8),
([c0,c6,c7,c5,g0,b0,a0,c8,e5],0x10000000000040400040000000202000200000002af000),
([c0,c6,c7,c5,g0,b0,a0,c8,d2],0x10000001007000040003c0001000021c000100007cc07cc00018e0007cc),
([c0,c6,c7,c5,g0,b0,a0,c8,d4],0x10000000018d00001d0004b000000020020000000001aa000),
([c0,c6,c7,c5,k8,b0,a0,g8,c8],0x10000000000000000000000000000000002ce000),
([c0,c6,c7,c5,k8,b0,a0,d1,c8],0x10000000000000005a00000000000000000019a000),
([c0,c6,c7,c5,y9,b0,a0,c8,i5],0x1000000000000000000000000000000000000),
([c0,c6,c7,c5,k8,b0,a0,c8,d2],0x1000000000100000403c00000000000000000018e000),
([c0,c6,c7,c5,k8,b0,a0,c8,d4],0x10000000000000004b0000000000000000001aa000),
([c0,c6,c7,c5,o0,b0,a0,c8,d4],0x10000000018d00000004b00000001cf000000005b80001aa0005b8),
([c0,c6,c7,c5,b0,p7,c9,a0,c8],0x100000000000001c02e0000000002002d20202000002ae02ae0002ae),
([c0,c6,c7,c5,b0,c9,a0,d1,c8],0x1000002d00002000002b01db0002b000002d0000000048a019a0048a004ff),
([c0,c6,c7,c5,b0,c9,a0,c8,d2],0x10020102d0010001002e0001010001b00002d00001990004f00018e07a0007a),
([c0,c6,c7,c5,b0,c9,a0,c8,d4],0x100003000010002e00018d00003d00005e005e0005e000001aa02df0002df),
([c0,c6,c7,c5,b0,e6,a0,d1,c8],0x1000000000000000000000000000000000000),
([c0,c6,c7,c5,b0,e6,a0,c8,d2],0x10000000000000003ea00000000000000003eb007b803eb00),
([c0,c6,c7,c5,b0,e6,a0,c8,d4],0x10000000000000000000000000000000000001ef8),
([c0,c6,c7,c5,b0,l9,a0,h8,c8],0x1000000000000000000000000000000002b90000),
([c0,c6,c7,c5,b0,l9,a0,d1,c8],0x1000000000000005a00000000000000000019a0000),
([c0,c6,c7,c5,b0,E9,a0,c8,i5],0x1000000000000000000000000000000000000),
([c0,c6,c7,c5,b0,l9,a0,c8,d2],0x1000000000000003c00000000000000000018e0000),
([c0,c6,c7,c5,b0,l9,a0,c8,d4],0x1000000000000004b0000000000000000001aa0000),
([c0,c6,c7,c5,b0,t7,a0,c8,d2],0x1000007000701070070703c700700107070021c00070100049a049a05ac049a049a05ac0049a),
([c0,c6,c7,c5,b0,a0,i0,d1,c8],0x10002d0000000000000000200002d000000001eb02002001edf),
([c0,c6,c7,c5,b0,a0,i0,c8,d2],0x1002000100000019b0010000001b00000000002aa002fc000001ee9),
([c0,c6,c7,c5,b0,a0,i0,c8,d4],0x1005e000002b01002019b00026cf000002290005e0005e005e00001ec00589000589),
([c0,c6,c7,c5,b0,a0,d0,d1,c8],0x1000500003000000000305000000000003048c001eb0000048c),
([c0,c6,c7,c5,b0,a0,d0,c8,d2],0x1000000000030003ac00051b0001b01b0000001b002de02cc002fc02eb02cc02eb02cc02cc),
([c0,c6,c7,c5,b0,a0,d0,c8,d4],0x100500000000000000500000000029680000001ec07c00001a8),
([c0,c6,c7,c5,b0,a0,F0,d1,c8],0x100000000000005a00000000000000000019a00000),
([c0,c6,c7,c5,b0,a0,d1,w9,c8],0x100000000000002b0000003000001e90000001eb001bcf001bcf001f88),
([c0,c6,c7,c5,b0,a0,d1,r0,c8],0x10000000000000000000000000000001eb000000),
([c0,c6,c7,c5,b0,a0,d1,c8,i8],0x100000000000000000003000000000019a0001afd001afd00),
([c0,c6,c7,c5,b0,a0,d1,c8,i5],0x1000000000000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d1,c8,d2],0x100000000001000100100001000000000019a002fc048e05a8048e00),
([c0,c6,c7,c5,b0,a0,d1,c8,d4],0x10000000030000300000000001e900000001eb048f01ec05a9000048f),
([c0,c6,c7,c5,b0,a0,d1,c8,n9],0x100000000000000000000001e900000001eb005aa00000),
([c0,c6,c7,c5,b0,a0,c8,i8,d2],0x1000020010000018f000000001b0000000000018e000000),
([c0,c6,c7,c5,b0,a0,c8,i8,d4],0x100000002b0010018f003a90000003000000000001aa000000),
([c0,c6,c7,c5,b0,a0,c8,i5,d2],0x1050000000000070000500000000000000001bb9001bb900),
([c0,c6,c7,c5,b0,a0,c8,i5,d4],0x1050000000000000005000000000000000000001efb),
([c0,c6,c7,c5,b0,a0,c8,d2,A8],0x10000101c0100000101f1f8b00000001b000019900000018e01f8a000000),
([c0,c6,c7,c5,b0,a0,c8,d2,B0],0x100007000000070000000000000000000001bda001bda00),
([c0,c6,c7,c5,b0,a0,c8,d2,d4],0x10718d000000000303c104b01e800006903a00001990011ce000003ca02ca02ca03ca02ca03ca002ca),
([c0,c6,c7,c5,b0,a0,c8,d2,n9],0x100000000000101f8d0000000100019900000002fc01f8c001bdc001bdc00),
([c0,c6,c7,c5,b0,a0,c8,d4,E7],0x1000000000000000000000005e0000001ec0000000),
([c0,c6,c7,c5,b0,a0,c8,d4,B1],0x100000000000000000000005e0002900001ec00000001f8f),
([c0,c6,c7,c5,b0,a0,c8,d4,n9],0x1000000000000030000000005e00000001ec01f9801be9000001be9)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D8 : List StD := ([
([c0,c6,b0,a0,h9,c8],0x1000280001d006c06c06c01ca01dd01dd01ca01ca),
([c0,c6,c7,v7,b0,a0,c8],0x1000000060000000003d9003d9000),
([c0,c6,q7,d8,b0,a0,c8],0x100019c30060600002800000006019e9060019e9),
([c0,c6,c7,d8,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c7,F2,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c7,e0,b0,a0,c8],0x100000000000000006ef006ef000),
([c0,c6,c7,B3,b0,a0,c8],0x1000000000000000000198c000),
([c0,c6,c7,B6,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c7,c5,B9,a0,c8],0x1000000000000000000000),
([c0,c6,c7,B8,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c7,s9,b0,a0,c8],0x100000000000000001abe001abe000),
([c0,c6,c7,c5,b0,a0,N5],0x10000400000000000000000),
([c0,c6,c7,c5,b0,a0,e5],0x1000040000000200020000000),
([c0,c6,c7,e4,b0,f6,c8],0x100000006028000000005ee005ee000),
([c0,c6,c7,c5,b0,M7,c8],0x10002f00180181d8f0002c02c00000000000198a),
([c0,c6,c7,c5,b0,N7,c8],0x1000000000000000000000),
([c0,c6,c7,c5,b0,g8,c8],0x1000000000000000000000),
([c0,c6,c7,c5,b0,s2,c8],0x10004a003cd1ac04a00000000000000039b),
([c0,c6,c7,c5,b0,N3,c8],0x1000000000000000000000),
([c0,c6,c7,c5,M6,a0,c8],0x10002f001f1d8e01f0002c02c000000000001989),
([c0,c6,c7,c5,N9,a0,c8],0x1000000000000000000000),
([c0,c6,c7,c5,a0,h8,c8],0x1000000000000000000000),
([c0,c6,c7,c5,a0,N2,c8],0x100020019be590200000000000000019bd),
([c0,c6,c7,c5,a0,n4,c8],0x10001c001cb1801c000000000000000),
([c0,c6,c7,c5,g8,c8,d2],0x1007007001000000000000000),
([c0,c6,c7,c5,d1,d2,d4],0x1000003db000000000003bc03bb03bc03bc003bb),
([c0,c6,c7,b0,k3,a0,e5],0x1004000000000200200000000),
([c0,c6,c7,b0,z0,g8,c8],0x1000000000000000000000),
([c0,c6,c7,b0,a0,h9,c8],0x1000000002801d0006c1e06c1e01e06c001dd01dd01ca01ca01e1ca),
([c0,c6,c7,b0,a0,x4,c8],0x101b80000000000000006ff06fe06fe06ff006ff),
([c0,c6,f3,b0,a0,c8,d7],0x1006a006a0019d06a03e03e03e06a00003e03dc03fe03dc03fe03fe03fe),
([c0,c6,c7,b0,a0,c8,o5],0x100000000000001e01e002c8002c803ad003ad),
([c0,c6,c7,b0,a0,c8,r5],0x1006d0306b006b0600300000002ef02f802ef02f8002f8),
([c0,c6,c7,b0,a0,p8,d7],0x103e005900003e03e004040004003e04dc03e04dc004dc),
([c0,c6,c7,b0,a0,d7,e5],0x10401d0404040019d0401d001bf780401bf0407802ed0401d02ed002ed),
([c0,c6,c7,b0,a0,e5,O0],0x100401d0404004019d01d00401bf7801bf040780402ee01d02ee002ee),
([c0,c6,c7,b0,j9,c8,d7],0x100000003fc0003e00000000000),
([c0,c6,c7,b0,g8,c8,d7],0x10000000400000000000000),
([c0,c6,c7,j8,a0,c8,d7],0x1001bb001bb0019d01bb0003e00000000000),
([c0,c6,c7,a0,z2,h8,c8],0x1000000000000000000000),
([c0,c6,c7,a0,h8,c8,d7],0x100000001d00000000000000),
([c0,c6,f7,d8,b0,a0,c8],0x1000338b0000000000000000001d8a),
([c0,c6,c5,a1Z,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c5,a21,b0,a0,c8],0x1000000000000000000000),
([c0,c6,d8,n8,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c5,a25,b0,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a2c,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,m9,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,m9,a0,e5],0x1000000040000200002000000),
([c0,c6,c5,i9,e6,a0,c8],0x1000000000000000000000),
([c0,c6,d8,b0,e6,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,m0,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,F8,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,m0,g8,c8],0x1000000000000000000000),
([c0,c6,c5,b0,z4,a0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,B4,a0,c8],0x1000004a0001f5db001f000000000006b8),
([c0,c6,d8,b0,a0,s1,c8],0x10000001c3002801c0181cd000000003ef04ea03ef04ea),
([c0,c6,F2,b0,a0,d0,c8],0x1000000000000000000000),
([c0,c6,e0,b0,a0,d0,c8],0x101800010006d00004d1801802bb02b04d029f03f903f9029f03f9029f),
([c0,c6,B6,b0,a0,d0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,l0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,a1G,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,j0,c8],0x100057000702dd0701070000002c902c901cc02c901cc02c9),
([c0,c6,c5,b0,a0,F7,c8],0x1000000000000000000000),
([c0,c6,c5,B9,a0,d0,c8],0x1000000000000000000000),
([c0,c6,B8,b0,a0,d0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,i4,c8],0x10180002f90000038e002c180180180102c02a902f902f902a902f902a9),
([c0,c6,c5,b0,a0,d0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,d0,e5],0x101c00010001d00002020020200200020),
([c0,c6,d8,b0,a0,v3,c8],0x100000038b30001c04d1cd0000000000019ea),
([c0,c6,c5,b0,a0,a1C,c8],0x1000000200020181dca000000000001dc9),
([c0,c6,c5,i9,a0,r0,c8],0x1000000000000000000000),
([c0,c6,d8,b0,a0,r0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,F5,c8],0x1000000000000000000000),
([c0,c6,c5,b0,a0,C0,c8],0x1000000000000000000000),
([c0,c6,c5,b0,j9,d0,c8],0x1000000006000006829029068000506dd0506dd),
([c0,c6,c5,b0,d0,i3,c8],0x10018050100029a00029a04d1801801802b029a01fe04e804e801fe04e801fe),
([c0,c6,c5,b0,d0,v5,c8],0x10000000000003f001a04c006df006de06df06de),
([c0,c6,d8,b0,d0,c8,d4],0x10000000000068000290682904e90003ed04e903ed),
([c0,c6,c5,b0,d0,g8,c8],0x10000000000003f1a001a03f006ec006eb06ec06eb),
([c0,c6,c5,b0,j9,c8,i5],0x10000000600000000000000),
([c0,l4,c5,b0,d0,c8,d4],0x10003f001b0004bb00004e04e04e04e03fa04ed03fa04ed03fa04ed),
([c0,c6,c5,b0,d0,d2,d4],0x10001b0000029900028e01b028e01b028e02ec01b902ec01b902ec01b9),
([c0,c6,c5,b0,g8,C0,c8],0x100000000000003f1a01a03f00078d078c078d078c),
([c0,c6,c5,j8,a0,d0,c8],0x1000000300604de604de0003f1901904de3f000504dd0504dd),
([c0,c6,c5,j8,a0,c8,i5],0x100000006006ee606ee00000000000),
([c0,c6,c5,m0,a0,c8,d2],0x1007000007001000000000000),
([c0,c6,c5,a0,l0,h8,c8],0x1000000000000000000000),
([c0,c6,c5,a0,d0,h8,c8],0x100000000000020003f0000020),
([c0,c6,c5,a0,d0,n4,c8],0x1000001c30001cb18001c003f19003f1901cb3f003fb004ef04ef03fb),
([c0,c6,b0,m9,k3,a0,c8],0x1004000000000200200000000),
([c0,c6,b0,m0,z0,a0,c8],0x1000000000000000000000),
([c0,c6,b0,m9,a0,c8,d7],0x100004000000040000404001d001aae01aae),
([c0,c6,b0,m0,a0,c8,d7],0x10000400000000000000000),
([c0,c6,b0,a0,h9,d0,c8],0x10000000000006c06c1e06c1e01e001dd01dd01dd01ca01ca),
([c0,c6,b0,a0,l0,z2,c8],0x1000000000000000000000),
([c0,c6,b0,a0,l0,c8,d7],0x1001d0000000000000000000),
([c0,c6,b0,a0,d0,c8,o5],0x100280000000001af0001af1e01e02c80002c803ad03ad),
([c0,c6,b0,d0,c8,d7,d4],0x104c00004c00304c0003f1a04c0003f1a03f803f80298002980298),
([c0,c7,p9,b0,a0,c8,d7],0x10000000400003e00000000400),
([c0,c7,s8,b0,a0,c8,d7],0x1001ff001ff0019d000001ff0003e0000000),
([c0,c7,c5,a1Y,b0,a0,c8],0x1000000000000000000000),
([c0,c7,c5,a20,b0,a0,c8],0x1000000000000000000000),
([c0,c7,c5,a24,b0,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,a2b,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,m8,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,m8,a0,e5],0x1002000004002000000000000),
([c0,c7,c5,i9,c9,a0,c8],0x1000000040000000003e900000),
([c0,c7,c5,b0,x3,a0,c8],0x1000000000000000000000),
([c0,c7,d8,b0,c9,a0,c8],0x100001b00000000000039d00039d00),
([c0,c7,e0,b0,c9,a0,c8],0x10002b00001b800000000039a04d8039a039a04d80),
([c0,c7,B3,b0,c9,a0,c8],0x10000000000000000000198c00),
([c0,c7,c5,b0,k9,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,a1V,a0,c8],0x1000000000000000000000),
([c0,f3,c5,b0,c9,a0,c8],0x103a00101dc0006e06e5b05b06e0000001fc01dc01fc001dc0),
([c0,N1,c5,b0,c9,a0,c8],0x1000000005b1dae0000000000000),
([c0,c7,c5,b0,m6,a0,c8],0x1003030002d4a05df003000030001c806cc01c801c806cc0),
([c0,c7,c5,b0,z6,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,e5],0x1004a02b0000400400000001fb001fb000),
([c0,c7,c5,b0,c9,j9,c8],0x1000000000000000000000),
([c0,c7,c5,b0,k9,g8,c8],0x1000000000000000000000),
([c0,c7,c5,b0,c9,g8,c8],0x1000000000000000000000),
([c0,c7,c5,b0,c9,s2,c8],0x1000004a0003cd1ac004a00290003800039b039b00),
([c0,c7,c5,b0,a1P,a0,c8],0x1000000001f1dea0000000000000),
([c0,c7,c5,b0,v6,a0,c8],0x1000000005b1da80000000000000),
([c0,c7,c5,b0,a0,m5,c8],0x1000000000000000000000),
([c0,c7,c5,b0,a0,F6,c8],0x1000000000000000000000),
([c0,c7,c5,b0,a0,v8,c8],0x10000001c0001c01838a00000000000),
([c0,c7,c5,b0,a0,F4,c8],0x1000000000000000000000),
([c0,c7,c5,b0,a0,B5,c8],0x100000000000000000001db900),
([c0,c7,c5,c9,j8,a0,c8],0x1000000005b1d9f0000000000000),
([c0,c7,c5,c9,g6,a0,c8],0x1001001ac02b01f2d01db01db0005b0001f001fa04ce04ce01fa04ce0),
([c0,c7,c5,c9,v4,a0,c8],0x100000000000000000019aa000),
([c0,c7,c5,c9,a0,h8,c8],0x10000000000000000019bb0000),
([c0,c7,c5,k9,a0,c8,d2],0x1007000007001000000000000),
([c0,f3,c5,c9,a0,c8,d2],0x10070000106e706e0101000006e01fc01fc01dc01fc01dc01fc),
([c0,c7,c5,c9,a0,d2,d4],0x100003d0103d002d9001003a00006cb01c906cb01c906cb0),
([c0,c7,c5,j8,v6,a0,c8],0x1000000005b1e8b0000000000000),
([c0,c7,c5,a0,m5,h8,c8],0x1000000000000000000000),
([c0,c7,c5,a0,h8,B5,c8],0x100000000000000000078f000),
([c0,c7,b0,m8,k3,a0,c8],0x1004002002000000000000000),
([c0,c7,b0,k9,z0,a0,c8],0x1000000000000000000000),
([c0,c7,b0,m8,a0,c8,d7],0x10000400000004001d000000040),
([c0,c7,b0,k9,a0,c8,d7],0x10000000000040000000000),
([c0,c7,b0,a0,m5,z2,c8],0x1000000000000000000000),
([c0,c7,b0,a0,m5,c8,d7],0x1000000000001d0000000000),
([c0,c7,c9,a0,c8,d7,d2],0x104800070480004800004800490019ab00000),
([c0,p9,c5,b0,a0,d0,c8],0x100001b00000000000019d900019d900),
([c0,s8,c5,b0,a0,d0,c8],0x10000003006019e86019e80000000001dec00),
([c0,s8,c5,b0,a0,c8,i5],0x1000000060019fe6019fe00000000000),
([c0,c5,n5,b0,a0,d0,c8],0x100001b00000001def0000038c00038c00),
([c0,c5,n8,b0,c9,a0,c8],0x100001b00000005d0000019a900019a900),
([c0,c5,b0,m8,m9,a0,c8],0x10000000000040000000000),
([c0,c5,b0,c9,m9,a0,c8],0x1000000000004000001daa00000),
([c0,c5,b0,k9,m0,a0,c8],0x1000000000000000000000),
([c0,c5,b0,c9,m0,a0,c8],0x1000000000000000000000),
([c0,c5,b0,c9,z4,a0,c8],0x100000000000000004da00004da0),
([c0,c5,b0,c9,B4,a0,c8],0x1000000004a00005db1f0001f00006b806b80),
([c0,c5,b0,m8,a0,d0,c8],0x100000001b00001d0000000000),
([c0,c5,i9,c9,a0,d0,c8],0x100000001b0000000003e900003e90),
([c0,c5,b0,x3,a0,d0,c8],0x100000001b0000000004ec00004ec0),
([c0,d8,b0,c9,a0,d0,c8],0x100000001b00000000039d000039d0),
([c0,c5,b0,c9,a0,l0,c8],0x1000000000000000000001db80),
([c0,c5,b0,k9,a0,d0,c8],0x1000000000000000000001dff0),
([c0,c5,b0,c9,d0,c8,d4],0x10001a03d01a029001b00003cc0038004cd01df04cd01df01df04cd),
([c0,c5,b0,a0,m5,l0,c8],0x1000000000000000000000),
([c0,c5,b0,a0,m5,d0,c8],0x1000000000000000000000),
([c0,c5,b0,a0,d0,v8,c8],0x100000000001c300001c038a18000001e8a0),
([c0,c5,c9,a0,d0,c8,d2],0x1001b0490103d001b7b01a01903d0101a1d903801038019f019f039e039e019f039e),
([c0,b0,c9,a0,d0,c8,d7],0x1005d01a003d005d01a01e01e188001b00006ba029b06ba06ba029b029b),
([c0,c6,e3,c7,c5,a0,h8,c8],0x100000000000000000000000000001ddb),
([c0,c6,f5,c7,c5,a0,h8,c8],0x10000000000000000000000000000),
([c0,c6,a2k,c7,c5,a0,h8,c8],0x10000000000000000000000000000),
([c0,c6,e3,c7,b0,g6,a0,c8],0x1002f006d9000600000000000000019cf00019cf000),
([c0,c6,e3,c7,b0,a0,c8,f4],0x100002f05c00606000590590000000000019d80019d8000),
([c0,c6,c7,f7,e0,b0,a0,c8],0x10000000000001800000000000000001d98),
([c0,c6,c7,f7,c5,b0,a0,e5],0x10000780002f020001c0200001c069f0020004c9020020004c9),
([c0,c6,c7,q8,c5,b0,a0,e5],0x1000000000000000000001c001aad0000001aad),
([c0,c6,c7,a2f,c5,b0,a0,e5],0x1000000000000000000001c001aba0000001aba),
([c0,c6,c7,e4,c5,b0,g8,c8],0x1001000000000000000000001aab0000001aab),
([c0,c6,c7,a2h,c5,b0,g8,c8],0x1001000000000000000000001abf0000001abf),
([c0,c6,c7,f8,c5,a0,h8,c8],0x1000000070000000000000001a9a0000001a9a),
([c0,c6,c7,a2l,c5,a0,h8,c8],0x1000000070000000000000001acd0000001acd),
([c0,c6,f5,f7,b0,a0,c8,d7],0x1000000028d00003e0030000000003e003e00001d88),
([c0,c6,e3,e4,b0,e6,a0,c8],0x10019c000000000000000028c00001dd800000028c),
([c0,c6,e3,c5,b0,q9,a0,c8],0x10000000028c000000000000000000001cf8),
([c0,c6,e3,e4,b0,a0,d0,c8],0x101c0000000000002800004d0000018b00000018b),
([c0,c6,e3,d8,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,e3,c5,b0,a0,s1,c8],0x10000070002a01c02e9001d02e902bd000007f000007f04ae02e9007f),
([c0,c6,e3,c5,b0,a0,l0,c8],0x10000000000000000000000000000),
([c0,c6,e3,c5,b0,a0,v3,c8],0x10000000004d06aa0001c02c000000000000001cf9),
([c0,c6,e3,c5,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,e3,c5,b0,d0,c8,d4],0x10000000000000000000002900000001dd9),
([c0,c6,e3,c5,e6,a0,c8,d2],0x100000003ea00000000000000019ce007d003ea0019ce),
([c0,c6,c7,d8,g0,b0,a0,c8],0x100003ac00000028019c000000000038b018b00000018b),
([c0,c6,c7,e0,g0,b0,a0,c8],0x100006d0006b0005a000000002bb000019e00018c00019e),
([c0,c6,c7,d8,i9,b0,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,k8,b0,a0,c8],0x100000000005a00000000000000018c000),
([c0,l4,c7,c5,o0,b0,a0,c8],0x10000200028f00028900000001cf01cf01cf001cf01eab0000001cf),
([c0,c6,c7,e0,b0,c9,a0,c8],0x10002bb002bb00000002b00000000000018c000039a),
([c0,c6,f3,c5,b0,c9,a0,c8],0x100018000000606e001000000000001da01ad001da001fc),
([c0,c6,c7,c5,b0,m6,a0,c8],0x100000000000030300001cf01cf001cf00001c801c80001c8),
([c0,c6,c7,c5,b0,c9,a0,e5],0x1004a0201020040040002000022b020002001fb001fb00001fb),
([c0,c6,c7,f8,b0,g6,a0,c8],0x10010010004a90000000000000001a8d0001a8d000),
([c0,c6,c7,f8,b0,a0,c8,f4],0x10000101005905906d000000000000001a8e001a8e000),
([c0,c6,c7,e0,b0,e6,a0,c8],0x10000000000000000000000000000),
([c0,c6,f5,c5,b0,q9,a0,c8],0x1000000000000300000000000000001cfe),
([c0,c6,f5,d8,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,f5,c5,b0,a0,s1,c8],0x1000000000000018002bd0000000002bd002bd00),
([c0,c6,f5,c5,b0,a0,l0,c8],0x10000000000000000000000000000),
([c0,c6,f5,c5,b0,a0,v3,c8],0x1000000000000018002c00000000000001cff),
([c0,c6,f5,c5,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,f5,c5,b0,d0,c8,d4],0x1000000000000000000000290000001a801ddd),
([c0,c6,c7,c5,b0,a1o,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a1t,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,M6,a0,c8],0x1000002f000001f00002c02c00000000000001989),
([c0,c6,c7,d8,b0,B7,a0,c8],0x100003ac00000006000000000003ab000000),
([c0,c6,c7,c5,b0,a2a,a0,c8],0x100000000000000000000001aac0000001aac),
([c0,c6,c7,e0,b0,g6,a0,c8],0x1002f0010001b80000000000000001a9b0001a9b000),
([c0,c6,c7,c5,b0,a28,a0,c8],0x1000010000000000000000001aaa0000001aaa),
([c0,c6,c7,c5,b0,N9,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,E4,a0,c8],0x1000010000000000000000001dbc000000),
([c0,c6,c7,c5,b0,B7,a0,c8],0x1000010000000000000000003ab000000),
([c0,c6,c7,c5,b0,a1D,a0,c8],0x10000000000001c0000000000000000),
([c0,c6,c7,c5,b0,a1S,a0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,O2,a0,c8],0x1001eb8000000000000000000001eaf000000),
([c0,c6,c7,e0,b0,l9,a0,c8],0x10000000005a00000000000000018c0000),
([c0,c6,f3,c5,b0,l9,a0,c8],0x10000000006a000000000000002bd01ad002bd00),
([c0,c6,f3,c5,b0,t7,a0,c8],0x10070070107070706a700070707000070100703ff01ac903ff03ff01ac903ff03ff),
([c0,c6,c7,e0,b0,a0,i0,c8],0x100000000000002bb0000000000000001dbd),
([c0,c6,f3,c5,b0,a0,i0,c8],0x1000000006000001800000000001fd05f005f001dbe),
([c0,c6,c7,e4,b0,a0,f6,c8],0x1000000000006002800000000018b000000),
([c0,c6,l5,d8,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c7,d8,b0,a0,f6,c8],0x1000000000006000000000001dcb000000),
([c0,c6,c7,c5,b0,a0,a1K,c8],0x100000000000000000000000000001dda),
([c0,c6,c7,v7,b0,a0,j7,c8],0x100000003000060000001800001803d90000003d9),
([c0,c6,c7,c5,b0,a0,a1M,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,b0,a0,d0,c8],0x10000000300006000000000018029f00000029f),
([c0,c6,c7,c5,b0,a0,j0,c8],0x100000000000000070000000001cc001cc00),
([c0,c6,c7,c5,b0,a0,d0,e5],0x101c00000000000000002000020000000),
([c0,c6,c7,e4,b0,a0,i3,c8],0x100000006d00000000000000019e000000),
([c0,c6,c7,e4,b0,a0,c8,s0],0x100000000590002a06000000000001dce00000),
([c0,c6,c7,e4,b0,a0,c8,i7],0x1000000059059004a906000000000006f906f9006f9000),
([c0,c6,c7,c5,b0,a0,a1p,c8],0x100000000000000000000001d8d000000),
([c0,c6,c7,c5,b0,a0,a1r,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,M7,c8],0x10000002f00018000002c02c0000000000000198a),
([c0,c6,c7,c5,i9,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,b0,a0,i3,c8],0x100000006d0000000000000006ef000000),
([c0,c6,c7,c5,b0,a0,a23,c8],0x100000000000000000000001a990000001a99),
([c0,c6,c7,c5,b0,a0,N7,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,M8,c8],0x100000000000000000000006af000000),
([c0,c6,c7,c5,b0,a0,M1,c8],0x100000000000000000000001ddf000000),
([c0,c6,c7,c5,b0,a0,a1E,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,a1T,c8],0x1000000000006000000000001e8c000000),
([c0,c6,c7,c5,b0,a0,O1,c8],0x100000000000000000000001ea8000000),
([c0,c6,c7,d8,b0,a0,d1,c8],0x100003000000030000000000304df0000004df),
([c0,c6,c7,d8,b0,a0,c8,o5],0x100000000000280000000000000002c800),
([c0,c6,c7,d8,b0,a0,c8,d2],0x1000000300003ac061b000000001b0003ae003ec03ae03ec003ae),
([c0,c6,c7,d8,b0,a0,c8,d4],0x100000000000600000002900000000003ed),
([c0,c6,c7,e0,b0,a0,F0,c8],0x1000000005a00000000000000018c00000),
([c0,c6,c7,B3,b0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,B6,b0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,a1U,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,h8,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,a1H,c8],0x100000000001d0000000000000000200),
([c0,c6,c7,c5,b0,a0,a1X,c8],0x10000000000000000000000000000),
([c0,c6,f3,c5,b0,a0,d1,c8],0x10000000060000000000000001fd02880028800),
([c0,c6,c7,c5,b0,a0,g8,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,a1F,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,a1W,c8],0x10000300000000000000000301a890000001a89),
([c0,c6,c7,s9,b0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,z5,c5,b0,a0,d1,c8],0x1000000006000000000000000500000),
([c0,c6,c7,c5,b0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d1,e5],0x10000100000000000002002000000000),
([c0,c6,c7,e0,b0,a0,w9,c8],0x100000000000003000000000001abb001abb001e9d),
([c0,c6,c7,c5,b0,a0,N2,c8],0x1000000200005919be00000000000000000019bd),
([c0,c6,c7,c5,b0,a0,s2,c8],0x10000004a0001ac3cd000000000000000000039b),
([c0,c6,c7,e0,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,y0,c5,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,D9,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,n4,c8],0x10000001c0000181cb0000070000000000000),
([c0,c6,c7,c5,b0,a0,N3,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,F3,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,b0,a0,c8,i8],0x100000000000001800000000018c000000),
([c0,c6,c7,e0,b0,a0,c8,i5],0x10000000000000000000000000000),
([c0,c6,c7,e0,b0,a0,c8,r5],0x100002f000006d01b806006d0000001b800002f8002f802ef00),
([c0,c6,c7,e0,b0,a0,c8,d2],0x100000002f00010600100000000018c004fc004fc00),
([c0,c6,c7,e0,b0,a0,c8,d4],0x10000000030000000000000001abc000001abc),
([c0,c6,c7,e0,b0,a0,c8,n9],0x100000000000600000000000000000),
([c0,c6,c7,c5,b0,a0,a29,c8],0x10000000000000000000000000000),
([c0,c6,f3,c5,b0,a0,c8,i8],0x10000000000000180000000001ad005f005f00),
([c0,c6,f3,c5,k8,a0,c8,d2],0x100701000100000003000000000005f005f00),
([c0,c6,c7,c5,b0,a0,c8,a1q],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1s],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1u],0x10000000000000000000000000000),
([c0,c6,a22,c5,b0,a0,c8,i7],0x100183a03a00006a06a0600000002c1f0000006f806f806006a006f8),
([c0,c6,c7,c5,b0,a0,c8,N5],0x100000000400000000000000000000),
([c0,a26,c7,c5,b0,a0,c8,f4],0x100289002f04f800289028902890000200000000001a9e001a9e000),
([c0,c6,c7,c5,b0,a0,c8,M9],0x10007800000003980600780000000004cb0004cb000),
([c0,c6,c7,c5,b0,a0,c8,a1N],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1A],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,o5],0x1000000000000000000000000002c800),
([c0,c6,c7,c5,b0,a0,c8,r5],0x100001bc0001bc01bc01bc01bc06006d0000006b00002f8002f802ef00),
([c0,c6,c7,c5,y9,a0,c8,d2],0x100000030000000000000000000000),
([c0,c6,N1,c5,b0,a0,c8,d2],0x1001c01000061e9e0000001b0000000001de000000),
([c0,c6,c7,c5,b0,a0,c8,e5],0x10000000404000000000200000000000),
([c0,c6,c7,c5,b0,a0,c8,a1B],0x100000000000002000000000000000),
([c0,c6,c7,c5,b0,a0,c8,t8],0x100000000400000000000000000000),
([c0,c6,c7,c5,o0,a0,c8,d2],0x10000000040000010000000003bd03bd000003bd),
([c0,c6,c7,s9,b0,a0,c8,d2],0x100000002f000060010000000001ea9001acc001acc00),
([c0,c6,z5,c5,b0,a0,c8,d2],0x1000000000000010000000001de007d007d00),
([c0,c6,c7,c5,b0,a0,c8,d2],0x10000000000000000000000000000),
([c0,c6,f3,c5,b0,a0,c8,A8],0x10018000006000000180000000001ad005f005f00),
([c0,c6,c7,c5,b0,a0,c8,B2],0x10000010001d000000002000000000000),
([c0,c6,f3,c5,b0,a0,c8,B0],0x10018000006000000000000000007d007d00),
([c0,c6,c7,c5,b0,a0,c8,a1I],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1O],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,a1Q],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,c8,N8],0x1001bc000002f01bc01bc0102f002f002f02f00010001a9d06fd01a9d06fd01bc006fd),
([c0,c6,f3,c5,b0,a0,c8,d4],0x100003a02fa006a6000069069069069002c3a0003a006902fa028a02fa028a02fa028a028a),
([c0,c6,f3,c5,b0,a0,c8,n9],0x1000000060000000002c0000001fd001aca001aca00),
([c0,c6,c7,c5,B9,a0,c8,d4],0x100000000000000000000000000001eae),
([c0,c6,c7,B8,b0,a0,c8,d4],0x100000000000600000002900000000001ead),
([c0,c6,c7,s9,b0,a0,c8,d4],0x10000000030000000000000001ad8000001ad8),
([c0,c6,z5,c5,b0,a0,c8,d4],0x1000000003000000002c000000501acf000001acf),
([c0,c6,c7,c5,b0,a0,c8,d4],0x10000000000000000000000000000),
([c0,c6,F1,c5,b0,a0,c8,B1],0x1000000060000000000000000000001eac),
([c0,c6,c7,c5,b0,a0,c8,a1J],0x1000000000000690000000004a0019cc0000019cc),
([c0,c6,c7,c5,b0,a0,c8,a1L],0x10000000030000690000000001f0019de0000019de),
([c0,c6,c7,c5,b0,a0,c8,N6],0x1000000001bc0000000000000001a8c000001a8c),
([c0,l4,c7,c5,b0,a0,c8,n9],0x1000000000002c00000000000000000),
([c0,c6,c7,s9,b0,a0,c8,n9],0x100000000000600000000000000000),
([c0,c6,z5,c5,b0,a0,c8,n9],0x1000000060000000002c0000005000000),
([c0,a2g,c7,c5,b0,a0,c8,n9],0x1000000000002c00000000000000000),
([c0,c6,c7,c5,b0,a0,c8,n9],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,i8,f4],0x1000001f003a9003a90000200000201f001f0019bf0019bf000),
([c0,c6,c7,c5,b0,a0,i8,e5],0x10200001c007801c000002000200202b001c06d806d80206d802002),
([c0,c6,c7,c5,k8,a0,d2,d4],0x100000000000010000000000000000),
([c0,c6,c7,c5,b0,a0,i5,i7],0x10000000000000000000001f019ff00000019ff),
([c0,c6,c7,c5,b0,a0,s0,d2],0x1000000000000000000038006a9019cd00000019cd),
([c0,c6,c7,c5,b0,a0,i5,e5],0x100000000000000000200001c01a880000001a88),
([c0,c6,c7,c5,b0,a0,x2,d2],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,p8,d4],0x1000000000000690000000006ac006dc000006dc),
([c0,c6,c7,c5,b0,a0,f4,d2],0x1000001010104fa04fa0101001005c01f04f80010004f901a9f01a9f04f904fa004f9),
([c0,c6,c7,c5,b0,a0,i7,d4],0x1000000001e800003a000000000006fa000006fa),
([c0,c6,c7,c5,b0,a0,e5,d2],0x1000000100400000100021c000100078a078a0000078a),
([c0,c6,c7,c5,b0,a0,e5,a2d],0x100001c0001c078000002000020202b001c078b078b02078b02002),
([c0,c6,c7,c5,b0,a0,e5,a2e],0x100000000000000002000001c001ab9000001ab9),
([c0,c6,f3,c5,b0,a0,d2,d4],0x103a000100100000003a03a003a0001003a02fa028a02fa028a02fa028a028a),
([c0,c6,c7,c5,b0,a0,e5,d4],0x1000000001d0000000020020000000000),
([c0,c6,c7,c5,o0,a0,d2,d4],0x100000000000010000001000003bd000003bd),
([c0,l4,c7,c5,b0,a0,d2,d4],0x1024f8000000000003a0000001ce01ce001ce0078e0000078e),
([c0,c6,c7,c5,b0,i0,d2,d4],0x10201ce0010000000000000000000000001dbf),
([c0,c6,l5,c5,b0,d0,c8,d4],0x1000000000000000000000290000000),
([c0,c6,c7,c5,b0,d0,i3,c8],0x10000000000000000000001801fe0000001fe),
([c0,c6,c7,c5,b0,f6,d1,c8],0x100003d800000000000000000019ca00000019ca),
([c0,c6,c7,c5,b0,f6,c8,d4],0x1000000004c0000690000000006a80019cb0000019cb),
([c0,c6,c7,c5,b0,j9,d1,c8],0x100000000600000000000000000000),
([c0,c6,c7,c5,b0,j7,c8,d4],0x100000000300006900000000030019dd0000019dd),
([c0,c6,c7,c5,b0,j9,F3,c8],0x100000000600000000000000000000),
([c0,c6,c7,c5,b0,j9,c8,d2],0x1001c00000000000000000000000000),
([c0,c6,c7,c5,b0,j9,c8,d4],0x10000000000000000000000000000),
([c0,c6,F1,c5,b0,d0,c8,d4],0x10000000000000000000002900000001ded),
([c0,l4,c7,c5,b0,d0,c8,d4],0x1000000005fe00003f0000004e0004e0068000004e),
([c0,c6,c7,c5,b0,d0,d2,d4],0x10000000000001b00000007e00001b9000001b9),
([c0,c6,c7,c5,b0,v5,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,i3,c8,d4],0x1000000003fd0000000000000001a8b000001a8b),
([c0,c6,c7,c5,b0,g8,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,b0,d1,c8,d4],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,g8,c8,d2],0x100000000004000000000000000000),
([c0,c6,c7,c5,b0,g8,c8,d4],0x10000000000000000000000000000),
([c0,l4,c7,c5,b0,d1,c8,d4],0x10000000000000000000000000000),
([c0,c6,c7,c5,b0,d1,d2,d4],0x100000000000000000000000003bb000),
([c0,c6,c7,c5,c9,g6,a0,c8],0x1002f001f0001db01db0000200001f0201f0001f01fa0001fa0001fa),
([c0,c6,f3,c5,c9,a0,c8,d2],0x10010102c0006e0000001000000000005f005f001fc),
([c0,c6,c7,c5,c9,a0,d2,d4],0x101000301ce0000000103d0001ce01ce01ce001ce0001c9000001c9),
([c0,c6,f5,c5,e6,a0,c8,d2],0x100000000000003000000000000000),
([c0,c6,c7,c5,s3,a0,c8,d2],0x100000000000001b000000000007d003ea00),
([c0,c6,c7,c5,j8,a0,d1,c8],0x1000000006000003000000000002880028800),
([c0,c6,c7,c5,u3,a0,c8,d2],0x100000000000003000000000007d007d00),
([c0,c6,c7,c5,j8,a0,F3,c8],0x1000000006000003000000000002880028800),
([c0,c6,f3,c5,j8,a0,c8,d2],0x100703a000061e9f0000000000000001de007d007d00),
([c0,c6,c7,c5,j8,a0,c8,d2],0x1001c03a000061de9000000000000000000000),
([c0,c6,f3,c5,e6,a0,c8,d2],0x100703a00000000003000000000007d007d00),
([c0,c6,c7,c5,j8,a0,c8,d4],0x1000003a001bb60000000690690000000000000),
([c0,c6,c7,c5,e6,a0,d2,d4],0x1000003a00000003a0000000000019df0000019df),
([c0,c6,c7,c5,v4,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,c5,g6,a0,c8,d2],0x10000000103ba03ba0101001006d901f0000006fc06fc01a9c01a9c03ba006fc),
([c0,c6,c7,c5,a0,h8,d1,c8],0x10000000000000000000000000000),
([c0,c6,c7,e0,a0,d1,c8,d2],0x1000000000000003000000000004fc04fc00),
([c0,c6,c7,c5,a0,h8,c8,d2],0x10000000000000000000000000000),
([c0,c6,f3,c5,a0,d1,c8,d2],0x100001010000000003000000000001abd01abd00),
([c0,c6,c7,c5,a0,g8,c8,d2],0x100700700000010100000000000000000),
([c0,c6,c7,c5,a0,h8,c8,d4],0x10000000000000000000000000000),
([c0,c6,c7,c5,a0,d1,d2,d4],0x101000000000001000000000003bb003bc0003bb),
([c0,c6,c7,c5,d1,c8,d2,d4],0x10000000003db00000000000003bc003bb003bc00),
([c0,c6,f5,b0,a0,d0,c8,d7],0x10000000000000000000001e00000029e01ddc),
([c0,c6,c7,b0,u3,a0,c8,d7],0x10000000000000000000000000000),
([c0,c6,c7,b0,j8,a0,c8,d7],0x100001bb0001bb0019d001bb0003e03e0000000000000),
([c0,c6,c7,b0,k3,a0,c8,e5],0x100004040000000000020200000000000),
([c0,c6,c7,b0,z0,a0,g8,c8],0x10000000000000000000000000000),
([c0,c6,c7,b0,a0,j7,c8,d7],0x1000300300000003e00000000030019dc0000019dc),
([c0,c6,c7,b0,a0,j9,c8,d7],0x10000000000000000000000000000),
([c0,c6,c7,b0,a0,z2,h8,c8],0x10000000000000000000000000000),
([c0,c6,c7,b0,a0,x4,d1,c8],0x1000000000000000000000006fe00000),
([c0,c6,c7,b0,a0,h8,c8,d7],0x10000000000000000000000000000),
([c0,c6,c7,b0,a0,g8,c8,d7],0x10000000000000000000000000000),
([c0,c6,c7,b0,a0,d1,c8,r5],0x1005a1b80000000001b80003000000002ef002ef02ef000),
([c0,c6,c7,b0,a0,c8,p8,d7],0x103e000030000003e03e03e0000000003e004dc03e000),
([c0,c6,c7,b0,a0,c8,x2,d7],0x1000000000003e000000000003e001deb03e000),
([c0,c6,f3,b0,a0,c8,d7,d2],0x106a000700006a00006a00000000003fe03dc003dc000),
([c0,c6,c7,b0,a0,c8,d7,e5],0x1040000401d004040004019d01d000401bf78004002ed0402ed01d02ed002ed),
([c0,l4,c7,b0,a0,c8,d7,d4],0x1028900002890028f00001af028900300000000789078901e9b0789000),
([c0,c6,c7,b0,a0,c8,d7,n9],0x101bc00000000003e01bc0030000000001ab8001ab8000),
([c0,c6,c7,b0,a0,c8,e5,O0],0x10000401d01d040404004019d019d01d00401bf7801bf7800400402ee02ee01d02ee002ee),
([c0,c6,c7,b0,a0,i8,d7,d4],0x103a900003a900000003a900300000000004db0000),
([c0,c6,c7,b0,a0,i5,d7,d2],0x1003e00000000000000000000000000),
([c0,c6,c7,b0,a0,d7,d2,d4],0x1041d01e801e80001e80001e8030001e8000001e8000078804fb0788078804fb004fb),
([c0,c6,c7,b0,d1,c8,d7,d4],0x1000003fd00000003fd00000000001e9a03fd01e990000),
([c0,c6,c7,a0,d1,c8,d7,d2],0x1000003ba000030003ba0003000000001aaf0001aaf00),
([c0,c6,E6,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,e3,c7,e4,b0,c9,a0,c8],0x1000000000005b001f000000000198f00198f0000),
([c0,e3,c7,c5,b0,a0,m5,c8],0x10000000000000000000000000000),
([c0,e3,c7,c5,c9,a0,c8,d2],0x1000000048048000003807f048007000006b906b902db06b904800),
([c0,c6,f7,c5,i9,b0,a0,c8],0x1000005000000000000000000000001d8b),
([c0,c6,f7,c5,y9,b0,a0,c8],0x1000003000000000000000000000001d8c),
([c0,c6,M3,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,f5,c7,c5,b0,a0,m5,c8],0x10000000000000000000000000000),
([c0,c6,f7,c5,b0,a0,f6,c8],0x104a06a8000004c80004c802c01c01c0001c00000049e00049e00049e),
([c0,c6,f7,c5,b0,a0,j7,c8],0x101f03000003018028d002c01801803001802c02c002c0049f0505049f050052c49f),
([c0,c6,f7,c5,b0,a0,c8,s0],0x1004a0006a900000198802c02c00000007f00000018ff00018ff),
([c0,c6,f7,c5,b0,a0,c8,p8],0x1001f06ac0000028d0002c06ab0000000000005005001cfd),
([c0,f5,c7,c5,c9,a0,c8,d2],0x100000000000001b000000048000000007a),
([c0,h7,c7,c5,c9,a0,c8,d2],0x1000000000000019000001900000000007a),
([c0,l5,c7,c5,c9,a0,c8,d2],0x100000000000003800000004800002db002db00),
([c0,f3,c7,c5,c9,a0,c8,d2],0x100703a00006e0000001b00000004800001dc001dc007a),
([c0,c6,e4,c5,b0,m0,a0,c8],0x1000010000000000000000001aa90000001aa9),
([c0,c6,d8,c5,b0,e6,a0,c8],0x10000000000000000000000000000),
([c0,c6,y8,c5,b0,e6,a0,c8],0x10000000000000000000000000000),
([c0,c6,f8,e4,b0,a0,d0,c8],0x1000000000000000000000019e0000004d),
([c0,c6,N4,d8,b0,a0,d0,c8],0x101800000000000000004d000001dfa0000004d),
([c0,c6,f8,d8,b0,a0,d0,c8],0x101800000000000000004d000001df90000004d),
([c0,c6,N4,c5,b0,a0,d0,c8],0x1018000000000000500004d000001df80000004d),
([c0,c6,f8,c5,b0,a0,l0,c8],0x1000000000007000000000001a980000001a98),
([c0,c6,f8,c5,b0,d0,i3,c8],0x1000000000003af00000000004d01fe000001fe01fe),
([c0,c6,f8,c5,b0,d0,c8,d4],0x1000000004c0000000000000290019ec00001a8019ec),
([c0,c6,j4,c5,b0,a0,d0,c8],0x10038000005d004d05d078000004d0000003e80003e8004d0),
([c0,c6,A7,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,e4,d8,b0,a0,d0,c8],0x101c0000000028000000004d0000018b00000018b),
([c0,c6,d8,c5,b0,a0,s1,c8],0x10006000002801c02e918002802e90180000038000003ef04ea03ef03ef04ea),
([c0,c6,a2i,c5,b0,a0,l0,c8],0x10000000000000000000000000000),
([c0,c6,F2,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,e0,c5,b0,a0,d0,c8],0x100000000029a006d0029a00000004d0029f00003f90029f),
([c0,c6,B6,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,A9,c5,b0,a0,d0,c8],0x1003f000003a800000001c003f0000003f0003f003f0),
([c0,c6,y8,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,z1,c5,b0,a0,d0,c8],0x1000000000001ba000000000001e880000004d),
([c0,c6,z3,c5,b0,a0,d0,c8],0x10000000004c00000000000006ed0000004d),
([c0,c6,B8,c5,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,d8,c5,b0,a0,v3,c8],0x100000000038d4d038d4d00038d04d0000000000000019ea),
([c0,c6,d8,c5,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,e4,c5,b0,d0,c8,d4],0x100000002804c00004c000000000290000007c0),
([c0,c6,d8,c5,b0,d0,c8,d4],0x10060000000000000000006804e29000004e907c03ed),
([c0,c6,z3,c5,b0,d0,c8,d4],0x100000004c04c00004c0000000004e006ed00007c06ed),
([c0,h7,c7,b0,c9,a0,c8,d7],0x1000000000000000000000000000029c),
([c0,l5,c7,b0,c9,a0,c8,d7],0x10000000000000000000000000000),
([c0,c6,c5,n8,b0,g6,a0,c8],0x1002f001000000000000000000000000),
([c0,c6,c5,n8,b0,a0,d1,c8],0x100003000000000000000000000000),
([c0,c6,c5,n8,b0,a0,c8,f4],0x100002f0100060004c04c0000000000000000),
([c0,c6,c5,n8,b0,a0,c8,d2],0x10000003060000000000001b0006fb001e8e06fb001ba06fb),
([c0,c6,c5,n8,b0,a0,c8,d4],0x1000000000000000000290000000000),
([c0,c6,d8,g0,b0,a0,d0,c8],0x101c00000000000000280038b0000018b00000018b),
([c0,c6,d8,i9,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c5,i9,b0,a0,s1,c8],0x1000000000180000001800000000019fc00019fc0),
([c0,c6,c5,a2j,b0,a0,l0,c8],0x10000000000000000000000000000),
([c0,c6,c5,a1R,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c5,M5,b0,a0,d0,c8],0x100003f0000000000000000003f000000),
([c0,c6,c5,y9,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c5,o0,b0,a0,d0,c8],0x100001000000000002800000004ee0000004ee),
([c0,c6,c5,B9,b0,a0,d0,c8],0x10000000000000000000000000000),
([c0,c6,c5,i9,b0,a0,v3,c8],0x1000000000180000004d00000000000001dee),
([c0,c6,c5,i9,b0,a0,r0,c8],0x10000000000000000000000000000),
([c0,c6,c5,g0,b0,d0,d1,c8],0x1000010003af0000000029a00002000000000),
([c0,c6,c5,g0,b0,d0,c8,d4],0x10000000018d00001d0004c00000290000001a800),
([c0,c6,c5,i9,b0,d0,c8,d4],0x10000000000000000000290290000001a8001dfe),
([c0,c6,c5,o0,b0,d0,c8,d4],0x10000000018d00000004c00000290004ee0001a8004ee),
([c0,c6,c5,b0,c9,d0,c8,d4],0x10029003029029001b0290001a029038004e01a0290004e02901df02901df01df0290291df),
([c0,c6,c5,b0,s3,a0,d0,c8],0x100000001b00000000000000019c800000019c8),
([c0,c6,c5,b0,e6,a0,f6,c8],0x1000000000000000000000019c900000019c9),
([c0,c6,c5,b0,e6,a0,j7,c8],0x100000003000000000000300019da00000019da),
([c0,c6,c5,b0,u3,a0,d0,c8],0x100000003000000000000000000000),
([c0,c6,c5,b0,j8,a0,d0,c8],0x1000000000300060004de000001900005004dd0504dd),
([c0,c6,c5,b0,m9,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,m9,a0,c8,e5],0x10000000000040400000200000000000),
([c0,c6,c5,b0,m9,a0,c8,d2],0x10000000000000000000000000000),
([c0,c6,c5,b0,m9,a0,c8,d4],0x10000000000000000000000000000),
([c0,c6,c5,b0,m0,a0,g8,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,m0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,e6,a0,c8,s0],0x100000000000000000000000000001dcc),
([c0,c6,c5,b0,e6,a0,c8,p8],0x100000000000040000000000000000),
([c0,c6,c5,b0,j8,a0,c8,i5],0x100000000000600006ee0000000000000),
([c0,c6,c5,b0,m0,a0,c8,d2],0x100000000000000040000000000000),
([c0,c6,c5,b0,m0,a0,c8,d4],0x10000000000000000000000000000),
([c0,c6,c5,b0,F8,a0,c8,d4],0x100000000000000000000000000001eb9),
([c0,c6,d8,b0,B7,a0,d0,c8],0x101cd000002801cd00000000001cd000003ab0000003ab),
([c0,c6,c5,b0,g6,a0,d0,c8],0x100002f000100000029a0000000200000000),
([c0,c6,c5,b0,B7,a0,d0,c8],0x1000000010000000000000003ab0000003ab),
([c0,c6,c5,b0,v4,a0,d0,c8],0x1000000000000000000001a000000001dfb),
([c0,c6,d8,b0,a0,f6,d0,c8],0x101c0000000000000280001c0000019ed00000019ed),
([c0,c6,c5,b0,a0,j7,d0,c8],0x10180000000000000000180000019db00000019db),
([c0,c6,c5,b0,a0,j0,d0,c8],0x100000000003000000001b001b0001cc02c901cc02c901cc02c9),
([c0,c6,c5,b0,a0,j9,d0,c8],0x10000000000000000000682900000050006dd),
([c0,c6,c5,b0,a0,d0,i3,c8],0x10000000000000000000180001fe0004e80001fe),
([c0,c6,c5,b0,a0,d0,v5,c8],0x100000000000000000003f1a0000006df0006de),
([c0,c6,c5,i9,a0,d0,d1,c8],0x10000000300000000000000019f800000019f8),
([c0,c6,d8,b0,a0,d0,d1,c8],0x100300000300000000000300004df0000004df),
([c0,c6,d8,b0,a0,d0,c8,o5],0x1002800000000000000000001af1e0000002c803ad),
([c0,c6,d8,b0,a0,d0,c8,d2],0x1001b000000003000001cd000001b003ae0003ec03ae03ec03ae),
([c0,c6,d8,b0,a0,d0,c8,d4],0x1000000000000000000068290000004e90003ed),
([c0,c6,e0,b0,a0,d0,d1,c8],0x1000000030000300000030000029f03f90000029f),
([c0,c6,c5,b0,a0,l0,h8,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,l0,d1,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,d0,h8,c8],0x100000000000000000000200000000),
([c0,c6,c5,b0,a0,d0,g8,c8],0x100000000000000000003f1a0000006ec0006eb),
([c0,c6,c5,b0,a0,d0,n4,c8],0x100000000001c3000001cb18001b0001b0003fb004ef03fb04ef03fb),
([c0,c6,c5,b0,a0,d0,c8,s0],0x1001d000000000000000000000000001dcd),
([c0,c6,c5,b0,a0,d0,c8,p8],0x1000000000000000000001b006db000506db0506db),
([c0,c6,c5,b0,a0,d0,c8,x2],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,j9,c8,i5],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,l0,c8,d2],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,l0,c8,d4],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,d0,c8,i7],0x100187006b00000001ba01ba0001ba00000003ee03ee019eb019eb03ee01ba03ee),
([c0,c6,c5,b0,a0,d0,c8,f4],0x10001c04c04c002f010004c04c004c002020000020020004c0),
([c0,c6,c5,b0,a0,d0,c8,o5],0x1002800000000000000000001af0000002c803ad),
([c0,c6,c5,b0,a0,j0,c8,d2],0x1000070101000007000000000002c90001cc001cc0),
([c0,c6,c5,b0,a0,F7,c8,d2],0x100000000000000000000000001acb001acb0),
([c0,c6,c5,b0,a0,d0,c8,e5],0x1001c01c018d018d0001003af01d01d0000020000000200020),
([c0,c6,c5,b0,a0,d0,c8,t8],0x10000000000300000000001b006ea00019fb06ea019fb06ea),
([c0,c6,c5,b0,a0,i4,c8,d2],0x100007000030303000038e002c1800001002a902a902f902f902a902f902a9),
([c0,l4,c5,b0,a0,d0,c8,d4],0x100000000000030000004e04e0003fa04ed003fa0004e),
([c0,c6,c5,b0,a0,d0,c8,n9],0x1005000000000030000000000019fa0000019fa),
([c0,c6,c5,b0,a0,d0,d2,d4],0x10100100000000000000001b03d0001b9002ec0001b9),
([c0,c6,c5,b0,a0,d1,F5,c8],0x10000000000000000000000000000),
([c0,c6,c5,b0,a0,g8,C0,c8],0x100000000000000000003f1a00000078d00078c),
([c0,c6,c5,b0,i0,d0,c8,d4],0x100290000001b0029001a0290004e02904e002904e02906ce02907c2906ce02904e6ce),
([c0,c6,c5,b0,j9,d0,c8,d4],0x10000000000000000680004e2900050007c0001e89),
([c0,c6,c5,b0,d0,d1,c8,d4],0x1000000003000030000004e290000019f907c000019f9),
([c0,c6,c5,b0,d0,c8,i8,d4],0x104e00000002901b0003f03cf0004e000029002901a83f0003f02904e),
([c0,c6,c5,b0,d0,c8,d2,d4],0x1018d000000000004c02990001b04e2901b001b002ec01b901b9001b902ec01b9),
([c0,c6,c5,b0,d0,c8,d4,E7],0x100000000000001a0000000007c001a00004e),
([c0,c6,c5,b0,d0,c8,d4,n9],0x1000000000000030004e0000007c0019fd000019fd),
([c0,c6,c5,c9,a0,d0,c8,d2],0x100190003d0000019001a0190002de1901a01902de19002de19019f019f019019019f01901919f),
([c0,c6,c5,a0,d0,d1,c8,d2],0x10000300010300003030301dfd0001900006e906e904eb04eb04eb04eb06e9),
([c0,c6,i9,b0,a0,d0,c8,d7],0x1000000000000000000001e01e00000029e01dfc),
([c0,c6,b0,c9,a0,d0,c8,d7],0x1005d1e0001a005d01e01e01e1bf001a01e00018a01a01e018a1e0005d029b01e01e029b029b01e29b),
([c0,c6,b0,a0,i0,d0,c8,d7],0x1001e1d001bf00001a0000001e0018a01e018a0018a01e01e06cd01e01d01e06cd01e6cd),
([c0,c6,b0,a0,d0,d1,c8,d7],0x100030000030000300000018a1e0000019ee03b8000019ee),
([c0,c6,b0,a0,d0,c8,i8,d7],0x1018a0003a800003f030001e000018a00001e01e03a8029e3f0001e03f018a),
([c0,c6,b0,a0,d0,c8,d7,d2],0x101ba00001ba003000001ba0003018a1e01ba00001b06e8019ef00019ef06e806e8),
([c0,c6,b0,a0,d0,c8,d7,d4],0x104c00004c0004c000300001d3018a304c03003f1a03d03f803f80298001d3f802980298),
([c0,c7,E6,c5,b0,c9,a0,c8],0x10000000000000000000000000000),
([c0,e3,f7,c5,b0,c9,a0,c8],0x10004bf07f00069e00002c000007f0000007f003dd0000),
([c0,e3,f7,c5,b0,a0,c8,i8],0x1004bf0000000018fe000000001c00003dd0001cef000),
([c0,f5,f7,c5,b0,c9,a0,c8],0x1000180000006028d0000000000000038f0000),
([c0,c7,f7,c5,b0,p7,a0,c8],0x100000000000000000001804bf000069f069f000),
([c0,c7,M4,c5,b0,c9,a0,c8],0x10000000000000000000000000000),
([c0,f5,f7,c5,b0,a0,c8,i8],0x100000000000000000018000038f000000),
([c0,c7,p9,c5,b0,a0,d1,c8],0x100000000600000000000000000000),
([c0,c7,p9,c5,b0,a0,c8,d2],0x10000000000000000001b00003aa000000),
([c0,c7,p9,c5,b0,a0,c8,d4],0x1000000000002c00000000000000000),
([c0,c7,f7,c5,b0,E8,a0,c8],0x1000000000000000000004bf00000000),
([c0,c7,s8,c5,b0,a0,d1,c8],0x1000000006000000000030000002880028800),
([c0,c7,s8,c5,b0,a0,c8,d2],0x1001c03a00001ff6000000000000000000000),
([c0,c7,s8,c5,b0,a0,c8,d4],0x1000003a001ff60000000000006906900000000),
([c0,f3,C1,c5,b0,a0,c8,d2],0x100703a00001ac860000000000000001de007d007d00),
([c0,c7,C1,c5,b0,a0,c8,d2],0x1001c03a000061ac8000000000001b00001de000000),
([c0,c7,f8,e4,b0,c9,a0,c8],0x100001000000000000000000199c00199c0000),
([c0,c7,j4,e4,b0,c9,a0,c8],0x1001ac02b010000001f02b0000002b05b00006bd006bd06bd000),
([c0,c7,a1x,c5,b0,c9,a0,c8],0x1000000000000002d0003900000000004f0),
([c0,c7,j4,c5,b0,y7,a0,c8],0x1000000001ac02e06be0002e0000380000000019a80019a80),
([c0,c7,a1v,c5,b0,c9,a0,c8],0x10000000000000000000000000000),
([c0,c7,e4,c5,b0,k9,a0,c8],0x1000010000000000000000001aa8001aa80000),
([c0,c7,A6,c5,b0,c9,a0,c8],0x10000000000000000000000000000),
([c0,c7,d8,c5,b0,c9,a0,c8],0x10000380000000000005b00000039d000000),
([c0,c7,e0,c5,b0,c9,a0,c8],0x1000010000001db06b0001db0000000039a0039a004d800),
([c0,c7,B3,c5,b0,c9,a0,c8],0x10000000000000000000000000000),
([c0,c7,A9,c5,b0,c9,a0,c8],0x10000000000000000000000000004f0),
([c0,c7,y8,c5,b0,c9,a0,c8],0x1000070000000000007f0000001da9000000),
([c0,c7,z1,c5,b0,c9,a0,c8],0x100002e8000000480000000000002e8002e80004f0),
([c0,c7,a1y,c5,b0,c9,a0,c8],0x100000000003980000000000000001daf004f0),
([c0,c7,z3,c5,b0,c9,a0,c8],0x100001000000029d0000000000019bc0019bc0000),
([c0,c7,f8,c5,b0,a0,m5,c8],0x1000000000007000000000001a8f01a8f00000),
([c0,c7,j4,c5,b0,q9,a0,c8],0x1000000005b0039c0000000005b039c028c00001d9e005b0),
([c0,c7,j4,c5,b0,a0,i0,c8],0x10000000000198b0000000000000001d9a000),
([c0,c7,j4,c5,b0,a0,w9,c8],0x10000000002b0199f000000000000000199e0039f199e0),
([c0,c7,A9,c5,b0,a0,i0,c8],0x10000000000000000000000000000),
([c0,c7,f8,c5,c9,a0,c8,d2],0x100000004804801000480100000100006bc06bc006bc007a0),
([c0,c7,j4,c5,c9,a0,c8,d2],0x100010100048001007001000100380000199d000007a199d0),
([c0,c7,e4,c5,c9,g6,a0,c8],0x1002f0000000002bc0001f000000001fa0001fa004ce0),
([c0,c7,e4,c5,c9,a0,c8,d2],0x10070000010480480101010000100100019106c806c806bf06c806bf06bf0),
([c0,c7,z1,c5,c9,a0,c8,d2],0x10000000480480100048010700700100002e802e801dab02e804802e80),
([c0,c7,c5,n5,b0,a0,i3,c8],0x100000000000000000000001e8d000000),
([c0,c7,c5,n5,b0,a0,d1,c8],0x10000000000000000000000000000),
([c0,c7,c5,n5,b0,a0,c8,i7],0x1000000000004804800000000001a8a01a8a00000),
([c0,c7,c5,n5,b0,a0,c8,d2],0x1000000000000004800001b00002a8000000),
([c0,c7,c5,n5,b0,a0,c8,d4],0x10000000000000000000000000000),
([c0,e3,c5,b0,c9,q9,a0,c8],0x1007f0004a007f000039c01f0039c007f000000198e000198e000),
([c0,e3,c5,b0,c9,a0,d0,c8],0x107f000000380000000000000001d9b000000),
([c0,c7,c5,b0,p7,y7,a0,c8],0x100030003000200000000300300000019ba019ba00),
([c0,c7,c5,b0,m6,c9,a0,c8],0x1000300000000004a00003d003d000001c801c801c800),
([c0,f5,c5,b0,c9,q9,a0,c8],0x1000004a0000000005b028d00000000001d9c000),
([c0,c7,c5,b0,c9,a1w,a0,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,p7,q9,a0,c8],0x1000000000000000000004a04a000019980199800),
([c0,f5,c5,b0,c9,a0,d0,c8],0x100000001b0000000001b0000001d9d000000189),
([c0,c7,c5,b0,c9,g6,a0,c8],0x100100000100000001f000000001fa0001fa01fa00),
([c0,c7,c5,b0,c9,v4,a0,c8],0x10000000000000000000000004f0019aa00),
([c0,c7,c5,b0,c9,E8,a0,c8],0x10000000000000000000000004f0000),
([c0,c7,c5,b0,c9,E9,a0,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,c9,t7,a0,c8],0x100000006ca0000002e00000000039004f039000),
([c0,c7,c5,b0,c9,a1z,a0,c8],0x1000000000000390000000000004f39003900),
([c0,c7,c5,b0,p7,a0,w9,c8],0x100000000000003900000000000039f3903900),
([c0,l5,c5,b0,c9,a0,d0,c8],0x100000003800000000000000039000000),
([c0,c7,c5,b0,c9,a0,f6,c8],0x1000004a000000000000000006ad0006ad000),
([c0,c7,c5,b0,c9,a0,j7,c8],0x10000004a00000000000000006ae0006ae000),
([c0,q7,c5,b0,c9,a0,d0,c8],0x1001a000001a00001a05b0000000005d01a000000189),
([c0,c7,c5,b0,c9,a0,j9,c8],0x10000000000000000000000000000),
([c0,c7,c5,g0,c9,a0,d1,c8],0x10000039002bc000000001db00000003900039000),
([c0,c7,c5,g0,c9,a0,c8,d2],0x100002000070000400048000100006c906c9006c907a00),
([c0,c7,c5,b0,m8,a0,d1,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,m8,a0,c8,e5],0x100002020000004040000000000000000),
([c0,c7,c5,b0,m8,a0,c8,d2],0x10000000000000000001b0000000000),
([c0,c7,c5,b0,m8,a0,c8,d4],0x100002000000000000000000000000),
([c0,c7,c5,b0,c9,a0,i3,c8],0x1000002b001000000001db0000000199b000199b000),
([c0,c7,c5,b0,c9,a0,M8,c8],0x1000002e0010000000000000006af0006af000),
([c0,c7,c5,b0,c9,a0,v5,c8],0x10000000000000000000000000000),
([c0,c7,e0,b0,c9,a0,d1,c8],0x1000000000000000000000004d800000),
([c0,c7,c5,b0,k9,a0,g8,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,k9,a0,d1,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,c9,a0,h8,c8],0x1000000000000000000000004f00019bb00),
([c0,c7,c5,b0,c9,a0,g8,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,c9,a0,s2,c8],0x1000003030004a00003cd1ac00003d03d000000039b039b00),
([c0,c7,c5,b0,c9,a0,c8,s0],0x100003800007000000000007f0000198d00198d000),
([c0,c7,c5,b0,c9,a0,c8,p8],0x1000000000000400040001b00004f000000),
([c0,c7,c5,b0,c9,a0,c8,x2],0x10000000000000000000000000000),
([c0,c7,c5,b0,k9,a0,c8,d2],0x100000000000000040000000000000),
([c0,c7,c5,b0,k9,a0,c8,d4],0x10000000000000000000000000000),
([c0,c7,c5,b0,c9,a0,c8,i7],0x100002b04a0048048000480480004800000004ca04ca004ca000),
([c0,c7,c5,b0,c9,a0,c8,M9],0x10002b03980000000002b0039802b002b00004cb00004cb00),
([c0,c7,c5,b0,c9,a0,c8,f4],0x1000001f0016d0100029d029d029d0000000004cf039904cf0399039904cf0),
([c0,f3,c5,b0,c9,a0,c8,d2],0x100701000000006e5b00006e000100001fc001dc001fc01dc0),
([c0,c7,c5,b0,c9,a0,c8,e5],0x100004a04a0070702bc0040400000000001fb01fb001fb000),
([c0,c7,c5,b0,c9,a0,c8,B2],0x1000030000100001880000003d000019b9000019b900),
([c0,c7,c5,b0,m6,a0,c8,d4],0x1000000300300003000000030006cc01c8001c8000),
([c0,c7,c5,b0,z6,a0,c8,d4],0x10000000000000000000000000000),
([c0,c7,c5,b0,t9,a0,c8,d4],0x100004a0000000000000000001eaa01ace001ace000),
([c0,c7,c5,b0,c9,a0,c8,n9],0x100002d000000000000000000000000),
([c0,c7,c5,b0,c9,a0,d2,d4],0x10000000000000000010000001c9001c901c900),
([c0,c7,c5,b0,c9,d0,c8,d4],0x10000000049000049000001a002900001df001df000),
([c0,c7,c5,b0,c9,d1,c8,d4],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,m5,h8,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,m5,d1,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,m5,c8,d2],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,m5,c8,d4],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,F6,c8,d2],0x100000000000000000001b000000000),
([c0,c7,c5,b0,a0,d1,F4,c8],0x10000000000000000000000000000),
([c0,c7,c5,b0,a0,h8,B5,c8],0x100000000000000000000000078f0078f00),
([c0,c7,c5,p7,c9,a0,c8,d2],0x10003d021000703d00000004801003d003d0019ae00007a19ae00),
([c0,c7,c5,N0,c9,a0,c8,d2],0x10020100010007001dac0001070001b000019af00019af07a00),
([c0,c7,c5,c9,e6,a0,c8,d2],0x10000000000000000001900000019000190),
([c0,c7,c5,c9,t7,a0,c8,d2],0x10000070020007007070487007001070004d904d906ca04d904d906ca0),
([c0,c7,c5,c9,a0,d0,c8,d2],0x1001901900490000000490380001b0490038019038019f019f019019019f019019f),
([c0,c7,c5,c9,a0,d1,c8,d2],0x100000000000001000000100000019ad0019ad0),
([c0,c7,c5,c9,a0,c8,i5,d2],0x1000001900000007000000019000000000),
([c0,c7,c5,c9,a0,c8,d2,B0],0x1000070000000700000000190000001900190),
([c0,c7,c5,c9,a0,c8,d2,d4],0x10700000030000481002d9000190003d00001c901c90000),
([c0,c7,c5,c9,a0,c8,d2,n9],0x100000001990000101dad0000000100000019b80019b80),
([c0,c7,b0,p7,c9,a0,c8,d7],0x10018800188000018800000000188001880018800000019ac019ac0),
([c0,c7,b0,c9,e6,a0,c8,d7],0x10000000000000000000000000000),
([c0,c7,b0,c9,a0,d0,c8,d7],0x100000490000000490400001a0001e00029b00029b00),
([c0,c7,b0,c9,a0,d1,c8,d7],0x10000000000000000000000000000),
([c0,c7,b0,c9,a0,c8,i5,d7],0x10000000000000000000000000000),
([c0,c7,b0,c9,a0,c8,d7,d2],0x104800000004800004800400048001b00029c0000019ab0),
([c0,c7,b0,c9,a0,c8,d7,d4],0x1029d000029d003029d00000000029d003d000005de0005de0),
([c0,f8,c5,n5,b0,a0,d0,c8],0x1000000000000000000000038c000038c0038c),
([c0,e4,c5,n8,b0,c9,a0,c8],0x1000010000000000000000003900390000),
([c0,f8,c5,b0,c9,a0,d0,c8],0x100000001000000005d000000019990001999000189),
([c0,j4,c5,b0,c9,a0,d0,c8],0x1003800380003800005d002b005d02b0039007b003e800003e8003e8),
([c0,e4,c5,b0,c9,a0,d0,c8],0x100000039010000005d02b00000390003900039000),
([c0,d8,c5,b0,c9,a0,d0,c8],0x10380000003800000000000000039d000000),
([c0,q8,c5,b0,c9,a0,d0,c8],0x100000001a0000000000000001a0001a000189),
([c0,c5,g0,b0,c9,a0,d0,c8],0x100000001000000000000005d03900039001890),
([c0,c5,i9,b0,x3,a0,d0,c8],0x1000000000001b000000000004ec000004ec0),
([c0,c5,i9,b0,c9,a0,d0,c8],0x100000001b00001b000000000003e900003e901890),
([c0,c5,k8,b0,c9,a0,d0,c8],0x100000001a000000000000005d01a0001a001890),
([c0,c5,b0,p7,c9,z4,a0,c8],0x1000030003d00003d000001880000004da0000394da0390),
([c0,c5,b0,p7,c9,a0,d0,c8],0x1003d0030003d00003d002b007b01880039003900390000189390390),
([c0,c5,b0,y7,c9,a0,d0,c8],0x1001a000030003d001a00007b1a01a0003805d1a004cc0004cc04cc04cc0),
([c0,c5,b0,c9,l9,a0,d0,c8],0x1000000000001a000000005d0003900018903900),
([c0,c5,b0,c9,a0,s1,d0,c8],0x100001a001a000001a001b0001a03805d1a00006bb006bb0006bb0),
([c0,c5,b0,c9,a0,d0,d1,c8],0x1000000007b002b0100000000000199a0000199a00),
([c0,c5,b0,c9,a0,d0,c8,d2],0x1001b0001b007b000001a01b010001b01b0001019f019f039e039e019f019f039e),
([c0,c5,b0,c9,a0,d0,c8,d4],0x100000003d0003d003d000003d0000001df004cd01df00),
([c0,c6,e3,c7,e4,b0,a0,c8,d2],0x100000002f05c006d9060000000000000000006da0000000),
([c0,c6,e3,c7,c5,a0,d1,c8,d2],0x100000000000000000003d800000000000000000),
([c0,c6,f5,c7,b0,a0,c8,d7,d4],0x10000000000000000300030000000000001dde00000),
([c0,c6,e3,f7,c5,b0,a0,d1,c8],0x10000000000000000000000000000000000001cfa),
([c0,c6,e3,f7,c5,b0,a0,c8,d2],0x100000007900002c0000006a9000000007f000000000001cfb),
([c0,c6,e3,f7,c5,b0,a0,c8,d4],0x1000000000002c000004a006a80000000000000000001cfc),
([c0,c6,f5,f7,c5,b0,a0,c8,d4],0x100000000000000001f06ac030000000000000000001d89),
([c0,c6,c7,f7,c5,b0,a0,c8,e5],0x100000007907800002f000001c0000001c00000004c90000004c9),
([c0,c6,c7,f7,c5,b0,a0,d2,d4],0x10000000000000000000000000000000000001d99),
([c0,c6,c7,f8,c5,b0,i0,c8,d4],0x10000000000000000000000000000000000001dbb),
([c0,c6,c7,e4,c5,e6,a0,c8,d2],0x1000060000000000000000000000000000003eb00),
([c0,c6,e3,c5,b0,a0,d0,c8,d2],0x10070000000000000000001b000000380000000000),
([c0,c6,c7,c5,k8,b0,a0,c8,f4],0x100000100000000004b0000000000000001e8f000000),
([c0,c6,c7,c5,a27,b0,a0,c8,f4],0x100000100000000004b0000000000000001e98000000),
([c0,c6,c7,c5,o0,b0,i0,c8,d4],0x1001cf0001000200000006cf0000000000000000000001dc8),
([c0,c6,c7,c5,b0,c9,a0,f6,c8],0x1000001c0000000000000000000000000003de00006ad),
([c0,c6,c7,c5,b0,c9,a0,j7,c8],0x1000000180000000000000300000000000003df00006ae),
([c0,c6,c7,c5,b0,c9,a0,c8,i7],0x100002b04a000000000048000000000000000001f900004ca),
([c0,c6,c7,c5,b0,c9,a0,c8,f4],0x1000001f002f010000000000000001f0000000399000000399),
([c0,c6,c7,c5,b0,c9,a0,c8,e5],0x100004a04a00010002e040000000000022b00000001fb0000001fb),
([c0,c6,c7,c5,b0,e6,a0,c8,f4],0x10000000000000000000000000000001de8000000),
([c0,c6,c7,c5,b0,g6,a0,c8,f4],0x100002f000010000000000000000002bc0000000000),
([c0,c6,c7,c5,b0,a0,i0,c8,i7],0x100000000000000002c000000000000000000001dba),
([c0,c6,c7,c5,b0,a0,f6,c8,d2],0x100000000003d800000000000000000003de0000000),
([c0,c6,c7,c5,b0,a0,j7,c8,d2],0x10000000000000000000030000000003df0000000),
([c0,c6,c7,c5,b0,a0,d0,c8,i7],0x100180000000000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d0,c8,f4],0x10001c000000000004c0000000000000000000000),
([c0,c6,f3,c5,b0,a0,i4,c8,d2],0x10000703a0000000000000000000000002a9001fd00002a90),
([c0,c6,c7,c5,b0,a0,d0,c8,e5],0x1001c01c00000000003ac00000000000000000000000),
([c0,c6,c7,c5,b0,a0,j9,c8,d2],0x1001c0000000000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,i4,c8,d2],0x10000000000000000000030000000001de0000000),
([c0,c6,c7,c5,b0,a0,i3,c8,i7],0x100000000000000000003af00000000003b90000000),
([c0,c6,c7,c5,b0,a0,d1,c8,i7],0x1000000000000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d1,c8,f4],0x10000000010000000000000000000000000000),
([c0,c6,c7,c5,b0,a0,d1,c8,e5],0x1000000001000006d0000003af00000002bc0000000000),
([c0,c6,c7,c5,b0,a0,c8,s0,d4],0x10000000000000000006900000000000001dcf00000),
([c0,c6,c7,c5,b0,a0,c8,p8,d4],0x1000000000000000006906900000000000006dc00000),
([c0,c6,c7,c5,b0,a0,c8,f4,d2],0x102f00000000100004fa00060000000000000004f900000),
([c0,c6,c7,c5,b0,a0,c8,i7,d4],0x100000000000001e8000069000000000000006fa00000),
([c0,c6,f3,c5,b0,a0,c8,d2,d4],0x10000000001000000000000000000001fd028a028a00000),
([c0,c6,c7,c5,o0,a0,c8,d2,d4],0x1000000000000000003a000000000000003bd00000),
([c0,l4,c7,c5,b0,a0,c8,d2,d4],0x10200000000000000003a001b000000000018fb0078e00000),
([c0,c6,c7,c5,b0,a0,e5,d2,d4],0x100000000000001e800003a000004f80000000002ca00000),
([c0,c6,c7,o0,b0,a0,c8,d7,d4],0x10000000000004b01d00000000028f0000000001e9c00000),
([c0,c6,c7,b0,a0,c8,d7,d2,d4],0x104000000000040000000000000000000004fb0000),
([c0,c6,f8,c5,b0,a0,d0,c8,i7],0x10018000000000000000003af00000000002ea0000003ee0),
([c0,c6,d8,c5,b0,a0,d0,c8,d2],0x100000000000000000000100000038000000003ec02eb0),
([c0,c6,c5,b0,a0,d0,c8,d2,d4],0x10000000000010000300000002de000003d002eb001b9002ec000),
([c0,c7,j4,c5,b0,c9,a0,c8,d4],0x100004a000010000000002b000000038000000000002df0),
([c0,c7,e4,c5,b0,c9,a0,c8,f4],0x100001ac0002f010000000000002bc0000000000399000004cf0),
([c0,c7,c5,b0,c9,a0,c8,d2,d4],0x1000000000000000000000003a001b000002df01c90001c900)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D7 : List StD := ([
([c0,c6,d8,b0,j9,c8],0x10000000068290290600605ef0605ef),
([c0,c6,d8,j8,a0,c8],0x100019c300606006f1906f190600603da0603da),
([c0,c6,d8,a0,n4,c8],0x10001c300181cd01c006f1906f1906f19002bf02be02be02bf),
([c0,c6,b0,h9,c8,d4],0x100000006f006f3b03b068b0068b068a068a),
([c0,s8,d8,b0,a0,c8],0x100019c30060600000001cbb00),
([c0,d8,b0,a0,v8,c8],0x10000001c30001c0181cd000018ca0),
([c0,c5,c9,a0,j0,c8],0x1003d070003d05c8070103801f801f801ef01f801ef),
([c0,c5,c9,d0,d2,d4],0x10001b03d01b07e00388003802d8019802d8019802d8),
([c0,b0,c9,a0,h9,c8],0x103b0003b03801e18801b00001d805d805d801d801d8),
([c0,c6,e3,c5,a0,n4,c8],0x1000001cb01c002dc01cb0007f000004ae07f01cb004ae),
([c0,c6,c7,d8,b0,a0,e5],0x1000000019c0000000038b018b0000018b),
([c0,c6,c7,e0,b0,a0,e5],0x100006b0000000002bb00019e0000019e),
([c0,c6,c7,e0,b0,g8,c8],0x1000000000000000000000),
([c0,c6,f5,c5,a0,n4,c8],0x10000000001802dc000000002dc02dc00),
([c0,c6,c7,e0,a0,h8,c8],0x1000000000000000000000),
([c0,c6,f3,c5,a0,h8,c8],0x10000000000000000005f05f00),
([c0,c6,f3,c5,a0,n4,c8],0x10000000001802dc000000002dc02dc00),
([c0,c6,c7,e0,d1,d2,d4],0x1000000000000000000000),
([c0,c6,f3,c5,g8,c8,d2],0x10070100000030000000005f05f00),
([c0,c6,f3,c5,d1,d2,d4],0x103a010000000000000018f900018f900),
([c0,c6,c7,c5,g8,d2,d4],0x10000000010000000000000),
([c0,l4,c7,c5,d1,d2,d4],0x1000000000000000000000),
([c0,c6,f5,b0,a0,h9,c8],0x10000000000000001e000001ca01cba),
([c0,c6,c7,b0,g6,f6,c8],0x1002f003d8000600000000018ba00018ba00),
([c0,c6,c7,b0,a0,a2p,c8],0x100000001cb90000000018018be0000018be),
([c0,c6,a2r,b0,a0,c8,o5],0x10000000000000001e0000001cbc),
([c0,c6,a2B,b0,a0,c8,r5],0x100002f0000066d00590006b006069b06069b0069b),
([c0,G0,c7,b0,a0,c8,o5],0x1000000006f0000000001af0000),
([c0,a2A,c7,b0,a0,c8,r5],0x1000000059003000000000000),
([c0,c6,c7,b0,a0,c8,O3],0x1000005c0060603030000188800018bd0018bd00),
([c0,c6,c7,b0,a0,c8,r5],0x100000006003000000000000),
([c0,c6,c7,b0,a0,i7,f4],0x100000000605f9000005da00018ee0018ee00),
([c0,c6,c7,b0,a0,o5,d2],0x10000000700000002cf004b8000004b8),
([c0,c6,c7,b0,f6,c8,f4],0x100002f05c0060604c0000000018bb0018bb00),
([c0,c6,c7,b0,x4,c8,d4],0x1000000000000000000000),
([c0,c6,c7,a0,x4,c8,d2],0x1000000000030000000018ef018ef00),
([c0,c6,c7,d1,d7,d2,d4],0x10000000003db00000001ceb003db000),
([c0,c6,d8,c5,a0,n4,c8],0x1000001cb1801c001801cb00038001cb6f0002bf02be02be02be02bf),
([c0,e3,c7,c9,g6,a0,c8],0x1002f000005b0001f0000007fe0007fe00),
([c0,c6,f7,b0,a0,p8,d7],0x1000000028d0000000003e003e0001c8e),
([c0,c6,e0,g0,b0,d0,c8],0x100006d0006b00029a0002bb00019e0000019e),
([c0,c6,e0,b0,m9,a0,c8],0x1000000000000000000000),
([c0,c6,v7,b0,e6,a0,c8],0x10019c003000300000028c0001caf0000028c),
([c0,c6,d8,b0,j8,a0,c8],0x10000019c300000600019c019c19000603da03da0603da),
([c0,c6,e0,b0,m0,a0,c8],0x1000000000000000000000),
([c0,c6,e4,b0,e6,f6,c8],0x10019c0000000000028c0001cad0000028c),
([c0,c6,v7,b0,a0,d0,c8],0x10180000003000004d00001cb8000004d),
([c0,c6,d8,b0,a0,j0,c8],0x1000000300001cd001b001b0005fd05fb05fd05fb05fd),
([c0,c6,d8,b0,a0,j9,c8],0x1000000000000068290000060005ef),
([c0,c6,r6,b0,a0,i4,c8],0x101800000030000018000069c0000069c),
([c0,c6,d8,b0,a0,d0,z8],0x1018000000000004d00005fc000005fc),
([c0,c6,d8,b0,a0,d0,e5],0x101c0000000000038b000018b0000018b),
([c0,c6,e0,b0,a0,l0,c8],0x1000000000000000000000),
([c0,c6,e0,b0,a0,d0,c8],0x10000000300000000019e0000019e),
([c0,c6,c5,b0,a0,a2q,c8],0x10000000000000000002bd002bd0),
([c0,c6,c5,b0,a0,a2s,c8],0x101800180018002dd02dd01802dd0018007004b904b901cc904b902dd04b9),
([c0,c6,c5,b0,a0,j0,c8],0x100000000000000000018df0018df0),
([c0,c6,c5,b0,t7,i4,c8],0x100000000038e0000010018fa0000018fa),
([c0,c6,s9,b0,a0,d0,c8],0x1000000030000000001cda000004d),
([c0,c6,c5,b0,a0,d0,z8],0x1018000000000004d00005f8000005f8),
([c0,c6,c5,i9,a0,n4,c8],0x1000000180000180000000018e80018e80),
([c0,c6,d8,b0,a0,n4,c8],0x10000001c30000181cd001b001b0002bf02be02bf02be02bf),
([c0,c6,e0,b0,a0,F5,c8],0x1000000000000000000000),
([c0,c6,d8,b0,a2t,d0,c8],0x1018000000000004d00001cca000004d),
([c0,l4,c5,b0,j9,d0,c8],0x100000003f0000068068000680000068),
([c0,c6,e4,b0,d0,i3,c8],0x100000006d00000000019e0000019e),
([c0,c6,d8,b0,d0,i3,c8],0x100000000000000001cbe000004d),
([c0,c6,e0,b0,d0,i3,c8],0x100000006d0000000001cbf000004d),
([c0,c6,c5,b0,d0,O1,c8],0x100000000000000001cdb000004d),
([c0,c6,d8,b0,j9,c8,d4],0x1000000000006800290006000001ccd),
([c0,l4,d8,b0,d0,c8,d4],0x10006f000005fe0000068000068000068),
([c0,c6,d8,b0,d0,d2,d4],0x10001b000000000007e00018cb000018cb),
([c0,c6,c5,b0,d0,d1,e5],0x100001000000000020000000),
([c0,c6,e0,b0,d0,c8,d4],0x100000000300000000018db000018db),
([c0,c6,c5,b0,G2,c8,i7],0x100180000038e038e06002c1f000006990699060038e0699),
([c0,c6,c5,b0,i4,c8,d4],0x100000000300000000018ed000018ed),
([c0,c6,s9,b0,d0,c8,d4],0x100000000300000000018ec000018ec),
([c0,c6,c5,b0,d0,c8,N6],0x1000000001cc800000000018c9000018c9),
([c0,c6,c5,b0,d0,p8,d4],0x10000000000000000018c8000018c8),
([c0,c6,c5,b0,d0,i7,d4],0x1000000002990000000005fa00005fa),
([c0,c6,c5,b0,d0,e5,d4],0x1000000001d0000000000000),
([c0,c6,c5,o0,d0,d2,d4],0x1000000000000007e00068f000068f),
([c0,c6,c5,b0,d0,t8,d4],0x1000000000000007e00018de000018de),
([c0,l4,c5,b0,d0,d2,d4],0x1000000000000028e028e0001cdd000028e),
([c0,c6,c5,b0,i4,d2,d4],0x10000000000000010004be00004be),
([c0,c6,c5,c9,a0,j0,c8],0x100000000000000000019001901f8),
([c0,c6,c5,c9,d0,d2,d4],0x100003000007e0028e028e7e07e0028e07e019807e019807e07e198),
([c0,c6,c5,a2C,a0,c8,d2],0x1001c0100030000000000005f005f0),
([c0,c6,c5,e6,a0,s0,d2],0x1000000000000000018bc0000018bc),
([c0,c6,c5,m0,a0,d2,d4],0x10000010000000000000000),
([c0,c6,c5,F8,a0,d2,d4],0x100000100000000000018fc000018fc),
([c0,c6,c5,a0,j0,d1,c8],0x1000000000000000000018dd018dd0),
([c0,c6,c5,a0,j0,n4,c8],0x10000001800018000000000018ea018ea0),
([c0,c6,c5,d0,d1,d2,d4],0x1010000000000007e000018dc000018dc),
([c0,c6,a2v,b0,a0,h9,c8],0x100000005ca000000001e018d900001ca018d9),
([c0,c6,i9,b0,a0,h9,c8],0x1000000000000001e01e000001ca01cce),
([c0,c6,b0,c9,a0,h9,c8],0x1003b001e01e1c01e1d03b00006c1e06c1e06c1e0001d801e01e01d801d801e1d8),
([c0,c6,b0,a0,i0,h9,c8],0x10001e03b000001e001e06c006c01e05ed01e01d01e05ed01e5ed),
([c0,c6,b0,a0,h9,a2u,c8],0x1001e003b038d0001e0001e006c06c01e068c01dd1e01e01e068c01e68c),
([c0,c6,b0,a0,d0,x4,c8],0x103000000300000000018cd0000018cd),
([c0,c6,b0,a0,h9,d1,c8],0x100000003000006c1e000018cc01dd000018cc),
([c0,c6,b0,a0,h9,a2w,c8],0x10000028001cd000006c1e000018da01dd000018da),
([c0,c6,b0,a0,h9,c8,i8],0x1006f006f0001e0000001e01e01e01ca6f001e01e06f06c),
([c0,c6,b0,a0,h9,c8,o5],0x1000000000001af001e0001d000001ccc),
([c0,G0,b0,a0,d0,c8,o5],0x10006f001ccb000000001af00001af00001af),
([c0,c6,b0,a0,j0,c8,d7],0x1002dd000002dd00000000018d800018d800),
([c0,c6,b0,a0,d0,c8,r5],0x1006d006b03000006b0300001b8068e068d068e068e068d068d),
([c0,c6,b0,a0,i4,c8,d7],0x100000300000000000069a000069a),
([c0,c6,b0,a0,h9,c8,d2],0x1001800000001cd0306c1e00001b06890018cf018cf06890689),
([c0,c6,b0,a0,h9,c8,d4],0x1000000000006c0006f3b001dd00068b0068a),
([c0,c6,b0,a0,d0,p8,d7],0x10000000000000000018bf000018bf),
([c0,c6,b0,a0,d0,d7,t8],0x10000000000000002cf018ce0000018ce),
([c0,c6,b0,a0,d0,o5,d2],0x100700000000000002cf04b8000004b8),
([c0,l4,b0,d0,c8,d7,d4],0x100003f04bb03f0001b0004bb03f03f01b01cd804bb03f1ccf05fe03f03f),
([c0,c6,b0,d0,i8,d7,d4],0x1003f03cf003cf00001a003f03cf0001a01a03cf02983f003f03f),
([c0,c6,b0,d0,d7,d2,d4],0x101d0029900029904ba00299001b01a0299001b05ff068805ff006880688),
([c0,c7,j4,c5,b0,s2,c8],0x1000001ac03cd0000003800000018980018980),
([c0,e3,c5,b0,a0,v8,c8],0x10000000001c038a00038a04af000004ae00),
([c0,c7,e0,g0,c9,a0,c8],0x100006d0006b0001db0000002ba002ba000),
([c0,c7,e0,b0,m8,a0,c8],0x1000000000000000000000),
([c0,c7,v7,b0,c9,a0,c8],0x10000000188800005b001f0007ff007ff000),
([c0,q7,d8,b0,c9,a0,c8],0x100003b0003b000003b0019c05d3b03b00019c003b),
([c0,c7,e0,b0,k9,a0,c8],0x1000000000000000000000),
([c0,c7,e0,b0,c9,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,F9,a0,c8],0x10000000000003000005dd0005dd0),
([c0,c7,c5,b0,m6,a0,c8],0x100000000000003000001caa000),
([c0,c7,c5,o0,t9,a0,c8],0x1000020002b0004bd00000018fd0018fd000),
([c0,c7,s9,b0,c9,a0,c8],0x1000000000000000000000),
([c0,c7,c5,b0,c9,a0,a2m],0x100000000000039000000000),
([c0,c7,c5,b0,p7,s2,c8],0x10000000000003030000018ae018ae00),
([c0,c7,e4,b0,c9,f6,c8],0x1000000000005b001f0007fc007fc000),
([c0,c7,c5,b0,m6,s2,c8],0x10000000000003030000018af018af00),
([c0,f5,c5,b0,a0,v8,c8],0x1000000000000018004af000000),
([c0,c7,e0,b0,a0,m5,c8],0x1000000000000000000000),
([c0,f3,c5,b0,a0,m5,c8],0x10000000000000000004af004af0),
([c0,f3,c5,b0,a0,F6,c8],0x10000000000000000005f005f0),
([c0,c7,e0,b0,a0,F4,c8],0x1000000000000000000000),
([c0,f3,c5,N0,c9,a0,c8],0x1000100700001f06e001000005f01ca9005f0),
([c0,c7,f8,c9,g6,a0,c8],0x1001000004a9000000000188d000188d00),
([c0,c7,j4,c9,g6,a0,c8],0x1001000002b000002b0000188e000188e00),
([c0,c7,e0,c9,g6,a0,c8],0x1002f000001b80000000001899000189900),
([c0,c7,c5,c9,O2,a0,c8],0x1001cab0000000000000018b800018b800),
([c0,f3,c5,c9,t7,a0,c8],0x100700007070706e700070707004ad018aa04ad04ad018aa04ad),
([c0,c7,c5,c9,a0,j0,c8],0x100000000000001f80070001900190),
([c0,c7,d8,c9,a0,c8,d2],0x100000000490001b03b03cb01901903cb0490190190190),
([c0,c7,c5,c9,a0,d1,e5],0x1000003900000000000390003900),
([c0,c7,e0,c9,a0,c8,d2],0x100000002f00000010000018a90018a90),
([c0,f3,c5,k9,a0,c8,d2],0x10070100000000003000005f005f0),
([c0,c7,c5,G3,a0,c8,f4],0x1004bd002f01004bd04bd020000200004bc004bc00),
([c0,c7,c5,c9,a0,c8,t8],0x1000000004000001900000000),
([c0,c7,c5,m6,a0,c8,d2],0x100000300049d00000303003ce0003ce00),
([c0,c7,s9,c9,a0,c8,d2],0x100000002f00000010000018ac0018ac0),
([c0,z5,c5,c9,a0,c8,d2],0x100000000000001000002db002db0),
([c0,c7,c5,c9,a0,c8,N8],0x1004aa002f0002f04aa04aa0102f002f002f0189b0189a0189b0189a04aa0),
([c0,c7,c5,c9,a0,s0,d2],0x1000000000000007f007fd0007fd00),
([c0,c7,c5,c9,a0,x2,d2],0x1000000000000000000000),
([c0,c7,c5,k9,a0,d2,d4],0x10000000000001000000000),
([c0,c7,c5,c9,a0,f4,d2],0x10000000104ab04ab0101001005c05dc0189c0189c05dc04ab0),
([c0,c7,c5,c9,a0,e5,d2],0x100002000040000010005e805e8005e800),
([c0,c7,c5,c9,a0,d2,B2],0x100003010000000103d00018ab018ab0000),
([c0,f3,c5,c9,a0,d2,d4],0x103a0003a0000000003a03a005ea04ac05ea04ac05ea04ac),
([c0,c7,c5,m6,a0,d2,d4],0x100000030000003a0030003ce003ce00),
([c0,c7,c5,z6,a0,d2,d4],0x10000000000001000001cee0000),
([c0,c7,c5,t9,a0,d2,d4],0x10210000000000010000069d0069d00),
([c0,c7,c5,c9,d0,d2,d4],0x10000000000001b007e0001980019800),
([c0,c7,c5,c9,d1,d2,d4],0x1000000000000000000000),
([c0,f3,c5,v6,a0,c8,d2],0x100703a00001ca8000000000002db002db0),
([c0,c7,b0,c9,a0,h9,c8],0x100000004900003b0001e001d80001d800),
([c0,c7,b0,c9,a0,x4,c8],0x1000000000000000000000),
([c0,f3,b0,c9,a0,c8,d7],0x100006e0006e0019d006e000006e005f000),
([c0,c7,b0,c9,a0,c8,o5],0x1000000004900003b001e00049001e00),
([c0,c7,b0,m6,a0,c8,d7],0x1005df000300028f0005df0030300000189f0189f0),
([c0,c7,b0,c9,a0,c8,r5],0x100006b0006b006b006b001b800018a80018a8000),
([c0,c7,b0,c9,a0,d7,B2],0x100018803018800000001880188000189e0000189e0),
([c0,f3,c9,a0,c8,d7,d2],0x106e000700006e00006e000006e005f00),
([c0,c7,c9,a0,i5,d7,d2],0x1000000000000000000000),
([c0,c7,c9,a0,d7,d2,d4],0x10402d900002d903002d900002d903d000189d0000),
([c0,p9,c5,b0,d0,c8,d4],0x1000000001a0000000001a000029),
([c0,j4,c5,b0,B4,a0,c8],0x1000000001f005db000000000188f00188f),
([c0,d8,c5,b0,a0,v8,c8],0x10000000001c038a1800038a0180000018ca00),
([c0,p9,b0,a0,d0,c8,d7],0x1000001a0000000000001a00001e),
([c0,c5,n5,b0,d0,i3,c8],0x100000000000000001cbd00004d0),
([c0,c5,n5,b0,d0,c8,d4],0x10000000000001a000001a000290),
([c0,c5,n8,c9,g6,a0,c8],0x1002f00000000000000390003900),
([c0,c5,n8,c9,a0,c8,d2],0x10000000001d90001d90001901c9e04901901901901d9),
([c0,c5,i9,b0,a0,v8,c8],0x10000000001800000018000000),
([c0,c5,b0,p7,B4,a0,c8],0x1000000000000000000018ad018ad0),
([c0,c5,b0,m6,a2o,a0,c8],0x100030303003003003000005ec018b9005ec05ec018b9),
([c0,c5,i9,c9,a0,s1,c8],0x1000000000000000000000),
([c0,d8,b0,c9,a0,s1,c8],0x1003b03b00003b01b0003b05d3b00005ce05ce0005ce0),
([c0,e0,b0,c9,a0,d0,c8],0x10000002b0100001b800000188a000188a00),
([c0,c5,b0,c9,a0,j0,c8],0x1000000000700000070001ef001f801ef),
([c0,c5,b0,m6,a0,d0,c8],0x1000003030300003000004a800188b04a800),
([c0,c5,b0,c9,a0,i4,c8],0x1000000102da0000000002da0002da00),
([c0,c5,b0,c9,a0,d0,e5],0x100000001000000000390003900),
([c0,c5,b0,c9,j9,d0,c8],0x100000001a0000000001a0002900),
([c0,c5,g0,c9,d0,d1,c8],0x100000002bc0000000049c0390003900),
([c0,c5,b0,m8,d0,c8,d4],0x10000000000001a000000000),
([c0,c5,b0,c9,d0,i3,c8],0x1000000010000000049c01889000188900),
([c0,c5,b0,c9,d0,v5,c8],0x100000001a0000000001a0001a00),
([c0,c5,i9,c9,d0,c8,d4],0x100000000490000490000049002900),
([c0,c5,b0,x3,d0,c8,d4],0x10000000000001a000001a002900),
([c0,d8,b0,c9,d0,c8,d4],0x10003b0002900490000490000049002900),
([c0,c5,b0,c9,d0,g8,c8],0x100000001a0000000001a0001a00),
([c0,c5,b0,c9,d0,s2,c8],0x1000290290302901a0029001a0029038005d902902905d905d9029),
([c0,c5,b0,m6,d0,c8,d4],0x10000003003000030000188b04a8004a800),
([c0,c5,b0,z6,d0,c8,d4],0x1000000001a00001a000001a002900),
([c0,c5,b0,t9,d0,c8,d4],0x1000000001b00001b0000018eb0018eb00),
([c0,c5,b0,c9,d0,d2,d4],0x1000000000000000001980019801980),
([c0,c5,b0,c9,g8,C0,c8],0x100000001a0000000001a0001a00),
([c0,c5,b0,c9,s2,a2n,c8],0x102902900290290301a0290001a0290038005eb02902905eb05eb029),
([c0,c5,b0,a0,j0,a2x,c8],0x10000001800000001800000018e90018e9),
([c0,c5,c9,j8,a0,d0,c8],0x101901a001900000001a0195b00001a01da01da001901da),
([c0,c5,c9,m9,a0,c8,d2],0x100000019000000000000000),
([c0,c5,c9,z4,a0,c8,d2],0x1000000190000000000001900019),
([c0,c5,c9,g6,a0,d0,c8],0x100002f0000039000049c002b0390000390),
([c0,c5,c9,v4,a0,d0,c8],0x100001d90000000000001a00001a0),
([c0,c5,c9,a0,j0,d0,c8],0x101901900490000019004903800001f801ef01f801ef01f801ef),
([c0,d8,c9,a0,d0,c8,d2],0x1001b03b00490000190004900003cb03cb01901903cb019),
([c0,c5,c9,a0,d0,h8,c8],0x101a000000000000000390000390),
([c0,c5,c9,a0,d0,n4,c8],0x101901901901a0000190001a0038000188c0188c019019019019),
([c0,c5,c9,a0,j0,c8,d2],0x1000070101000007000001f80001ef001ef),
([c0,c5,c9,a0,F7,c8,d2],0x1000000190000000000000190019),
([c0,c5,c9,a0,d0,c8,t8],0x10019000490000000490190001c9b049019019019019),
([c0,c5,c9,a0,i4,c8,d2],0x1000070001000100007ee002da02da05e905e902da05e9),
([c0,c5,c9,a0,d0,d2,d4],0x10100100000003d0000000198002d801980),
([c0,c5,c9,d0,c8,d2,d4],0x100001a04901a0304e01a00001a388049002d80198019802d8019802d8),
([c0,c5,j8,v6,a0,d0,c8],0x101901a000001900001a0195b00001a01da01da019001da),
([c0,c5,a0,d0,h8,B5,c8],0x1001a00000000000000390390000),
([c0,c5,a0,d0,n4,G1,c8],0x10190190019001901a00001a000380069806980698019019019),
([c0,b0,c9,z4,a0,c8,d7],0x1000000000000000000000),
([c0,b0,c9,a0,h9,d0,c8],0x103b00000001e00049000001d805d80001d80),
([c0,i9,c9,a0,d0,c8,d7],0x1000004900000004900000490001e0),
([c0,b0,x3,a0,d0,c8,d7],0x1000001a0000000000001a0001e0),
([c0,b0,c9,a0,d0,c8,o5],0x1005d03b004900001e0004900000490001e0),
([c0,b0,c9,d0,c8,d7,d4],0x1000003cc01a0303cc01a00001b049001a03cc05cf01a05cf05cf),
([c0,c9,a0,d0,c8,d7,d2],0x100004901d94900003d0018a01d901a0001c9a01d901a01a01a01a),
([c0,c6,e3,e4,e6,a0,c8,d2],0x10000600005c00000000000000000000),
([c0,c6,c7,v7,b0,a0,c8,d2],0x1000000005c00060003000000003d9000000),
([c0,c6,f3,r6,b0,a0,c8,d2],0x10070000005c00000000000000389000000),
([c0,c6,c7,r6,b0,a0,c8,d2],0x1000000005c000389000300000000389000000),
([c0,l4,c7,c5,o0,a0,c8,d2],0x10000000028f0003a00000000000000000),
([c0,c6,c7,c5,b0,i0,i7,d4],0x100000000000000000000000000001cac),
([c0,c6,c7,e4,b0,f6,c8,d2],0x100000002f05c003d806000000000005ee000000),
([c0,c6,c7,c5,b0,g8,c8,f4],0x10000010000000000000000001ce800000),
([c0,c6,c7,c5,e6,a0,f4,d2],0x10000000000000005c0000000000000),
([c0,c6,c7,c5,d1,e5,d2,d4],0x10000000003db0003a0000000000000000),
([c0,c6,e3,b0,e6,a0,c8,f4],0x1000000005c0000000000000001cae00000),
([c0,c6,e3,b0,a0,d0,c8,f4],0x10001c000000000004c00000000018b00000),
([c0,c6,c7,b0,a0,f6,c8,f4],0x1000000000000004c00000000018b00000),
([c0,c6,f3,b0,a0,c8,d7,d4],0x1000000019d00000003000000003dc0018f80000),
([c0,c6,c7,b0,a0,p8,d7,d4],0x10000000000000000000000000000),
([c0,c6,f3,b0,a0,d7,d2,d4],0x1019d000000000000000000000018f800000),
([c0,c6,c7,o0,a0,d7,d2,d4],0x1000000000000004ba0028f000000000000),
([c0,l4,c7,b0,a0,d7,d2,d4],0x101bf00000028f00000001b00000000000000),
([c0,e3,c7,e4,c9,a0,c8,d2],0x100000002f05c0000000000001900000000),
([c0,c6,f7,c5,b0,f6,d1,c8],0x100000000000000000000000000001c8d),
([c0,c6,d8,c5,b0,a0,j0,c8],0x1000000000000001000003800000005fb01cc0),
([c0,c6,d8,c5,b0,a0,n4,c8],0x100000000001cb1800001800000380000002bf02be00),
([c0,e3,c7,b0,c9,a0,c8,f4],0x100000002f05c0000000000000001c9800000),
([c0,c6,f8,b0,a0,d0,c8,f4],0x100000000000305f9006d00000000019e00000),
([c0,c6,c5,b0,m0,a0,c8,f4],0x10000000010000000000000001cdf00000),
([c0,c6,c5,b0,a2z,a0,c8,f4],0x10000000010000000000000001cea00000),
([c0,c6,c5,b0,q9,a0,f6,c8],0x1000000000000028c0000000000000001c8c),
([c0,c6,c5,b0,a0,j0,i4,c8],0x10000000001800000000018000001cc01de0000),
([c0,c6,e4,b0,a0,d0,c8,i7],0x10018000000000305f90000000000000000),
([c0,c6,d8,b0,a0,d0,c8,z8],0x10018018000000000000000000005fc00000),
([c0,c6,d8,b0,a0,d0,c8,i7],0x1001800000000000000000000000000),
([c0,c6,d8,b0,a0,d0,c8,f4],0x10001c000000000004c00000000018b00000),
([c0,c6,d8,b0,a0,d0,c8,e5],0x1001c01c0000000000000000000018b00000),
([c0,c6,r6,b0,a0,i4,c8,d2],0x10000000003000000000000069c000000),
([c0,c6,c5,b0,a0,d0,c8,z8],0x10018018000000000000000000005f800000),
([c0,c6,c5,b0,a0,G2,c8,i7],0x100180000000000006000000001de0006000),
([c0,c6,c5,b0,a0,j0,c8,d4],0x10000000700000000000003d001cc0001cdc000),
([c0,c6,c5,b0,d0,c8,i7,d4],0x10000000000000299000000000005fa0000),
([c0,c6,c5,o0,d0,c8,d2,d4],0x100000000000004ba00000001a000068f0000),
([c0,c6,c5,b0,i4,c8,d2,d4],0x1000000000000000000000004be04be0000),
([c0,c6,c5,b0,d0,e5,d2,d4],0x10000000000000299000000000001b90000),
([c0,c6,c5,e6,a0,f6,c8,d2],0x10000000000000000000000000000),
([c0,c6,c5,j8,a0,i4,c8,d2],0x10000703a000000000000000001de000000),
([c0,c6,o0,b0,d0,c8,d7,d4],0x10000000004ba0004c01d000000001a0001cd90002980),
([c0,c6,b0,a0,i4,c8,d7,d2],0x1000005ca0000000000000000069a000000),
([c0,c6,b0,a0,d0,d7,d2,d4],0x100000000000000030000003d002980005ff00),
([c0,c7,j4,c5,b0,a0,s2,c8],0x10000000001ac000000000380000000000),
([c0,c7,f8,b0,c9,a0,c8,f4],0x1000000010100005da000000000001c9c00000),
([c0,c7,j4,b0,c9,a0,c8,f4],0x1000000010100002b000000000001c9d00000),
([c0,c7,e4,b0,c9,a0,c8,i7],0x10000000000005da0004a905b000000000000),
([c0,c7,c5,b0,k9,a0,c8,f4],0x10000000010000000000000001cde00000),
([c0,c7,c5,b0,F9,a0,c8,f4],0x100000000000000000000005dd01c9f00000),
([c0,c7,c5,b0,a2y,a0,c8,f4],0x10000000010000000000000001ce900000),
([c0,c7,c5,b0,G3,a0,c8,f4],0x100000002f010000000000000004bc0004bc00),
([c0,c7,c5,b0,m6,a0,c8,d2],0x100000000000028f00003a0000001c800003ce00),
([c0,c7,c5,c9,a0,f6,c8,d2],0x1000000000000019000001d90000000000),
([c0,c7,c5,c9,a0,j7,c8,d2],0x1000000000000000000190000000000),
([c0,f3,c5,c9,a0,i4,c8,d2],0x10000703a00000000000000000001dc00002da),
([c0,c7,c5,c9,a0,i4,c8,d2],0x1000000000000000000190000000000),
([c0,c7,c5,c9,a0,c8,f4,d2],0x102f0000000000004ab000000000005dc0000),
([c0,f3,c5,c9,a0,c8,d2,d4],0x100000000000000000000001dc004ac0000),
([c0,c7,c5,t9,a0,c8,d2,d4],0x1020000000000000000001b00018fb0069d0000),
([c0,c7,c5,c9,a0,e5,d2,d4],0x100000000000002d900003a00000001c90000),
([c0,c7,b0,t9,a0,c8,d7,d4],0x1000000000002b000000001b0001ced001cec0000),
([c0,c7,b0,c9,a0,d7,d2,d4],0x1000000028f0000000000001b00005de0000189d0),
([c0,f7,c5,b0,c9,a0,f6,c8],0x1000001c0000000000000000000049e000),
([c0,f7,c5,b0,c9,a0,j7,c8],0x100000018000000000000000000049f000),
([c0,C1,c5,b0,a0,i4,c8,d2],0x10000703a000000000000000001de000000),
([c0,c5,n5,b0,a0,d0,c8,i7],0x100180000000000000000000038c000000),
([c0,c5,n8,b0,c9,a0,c8,f4],0x1000030002f010000000000000003900000),
([c0,c5,b0,c9,q9,a0,f6,c8],0x1000000004a00000000001f000000001c8f00),
([c0,c5,b0,c9,q9,a0,j7,c8],0x10000000003000000001f0000000001c9900),
([c0,c5,b0,c9,a0,d0,c8,i7],0x10070000000001d900000000001d90000000),
([c0,c5,b0,c9,a0,d0,c8,f4],0x10000000300002f0100000003cc00003900000),
([c0,c5,b0,c9,a0,d0,c8,e5],0x1000000000001a01002bc0000000003900000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D6 : List StD := ([
([c0,l4,d8,b0,j9,c8],0x100006f00006800068000068),
([c0,c6,e0,b0,d0,e5],0x100006b000002bb0019e000019e),
([c0,G0,b0,a0,h9,c8],0x1006f0000001af0001af00001af),
([c0,c6,b0,a0,a2G,c8],0x1000000000007fa00007fa),
([c0,c6,b0,a0,h9,z8],0x1000000000007f900007f9),
([c0,c6,b0,a2F,h9,c8],0x1000000000007f800007f8),
([c0,c6,b0,G2,c8,r5],0x100002f000590006b0605cd0605cd05cd),
([c0,l4,b0,h9,c8,d4],0x10000000000006f0006f),
([c0,c6,b0,h9,d2,d4],0x100000000003b007ef0007ef),
([c0,c7,e0,c9,a0,e5],0x100006b00000002ba002ba00),
([c0,c7,c9,g6,f6,c8],0x1002f000005b0001f07df0007df0),
([c0,c7,G3,a0,c8,r5],0x1000000059003000000),
([c0,c7,m6,a0,d7,d2],0x100049d0000049d030307eb0007eb0),
([c0,c7,c9,a0,o5,d2],0x1000000070002cf05bf0002cf0),
([c0,p9,b0,a0,h9,c8],0x1000000000003b00001e),
([c0,e0,g0,c9,d0,c8],0x100006d0006b00049c02ba002ba00),
([c0,d8,b0,c9,j9,c8],0x100003b00000003b002900),
([c0,d8,c9,j8,a0,c8],0x10000001903b00003b019019c019019),
([c0,c5,c9,a2D,a0,c8],0x10000000000001900019),
([c0,d8,c9,a0,j0,c8],0x1004900019004900007e807e8019019019),
([c0,c5,c9,a0,j0,c8],0x10000000000000190019),
([c0,c5,c9,t7,i4,c8],0x10000000007ee007ed0007ed0),
([c0,d8,c9,a0,n4,c8],0x1003b00019003b00007e907e9019019019),
([c0,d8,c9,d0,d2,d4],0x10001b0007e0000001bf9007e0),
([c0,c5,c9,d0,d1,e5],0x10000000000039000390),
([c0,c5,m6,d0,d2,d4],0x100000030000007ea007ea0),
([c0,c5,c9,d0,t8,d4],0x10000000000001bfe007e0),
([c0,c5,z6,d0,d2,d4],0x10000000000001c89007e0),
([c0,c5,c9,i4,d2,d4],0x10000000000005cb005cb0),
([c0,c5,t9,d0,d2,d4],0x10000000000007fb007fb0),
([c0,d8,j8,v6,a0,c8],0x10000190003b00003b019019019c019),
([c0,c5,a0,j0,G1,c8],0x10000000000000019019),
([c0,d8,a0,n4,G1,c8],0x1019019003b0003b00005cc05cc05cc019019),
([c0,i9,c9,a0,h9,c8],0x10000000490000490001e0),
([c0,b0,a2E,a0,h9,c8],0x1000000000003b0001e0),
([c0,b0,x3,a0,h9,c8],0x1000000000003b0001e0),
([c0,b0,c9,h9,c8,d4],0x1000000003b00003b003b0),
([c0,c9,a0,j0,c8,d7],0x1000003d005c800005c80001bfd0),
([c0,c9,a0,h9,c8,d2],0x1000003b006c03b0001bfc03b03b03b03b),
([c0,c9,a0,d0,d7,t8],0x1000000000001bfa00002cf),
([c0,c9,a0,d0,o5,d2],0x100700000002cf005bf00005bf),
([c0,c9,d0,d7,d2,d4],0x1000004903880300388001a01bfb038801a01a),
([c0,c6,r6,b0,a0,j0,c8],0x10000018005c0000018005c90000000),
([c0,c6,r6,j8,a0,c8,d2],0x10070000005c0000000038900000),
([c0,c6,e4,e6,f6,c8,d2],0x1000038900005c0000000000000),
([c0,c6,b0,e6,f6,c8,f4],0x1000000005c0000000001bff0000),
([c0,c6,b0,a0,i4,O3,d2],0x1005c000000030000007ec01c8b00000),
([c0,c6,b0,a0,j0,d7,d4],0x10000000000000003d00001c8800),
([c0,c6,b0,i4,d7,d2,d4],0x1000000000000000001c8a0000),
([c0,c7,v7,c9,a0,c8,d2],0x1000000005c0000000000000),
([c0,f3,r6,c9,a0,c8,d2],0x10070000005c0000000000000),
([c0,c7,r6,c9,a0,c8,d2],0x1000000005c0000000000000),
([c0,f3,c5,m6,a0,c8,d2],0x10000000000000300000000),
([c0,c7,c5,F9,a0,f4,d2],0x1000000000000000000000),
([c0,c7,c5,m6,a0,e5,d2],0x10000000049d0003a0000000000),
([c0,c7,e4,c9,f6,c8,d2],0x100000002f05c0000000000000),
([c0,c7,b0,c9,f6,c8,f4],0x100000002f05c0000000001bf80000),
([c0,f3,c9,a0,d7,d2,d4],0x1019d00000000000000000000),
([c0,c7,t9,a0,d7,d2,d4],0x101bf00000000000001b0000000),
([c0,C1,r6,b0,a0,c8,d2],0x10070000005c0000000038900000),
([c0,c5,c9,a0,j0,i4,c8],0x10000000000005c9000001ef0000),
([c0,r6,c9,a0,i4,c8,d2],0x1005c900000000007ec000000000),
([c0,c5,c9,i4,c8,d2,d4],0x100000003000000000005cb000),
([c0,c5,c9,d0,e5,d2,d4],0x1000000000000038800000198000),
([c0,c5,v6,a0,i4,c8,d2],0x10000703a0000000000000000),
([c0,c9,a0,i4,c8,d7,d2],0x1000005ca0000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D5 : List StD := ([
([c0,e0,c9,d0,e5],0x100006b0002ba002ba0),
([c0,c9,h9,d2,d4],0x1000000001bef003b),
([c0,f3,m6,a0,d7,d2],0x10000000003000000),
([c0,r6,v6,a0,c8,d2],0x10070000005c0000000),
([c0,c9,i4,d7,d2,d4],0x10000000300000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D4 : List StD := []
theorem b18_I4 : LevelN false b18_T 4 b18_D4 := by intro s h; cases h
theorem b18_C5x0:lv false b18_T b18_t 4 b18_D4 b18_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN false b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 24 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
theorem b18_C6x0:lv false b18_T b18_t 5 b18_D5 b18_D6 0:=lF (by decide +kernel)
theorem b18_C6x1:lv false b18_T b18_t 5 b18_D5 b18_D6 1:=lF (by decide +kernel)
theorem b18_C6x2:lv false b18_T b18_t 5 b18_D5 b18_D6 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN false b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 24 b18_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  · exact b18_C6x1
  · exact b18_C6x2
  ))
theorem b18_C7x0:lv false b18_T b18_t 6 b18_D6 b18_D7 0:=lF (by decide +kernel)
theorem b18_C7x1:lv false b18_T b18_t 6 b18_D6 b18_D7 1:=lF (by decide +kernel)
theorem b18_C7x2:lv false b18_T b18_t 6 b18_D6 b18_D7 2:=lF (by decide +kernel)
theorem b18_C7x3:lv false b18_T b18_t 6 b18_D6 b18_D7 3:=lF (by decide +kernel)
theorem b18_C7x4:lv false b18_T b18_t 6 b18_D6 b18_D7 4:=lF (by decide +kernel)
theorem b18_C7x5:lv false b18_T b18_t 6 b18_D6 b18_D7 5:=lF (by decide +kernel)
theorem b18_C7x6:lv false b18_T b18_t 6 b18_D6 b18_D7 6:=lF (by decide +kernel)
theorem b18_C7x7:lv false b18_T b18_t 6 b18_D6 b18_D7 7:=lF (by decide +kernel)
theorem b18_C7x8:lv false b18_T b18_t 6 b18_D6 b18_D7 8:=lF (by decide +kernel)
theorem b18_C7x9:lv false b18_T b18_t 6 b18_D6 b18_D7 9:=lF (by decide +kernel)
theorem b18_C7x10:lv false b18_T b18_t 6 b18_D6 b18_D7 10:=lF (by decide +kernel)
theorem b18_C7x11:lv false b18_T b18_t 6 b18_D6 b18_D7 11:=lF (by decide +kernel)
theorem b18_C7x12:lv false b18_T b18_t 6 b18_D6 b18_D7 12:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN false b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 24 b18_D7 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C7x0
  · exact b18_C7x1
  · exact b18_C7x2
  · exact b18_C7x3
  · exact b18_C7x4
  · exact b18_C7x5
  · exact b18_C7x6
  · exact b18_C7x7
  · exact b18_C7x8
  · exact b18_C7x9
  · exact b18_C7x10
  · exact b18_C7x11
  · exact b18_C7x12
  ))
theorem b18_C8x0:lv false b18_T b18_t 7 b18_D7 b18_D8 0:=lF (by decide +kernel)
theorem b18_C8x1:lv false b18_T b18_t 7 b18_D7 b18_D8 1:=lF (by decide +kernel)
theorem b18_C8x2:lv false b18_T b18_t 7 b18_D7 b18_D8 2:=lF (by decide +kernel)
theorem b18_C8x3:lv false b18_T b18_t 7 b18_D7 b18_D8 3:=lF (by decide +kernel)
theorem b18_C8x4:lv false b18_T b18_t 7 b18_D7 b18_D8 4:=lF (by decide +kernel)
theorem b18_C8x5:lv false b18_T b18_t 7 b18_D7 b18_D8 5:=lF (by decide +kernel)
theorem b18_C8x6:lv false b18_T b18_t 7 b18_D7 b18_D8 6:=lF (by decide +kernel)
theorem b18_C8x7:lv false b18_T b18_t 7 b18_D7 b18_D8 7:=lF (by decide +kernel)
theorem b18_C8x8:lv false b18_T b18_t 7 b18_D7 b18_D8 8:=lF (by decide +kernel)
theorem b18_C8x9:lv false b18_T b18_t 7 b18_D7 b18_D8 9:=lF (by decide +kernel)
theorem b18_C8x10:lv false b18_T b18_t 7 b18_D7 b18_D8 10:=lF (by decide +kernel)
theorem b18_C8x11:lv false b18_T b18_t 7 b18_D7 b18_D8 11:=lF (by decide +kernel)
theorem b18_C8x12:lv false b18_T b18_t 7 b18_D7 b18_D8 12:=lF (by decide +kernel)
theorem b18_C8x13:lv false b18_T b18_t 7 b18_D7 b18_D8 13:=lF (by decide +kernel)
theorem b18_C8x14:lv false b18_T b18_t 7 b18_D7 b18_D8 14:=lF (by decide +kernel)
theorem b18_C8x15:lv false b18_T b18_t 7 b18_D7 b18_D8 15:=lF (by decide +kernel)
theorem b18_C8x16:lv false b18_T b18_t 7 b18_D7 b18_D8 16:=lF (by decide +kernel)
theorem b18_C8x17:lv false b18_T b18_t 7 b18_D7 b18_D8 17:=lF (by decide +kernel)
theorem b18_C8x18:lv false b18_T b18_t 7 b18_D7 b18_D8 18:=lF (by decide +kernel)
theorem b18_C8x19:lv false b18_T b18_t 7 b18_D7 b18_D8 19:=lF (by decide +kernel)
theorem b18_C8x20:lv false b18_T b18_t 7 b18_D7 b18_D8 20:=lF (by decide +kernel)
theorem b18_C8x21:lv false b18_T b18_t 7 b18_D7 b18_D8 21:=lF (by decide +kernel)
theorem b18_C8x22:lv false b18_T b18_t 7 b18_D7 b18_D8 22:=lF (by decide +kernel)
theorem b18_C8x23:lv false b18_T b18_t 7 b18_D7 b18_D8 23:=lF (by decide +kernel)
theorem b18_C8x24:lv false b18_T b18_t 7 b18_D7 b18_D8 24:=lF (by decide +kernel)
theorem b18_C8x25:lv false b18_T b18_t 7 b18_D7 b18_D8 25:=lF (by decide +kernel)
theorem b18_C8x26:lv false b18_T b18_t 7 b18_D7 b18_D8 26:=lF (by decide +kernel)
theorem b18_C8x27:lv false b18_T b18_t 7 b18_D7 b18_D8 27:=lF (by decide +kernel)
theorem b18_C8x28:lv false b18_T b18_t 7 b18_D7 b18_D8 28:=lF (by decide +kernel)
theorem b18_C8x29:lv false b18_T b18_t 7 b18_D7 b18_D8 29:=lF (by decide +kernel)
theorem b18_C8x30:lv false b18_T b18_t 7 b18_D7 b18_D8 30:=lF (by decide +kernel)
theorem b18_C8x31:lv false b18_T b18_t 7 b18_D7 b18_D8 31:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I8 : LevelN false b18_T 8 b18_D8 := levelStep b18_B b18_W b18_I7 (chunks 24 b18_D8 32 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C8x0
  · exact b18_C8x1
  · exact b18_C8x2
  · exact b18_C8x3
  · exact b18_C8x4
  · exact b18_C8x5
  · exact b18_C8x6
  · exact b18_C8x7
  · exact b18_C8x8
  · exact b18_C8x9
  · exact b18_C8x10
  · exact b18_C8x11
  · exact b18_C8x12
  · exact b18_C8x13
  · exact b18_C8x14
  · exact b18_C8x15
  · exact b18_C8x16
  · exact b18_C8x17
  · exact b18_C8x18
  · exact b18_C8x19
  · exact b18_C8x20
  · exact b18_C8x21
  · exact b18_C8x22
  · exact b18_C8x23
  · exact b18_C8x24
  · exact b18_C8x25
  · exact b18_C8x26
  · exact b18_C8x27
  · exact b18_C8x28
  · exact b18_C8x29
  · exact b18_C8x30
  · exact b18_C8x31
  ))
theorem b18_C9x0:lv false b18_T b18_t 8 b18_D8 b18_D9 0:=lF (by decide +kernel)
theorem b18_C9x1:lv false b18_T b18_t 8 b18_D8 b18_D9 1:=lF (by decide +kernel)
theorem b18_C9x2:lv false b18_T b18_t 8 b18_D8 b18_D9 2:=lF (by decide +kernel)
theorem b18_C9x3:lv false b18_T b18_t 8 b18_D8 b18_D9 3:=lF (by decide +kernel)
theorem b18_C9x4:lv false b18_T b18_t 8 b18_D8 b18_D9 4:=lF (by decide +kernel)
theorem b18_C9x5:lv false b18_T b18_t 8 b18_D8 b18_D9 5:=lF (by decide +kernel)
theorem b18_C9x6:lv false b18_T b18_t 8 b18_D8 b18_D9 6:=lF (by decide +kernel)
theorem b18_C9x7:lv false b18_T b18_t 8 b18_D8 b18_D9 7:=lF (by decide +kernel)
theorem b18_C9x8:lv false b18_T b18_t 8 b18_D8 b18_D9 8:=lF (by decide +kernel)
theorem b18_C9x9:lv false b18_T b18_t 8 b18_D8 b18_D9 9:=lF (by decide +kernel)
theorem b18_C9x10:lv false b18_T b18_t 8 b18_D8 b18_D9 10:=lF (by decide +kernel)
theorem b18_C9x11:lv false b18_T b18_t 8 b18_D8 b18_D9 11:=lF (by decide +kernel)
theorem b18_C9x12:lv false b18_T b18_t 8 b18_D8 b18_D9 12:=lF (by decide +kernel)
theorem b18_C9x13:lv false b18_T b18_t 8 b18_D8 b18_D9 13:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I9 : LevelN false b18_T 9 b18_D9 := levelStep b18_B b18_W b18_I8 (chunks 24 b18_D9 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C9x0
  · exact b18_C9x1
  · exact b18_C9x2
  · exact b18_C9x3
  · exact b18_C9x4
  · exact b18_C9x5
  · exact b18_C9x6
  · exact b18_C9x7
  · exact b18_C9x8
  · exact b18_C9x9
  · exact b18_C9x10
  · exact b18_C9x11
  · exact b18_C9x12
  · exact b18_C9x13
  ))
theorem b18_C10x0:lv false b18_T b18_t 9 b18_D9 b18_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I10 : LevelN false b18_T 10 b18_D10 := levelStep b18_B b18_W b18_I9 (chunks 24 b18_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C10x0
  ))
theorem b18_C11x0:lv false b18_T b18_t 10 b18_D10 b18_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I11 : LevelN false b18_T 11 b18_D11 := levelStep b18_B b18_W b18_I10 (chunks 24 b18_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C11x0
  ))
theorem b18_L : LowN false b18_R b18_T 12 := lowSearch b18_B b18_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b18_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b18_T
theorem graph_proper : proper graph := (baseOK_ok b18_B).prop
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
  have b := baseOK_ok b18_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b18_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b18_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366920938449240934906814521147392 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [17, 16]⟩]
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
  exact excludes b18_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b8_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_106128__k12

theorem PEqualNP.Outside.V_meta_106128__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934906814521147392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934906814521147392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_106128__k12.wg, 18⟩, PEqualNP.Outside.V_meta_106128__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_106128__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_106128__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
