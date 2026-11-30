import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114980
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
  bif Nat.blt i 60 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 61 then (match t.seps[i-60]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 75 then (match t.kws[i-61]? with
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
  | i::l,c => bif Nat.blt i 60 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 61 then (match t.seps[i-60]? with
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
    cases h1 : Nat.blt i 60
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 61
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-60]? with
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
      cases h1 : Nat.blt i 60
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 61
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 75
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-61]? with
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
          cases hg : t.seps[i-60]? with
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
    (fun i _ ih c => bi (Nat.blt i 60)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 61)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 60))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 60)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 61)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 60))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 60 = i - 60 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-60]? <;> rfl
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
  bi (Nat.blt i 75) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 75
  · have g : ¬ i < 75 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 60 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 61 = false := by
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
def b0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def a0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def P4:=0xffffffffffffffff0000000000000000
def d3:=oA b0 c6
def d8:=oO b0 c6
def d0:=oD b0 c6
def d4:=oD c6 b0
def d5:=oA c5 c6
def d9:=oO c5 c6
def d1:=oD c5 c6
def d6:=oD c6 c5
def e0:=oA c5 b0
def e3:=oO c5 b0
def g4:=oD c5 b0
def g0:=oD b0 c5
def e5:=oA c0 c6
def e4:=oO c0 c6
def d7:=oD c0 c6
def d2:=oD c6 c0
def e6:=oA c0 b0
def e7:=oO c0 b0
def g6:=oD c0 b0
def g5:=oD b0 c0
def e8:=oA c0 c5
def e9:=oO c0 c5
def c9:=oD c0 c5
def c8:=oD c5 c0
def f2:=oA a0 c6
def f5:=oO a0 c6
def g8:=oD a0 c6
def g7:=oD c6 a0
def f3:=oA a0 b0
def f6:=oO a0 b0
def h7:=oD a0 b0
def g9:=oD b0 a0
def f4:=oA a0 c5
def f7:=oO a0 c5
def h9:=oD a0 c5
def h8:=oD c5 a0
def f8:=oA a0 c0
def f9:=oO a0 c0
def i3:=oD a0 c0
def i0:=oD c0 a0
def s6:=oA c7 c6
def P5:=oO c7 c6
def s7:=oA c7 b0
def P6:=oO c7 b0
def s8:=oA c7 c5
def P7:=oO c7 c5
def s5:=oA c7 a0
def w6:=oO c7 a0
def w5:=oA d3 c5
def R0:=oO d3 c5
def R1:=oD d3 c5
def A8:=oD c5 d3
def w7:=oA d3 c0
def R2:=oO d3 c0
def R3:=oD d3 c0
def A9:=oD c0 d3
def B0:=oA d3 a0
def x9:=oO d3 a0
def E6:=oD d3 a0
def R4:=oD a0 d3
def a8u:=oA d3 c7
def R5:=oA d8 c5
def w8:=oO d8 c5
def B1:=oD d8 c5
def R6:=oD c5 d8
def R7:=oA d8 c0
def w9:=oO d8 c0
def B2:=oD d8 c0
def R8:=oD c0 d8
def x2:=oA d8 a0
def R9:=oO d8 a0
def S0:=oD d8 a0
def E7:=oD a0 d8
def P8:=oA d8 c7
def s1:=oD d8 d3
def S7:=oA d0 c5
def l5:=oO d0 c5
def S8:=oD d0 c5
def i6:=oD c5 d0
def S9:=oA d0 c0
def l6:=oO d0 c0
def T0:=oD d0 c0
def l7:=oD c0 d0
def T1:=oA d0 a0
def F0:=oO d0 a0
def T2:=oD d0 a0
def F1:=oD a0 d0
def S1:=oA d4 c5
def k8:=oO d4 c5
def S2:=oD d4 c5
def k9:=oD c5 d4
def S3:=oA d4 c0
def l0:=oO d4 c0
def S4:=oD d4 c0
def l4:=oD c0 d4
def S5:=oA d4 a0
def E8:=oO d4 a0
def S6:=oD d4 a0
def E9:=oD a0 d4
def T3:=oO d5 b0
def B3:=oD b0 d5
def x3:=oA d5 c0
def T4:=oO d5 c0
def T5:=oD d5 c0
def y0:=oD c0 d5
def B4:=oA d5 a0
def y1:=oO d5 a0
def F2:=oD d5 a0
def T6:=oD a0 d5
def a8v:=oA d5 c7
def X1:=oO d5 d3
def a0Q:=oD d8 d5
def q2:=oO d5 d4
def T7:=oA d9 b0
def B5:=oD d9 b0
def T8:=oA d9 c0
def x4:=oO d9 c0
def y2:=oD d9 c0
def T9:=oD c0 d9
def x5:=oA d9 a0
def U0:=oO d9 a0
def U1:=oD d9 a0
def F3:=oD a0 d9
def P9:=oA d9 c7
def a0K:=oD d9 d3
def W7:=oA d9 d8
def q5:=oD d9 d0
def s2:=oD d9 d5
def m6:=oO d1 b0
def i7:=oD b0 d1
def U6:=oA d1 c0
def m7:=oO d1 c0
def U7:=oD d1 c0
def m8:=oD c0 d1
def U8:=oA d1 a0
def F6:=oO d1 a0
def U9:=oD d1 a0
def F7:=oD a0 d1
def q1:=oD d8 d1
def z0:=oO d1 d0
def l8:=oO d6 b0
def l9:=oD b0 d6
def U2:=oA d6 c0
def m0:=oO d6 c0
def U3:=oD d6 c0
def m5:=oD c0 d6
def U4:=oA d6 a0
def F4:=oO d6 a0
def U5:=oD d6 a0
def F5:=oD a0 d6
def q6:=oO d6 d3
def y7:=oO d6 d4
def x6:=oA e0 c0
def W8:=oO e0 c0
def W9:=oD e0 c0
def y8:=oD c0 e0
def B8:=oA e0 a0
def y9:=oO e0 a0
def H2:=oD e0 a0
def X0:=oD a0 e0
def a8A:=oA e0 c7
def a0T:=oD d8 e0
def a22:=oD d9 e0
def X2:=oA e3 c0
def x7:=oO e3 c0
def z1:=oD e3 c0
def X3:=oD c0 e3
def x8:=oA e3 a0
def X4:=oO e3 a0
def X5:=oD e3 a0
def H3:=oD a0 e3
def Q2:=oA e3 c7
def a0N:=oD e3 d3
def a1X:=oD e3 d5
def A3:=oD e3 e0
def Y0:=oA g4 c0
def q7:=oO g4 c0
def Y1:=oD g4 c0
def q8:=oD c0 g4
def Y2:=oA g4 a0
def H6:=oO g4 a0
def Y3:=oD g4 a0
def H7:=oD a0 g4
def X6:=oA g0 c0
def q3:=oO g0 c0
def X7:=oD g0 c0
def q4:=oD c0 g0
def X8:=oA g0 a0
def H4:=oO g0 a0
def X9:=oD g0 a0
def H5:=oD a0 g0
def V0:=oO e5 b0
def B6:=oD b0 e5
def V1:=oO e5 c5
def y3:=oD c5 e5
def V2:=oA e5 a0
def y4:=oO e5 a0
def F8:=oD e5 a0
def V3:=oD a0 e5
def Y8:=oO e5 d3
def a0R:=oD d8 e5
def r0:=oO e5 d4
def a0a:=oO e5 d5
def a20:=oD d9 e5
def p0:=oO e5 d6
def F9:=oA e4 b0
def B7:=oD e4 b0
def G0:=oA e4 c5
def y5:=oD e4 c5
def y6:=oA e4 a0
def V4:=oO e4 a0
def V5:=oD e4 a0
def G1:=oD a0 e4
def a0L:=oD e4 d3
def Y4:=oA e4 d8
def r7:=oD e4 d0
def a1V:=oD e4 d5
def a06:=oA e4 d9
def p5:=oD e4 d1
def s3:=oD e4 e5
def n6:=oO d7 b0
def n7:=oD b0 d7
def n8:=oO d7 c5
def n9:=oD c5 d7
def V8:=oA d7 a0
def G4:=oO d7 a0
def V9:=oD d7 a0
def G5:=oD a0 d7
def q9:=oD d8 d7
def z5:=oO d7 d0
def o9:=oD d9 d7
def A1:=oO d7 d1
def m9:=oO d2 b0
def n0:=oD b0 d2
def n4:=oO d2 c5
def n5:=oD c5 d2
def V6:=oA d2 a0
def G2:=oO d2 a0
def V7:=oD d2 a0
def G3:=oD a0 d2
def r8:=oO d2 d3
def z2:=oO d2 d4
def p6:=oO d2 d5
def z9:=oO d2 d6
def Y5:=oO e6 c5
def z3:=oD c5 e6
def Y6:=oA e6 a0
def z4:=oO e6 a0
def H8:=oD e6 a0
def Y7:=oD a0 e6
def a0U:=oD d8 e6
def a0b:=oO e6 e0
def N1:=oD e3 e6
def p4:=oO e6 g0
def a2Q:=oD e4 e6
def Y9:=oA e7 c5
def z6:=oD e7 c5
def z8:=oA e7 a0
def Z0:=oO e7 a0
def Z1:=oD e7 a0
def H9:=oD a0 e7
def a0O:=oD e7 d3
def M8:=oD e7 e0
def a07:=oA e7 e3
def p7:=oD e7 g4
def a2M:=oD e7 e5
def A4:=oD e7 e6
def r9:=oO g6 c5
def s0:=oD c5 g6
def Z4:=oA g6 a0
def I2:=oO g6 a0
def Z5:=oD g6 a0
def I3:=oD a0 g6
def p3:=oD e3 g6
def C0:=oO g6 g4
def r5:=oO g5 c5
def r6:=oD c5 g5
def Z2:=oA g5 a0
def I0:=oO g5 a0
def Z3:=oD g5 a0
def I1:=oD a0 g5
def p8:=oO g5 e0
def B9:=oO g5 g0
def a08:=oA e8 a0
def A0:=oO e8 a0
def I6:=oD e8 a0
def a09:=oD a0 e8
def a24:=oD d9 e8
def N2:=oD e3 e8
def a2S:=oD e4 e8
def O2:=oD e7 e8
def A2:=oA e9 a0
def a0c:=oO e9 a0
def a0d:=oD e9 a0
def I7:=oD a0 e9
def a1Y:=oD e9 d5
def M9:=oD e9 e0
def a2N:=oD e9 e5
def O0:=oD e9 e6
def s4:=oD e9 e8
def a0g:=oA c9 a0
def J0:=oO c9 a0
def a0h:=oD c9 a0
def J1:=oD a0 c9
def a0e:=oA c8 a0
def I8:=oO c8 a0
def a0f:=oD c8 a0
def I9:=oD a0 c8
def i8:=oO f2 b0
def s9:=oD b0 f2
def o0:=oO f2 c5
def t0:=oD c5 f2
def i9:=oO f2 c0
def t7:=oD c0 f2
def a8w:=oA f2 c7
def a8x:=oO f2 c7
def j4:=oO f2 d3
def a0S:=oO f2 d0
def I4:=oO f2 d4
def j9:=oO f2 d5
def a21:=oO f2 d1
def J2:=oO f2 d6
def k5:=oO f2 e5
def a2P:=oO f2 d7
def J6:=oO f2 d2
def j0:=oA f5 b0
def t8:=oD f5 b0
def o5:=oA f5 c5
def t9:=oD f5 c5
def j1:=oA f5 c0
def u2:=oD f5 c0
def a8y:=oA f5 c7
def j2:=oA f5 d8
def I5:=oD f5 d0
def a0M:=oD f5 d4
def j6:=oA f5 d9
def J4:=oD f5 d1
def a1W:=oD f5 d6
def k2:=oA f5 e4
def J8:=oD f5 d7
def a2L:=oD f5 d2
def p9:=oD f5 f2
def G9:=oO g8 b0
def W4:=oD b0 g8
def H0:=oO g8 c5
def W5:=oD c5 g8
def H1:=oO g8 c0
def W6:=oD c0 g8
def Z6:=oD d8 g8
def u6:=oO g8 d0
def a0i:=oD d9 g8
def v2:=oO g8 d1
def a0q:=oD e4 g8
def v8:=oO g8 d7
def W0:=oO g7 b0
def G6:=oD b0 g7
def W2:=oO g7 c5
def G7:=oD c5 g7
def W3:=oO g7 c0
def G8:=oD c0 g7
def a01:=oO g7 d3
def u3:=oO g7 d4
def a0m:=oO g7 d5
def u9:=oO g7 d6
def a0u:=oO g7 e5
def v5:=oO g7 d2
def j3:=oO f3 c5
def u4:=oD c5 f3
def o6:=oO f3 c0
def u5:=oD c0 f3
def a8B:=oA f3 c7
def a8C:=oO f3 c7
def a0V:=oO f3 d4
def k0:=oO f3 e0
def a3S:=oO f3 g4
def a0k:=oO f3 g0
def k6:=oO f3 e6
def a4C:=oO f3 g6
def a0s:=oO f3 g5
def j5:=oA f6 c5
def u7:=oD f6 c5
def o8:=oA f6 c0
def u8:=oD f6 c0
def a8D:=oA f6 c7
def a0P:=oD f6 d0
def j7:=oA f6 e3
def a0n:=oD f6 g4
def a3P:=oD f6 g0
def k3:=oA f6 e7
def a0v:=oD f6 g6
def a4z:=oD f6 g5
def q0:=oD f6 f3
def a02:=oO h7 c5
def a03:=oD c5 h7
def a04:=oO h7 c0
def a05:=oD c0 h7
def a0j:=oD e3 h7
def v3:=oO h7 g4
def a0r:=oD e7 h7
def v9:=oO h7 g6
def Z7:=oO g9 c5
def Z8:=oD c5 g9
def Z9:=oO g9 c0
def a00:=oD c0 g9
def a0o:=oO g9 e0
def v0:=oO g9 g0
def a0w:=oO g9 e6
def v6:=oO g9 g5
def j8:=oO f4 c0
def v1:=oD c0 f4
def a8F:=oA f4 c7
def a8G:=oO f4 c7
def a25:=oO f4 d6
def a3T:=oO f4 g0
def k7:=oO f4 e8
def a5B:=oO f4 c9
def J7:=oO f4 c8
def k1:=oA f7 c0
def v4:=oD f7 c0
def a8H:=oA f7 c7
def a1Z:=oD f7 d1
def a3Q:=oD f7 g4
def k4:=oA f7 e9
def J9:=oD f7 c9
def a5x:=oD f7 c8
def i4:=oD f7 f4
def J5:=oO h9 c0
def a0p:=oD c0 h9
def a0t:=oD e9 h9
def w0:=oO h9 c9
def a0l:=oO h8 c0
def J3:=oD c0 h8
def a0x:=oO h8 e8
def v7:=oO h8 c8
def a2U:=oO f8 d2
def a4E:=oO f8 g5
def a5C:=oO f8 c8
def a2O:=oD f9 d7
def a4A:=oD f9 g6
def a5y:=oD f9 c9
def i5:=oD f9 f8
def D7:=oO s6 b0
def D8:=oO s6 c5
def a8z:=oO s6 a0
def Q3:=oO s6 d3
def Q5:=oO s6 d5
def w3:=oO s6 f2
def Q0:=oA P5 b0
def Q1:=oA P5 c5
def A5:=oA P5 c0
def D9:=oA P5 a0
def E0:=oA P5 d8
def E3:=oA P5 d9
def a8M:=oA P5 e6
def a8N:=oA P5 e8
def Q7:=oA P5 f5
def E1:=oO s7 c5
def a8E:=oO s7 a0
def Q6:=oO s7 e0
def w4:=oO s7 f3
def Q4:=oA P6 c5
def A6:=oA P6 c0
def E2:=oA P6 a0
def E4:=oA P6 e3
def a8R:=oA P6 e5
def a8S:=oA P6 e8
def Q8:=oA P6 f6
def a8I:=oO s8 a0
def w2:=oO s8 f4
def A7:=oA P7 c0
def E5:=oA P7 a0
def a8W:=oA P7 e5
def a8X:=oA P7 e6
def Q9:=oA P7 f7
def w1:=oA w6 c0
def a8Y:=oA w6 e5
def a8Z:=oA w6 e6
def a90:=oA w6 e8
def a6L:=oD d8 w5
def a6M:=oD d9 w5
def M5:=oO w5 d2
def K9:=oO w5 g5
def K1:=oO w5 c8
def M6:=oO w5 f2
def L0:=oO w5 f3
def K2:=oO w5 f4
def a0B:=oD R0 c9
def a0E:=oA R0 f7
def a0y:=oO R1 c0
def a0z:=oD c0 R1
def a0D:=oD e9 R1
def a0I:=oO R1 h9
def a0A:=oO A8 c0
def K0:=oD c0 A8
def a6N:=oD d8 A8
def a0C:=oO A8 e8
def a0F:=oO A8 h8
def a6O:=oD d8 w7
def N7:=oO w7 d6
def L7:=oO w7 g0
def a6P:=oD e4 w7
def N8:=oO w7 f2
def L8:=oO w7 f3
def K3:=oO w7 f8
def a0G:=oA R2 f9
def a0J:=oO R3 i3
def a6Q:=oD d8 A9
def a0H:=oO A9 i0
def a8O:=oO B0 s6
def a8J:=oO B0 s7
def a6R:=oA x9 d8
def a6S:=oD d8 E6
def a56:=oO E6 d6
def a3m:=oO E6 g0
def a5a:=oO E6 d2
def a3q:=oO E6 g5
def a18:=oO R5 c8
def a1b:=oO R5 f4
def a6T:=oD w8 d3
def a6W:=oD w8 d5
def N3:=oD w8 d7
def L3:=oD w8 g6
def K5:=oD w8 c9
def N4:=oA w8 f5
def L4:=oA w8 f6
def K6:=oA w8 f7
def C1:=oD w8 R1
def K4:=oO B1 c0
def a0W:=oD c0 B1
def a17:=oD e9 B1
def a1c:=oO B1 h9
def a0X:=oO R6 c0
def a0Y:=oD c0 R6
def a0Z:=oO R6 e8
def a19:=oO R6 h8
def C3:=oO R6 w5
def a1d:=oO R7 f8
def a6U:=oD w9 d3
def O3:=oD w9 d1
def M1:=oD w9 g4
def a6X:=oD w9 e5
def O4:=oA w9 f5
def M2:=oA w9 f6
def K7:=oA w9 f9
def C2:=oD w9 R3
def a1e:=oO B2 i3
def a1a:=oO R8 i0
def C4:=oO R8 w7
def a6V:=oO E7 d3
def a5i:=oO E7 d1
def a3y:=oO E7 g4
def a5m:=oO E7 d7
def a3C:=oO E7 g6
def a1v:=oO S7 c0
def a1w:=oD c0 S7
def a3I:=oD e4 S7
def a3N:=oO S7 g8
def a7S:=oD w8 S7
def a71:=oD l5 d4
def O1:=oO l5 d7
def a7a:=oD l5 g6
def a2D:=oO l5 g5
def a1z:=oA l5 e9
def a1B:=oD l5 c9
def a5e:=oD f5 l5
def a3h:=oO l5 f3
def a7b:=oA l5 f6
def a1D:=oA l5 f7
def a1H:=oD l5 h9
def C7:=oD l5 A8
def a1x:=oO S8 c0
def a1y:=oD c0 S8
def a26:=oO S8 e6
def a29:=oO S8 g9
def a6Y:=oO i6 d4
def a4B:=oD i6 d7
def a7c:=oO i6 d2
def L6:=oD i6 g5
def a1C:=oO i6 e8
def a1A:=oO i6 c8
def a7d:=oO i6 f2
def a5d:=oA i6 f5
def a3i:=oD i6 f3
def a1I:=oO i6 f4
def a1E:=oO i6 h8
def a4s:=oD d9 S9
def a4x:=oO S9 g8
def a84:=oD w9 S9
def a77:=oD l6 d4
def N0:=oO l6 d1
def a7e:=oD l6 g4
def a1L:=oO l6 g0
def a5g:=oD f5 l6
def a3j:=oO l6 f3
def a7f:=oA l6 f6
def a1F:=oA l6 f9
def a1J:=oD l6 i3
def D1:=oD l6 A9
def a2T:=oO T0 e0
def a2V:=oO T0 g9
def a74:=oO l7 d4
def a3R:=oD l7 d1
def a7g:=oO l7 d6
def K8:=oD l7 g0
def a7h:=oO l7 f2
def a5f:=oA l7 f5
def a3k:=oD l7 f3
def a1K:=oO l7 f8
def a1G:=oO l7 i0
def a3x:=oO T1 e0
def a3B:=oO T1 e6
def a7L:=oO T1 E6
def a8b:=oD F0 x2
def a55:=oD d9 T2
def a59:=oD e4 T2
def a1f:=oO S1 c0
def a1g:=oD c0 S1
def a1O:=oD e7 S1
def a1T:=oO S1 h7
def C5:=oD w8 S1
def a6Z:=oD k8 d7
def a4r:=oO k8 d2
def M0:=oO k8 g6
def a1j:=oA k8 e9
def a1l:=oD k8 c9
def a51:=oO k8 f2
def a70:=oA k8 f5
def a3u:=oD f6 k8
def a1n:=oA k8 f7
def a1r:=oD k8 h9
def a7U:=oD k8 A8
def a1h:=oO S2 c0
def a1i:=oD c0 S2
def a3U:=oO S2 e5
def a3X:=oO S2 g7
def N6:=oD k9 d2
def a2R:=oD k9 g6
def a72:=oO k9 g5
def a1m:=oO k9 e8
def a1k:=oO k9 c8
def a52:=oD k9 f2
def a73:=oO k9 f3
def a3t:=oA k9 f6
def a1s:=oO k9 f4
def a1o:=oO k9 h8
def a2E:=oD e3 S3
def a2J:=oO S3 h7
def C9:=oD w9 S3
def a75:=oD l0 d1
def a3F:=oO l0 d6
def L2:=oO l0 g4
def a53:=oO l0 f2
def a76:=oA l0 f5
def a3w:=oD f6 l0
def a1p:=oA l0 f9
def a1t:=oD l0 i3
def a86:=oD l0 A9
def a4D:=oO S4 d5
def a4F:=oO S4 g7
def M4:=oD l4 d6
def a23:=oD l4 g4
def a78:=oO l4 g0
def a54:=oD l4 f2
def a79:=oO l4 f3
def a3v:=oA l4 f6
def a1u:=oO l4 f8
def a1q:=oO l4 i0
def a5h:=oO S5 d5
def a5l:=oO S5 e5
def a8a:=oO S5 E6
def a7M:=oD E8 x2
def a3l:=oD e3 S6
def a3p:=oD e7 S6
def a1M:=oD T3 g6
def a1P:=oA T3 f6
def a1N:=oO B3 e6
def a1Q:=oO B3 g9
def O7:=oO x3 d4
def a7i:=oD d9 x3
def a7j:=oD e4 x3
def a7k:=oD e9 x3
def O8:=oO x3 f2
def L9:=oO x3 f4
def L1:=oO x3 f8
def a1R:=oA T4 f9
def a1U:=oO T5 i3
def a7l:=oD d9 y0
def a1S:=oO y0 i0
def a8T:=oO B4 s6
def a8K:=oO B4 s8
def a7m:=oA y1 d9
def a64:=oO F2 d4
def a7n:=oD d9 F2
def a68:=oO F2 d2
def a3s:=oO F2 c8
def a3W:=oO X1 d2
def a3Z:=oO X1 f2
def a46:=oO q2 e5
def a44:=oO q2 d2
def a4c:=oO q2 f2
def a48:=oO q2 g7
def a28:=oO T7 g5
def a2b:=oO T7 f3
def a27:=oD e7 B5
def a2c:=oO B5 h7
def a2d:=oO T8 f8
def P1:=oD x4 d0
def a7o:=oD x4 d5
def a7q:=oD x4 e5
def a7r:=oD x4 e8
def P2:=oA x4 f5
def M3:=oA x4 f7
def L5:=oA x4 f9
def C6:=oD x4 T5
def a2e:=oO y2 i3
def a2a:=oO T9 i0
def C8:=oO T9 x3
def a6g:=oO F3 d0
def a7p:=oO F3 d5
def a6k:=oO F3 d7
def a3E:=oO F3 c9
def a3G:=oD W7 d7
def a3J:=oA W7 f5
def a4f:=oA q5 e4
def a4h:=oD q5 d7
def a4j:=oA q5 f5
def a4n:=oD q5 g8
def P0:=oO m6 d7
def a2r:=oA m6 e7
def a2t:=oD m6 g6
def a6c:=oD f5 m6
def a2v:=oA m6 f6
def a2z:=oD m6 h7
def a5z:=oD i7 d7
def a7z:=oO i7 d2
def a2u:=oO i7 e6
def a2s:=oO i7 g5
def a7A:=oO i7 f2
def a6b:=oA i7 f5
def a2A:=oO i7 f3
def a2w:=oO i7 g9
def a5q:=oD d8 U6
def a5v:=oO U6 g8
def D3:=oD x4 U6
def a7w:=oD m7 d6
def a7B:=oD m7 g0
def a6e:=oD f5 m7
def a3n:=oO m7 f4
def a7C:=oA m7 f7
def a2x:=oA m7 f9
def a2B:=oD m7 i3
def D2:=oD m7 y0
def a2W:=oO U7 h8
def a7u:=oO m8 d6
def a7D:=oO m8 f2
def a6d:=oA m8 f5
def a3o:=oD m8 f4
def a2C:=oO m8 f8
def a2y:=oO m8 i0
def a3D:=oO U8 e8
def a8i:=oD F6 x5
def a63:=oD d8 U9
def a67:=oD e4 U9
def a43:=oA q1 e4
def a45:=oD q1 d7
def a47:=oA q1 f5
def a4b:=oD q1 g8
def a3V:=oD e4 z0
def a40:=oO z0 g8
def a7s:=oD l8 d7
def a5p:=oO l8 d2
def a2f:=oA l8 e7
def a2h:=oD l8 g6
def a5Z:=oO l8 f2
def a7t:=oA l8 f5
def a2j:=oA l8 f6
def a2n:=oD l8 h7
def O6:=oD l9 d2
def a2i:=oO l9 e6
def a2g:=oO l9 g5
def a60:=oD l9 f2
def a2o:=oO l9 f3
def a2k:=oO l9 g9
def a2K:=oO U2 h9
def D0:=oD x4 U2
def a61:=oO m0 f2
def a7v:=oA m0 f5
def a3A:=oD f7 m0
def a2l:=oA m0 f9
def a2p:=oD m0 i3
def D5:=oD m0 y0
def a5A:=oO U3 d3
def a5D:=oO U3 g7
def a7x:=oO m5 g4
def a62:=oD m5 f2
def a7y:=oO m5 f4
def a3z:=oA m5 f7
def a2q:=oO m5 f8
def a2m:=oO m5 i0
def a6f:=oO U4 d3
def a6j:=oO U4 e5
def a8h:=oO U4 F2
def a3r:=oD e9 U5
def a4i:=oO q6 e5
def a4g:=oO q6 d2
def a4o:=oO q6 f2
def a4k:=oO q6 g7
def a3H:=oO y7 e5
def a3K:=oO y7 g7
def a7P:=oD e9 x6
def O9:=oO x6 f3
def N9:=oO x6 f4
def M7:=oO x6 f8
def a3L:=oA W8 f9
def a3O:=oO W9 i3
def a7Q:=oD e3 y8
def a3M:=oO y8 i0
def a8U:=oO B8 s7
def a8P:=oO B8 s8
def a7R:=oA y9 e3
def a6a:=oO H2 g5
def a5c:=oO H2 c8
def a41:=oO X2 f8
def a7W:=oD x7 e8
def P3:=oA x7 f6
def O5:=oA x7 f7
def N5:=oA x7 f9
def a8t:=oD x7 x6
def a7T:=oD x7 W9
def a42:=oO z1 i3
def a3Y:=oO X3 i0
def a7V:=oO X3 x6
def a6m:=oO H3 g6
def a5o:=oO H3 c9
def a5w:=oO Y0 h7
def D4:=oD x7 Y0
def a7Z:=oD q7 g0
def a6i:=oD f6 q7
def a57:=oO q7 f4
def a81:=oA q7 f7
def a4l:=oA q7 f9
def a4p:=oD q7 i3
def a87:=oD q7 y8
def a4G:=oO Y1 h8
def a7X:=oO q8 g0
def a82:=oO q8 f3
def a6h:=oA q8 f6
def a58:=oD q8 f4
def a4q:=oO q8 f8
def a4m:=oO q8 i0
def a5n:=oO Y2 e8
def a8c:=oO Y2 H2
def a8k:=oD H6 x8
def a69:=oD e7 Y3
def a4y:=oO X6 h9
def a85:=oD x7 X6
def a65:=oO q3 f3
def a7Y:=oA q3 f6
def a5k:=oD f7 q3
def a49:=oA q3 f9
def a4d:=oD q3 i3
def D6:=oD q3 y8
def a5E:=oO X7 g9
def a66:=oD q4 f3
def a80:=oO q4 f4
def a5j:=oA q4 f7
def a4e:=oO q4 f8
def a4a:=oO q4 i0
def a6l:=oO X8 e6
def a8j:=oO X8 H2
def a8d:=oD H4 x8
def a5b:=oD e9 X9
def a2F:=oA V0 f6
def a2G:=oO B6 g9
def a2H:=oA V1 f7
def a2I:=oO y3 h8
def a7E:=oA y4 e4
def a6s:=oO F8 d4
def a6w:=oO F8 d6
def a7F:=oD e4 F8
def a4H:=oO Y8 f2
def a4Q:=oO r0 f2
def a4M:=oO r0 g7
def a5F:=oO a0a f2
def a5O:=oO p0 f2
def a5K:=oO p0 g7
def a2X:=oO F9 f3
def a2Y:=oO B7 h7
def a2Z:=oO G0 f4
def a30:=oO y5 h9
def a6E:=oO G1 d0
def a6I:=oO G1 d1
def a7G:=oO G1 e5
def a4t:=oA Y4 f5
def a4T:=oA r7 f5
def a4X:=oD r7 g8
def a5r:=oA a06 f5
def a5R:=oA p5 f5
def a5V:=oD p5 g8
def a6A:=oD f5 n6
def a39:=oA n6 f6
def a3d:=oD n6 h7
def a7J:=oO n7 f2
def a6z:=oA n7 f5
def a3e:=oO n7 f3
def a3a:=oO n7 g9
def a6C:=oD f5 n8
def a3b:=oA n8 f7
def a3f:=oD n8 h9
def a7K:=oO n9 f2
def a6B:=oA n9 f5
def a3g:=oO n9 f4
def a3c:=oO n9 h8
def a7N:=oO V8 F8
def a8o:=oD G4 y6
def a6r:=oD d8 V9
def a6v:=oD d9 V9
def a4L:=oA q9 f5
def a4P:=oD q9 g8
def a4I:=oO z5 g8
def a5J:=oA o9 f5
def a5N:=oD o9 g8
def a5G:=oO A1 g8
def a6n:=oO m9 f2
def a7H:=oA m9 f5
def a31:=oA m9 f6
def a35:=oD m9 h7
def a6o:=oD n0 f2
def a36:=oO n0 f3
def a32:=oO n0 g9
def a6p:=oO n4 f2
def a7I:=oA n4 f5
def a33:=oA n4 f7
def a37:=oD n4 h9
def a6q:=oD n5 f2
def a38:=oO n5 f4
def a34:=oO n5 h8
def a6D:=oO V6 d3
def a6H:=oO V6 d5
def a8n:=oO V6 F8
def a7O:=oD G2 y6
def a4Y:=oO r8 f2
def a4U:=oO r8 g7
def a4u:=oO z2 g7
def a5W:=oO p6 f2
def a5S:=oO p6 g7
def a5s:=oO z9 g7
def a4v:=oA Y5 f7
def a4w:=oO z3 h8
def a83:=oA z4 e7
def a6y:=oO H8 g0
def a5H:=oO a0b f3
def a5Q:=oO p4 f3
def a5M:=oO p4 g9
def a4J:=oO Y9 f4
def a4K:=oO z6 h9
def a6K:=oO H9 g4
def a5t:=oA a07 f6
def a5T:=oA p7 f6
def a5X:=oD p7 h7
def a6G:=oD f6 r9
def a4V:=oA r9 f7
def a4Z:=oD r9 h9
def a89:=oO s0 f3
def a6F:=oA s0 f6
def a50:=oO s0 f4
def a4W:=oO s0 h8
def a8q:=oD I2 z8
def a6x:=oD e3 Z5
def a5L:=oA p3 f6
def a5P:=oD p3 h7
def a5I:=oO C0 h7
def a6t:=oO r5 f3
def a88:=oA r5 f6
def a4N:=oA r5 f7
def a4R:=oD r5 h9
def a6u:=oD r6 f3
def a4S:=oO r6 f4
def a4O:=oO r6 h8
def a6J:=oO Z2 e0
def a8p:=oO Z2 H8
def a5Y:=oO p8 f3
def a5U:=oO p8 g9
def a5u:=oO B9 g9
def a8e:=oA A0 e9
def a8f:=oD e9 I6
def a8g:=oO I7 e8
def a8l:=oO a0g I6
def a8s:=oD J0 A2
def a8r:=oO a0e I6
def a8m:=oD I8 A2
def a8L:=oA a8x c0
def a8Q:=oA a8C c0
def a8V:=oA a8G c0
def b0_T : Nat := 0xfffe8000fffe8000fffe8000fffe8000
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,1,17)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,13),(0,11),(0,7),(0,10),(0,6)],0x5e8000005e8000005e8000005e80000000000000000000000000000000000005fe800005fe800005fe800005fe80000000000000000000000000000000000000be800000be800000be800000be8000000000000000000000000000000000000bfe80000bfe80000bfe80000bfe8000000000000000000000000000000000002ffe80002ffe80002ffe80002ffe8000000000000000000000000000000000007ffe00007ffe00007ffe00007ffe000000000000000000000000000000000000017e8000017e8000017e8000017e8000000000000000000000000000000000000016800000168000001680000016800000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028000))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [75]
def b0_P : List Nat := []
noncomputable def b0_D7 : List StD := ([
([c6,b0,c5,c0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D6 : List StD := ([
([g7,c6,b0,c5,c0,a0],0x1000000000000000),
([g9,c6,b0,c5,c0,a0],0x1000000000000000),
([h8,c6,b0,c5,c0,a0],0x1000000000000000),
([i0,c6,b0,c5,c0,a0],0x1000000000000000),
([d2,c6,b0,c5,c0,a0],0x1000000000000000),
([g5,c6,b0,c5,c0,a0],0x1000000000000000),
([c8,c6,b0,c5,c0,a0],0x1000000000000000),
([i3,c6,b0,c5,c0,a0],0x1000000000000000),
([d6,c6,b0,c5,c0,a0],0x1000000000000000),
([g0,c6,b0,c5,c0,a0],0x1000000000000000),
([c9,c6,b0,c5,c0,a0],0x1000000000000000),
([h9,c6,b0,c5,c0,a0],0x1000000000000000),
([d4,c6,b0,c5,c0,a0],0x1000000000000000),
([g4,c6,b0,c5,c0,a0],0x1000000000000000),
([g6,c6,b0,c5,c0,a0],0x1000000000000000),
([h7,c6,b0,c5,c0,a0],0x1000000000000000),
([d0,c6,b0,c5,c0,a0],0x1000000000000000),
([d1,c6,b0,c5,c0,a0],0x1000000000000000),
([d7,c6,b0,c5,c0,a0],0x1000000000000000),
([g8,c6,b0,c5,c0,a0],0x1000000000000000),
([d3,c6,b0,c5,c0,a0],0x1000000000000000),
([d5,c6,b0,c5,c0,a0],0x1000000000000000),
([e5,c6,b0,c5,c0,a0],0x1000000000000000),
([f2,c6,b0,c5,c0,a0],0x1000000000000000),
([c6,e0,b0,c5,c0,a0],0x1000000000000000),
([c6,e6,b0,c5,c0,a0],0x1000000000000000),
([c6,f3,b0,c5,c0,a0],0x1000000000000000),
([c6,b0,d8,c5,c0,a0],0x1000000000000000),
([c6,b0,e8,c5,c0,a0],0x1000000000000000),
([c6,b0,f4,c5,c0,a0],0x1000000000000000),
([c6,b0,c5,d9,c0,a0],0x1000000000000000),
([c6,b0,c5,e3,c0,a0],0x1000000000000000),
([c6,b0,c5,f8,c0,a0],0x1000000000000000),
([c6,b0,c5,c0,e4,a0],0x1000000000000000),
([c6,b0,c5,c0,e7,a0],0x1000000000000000),
([c6,b0,c5,c0,e9,a0],0x1000000000000000),
([c6,b0,c5,c0,a0,f5],0x1000000000000000),
([c6,b0,c5,c0,a0,f6],0x1000000000000000),
([c6,b0,c5,c0,a0,f7],0x1000000000000000),
([c6,b0,c5,c0,a0,f9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([i0,i3,c6,b0,c5],0x10000000000),
([h8,h9,c6,b0,c0],0x10000000000),
([g9,h7,c6,c5,c0],0x10000000000),
([g7,g8,b0,c5,c0],0x10000000000),
([c8,c9,c6,b0,a0],0x10000000000),
([d2,d7,b0,c5,a0],0x10000000000),
([u2,c6,b0,c5,a0],0x10000000000),
([u8,c6,b0,c5,a0],0x10000000000),
([v4,c6,b0,c5,a0],0x10000000000),
([v1,c6,b0,c5,a0],0x10000000000),
([u5,c6,b0,c5,a0],0x10000000000),
([t7,c6,b0,c5,a0],0x10000000000),
([c6,m8,b0,c5,a0],0x10000000000),
([c6,l7,b0,c5,a0],0x10000000000),
([c6,b0,q8,c5,a0],0x10000000000),
([c6,b0,l4,c5,a0],0x10000000000),
([c6,b0,c5,q4,a0],0x10000000000),
([c6,b0,c5,m5,a0],0x10000000000),
([c6,b0,c5,j1,a0],0x10000000000),
([c6,b0,c5,o8,a0],0x10000000000),
([c6,b0,c5,k1,a0],0x10000000000),
([d6,d1,b0,c0,a0],0x10000000000),
([v7,c6,b0,c0,a0],0x10000000000),
([t9,c6,b0,c0,a0],0x10000000000),
([u7,c6,b0,c0,a0],0x10000000000),
([w0,c6,b0,c0,a0],0x10000000000),
([u4,c6,b0,c0,a0],0x10000000000),
([t0,c6,b0,c0,a0],0x10000000000),
([n9,c6,b0,c0,a0],0x10000000000),
([c6,i6,b0,c0,a0],0x10000000000),
([c6,s0,b0,c0,a0],0x10000000000),
([c6,b0,k9,c0,a0],0x10000000000),
([c6,b0,r6,c0,a0],0x10000000000),
([c6,b0,n5,c0,a0],0x10000000000),
([c6,b0,o5,c0,a0],0x10000000000),
([c6,b0,j5,c0,a0],0x10000000000),
([d4,d0,c5,c0,a0],0x10000000000),
([v6,c6,c5,c0,a0],0x10000000000),
([v0,c6,c5,c0,a0],0x10000000000),
([t8,c6,c5,c0,a0],0x10000000000),
([v3,c6,c5,c0,a0],0x10000000000),
([v9,c6,c5,c0,a0],0x10000000000),
([s9,c6,c5,c0,a0],0x10000000000),
([n7,c6,c5,c0,a0],0x10000000000),
([i7,c6,c5,c0,a0],0x10000000000),
([c6,b0,k7,c0,a0],0x10000000000),
([c6,p8,c5,c0,a0],0x10000000000),
([c6,l9,c5,c0,a0],0x10000000000),
([c6,p4,c5,c0,a0],0x10000000000),
([c6,n0,c5,c0,a0],0x10000000000),
([c6,j0,c5,c0,a0],0x10000000000),
([c6,k0,c5,c0,a0],0x10000000000),
([v5,b0,c5,c0,a0],0x10000000000),
([u9,b0,c5,c0,a0],0x10000000000),
([u3,b0,c5,c0,a0],0x10000000000),
([u6,b0,c5,c0,a0],0x10000000000),
([v2,b0,c5,c0,a0],0x10000000000),
([v8,b0,c5,c0,a0],0x10000000000),
([r8,b0,c5,c0,a0],0x10000000000),
([q6,b0,c5,c0,a0],0x10000000000),
([c6,k6,c5,c0,a0],0x10000000000),
([p6,b0,c5,c0,a0],0x10000000000),
([q2,b0,c5,c0,a0],0x10000000000),
([p0,b0,c5,c0,a0],0x10000000000),
([r0,b0,c5,c0,a0],0x10000000000),
([j4,b0,c5,c0,a0],0x10000000000),
([j9,b0,c5,c0,a0],0x10000000000),
([k5,b0,c5,c0,a0],0x10000000000),
([q9,b0,c5,c0,a0],0x10000000000),
([o9,b0,c5,c0,a0],0x10000000000),
([q1,b0,c5,c0,a0],0x10000000000),
([p5,b0,c5,c0,a0],0x10000000000),
([q5,b0,c5,c0,a0],0x10000000000),
([r7,b0,c5,c0,a0],0x10000000000),
([c6,m9,c5,c0,a0],0x10000000000),
([c6,p3,c5,c0,a0],0x10000000000),
([c6,l8,c5,c0,a0],0x10000000000),
([c6,p7,c5,c0,a0],0x10000000000),
([c6,m6,c5,c0,a0],0x10000000000),
([c6,n6,c5,c0,a0],0x10000000000),
([b0,j2,c5,c0,a0],0x10000000000),
([c6,i8,c5,c0,a0],0x10000000000),
([d3,d8,c5,c0,a0],0x10000000000),
([c6,b0,n4,c0,a0],0x10000000000),
([c6,b0,r5,c0,a0],0x10000000000),
([c6,b0,k8,c0,a0],0x10000000000),
([c6,b0,r9,c0,a0],0x10000000000),
([c6,b0,l5,c0,a0],0x10000000000),
([c6,b0,n8,c0,a0],0x10000000000),
([b0,c5,j6,c0,a0],0x10000000000),
([c6,b0,o0,c0,a0],0x10000000000),
([d5,b0,d9,c0,a0],0x10000000000),
([c6,c5,j7,c0,a0],0x10000000000),
([c6,b0,j3,c0,a0],0x10000000000),
([c6,e0,e3,c0,a0],0x10000000000),
([c6,b0,c5,m0,a0],0x10000000000),
([c6,b0,c5,q3,a0],0x10000000000),
([c6,b0,c5,l0,a0],0x10000000000),
([c6,b0,c5,q7,a0],0x10000000000),
([c6,b0,c5,l6,a0],0x10000000000),
([c6,b0,c5,m7,a0],0x10000000000),
([b0,c5,c0,k2,a0],0x10000000000),
([c6,b0,c5,i9,a0],0x10000000000),
([e5,b0,c5,e4,a0],0x10000000000),
([c6,c5,c0,k3,a0],0x10000000000),
([c6,b0,c5,o6,a0],0x10000000000),
([c6,e6,c5,e7,a0],0x10000000000),
([c6,b0,c0,k4,a0],0x10000000000),
([c6,b0,c5,j8,a0],0x10000000000),
([c6,b0,e8,e9,a0],0x10000000000),
([f2,b0,c5,c0,f5],0x10000000000),
([c6,f3,c5,c0,f6],0x10000000000),
([c6,b0,f4,c0,f7],0x10000000000),
([c6,b0,c5,f8,f9],0x10000000000),
([i0,i3,c6,b0,c5,c0],0x1000000000000000),
([h8,h9,c6,b0,c5,c0],0x1000000000000000),
([g9,h7,c6,b0,c5,c0],0x1000000000000000),
([g7,g8,c6,b0,c5,c0],0x1000000000000000),
([g8,f2,c6,b0,c5,c0],0x1000000000000000),
([h7,c6,f3,b0,c5,c0],0x1000000000000000),
([h9,c6,b0,f4,c5,c0],0x1000000000000000),
([i3,c6,b0,c5,f8,c0],0x1000000000000000),
([i0,i3,c6,b0,c5,a0],0x1000000000000000),
([d2,i3,c6,b0,c5,a0],0x1000000000000000),
([g5,i3,c6,b0,c5,a0],0x1000000000000000),
([c8,i3,c6,b0,c5,a0],0x1000000000000000),
([i0,c9,c6,b0,c5,a0],0x1000000000000000),
([d2,c9,c6,b0,c5,a0],0x1000000000000000),
([g5,c9,c6,b0,c5,a0],0x1000000000000000),
([c8,c9,c6,b0,c5,a0],0x1000000000000000),
([i0,g6,c6,b0,c5,a0],0x1000000000000000),
([d2,g6,c6,b0,c5,a0],0x1000000000000000),
([g5,g6,c6,b0,c5,a0],0x1000000000000000),
([c8,g6,c6,b0,c5,a0],0x1000000000000000),
([i0,d7,c6,b0,c5,a0],0x1000000000000000),
([d2,d7,c6,b0,c5,a0],0x1000000000000000),
([g5,d7,c6,b0,c5,a0],0x1000000000000000),
([c8,d7,c6,b0,c5,a0],0x1000000000000000),
([i3,e5,c6,b0,c5,a0],0x1000000000000000),
([c9,e5,c6,b0,c5,a0],0x1000000000000000),
([g6,e5,c6,b0,c5,a0],0x1000000000000000),
([d7,e5,c6,b0,c5,a0],0x1000000000000000),
([t7,f2,c6,b0,c5,a0],0x1000000000000000),
([d1,c6,m8,b0,c5,a0],0x1000000000000000),
([d0,c6,l7,b0,c5,a0],0x1000000000000000),
([i3,c6,e6,b0,c5,a0],0x1000000000000000),
([c9,c6,e6,b0,c5,a0],0x1000000000000000),
([g6,c6,e6,b0,c5,a0],0x1000000000000000),
([d7,c6,e6,b0,c5,a0],0x1000000000000000),
([u5,c6,f3,b0,c5,a0],0x1000000000000000),
([g4,c6,b0,q8,c5,a0],0x1000000000000000),
([d4,c6,b0,l4,c5,a0],0x1000000000000000),
([i3,c6,b0,e8,c5,a0],0x1000000000000000),
([c9,c6,b0,e8,c5,a0],0x1000000000000000),
([g6,c6,b0,e8,c5,a0],0x1000000000000000),
([d7,c6,b0,e8,c5,a0],0x1000000000000000),
([v1,c6,b0,f4,c5,a0],0x1000000000000000),
([g0,c6,b0,c5,q4,a0],0x1000000000000000),
([d6,c6,b0,c5,m5,a0],0x1000000000000000),
([i0,c6,b0,c5,f8,a0],0x1000000000000000),
([d2,c6,b0,c5,f8,a0],0x1000000000000000),
([g5,c6,b0,c5,f8,a0],0x1000000000000000),
([c8,c6,b0,c5,f8,a0],0x1000000000000000),
([e5,c6,b0,c5,f8,a0],0x1000000000000000),
([c6,e6,b0,c5,f8,a0],0x1000000000000000),
([c6,b0,e8,c5,f8,a0],0x1000000000000000),
([h8,c8,c6,b0,c0,a0],0x1000000000000000),
([c8,d6,c6,b0,c0,a0],0x1000000000000000),
([c8,g0,c6,b0,c0,a0],0x1000000000000000),
([c8,c9,c6,b0,c0,a0],0x1000000000000000),
([h8,h9,c6,b0,c0,a0],0x1000000000000000),
([d6,h9,c6,b0,c0,a0],0x1000000000000000),
([g0,h9,c6,b0,c0,a0],0x1000000000000000),
([c9,h9,c6,b0,c0,a0],0x1000000000000000),
([h8,g4,c6,b0,c0,a0],0x1000000000000000),
([d6,g4,c6,b0,c0,a0],0x1000000000000000),
([g0,g4,c6,b0,c0,a0],0x1000000000000000),
([c9,g4,c6,b0,c0,a0],0x1000000000000000),
([h8,d1,c6,b0,c0,a0],0x1000000000000000),
([d6,d1,c6,b0,c0,a0],0x1000000000000000),
([g0,d1,c6,b0,c0,a0],0x1000000000000000),
([c9,d1,c6,b0,c0,a0],0x1000000000000000),
([c8,d5,c6,b0,c0,a0],0x1000000000000000),
([h9,d5,c6,b0,c0,a0],0x1000000000000000),
([g4,d5,c6,b0,c0,a0],0x1000000000000000),
([d1,d5,c6,b0,c0,a0],0x1000000000000000),
([d7,n9,c6,b0,c0,a0],0x1000000000000000),
([t0,f2,c6,b0,c0,a0],0x1000000000000000),
([d0,c6,i6,b0,c0,a0],0x1000000000000000),
([c8,c6,e0,b0,c0,a0],0x1000000000000000),
([h9,c6,e0,b0,c0,a0],0x1000000000000000),
([g4,c6,e0,b0,c0,a0],0x1000000000000000),
([d1,c6,e0,b0,c0,a0],0x1000000000000000),
([g6,c6,s0,b0,c0,a0],0x1000000000000000),
([u4,c6,f3,b0,c0,a0],0x1000000000000000),
([d4,c6,b0,k9,c0,a0],0x1000000000000000),
([c8,c6,b0,e8,c0,a0],0x1000000000000000),
([h9,c6,b0,e8,c0,a0],0x1000000000000000),
([g4,c6,b0,e8,c0,a0],0x1000000000000000),
([d1,c6,b0,e8,c0,a0],0x1000000000000000),
([g5,c6,b0,r6,c0,a0],0x1000000000000000),
([d2,c6,b0,n5,c0,a0],0x1000000000000000),
([h8,c6,b0,f4,c0,a0],0x1000000000000000),
([d6,c6,b0,f4,c0,a0],0x1000000000000000),
([g0,c6,b0,f4,c0,a0],0x1000000000000000),
([c9,c6,b0,f4,c0,a0],0x1000000000000000),
([d5,c6,b0,f4,c0,a0],0x1000000000000000),
([c6,e0,b0,f4,c0,a0],0x1000000000000000),
([c6,b0,e8,f4,c0,a0],0x1000000000000000),
([g9,g5,c6,c5,c0,a0],0x1000000000000000),
([g9,g0,c6,c5,c0,a0],0x1000000000000000),
([g5,d4,c6,c5,c0,a0],0x1000000000000000),
([g0,d4,c6,c5,c0,a0],0x1000000000000000),
([g5,g4,c6,c5,c0,a0],0x1000000000000000),
([g0,g4,c6,c5,c0,a0],0x1000000000000000),
([g5,g6,c6,c5,c0,a0],0x1000000000000000),
([g0,g6,c6,c5,c0,a0],0x1000000000000000),
([g9,h7,c6,c5,c0,a0],0x1000000000000000),
([d4,h7,c6,c5,c0,a0],0x1000000000000000),
([g4,h7,c6,c5,c0,a0],0x1000000000000000),
([g6,h7,c6,c5,c0,a0],0x1000000000000000),
([g9,d0,c6,c5,c0,a0],0x1000000000000000),
([d4,d0,c6,c5,c0,a0],0x1000000000000000),
([g4,d0,c6,c5,c0,a0],0x1000000000000000),
([g6,d0,c6,c5,c0,a0],0x1000000000000000),
([g5,d3,c6,c5,c0,a0],0x1000000000000000),
([g0,d3,c6,c5,c0,a0],0x1000000000000000),
([h7,d3,c6,c5,c0,a0],0x1000000000000000),
([d0,d3,c6,c5,c0,a0],0x1000000000000000),
([d7,n7,c6,c5,c0,a0],0x1000000000000000),
([d1,i7,c6,c5,c0,a0],0x1000000000000000),
([s9,f2,c6,c5,c0,a0],0x1000000000000000),
([g5,c6,e0,c5,c0,a0],0x1000000000000000),
([g0,c6,e0,c5,c0,a0],0x1000000000000000),
([h7,c6,e0,c5,c0,a0],0x1000000000000000),
([d0,c6,e0,c5,c0,a0],0x1000000000000000),
([c9,c6,p8,c5,c0,a0],0x1000000000000000),
([d6,c6,l9,c5,c0,a0],0x1000000000000000),
([g5,c6,e6,c5,c0,a0],0x1000000000000000),
([g0,c6,e6,c5,c0,a0],0x1000000000000000),
([h7,c6,e6,c5,c0,a0],0x1000000000000000),
([d0,c6,e6,c5,c0,a0],0x1000000000000000),
([c8,c6,p4,c5,c0,a0],0x1000000000000000),
([d2,c6,n0,c5,c0,a0],0x1000000000000000),
([g9,c6,f3,c5,c0,a0],0x1000000000000000),
([d4,c6,f3,c5,c0,a0],0x1000000000000000),
([g4,c6,f3,c5,c0,a0],0x1000000000000000),
([g6,c6,f3,c5,c0,a0],0x1000000000000000),
([d3,c6,f3,c5,c0,a0],0x1000000000000000),
([c6,e0,f3,c5,c0,a0],0x1000000000000000),
([c6,e6,f3,c5,c0,a0],0x1000000000000000),
([g7,d2,b0,c5,c0,a0],0x1000000000000000),
([g7,d6,b0,c5,c0,a0],0x1000000000000000),
([g7,d4,b0,c5,c0,a0],0x1000000000000000),
([d2,d0,b0,c5,c0,a0],0x1000000000000000),
([d6,d0,b0,c5,c0,a0],0x1000000000000000),
([d4,d0,b0,c5,c0,a0],0x1000000000000000),
([d2,d1,b0,c5,c0,a0],0x1000000000000000),
([d6,d1,b0,c5,c0,a0],0x1000000000000000),
([d4,d1,b0,c5,c0,a0],0x1000000000000000),
([d2,d7,b0,c5,c0,a0],0x1000000000000000),
([d6,d7,b0,c5,c0,a0],0x1000000000000000),
([d4,d7,b0,c5,c0,a0],0x1000000000000000),
([g7,g8,b0,c5,c0,a0],0x1000000000000000),
([d0,g8,b0,c5,c0,a0],0x1000000000000000),
([d1,g8,b0,c5,c0,a0],0x1000000000000000),
([d7,g8,b0,c5,c0,a0],0x1000000000000000),
([d2,d3,b0,c5,c0,a0],0x1000000000000000),
([d6,d3,b0,c5,c0,a0],0x1000000000000000),
([d4,d3,b0,c5,c0,a0],0x1000000000000000),
([g8,d3,b0,c5,c0,a0],0x1000000000000000),
([g6,r8,b0,c5,c0,a0],0x1000000000000000),
([g4,q6,b0,c5,c0,a0],0x1000000000000000),
([d2,d5,b0,c5,c0,a0],0x1000000000000000),
([d6,d5,b0,c5,c0,a0],0x1000000000000000),
([d4,d5,b0,c5,c0,a0],0x1000000000000000),
([g8,d5,b0,c5,c0,a0],0x1000000000000000),
([c9,p6,b0,c5,c0,a0],0x1000000000000000),
([g0,q2,b0,c5,c0,a0],0x1000000000000000),
([d2,e5,b0,c5,c0,a0],0x1000000000000000),
([d6,e5,b0,c5,c0,a0],0x1000000000000000),
([d4,e5,b0,c5,c0,a0],0x1000000000000000),
([g8,e5,b0,c5,c0,a0],0x1000000000000000),
([c8,p0,b0,c5,c0,a0],0x1000000000000000),
([g5,r0,b0,c5,c0,a0],0x1000000000000000),
([g7,f2,b0,c5,c0,a0],0x1000000000000000),
([d0,f2,b0,c5,c0,a0],0x1000000000000000),
([d1,f2,b0,c5,c0,a0],0x1000000000000000),
([d7,f2,b0,c5,c0,a0],0x1000000000000000),
([d3,f2,b0,c5,c0,a0],0x1000000000000000),
([d5,f2,b0,c5,c0,a0],0x1000000000000000),
([e5,f2,b0,c5,c0,a0],0x1000000000000000),
([V7,c6,b0,c5,c0,a0],0x1000000000000000),
([Z3,c6,b0,c5,c0,a0],0x1000000000000000),
([a0f,c6,b0,c5,c0,a0],0x1000000000000000),
([U5,c6,b0,c5,c0,a0],0x1000000000000000),
([X9,c6,b0,c5,c0,a0],0x1000000000000000),
([a0h,c6,b0,c5,c0,a0],0x1000000000000000),
([S6,c6,b0,c5,c0,a0],0x1000000000000000),
([Y3,c6,b0,c5,c0,a0],0x1000000000000000),
([Z5,c6,b0,c5,c0,a0],0x1000000000000000),
([T2,c6,b0,c5,c0,a0],0x1000000000000000),
([U9,c6,b0,c5,c0,a0],0x1000000000000000),
([V9,c6,b0,c5,c0,a0],0x1000000000000000),
([E6,c6,b0,c5,c0,a0],0x1000000000000000),
([F2,c6,b0,c5,c0,a0],0x1000000000000000),
([F8,c6,b0,c5,c0,a0],0x1000000000000000),
([g7,c6,b0,c5,c0,a0],0x1000000000000000),
([H2,c6,b0,c5,c0,a0],0x1000000000000000),
([H8,c6,b0,c5,c0,a0],0x1000000000000000),
([g9,c6,b0,c5,c0,a0],0x1000000000000000),
([S0,c6,b0,c5,c0,a0],0x1000000000000000),
([I6,c6,b0,c5,c0,a0],0x1000000000000000),
([h8,c6,b0,c5,c0,a0],0x1000000000000000),
([U1,c6,b0,c5,c0,a0],0x1000000000000000),
([X5,c6,b0,c5,c0,a0],0x1000000000000000),
([i0,c6,b0,c5,c0,a0],0x1000000000000000),
([V5,c6,b0,c5,c0,a0],0x1000000000000000),
([Z1,c6,b0,c5,c0,a0],0x1000000000000000),
([a0d,c6,b0,c5,c0,a0],0x1000000000000000),
([U3,c6,b0,c5,c0,a0],0x1000000000000000),
([X7,c6,b0,c5,c0,a0],0x1000000000000000),
([I7,c6,b0,c5,c0,a0],0x1000000000000000),
([S4,c6,b0,c5,c0,a0],0x1000000000000000),
([Y1,c6,b0,c5,c0,a0],0x1000000000000000),
([H9,c6,b0,c5,c0,a0],0x1000000000000000),
([T0,c6,b0,c5,c0,a0],0x1000000000000000),
([U7,c6,b0,c5,c0,a0],0x1000000000000000),
([G1,c6,b0,c5,c0,a0],0x1000000000000000),
([R3,c6,b0,c5,c0,a0],0x1000000000000000),
([T5,c6,b0,c5,c0,a0],0x1000000000000000),
([V6,c6,b0,c5,c0,a0],0x1000000000000000),
([d2,c6,b0,c5,c0,a0],0x1000000000000000),
([v5,c6,b0,c5,c0,a0],0x1000000000000000),
([W9,c6,b0,c5,c0,a0],0x1000000000000000),
([Z2,c6,b0,c5,c0,a0],0x1000000000000000),
([g5,c6,b0,c5,c0,a0],0x1000000000000000),
([v6,c6,b0,c5,c0,a0],0x1000000000000000),
([B2,c6,b0,c5,c0,a0],0x1000000000000000),
([a0e,c6,b0,c5,c0,a0],0x1000000000000000),
([c8,c6,b0,c5,c0,a0],0x1000000000000000),
([v7,c6,b0,c5,c0,a0],0x1000000000000000),
([y2,c6,b0,c5,c0,a0],0x1000000000000000),
([z1,c6,b0,c5,c0,a0],0x1000000000000000),
([i3,c6,b0,c5,c0,a0],0x1000000000000000),
([u2,c6,b0,c5,c0,a0],0x1000000000000000),
([u8,c6,b0,c5,c0,a0],0x1000000000000000),
([v4,c6,b0,c5,c0,a0],0x1000000000000000),
([S2,c6,b0,c5,c0,a0],0x1000000000000000),
([X3,c6,b0,c5,c0,a0],0x1000000000000000),
([H3,c6,b0,c5,c0,a0],0x1000000000000000),
([S8,c6,b0,c5,c0,a0],0x1000000000000000),
([T9,c6,b0,c5,c0,a0],0x1000000000000000),
([F3,c6,b0,c5,c0,a0],0x1000000000000000),
([R1,c6,b0,c5,c0,a0],0x1000000000000000),
([U2,c6,b0,c5,c0,a0],0x1000000000000000),
([U4,c6,b0,c5,c0,a0],0x1000000000000000),
([d6,c6,b0,c5,c0,a0],0x1000000000000000),
([u9,c6,b0,c5,c0,a0],0x1000000000000000),
([z9,c6,b0,c5,c0,a0],0x1000000000000000),
([X6,c6,b0,c5,c0,a0],0x1000000000000000),
([X8,c6,b0,c5,c0,a0],0x1000000000000000),
([g0,c6,b0,c5,c0,a0],0x1000000000000000),
([v0,c6,b0,c5,c0,a0],0x1000000000000000),
([B9,c6,b0,c5,c0,a0],0x1000000000000000),
([B1,c6,b0,c5,c0,a0],0x1000000000000000),
([a0g,c6,b0,c5,c0,a0],0x1000000000000000),
([c9,c6,b0,c5,c0,a0],0x1000000000000000),
([v1,c6,b0,c5,c0,a0],0x1000000000000000),
([y5,c6,b0,c5,c0,a0],0x1000000000000000),
([z6,c6,b0,c5,c0,a0],0x1000000000000000),
([h9,c6,b0,c5,c0,a0],0x1000000000000000),
([t9,c6,b0,c5,c0,a0],0x1000000000000000),
([u7,c6,b0,c5,c0,a0],0x1000000000000000),
([w0,c6,b0,c5,c0,a0],0x1000000000000000),
([a09,c6,b0,c5,c0,a0],0x1000000000000000),
([R6,c6,b0,c5,c0,a0],0x1000000000000000),
([R8,c6,b0,c5,c0,a0],0x1000000000000000),
([E7,c6,b0,c5,c0,a0],0x1000000000000000),
([S1,c6,b0,c5,c0,a0],0x1000000000000000),
([S3,c6,b0,c5,c0,a0],0x1000000000000000),
([S5,c6,b0,c5,c0,a0],0x1000000000000000),
([d4,c6,b0,c5,c0,a0],0x1000000000000000),
([u3,c6,b0,c5,c0,a0],0x1000000000000000),
([z2,c6,b0,c5,c0,a0],0x1000000000000000),
([y7,c6,b0,c5,c0,a0],0x1000000000000000),
([Y0,c6,b0,c5,c0,a0],0x1000000000000000),
([Y2,c6,b0,c5,c0,a0],0x1000000000000000),
([g4,c6,b0,c5,c0,a0],0x1000000000000000),
([u4,c6,b0,c5,c0,a0],0x1000000000000000),
([z3,c6,b0,c5,c0,a0],0x1000000000000000),
([B5,c6,b0,c5,c0,a0],0x1000000000000000),
([Z4,c6,b0,c5,c0,a0],0x1000000000000000),
([g6,c6,b0,c5,c0,a0],0x1000000000000000),
([u5,c6,b0,c5,c0,a0],0x1000000000000000),
([B7,c6,b0,c5,c0,a0],0x1000000000000000),
([C0,c6,b0,c5,c0,a0],0x1000000000000000),
([h7,c6,b0,c5,c0,a0],0x1000000000000000),
([t8,c6,b0,c5,c0,a0],0x1000000000000000),
([v3,c6,b0,c5,c0,a0],0x1000000000000000),
([v9,c6,b0,c5,c0,a0],0x1000000000000000),
([Y7,c6,b0,c5,c0,a0],0x1000000000000000),
([y8,c6,b0,c5,c0,a0],0x1000000000000000),
([X0,c6,b0,c5,c0,a0],0x1000000000000000),
([S7,c6,b0,c5,c0,a0],0x1000000000000000),
([S9,c6,b0,c5,c0,a0],0x1000000000000000),
([T1,c6,b0,c5,c0,a0],0x1000000000000000),
([d0,c6,b0,c5,c0,a0],0x1000000000000000),
([s9,c6,b0,c5,c0,a0],0x1000000000000000),
([B6,c6,b0,c5,c0,a0],0x1000000000000000),
([B3,c6,b0,c5,c0,a0],0x1000000000000000),
([U6,c6,b0,c5,c0,a0],0x1000000000000000),
([U8,c6,b0,c5,c0,a0],0x1000000000000000),
([d1,c6,b0,c5,c0,a0],0x1000000000000000),
([t0,c6,b0,c5,c0,a0],0x1000000000000000),
([y3,c6,b0,c5,c0,a0],0x1000000000000000),
([z0,c6,b0,c5,c0,a0],0x1000000000000000),
([V8,c6,b0,c5,c0,a0],0x1000000000000000),
([d7,c6,b0,c5,c0,a0],0x1000000000000000),
([t7,c6,b0,c5,c0,a0],0x1000000000000000),
([z5,c6,b0,c5,c0,a0],0x1000000000000000),
([A1,c6,b0,c5,c0,a0],0x1000000000000000),
([g8,c6,b0,c5,c0,a0],0x1000000000000000),
([u6,c6,b0,c5,c0,a0],0x1000000000000000),
([v2,c6,b0,c5,c0,a0],0x1000000000000000),
([v8,c6,b0,c5,c0,a0],0x1000000000000000),
([V3,c6,b0,c5,c0,a0],0x1000000000000000),
([y0,c6,b0,c5,c0,a0],0x1000000000000000),
([T6,c6,b0,c5,c0,a0],0x1000000000000000),
([A8,c6,b0,c5,c0,a0],0x1000000000000000),
([A9,c6,b0,c5,c0,a0],0x1000000000000000),
([R4,c6,b0,c5,c0,a0],0x1000000000000000),
([w5,c6,b0,c5,c0,a0],0x1000000000000000),
([w7,c6,b0,c5,c0,a0],0x1000000000000000),
([B0,c6,b0,c5,c0,a0],0x1000000000000000),
([d3,c6,b0,c5,c0,a0],0x1000000000000000),
([a01,c6,b0,c5,c0,a0],0x1000000000000000),
([W4,c6,b0,c5,c0,a0],0x1000000000000000),
([r8,c6,b0,c5,c0,a0],0x1000000000000000),
([n7,c6,b0,c5,c0,a0],0x1000000000000000),
([q6,c6,b0,c5,c0,a0],0x1000000000000000),
([i7,c6,b0,c5,c0,a0],0x1000000000000000),
([x3,c6,b0,c5,c0,a0],0x1000000000000000),
([B4,c6,b0,c5,c0,a0],0x1000000000000000),
([d5,c6,b0,c5,c0,a0],0x1000000000000000),
([a0m,c6,b0,c5,c0,a0],0x1000000000000000),
([W5,c6,b0,c5,c0,a0],0x1000000000000000),
([p6,c6,b0,c5,c0,a0],0x1000000000000000),
([n9,c6,b0,c5,c0,a0],0x1000000000000000),
([q2,c6,b0,c5,c0,a0],0x1000000000000000),
([X1,c6,b0,c5,c0,a0],0x1000000000000000),
([V2,c6,b0,c5,c0,a0],0x1000000000000000),
([e5,c6,b0,c5,c0,a0],0x1000000000000000),
([a0u,c6,b0,c5,c0,a0],0x1000000000000000),
([W6,c6,b0,c5,c0,a0],0x1000000000000000),
([p0,c6,b0,c5,c0,a0],0x1000000000000000),
([r0,c6,b0,c5,c0,a0],0x1000000000000000),
([Y8,c6,b0,c5,c0,a0],0x1000000000000000),
([a0a,c6,b0,c5,c0,a0],0x1000000000000000),
([f2,c6,b0,c5,c0,a0],0x1000000000000000),
([J6,c6,b0,c5,c0,a0],0x1000000000000000),
([J2,c6,b0,c5,c0,a0],0x1000000000000000),
([I4,c6,b0,c5,c0,a0],0x1000000000000000),
([j4,c6,b0,c5,c0,a0],0x1000000000000000),
([j9,c6,b0,c5,c0,a0],0x1000000000000000),
([k5,c6,b0,c5,c0,a0],0x1000000000000000),
([c6,Z6,b0,c5,c0,a0],0x1000000000000000),
([c6,a0i,b0,c5,c0,a0],0x1000000000000000),
([c6,a0q,b0,c5,c0,a0],0x1000000000000000),
([g5,q9,b0,c5,c0,a0],0x1000000000000000),
([c6,q9,b0,c5,c0,a0],0x1000000000000000),
([c8,o9,b0,c5,c0,a0],0x1000000000000000),
([c6,o9,b0,c5,c0,a0],0x1000000000000000),
([c6,G5,b0,c5,c0,a0],0x1000000000000000),
([c6,J8,b0,c5,c0,a0],0x1000000000000000),
([g0,q1,b0,c5,c0,a0],0x1000000000000000),
([c6,q1,b0,c5,c0,a0],0x1000000000000000),
([c6,m8,b0,c5,c0,a0],0x1000000000000000),
([c9,p5,b0,c5,c0,a0],0x1000000000000000),
([c6,p5,b0,c5,c0,a0],0x1000000000000000),
([c6,F7,b0,c5,c0,a0],0x1000000000000000),
([c6,J4,b0,c5,c0,a0],0x1000000000000000),
([c6,i6,b0,c5,c0,a0],0x1000000000000000),
([g4,q5,b0,c5,c0,a0],0x1000000000000000),
([c6,q5,b0,c5,c0,a0],0x1000000000000000),
([c6,l7,b0,c5,c0,a0],0x1000000000000000),
([g6,r7,b0,c5,c0,a0],0x1000000000000000),
([c6,r7,b0,c5,c0,a0],0x1000000000000000),
([c6,F1,b0,c5,c0,a0],0x1000000000000000),
([c6,I5,b0,c5,c0,a0],0x1000000000000000),
([c6,x6,b0,c5,c0,a0],0x1000000000000000),
([c6,B8,b0,c5,c0,a0],0x1000000000000000),
([c6,e0,b0,c5,c0,a0],0x1000000000000000),
([c6,a0o,b0,c5,c0,a0],0x1000000000000000),
([c6,a03,b0,c5,c0,a0],0x1000000000000000),
([c6,p8,b0,c5,c0,a0],0x1000000000000000),
([c6,s0,b0,c5,c0,a0],0x1000000000000000),
([c6,l9,b0,c5,c0,a0],0x1000000000000000),
([c6,T7,b0,c5,c0,a0],0x1000000000000000),
([c6,Y6,b0,c5,c0,a0],0x1000000000000000),
([c6,e6,b0,c5,c0,a0],0x1000000000000000),
([c6,a0w,b0,c5,c0,a0],0x1000000000000000),
([c6,a05,b0,c5,c0,a0],0x1000000000000000),
([c6,p4,b0,c5,c0,a0],0x1000000000000000),
([c6,n0,b0,c5,c0,a0],0x1000000000000000),
([c6,F9,b0,c5,c0,a0],0x1000000000000000),
([c6,a0b,b0,c5,c0,a0],0x1000000000000000),
([u3,f3,b0,c5,c0,a0],0x1000000000000000),
([c6,f3,b0,c5,c0,a0],0x1000000000000000),
([c6,a0s,b0,c5,c0,a0],0x1000000000000000),
([c6,a0k,b0,c5,c0,a0],0x1000000000000000),
([c6,G6,b0,c5,c0,a0],0x1000000000000000),
([c6,j0,b0,c5,c0,a0],0x1000000000000000),
([c6,k0,b0,c5,c0,a0],0x1000000000000000),
([c6,k6,b0,c5,c0,a0],0x1000000000000000),
([c6,b0,W0,c5,c0,a0],0x1000000000000000),
([c6,b0,a0j,c5,c0,a0],0x1000000000000000),
([c6,b0,a0r,c5,c0,a0],0x1000000000000000),
([d2,c6,m9,c5,c0,a0],0x1000000000000000),
([c6,b0,m9,c5,c0,a0],0x1000000000000000),
([c8,c6,p3,c5,c0,a0],0x1000000000000000),
([c6,b0,p3,c5,c0,a0],0x1000000000000000),
([c6,b0,I3,c5,c0,a0],0x1000000000000000),
([c6,b0,a0v,c5,c0,a0],0x1000000000000000),
([d6,c6,l8,c5,c0,a0],0x1000000000000000),
([c6,b0,l8,c5,c0,a0],0x1000000000000000),
([c6,b0,q8,c5,c0,a0],0x1000000000000000),
([c9,c6,p7,c5,c0,a0],0x1000000000000000),
([c6,b0,p7,c5,c0,a0],0x1000000000000000),
([c6,b0,H7,c5,c0,a0],0x1000000000000000),
([c6,b0,a0n,c5,c0,a0],0x1000000000000000),
([c6,b0,k9,c5,c0,a0],0x1000000000000000),
([d1,c6,m6,c5,c0,a0],0x1000000000000000),
([c6,b0,m6,c5,c0,a0],0x1000000000000000),
([c6,b0,l4,c5,c0,a0],0x1000000000000000),
([d7,c6,n6,c5,c0,a0],0x1000000000000000),
([c6,b0,n6,c5,c0,a0],0x1000000000000000),
([c6,b0,E9,c5,c0,a0],0x1000000000000000),
([c6,b0,G9,c5,c0,a0],0x1000000000000000),
([c6,b0,R5,c5,c0,a0],0x1000000000000000),
([c6,b0,W7,c5,c0,a0],0x1000000000000000),
([c6,b0,T3,c5,c0,a0],0x1000000000000000),
([c6,b0,R7,c5,c0,a0],0x1000000000000000),
([c6,b0,Y4,c5,c0,a0],0x1000000000000000),
([c6,b0,V0,c5,c0,a0],0x1000000000000000),
([c6,b0,x2,c5,c0,a0],0x1000000000000000),
([c6,b0,j2,c5,c0,a0],0x1000000000000000),
([f3,b0,j2,c5,c0,a0],0x1000000000000000),
([f2,c6,i8,c5,c0,a0],0x1000000000000000),
([c6,b0,i8,c5,c0,a0],0x1000000000000000),
([g9,c6,d8,c5,c0,a0],0x1000000000000000),
([d4,c6,d8,c5,c0,a0],0x1000000000000000),
([g4,c6,d8,c5,c0,a0],0x1000000000000000),
([g6,c6,d8,c5,c0,a0],0x1000000000000000),
([d3,c6,d8,c5,c0,a0],0x1000000000000000),
([c6,e0,d8,c5,c0,a0],0x1000000000000000),
([c6,e6,d8,c5,c0,a0],0x1000000000000000),
([g7,b0,d8,c5,c0,a0],0x1000000000000000),
([d0,b0,d8,c5,c0,a0],0x1000000000000000),
([d1,b0,d8,c5,c0,a0],0x1000000000000000),
([d7,b0,d8,c5,c0,a0],0x1000000000000000),
([d3,b0,d8,c5,c0,a0],0x1000000000000000),
([d5,b0,d8,c5,c0,a0],0x1000000000000000),
([e5,b0,d8,c5,c0,a0],0x1000000000000000),
([c6,b0,d8,c5,c0,a0],0x1000000000000000),
([c6,b0,a08,c5,c0,a0],0x1000000000000000),
([c6,b0,e8,c5,c0,a0],0x1000000000000000),
([c6,b0,a0x,c5,c0,a0],0x1000000000000000),
([c6,b0,a0p,c5,c0,a0],0x1000000000000000),
([c6,b0,r6,c5,c0,a0],0x1000000000000000),
([c6,b0,n5,c5,c0,a0],0x1000000000000000),
([c6,b0,G0,c5,c0,a0],0x1000000000000000),
([c6,b0,Y9,c5,c0,a0],0x1000000000000000),
([v0,c6,f4,c5,c0,a0],0x1000000000000000),
([u9,b0,f4,c5,c0,a0],0x1000000000000000),
([c6,b0,f4,c5,c0,a0],0x1000000000000000),
([c6,b0,J7,c5,c0,a0],0x1000000000000000),
([c6,b0,Z8,c5,c0,a0],0x1000000000000000),
([c6,b0,G7,c5,c0,a0],0x1000000000000000),
([c6,b0,o5,c5,c0,a0],0x1000000000000000),
([c6,b0,j5,c5,c0,a0],0x1000000000000000),
([c6,b0,k7,c5,c0,a0],0x1000000000000000),
([c6,b0,c5,W2,c0,a0],0x1000000000000000),
([c6,b0,c5,Z7,c0,a0],0x1000000000000000),
([c6,b0,c5,a0t,c0,a0],0x1000000000000000),
([d2,c6,b0,n4,c0,a0],0x1000000000000000),
([c6,b0,c5,n4,c0,a0],0x1000000000000000),
([g5,c6,b0,r5,c0,a0],0x1000000000000000),
([c6,b0,c5,r5,c0,a0],0x1000000000000000),
([c6,b0,c5,J1,c0,a0],0x1000000000000000),
([c6,b0,c5,J9,c0,a0],0x1000000000000000),
([d4,c6,b0,k8,c0,a0],0x1000000000000000),
([c6,b0,c5,k8,c0,a0],0x1000000000000000),
([c6,b0,c5,q4,c0,a0],0x1000000000000000),
([g6,c6,b0,r9,c0,a0],0x1000000000000000),
([c6,b0,c5,r9,c0,a0],0x1000000000000000),
([c6,b0,c5,H5,c0,a0],0x1000000000000000),
([c6,b0,c5,a02,c0,a0],0x1000000000000000),
([d0,c6,b0,l5,c0,a0],0x1000000000000000),
([c6,b0,c5,l5,c0,a0],0x1000000000000000),
([c6,b0,c5,m5,c0,a0],0x1000000000000000),
([d7,c6,b0,n8,c0,a0],0x1000000000000000),
([c6,b0,c5,n8,c0,a0],0x1000000000000000),
([c6,b0,c5,F5,c0,a0],0x1000000000000000),
([c6,b0,c5,H0,c0,a0],0x1000000000000000),
([c6,b0,c5,R0,c0,a0],0x1000000000000000),
([c6,b0,c5,T8,c0,a0],0x1000000000000000),
([c6,b0,c5,a06,c0,a0],0x1000000000000000),
([c6,b0,c5,V1,c0,a0],0x1000000000000000),
([c6,b0,c5,x5,c0,a0],0x1000000000000000),
([c6,b0,c5,j6,c0,a0],0x1000000000000000),
([b0,f4,c5,j6,c0,a0],0x1000000000000000),
([f2,c6,b0,o0,c0,a0],0x1000000000000000),
([c6,b0,c5,o0,c0,a0],0x1000000000000000),
([h8,c6,b0,d9,c0,a0],0x1000000000000000),
([d6,c6,b0,d9,c0,a0],0x1000000000000000),
([g0,c6,b0,d9,c0,a0],0x1000000000000000),
([c9,c6,b0,d9,c0,a0],0x1000000000000000),
([d5,c6,b0,d9,c0,a0],0x1000000000000000),
([c6,e0,b0,d9,c0,a0],0x1000000000000000),
([c6,b0,e8,d9,c0,a0],0x1000000000000000),
([g7,b0,c5,d9,c0,a0],0x1000000000000000),
([d0,b0,c5,d9,c0,a0],0x1000000000000000),
([d1,b0,c5,d9,c0,a0],0x1000000000000000),
([d7,b0,c5,d9,c0,a0],0x1000000000000000),
([d3,b0,c5,d9,c0,a0],0x1000000000000000),
([d5,b0,c5,d9,c0,a0],0x1000000000000000),
([e5,b0,c5,d9,c0,a0],0x1000000000000000),
([c6,b0,c5,d9,c0,a0],0x1000000000000000),
([c6,b0,c5,X2,c0,a0],0x1000000000000000),
([c6,b0,c5,a07,c0,a0],0x1000000000000000),
([c6,b0,c5,Y5,c0,a0],0x1000000000000000),
([c6,b0,c5,x8,c0,a0],0x1000000000000000),
([c6,b0,c5,j7,c0,a0],0x1000000000000000),
([c6,f4,c5,j7,c0,a0],0x1000000000000000),
([c6,f3,b0,j3,c0,a0],0x1000000000000000),
([c6,b0,c5,j3,c0,a0],0x1000000000000000),
([h8,c6,b0,e3,c0,a0],0x1000000000000000),
([d6,c6,b0,e3,c0,a0],0x1000000000000000),
([g0,c6,b0,e3,c0,a0],0x1000000000000000),
([c9,c6,b0,e3,c0,a0],0x1000000000000000),
([d5,c6,b0,e3,c0,a0],0x1000000000000000),
([c6,e0,b0,e3,c0,a0],0x1000000000000000),
([c6,b0,e8,e3,c0,a0],0x1000000000000000),
([g9,c6,c5,e3,c0,a0],0x1000000000000000),
([d4,c6,c5,e3,c0,a0],0x1000000000000000),
([g4,c6,c5,e3,c0,a0],0x1000000000000000),
([g6,c6,c5,e3,c0,a0],0x1000000000000000),
([d3,c6,c5,e3,c0,a0],0x1000000000000000),
([c6,e0,c5,e3,c0,a0],0x1000000000000000),
([c6,e6,c5,e3,c0,a0],0x1000000000000000),
([c6,b0,c5,e3,c0,a0],0x1000000000000000),
([c6,b0,c5,w8,c0,a0],0x1000000000000000),
([v7,c6,b0,f8,c0,a0],0x1000000000000000),
([v6,c6,c5,f8,c0,a0],0x1000000000000000),
([v5,b0,c5,f8,c0,a0],0x1000000000000000),
([c6,b0,c5,f8,c0,a0],0x1000000000000000),
([c6,b0,c5,J3,c0,a0],0x1000000000000000),
([c6,b0,c5,a00,c0,a0],0x1000000000000000),
([c6,b0,c5,G8,c0,a0],0x1000000000000000),
([c6,b0,c5,j1,c0,a0],0x1000000000000000),
([c6,b0,c5,o8,c0,a0],0x1000000000000000),
([c6,b0,c5,k1,c0,a0],0x1000000000000000),
([c6,b0,c5,c0,W3,a0],0x1000000000000000),
([c6,b0,c5,c0,Z9,a0],0x1000000000000000),
([c6,b0,c5,c0,a0l,a0],0x1000000000000000),
([d6,c6,b0,c5,m0,a0],0x1000000000000000),
([c6,b0,c5,c0,m0,a0],0x1000000000000000),
([g0,c6,b0,c5,q3,a0],0x1000000000000000),
([c6,b0,c5,c0,q3,a0],0x1000000000000000),
([c6,b0,c5,c0,I9,a0],0x1000000000000000),
([c6,b0,c5,c0,J5,a0],0x1000000000000000),
([d4,c6,b0,c5,l0,a0],0x1000000000000000),
([c6,b0,c5,c0,l0,a0],0x1000000000000000),
([g4,c6,b0,c5,q7,a0],0x1000000000000000),
([c6,b0,c5,c0,q7,a0],0x1000000000000000),
([c6,b0,c5,c0,I1,a0],0x1000000000000000),
([c6,b0,c5,c0,a04,a0],0x1000000000000000),
([d0,c6,b0,c5,l6,a0],0x1000000000000000),
([c6,b0,c5,c0,l6,a0],0x1000000000000000),
([d1,c6,b0,c5,m7,a0],0x1000000000000000),
([c6,b0,c5,c0,m7,a0],0x1000000000000000),
([c6,b0,c5,c0,G3,a0],0x1000000000000000),
([c6,b0,c5,c0,H1,a0],0x1000000000000000),
([c6,b0,c5,c0,R2,a0],0x1000000000000000),
([c6,b0,c5,c0,T4,a0],0x1000000000000000),
([c6,b0,c5,c0,y6,a0],0x1000000000000000),
([c6,b0,c5,c0,k2,a0],0x1000000000000000),
([b0,c5,f8,c0,k2,a0],0x1000000000000000),
([f2,c6,b0,c5,i9,a0],0x1000000000000000),
([i0,c6,b0,c5,e4,a0],0x1000000000000000),
([d2,c6,b0,c5,e4,a0],0x1000000000000000),
([g5,c6,b0,c5,e4,a0],0x1000000000000000),
([c8,c6,b0,c5,e4,a0],0x1000000000000000),
([e5,c6,b0,c5,e4,a0],0x1000000000000000),
([c6,e6,b0,c5,e4,a0],0x1000000000000000),
([c6,b0,e8,c5,e4,a0],0x1000000000000000),
([c6,b0,c5,c0,i9,a0],0x1000000000000000),
([g7,b0,c5,c0,e4,a0],0x1000000000000000),
([d0,b0,c5,c0,e4,a0],0x1000000000000000),
([d1,b0,c5,c0,e4,a0],0x1000000000000000),
([d7,b0,c5,c0,e4,a0],0x1000000000000000),
([d3,b0,c5,c0,e4,a0],0x1000000000000000),
([d5,b0,c5,c0,e4,a0],0x1000000000000000),
([e5,b0,c5,c0,e4,a0],0x1000000000000000),
([c6,b0,c5,c0,e4,a0],0x1000000000000000),
([c6,b0,c5,c0,W8,a0],0x1000000000000000),
([c6,b0,c5,c0,z8,a0],0x1000000000000000),
([c6,b0,c5,c0,k3,a0],0x1000000000000000),
([c6,c5,f8,c0,k3,a0],0x1000000000000000),
([c6,f3,b0,c5,o6,a0],0x1000000000000000),
([i0,c6,b0,c5,e7,a0],0x1000000000000000),
([d2,c6,b0,c5,e7,a0],0x1000000000000000),
([g5,c6,b0,c5,e7,a0],0x1000000000000000),
([c8,c6,b0,c5,e7,a0],0x1000000000000000),
([e5,c6,b0,c5,e7,a0],0x1000000000000000),
([c6,e6,b0,c5,e7,a0],0x1000000000000000),
([c6,b0,e8,c5,e7,a0],0x1000000000000000),
([c6,b0,c5,c0,o6,a0],0x1000000000000000),
([g9,c6,c5,c0,e7,a0],0x1000000000000000),
([d4,c6,c5,c0,e7,a0],0x1000000000000000),
([g4,c6,c5,c0,e7,a0],0x1000000000000000),
([g6,c6,c5,c0,e7,a0],0x1000000000000000),
([d3,c6,c5,c0,e7,a0],0x1000000000000000),
([c6,e0,c5,c0,e7,a0],0x1000000000000000),
([c6,e6,c5,c0,e7,a0],0x1000000000000000),
([c6,b0,c5,c0,e7,a0],0x1000000000000000),
([c6,b0,c5,c0,w9,a0],0x1000000000000000),
([c6,b0,c5,c0,A2,a0],0x1000000000000000),
([c6,b0,c5,c0,k4,a0],0x1000000000000000),
([c6,b0,f8,c0,k4,a0],0x1000000000000000),
([c6,b0,f4,c5,j8,a0],0x1000000000000000),
([c6,b0,c5,c0,j8,a0],0x1000000000000000),
([i0,c6,b0,c5,e9,a0],0x1000000000000000),
([d2,c6,b0,c5,e9,a0],0x1000000000000000),
([g5,c6,b0,c5,e9,a0],0x1000000000000000),
([c8,c6,b0,c5,e9,a0],0x1000000000000000),
([e5,c6,b0,c5,e9,a0],0x1000000000000000),
([c6,e6,b0,c5,e9,a0],0x1000000000000000),
([c6,b0,e8,c5,e9,a0],0x1000000000000000),
([h8,c6,b0,c0,e9,a0],0x1000000000000000),
([d6,c6,b0,c0,e9,a0],0x1000000000000000),
([g0,c6,b0,c0,e9,a0],0x1000000000000000),
([c9,c6,b0,c0,e9,a0],0x1000000000000000),
([d5,c6,b0,c0,e9,a0],0x1000000000000000),
([c6,e0,b0,c0,e9,a0],0x1000000000000000),
([c6,b0,e8,c0,e9,a0],0x1000000000000000),
([c6,b0,c5,c0,e9,a0],0x1000000000000000),
([c6,b0,c5,c0,x4,a0],0x1000000000000000),
([c6,b0,c5,c0,x7,a0],0x1000000000000000),
([c6,b0,c5,c0,a0,G2],0x1000000000000000),
([c6,b0,c5,c0,a0,I0],0x1000000000000000),
([c6,b0,c5,c0,a0,I8],0x1000000000000000),
([c6,b0,c5,c0,a0,F4],0x1000000000000000),
([c6,b0,c5,c0,a0,H4],0x1000000000000000),
([c6,b0,c5,c0,a0,J0],0x1000000000000000),
([c6,b0,c5,c0,a0,E8],0x1000000000000000),
([c6,b0,c5,c0,a0,H6],0x1000000000000000),
([c6,b0,c5,c0,a0,I2],0x1000000000000000),
([c6,b0,c5,c0,a0,F0],0x1000000000000000),
([c6,b0,c5,c0,a0,F6],0x1000000000000000),
([c6,b0,c5,c0,a0,G4],0x1000000000000000),
([c6,b0,c5,c0,a0,x9],0x1000000000000000),
([c6,b0,c5,c0,a0,y1],0x1000000000000000),
([c6,b0,c5,c0,a0,y4],0x1000000000000000),
([g7,c6,b0,c5,c0,f5],0x1000000000000000),
([f2,c6,b0,c5,c0,f5],0x1000000000000000),
([u2,c6,b0,c5,a0,f5],0x1000000000000000),
([c6,b0,c5,j1,a0,f5],0x1000000000000000),
([t9,c6,b0,c0,a0,f5],0x1000000000000000),
([c6,b0,o5,c0,a0,f5],0x1000000000000000),
([t8,c6,c5,c0,a0,f5],0x1000000000000000),
([c6,j0,c5,c0,a0,f5],0x1000000000000000),
([d2,b0,c5,c0,a0,f5],0x1000000000000000),
([d6,b0,c5,c0,a0,f5],0x1000000000000000),
([d4,b0,c5,c0,a0,f5],0x1000000000000000),
([g8,b0,c5,c0,a0,f5],0x1000000000000000),
([f2,b0,c5,c0,a0,f5],0x1000000000000000),
([c6,b0,c5,c0,a0,f5],0x1000000000000000),
([b0,d8,c5,c0,a0,f5],0x1000000000000000),
([b0,c5,d9,c0,a0,f5],0x1000000000000000),
([b0,c5,c0,e4,a0,f5],0x1000000000000000),
([c6,b0,c5,c0,a0,y9],0x1000000000000000),
([c6,b0,c5,c0,a0,z4],0x1000000000000000),
([g9,c6,b0,c5,c0,f6],0x1000000000000000),
([c6,f3,b0,c5,c0,f6],0x1000000000000000),
([u8,c6,b0,c5,a0,f6],0x1000000000000000),
([c6,b0,c5,o8,a0,f6],0x1000000000000000),
([u7,c6,b0,c0,a0,f6],0x1000000000000000),
([c6,b0,j5,c0,a0,f6],0x1000000000000000),
([g5,c6,c5,c0,a0,f6],0x1000000000000000),
([g0,c6,c5,c0,a0,f6],0x1000000000000000),
([h7,c6,c5,c0,a0,f6],0x1000000000000000),
([d0,c6,c5,c0,a0,f6],0x1000000000000000),
([c6,f3,c5,c0,a0,f6],0x1000000000000000),
([u6,b0,c5,c0,a0,f6],0x1000000000000000),
([j4,b0,c5,c0,a0,f6],0x1000000000000000),
([c6,b0,c5,c0,a0,f6],0x1000000000000000),
([c6,d8,c5,c0,a0,f6],0x1000000000000000),
([c6,c5,e3,c0,a0,f6],0x1000000000000000),
([c6,c5,c0,e7,a0,f6],0x1000000000000000),
([c6,b0,c5,c0,a0,R9],0x1000000000000000),
([c6,b0,c5,c0,a0,A0],0x1000000000000000),
([h8,c6,b0,c5,c0,f7],0x1000000000000000),
([c6,b0,f4,c5,c0,f7],0x1000000000000000),
([v4,c6,b0,c5,a0,f7],0x1000000000000000),
([c6,b0,c5,k1,a0,f7],0x1000000000000000),
([c8,c6,b0,c0,a0,f7],0x1000000000000000),
([h9,c6,b0,c0,a0,f7],0x1000000000000000),
([g4,c6,b0,c0,a0,f7],0x1000000000000000),
([d1,c6,b0,c0,a0,f7],0x1000000000000000),
([c6,b0,f4,c0,a0,f7],0x1000000000000000),
([v3,c6,c5,c0,a0,f7],0x1000000000000000),
([c6,k0,c5,c0,a0,f7],0x1000000000000000),
([v2,b0,c5,c0,a0,f7],0x1000000000000000),
([j9,b0,c5,c0,a0,f7],0x1000000000000000),
([c6,b0,c5,c0,a0,f7],0x1000000000000000),
([c6,b0,d9,c0,a0,f7],0x1000000000000000),
([c6,b0,e3,c0,a0,f7],0x1000000000000000),
([c6,b0,c0,e9,a0,f7],0x1000000000000000),
([c6,b0,c5,c0,a0,U0],0x1000000000000000),
([c6,b0,c5,c0,a0,X4],0x1000000000000000),
([i0,c6,b0,c5,c0,f9],0x1000000000000000),
([c6,b0,c5,f8,c0,f9],0x1000000000000000),
([i3,c6,b0,c5,a0,f9],0x1000000000000000),
([c9,c6,b0,c5,a0,f9],0x1000000000000000),
([g6,c6,b0,c5,a0,f9],0x1000000000000000),
([d7,c6,b0,c5,a0,f9],0x1000000000000000),
([c6,b0,c5,f8,a0,f9],0x1000000000000000),
([w0,c6,b0,c0,a0,f9],0x1000000000000000),
([v9,c6,c5,c0,a0,f9],0x1000000000000000),
([c6,b0,k7,c0,a0,f9],0x1000000000000000),
([v8,b0,c5,c0,a0,f9],0x1000000000000000),
([c6,k6,c5,c0,a0,f9],0x1000000000000000),
([k5,b0,c5,c0,a0,f9],0x1000000000000000),
([c6,b0,c5,c0,a0,f9],0x1000000000000000),
([c6,b0,c5,e4,a0,f9],0x1000000000000000),
([c6,b0,c5,e7,a0,f9],0x1000000000000000),
([c6,b0,c5,e9,a0,f9],0x1000000000000000),
([c6,b0,c5,c0,a0,V4],0x1000000000000000),
([c6,b0,c5,c0,a0,Z0],0x1000000000000000),
([c6,b0,c5,c0,a0,a0c],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([i5,c6,b0,c5],0x1000000),
([i4,c6,b0,c0],0x1000000),
([q0,c6,c5,c0],0x1000000),
([p9,b0,c5,c0],0x1000000),
([s4,c6,b0,a0],0x1000000),
([s3,b0,c5,a0],0x1000000),
([s2,b0,c0,a0],0x1000000),
([s1,c5,c0,a0],0x1000000),
([i0,i3,c6,b0,c5],0x10000000000),
([i0,i5,c6,b0,c5],0x10000000000),
([i3,i5,c6,b0,c5],0x10000000000),
([i0,c6,G5,b0,c5],0x10000000000),
([i0,c6,b0,I3,c5],0x10000000000),
([i0,c6,b0,c5,J1],0x10000000000),
([i5,c6,b0,c5,f8],0x10000000000),
([h8,h9,c6,b0,c0],0x10000000000),
([h8,i4,c6,b0,c0],0x10000000000),
([h9,i4,c6,b0,c0],0x10000000000),
([h8,c6,F7,b0,c0],0x10000000000),
([h8,c6,b0,H7,c0],0x10000000000),
([i4,c6,b0,f4,c0],0x10000000000),
([g9,h7,c6,c5,c0],0x10000000000),
([g9,q0,c6,c5,c0],0x10000000000),
([h7,q0,c6,c5,c0],0x10000000000),
([g9,c6,F1,c5,c0],0x10000000000),
([q0,c6,f3,c5,c0],0x10000000000),
([g7,g8,b0,c5,c0],0x10000000000),
([g7,p9,b0,c5,c0],0x10000000000),
([g8,p9,b0,c5,c0],0x10000000000),
([p9,f2,b0,c5,c0],0x10000000000),
([i5,c6,b0,c5,c0],0x10000000000),
([i4,c6,b0,c5,c0],0x10000000000),
([q0,c6,b0,c5,c0],0x10000000000),
([p9,c6,b0,c5,c0],0x10000000000),
([g7,b0,E9,c5,c0],0x10000000000),
([g9,c6,c5,H5,c0],0x10000000000),
([g7,b0,c5,F5,c0],0x10000000000),
([h8,c6,b0,c0,I9],0x10000000000),
([g9,c6,c5,c0,I1],0x10000000000),
([g7,b0,c5,c0,G3],0x10000000000),
([g5,c9,g4,c6,a0],0x10000000000),
([c8,g0,g6,c6,a0],0x10000000000),
([c8,c9,c6,p8,a0],0x10000000000),
([c8,c9,c6,p4,a0],0x10000000000),
([c8,c9,p6,b0,a0],0x10000000000),
([d2,d7,n9,b0,a0],0x10000000000),
([c8,c9,p0,b0,a0],0x10000000000),
([c8,c9,c6,b0,a0],0x10000000000),
([y2,c9,c6,b0,a0],0x10000000000),
([z1,c9,c6,b0,a0],0x10000000000),
([c8,y5,c6,b0,a0],0x10000000000),
([c8,z6,c6,b0,a0],0x10000000000),
([u2,t9,c6,b0,a0],0x10000000000),
([u8,u7,c6,b0,a0],0x10000000000),
([c8,s4,c6,b0,a0],0x10000000000),
([c9,s4,c6,b0,a0],0x10000000000),
([c9,z3,c6,b0,a0],0x10000000000),
([u4,u5,c6,b0,a0],0x10000000000),
([c8,y8,c6,b0,a0],0x10000000000),
([c9,y3,c6,b0,a0],0x10000000000),
([t0,t7,c6,b0,a0],0x10000000000),
([c8,y0,c6,b0,a0],0x10000000000),
([c8,c9,o9,b0,a0],0x10000000000),
([d6,d1,m8,b0,a0],0x10000000000),
([c8,c9,p5,b0,a0],0x10000000000),
([c6,i6,l7,b0,a0],0x10000000000),
([c8,c9,c6,p3,a0],0x10000000000),
([c8,c9,c6,p7,a0],0x10000000000),
([c6,b0,k9,l4,a0],0x10000000000),
([I7,c6,b0,e8,a0],0x10000000000),
([s4,c6,b0,e8,a0],0x10000000000),
([C0,c6,b0,e8,a0],0x10000000000),
([A1,c6,b0,e8,a0],0x10000000000),
([i3,c6,b0,r6,a0],0x10000000000),
([c9,c6,b0,r6,a0],0x10000000000),
([g6,c6,b0,r6,a0],0x10000000000),
([d7,c6,b0,r6,a0],0x10000000000),
([d2,d7,b0,n5,a0],0x10000000000),
([i3,c6,b0,n5,a0],0x10000000000),
([c9,c6,b0,n5,a0],0x10000000000),
([g6,c6,b0,n5,a0],0x10000000000),
([d7,c6,b0,n5,a0],0x10000000000),
([c9,c6,b0,J7,a0],0x10000000000),
([u2,c6,b0,o5,a0],0x10000000000),
([u8,c6,b0,j5,a0],0x10000000000),
([d2,d7,n7,c5,a0],0x10000000000),
([v0,v1,c6,c5,a0],0x10000000000),
([u2,t8,c6,c5,a0],0x10000000000),
([v4,v3,c6,c5,a0],0x10000000000),
([s9,t7,c6,c5,a0],0x10000000000),
([i7,c6,m8,c5,a0],0x10000000000),
([d4,d0,l7,c5,a0],0x10000000000),
([i3,c6,b0,k7,a0],0x10000000000),
([c9,c6,b0,k7,a0],0x10000000000),
([g6,c6,b0,k7,a0],0x10000000000),
([d7,c6,b0,k7,a0],0x10000000000),
([H9,c6,e6,c5,a0],0x10000000000),
([z6,c6,e6,c5,a0],0x10000000000),
([A4,c6,e6,c5,a0],0x10000000000),
([z5,c6,e6,c5,a0],0x10000000000),
([i3,c6,p4,c5,a0],0x10000000000),
([c9,c6,p4,c5,a0],0x10000000000),
([g6,c6,p4,c5,a0],0x10000000000),
([d7,c6,p4,c5,a0],0x10000000000),
([d2,d7,n0,c5,a0],0x10000000000),
([i3,c6,n0,c5,a0],0x10000000000),
([c9,c6,n0,c5,a0],0x10000000000),
([g6,c6,n0,c5,a0],0x10000000000),
([d7,c6,n0,c5,a0],0x10000000000),
([u2,c6,j0,c5,a0],0x10000000000),
([v4,c6,k0,c5,a0],0x10000000000),
([u9,v1,b0,c5,a0],0x10000000000),
([u3,u5,b0,c5,a0],0x10000000000),
([d2,d7,b0,c5,a0],0x10000000000),
([B2,d7,b0,c5,a0],0x10000000000),
([y2,d7,b0,c5,a0],0x10000000000),
([z9,d7,b0,c5,a0],0x10000000000),
([z2,d7,b0,c5,a0],0x10000000000),
([d2,z5,b0,c5,a0],0x10000000000),
([d2,A1,b0,c5,a0],0x10000000000),
([u8,u6,b0,c5,a0],0x10000000000),
([v4,v2,b0,c5,a0],0x10000000000),
([d2,s3,b0,c5,a0],0x10000000000),
([d7,s3,b0,c5,a0],0x10000000000),
([d2,y0,b0,c5,a0],0x10000000000),
([d2,A9,b0,c5,a0],0x10000000000),
([i3,c6,k6,c5,a0],0x10000000000),
([c9,c6,k6,c5,a0],0x10000000000),
([g6,c6,k6,c5,a0],0x10000000000),
([d7,c6,k6,c5,a0],0x10000000000),
([G1,e5,b0,c5,a0],0x10000000000),
([y5,e5,b0,c5,a0],0x10000000000),
([B7,e5,b0,c5,a0],0x10000000000),
([s3,e5,b0,c5,a0],0x10000000000),
([i3,p0,b0,c5,a0],0x10000000000),
([c9,p0,b0,c5,a0],0x10000000000),
([g6,p0,b0,c5,a0],0x10000000000),
([d7,p0,b0,c5,a0],0x10000000000),
([i3,r0,b0,c5,a0],0x10000000000),
([c9,r0,b0,c5,a0],0x10000000000),
([g6,r0,b0,c5,a0],0x10000000000),
([d7,r0,b0,c5,a0],0x10000000000),
([d7,J6,b0,c5,a0],0x10000000000),
([u8,j4,b0,c5,a0],0x10000000000),
([v4,j9,b0,c5,a0],0x10000000000),
([i3,k5,b0,c5,a0],0x10000000000),
([a6e,c6,b0,c5,a0],0x10000000000),
([a5g,c6,b0,c5,a0],0x10000000000),
([a6i,c6,b0,c5,a0],0x10000000000),
([a3w,c6,b0,c5,a0],0x10000000000),
([a5k,c6,b0,c5,a0],0x10000000000),
([a3A,c6,b0,c5,a0],0x10000000000),
([a0J,c6,b0,c5,a0],0x10000000000),
([a1U,c6,b0,c5,a0],0x10000000000),
([u2,c6,b0,c5,a0],0x10000000000),
([a3O,c6,b0,c5,a0],0x10000000000),
([u8,c6,b0,c5,a0],0x10000000000),
([a1e,c6,b0,c5,a0],0x10000000000),
([v4,c6,b0,c5,a0],0x10000000000),
([a2e,c6,b0,c5,a0],0x10000000000),
([a42,c6,b0,c5,a0],0x10000000000),
([i5,c6,b0,c5,a0],0x10000000000),
([a3Y,c6,b0,c5,a0],0x10000000000),
([c9,k5,b0,c5,a0],0x10000000000),
([a2a,c6,b0,c5,a0],0x10000000000),
([a3o,c6,b0,c5,a0],0x10000000000),
([a58,c6,b0,c5,a0],0x10000000000),
([v1,c6,b0,c5,a0],0x10000000000),
([a2S,c6,b0,c5,a0],0x10000000000),
([O2,c6,b0,c5,a0],0x10000000000),
([s4,c6,b0,c5,a0],0x10000000000),
([a1a,c6,b0,c5,a0],0x10000000000),
([g6,k5,b0,c5,a0],0x10000000000),
([a3k,c6,b0,c5,a0],0x10000000000),
([a66,c6,b0,c5,a0],0x10000000000),
([u5,c6,b0,c5,a0],0x10000000000),
([a2Q,c6,b0,c5,a0],0x10000000000),
([A4,c6,b0,c5,a0],0x10000000000),
([O0,c6,b0,c5,a0],0x10000000000),
([a3M,c6,b0,c5,a0],0x10000000000),
([d7,k5,b0,c5,a0],0x10000000000),
([a54,c6,b0,c5,a0],0x10000000000),
([a62,c6,b0,c5,a0],0x10000000000),
([t7,c6,b0,c5,a0],0x10000000000),
([s3,c6,b0,c5,a0],0x10000000000),
([a2M,c6,b0,c5,a0],0x10000000000),
([a2N,c6,b0,c5,a0],0x10000000000),
([a1S,c6,b0,c5,a0],0x10000000000),
([a0H,c6,b0,c5,a0],0x10000000000),
([K0,c6,b0,c5,a0],0x10000000000),
([d2,J8,b0,c5,a0],0x10000000000),
([c6,a2O,b0,c5,a0],0x10000000000),
([c6,a3R,b0,c5,a0],0x10000000000),
([d2,m8,b0,c5,a0],0x10000000000),
([d6,m8,b0,c5,a0],0x10000000000),
([d4,m8,b0,c5,a0],0x10000000000),
([g8,m8,b0,c5,a0],0x10000000000),
([c6,a6d,b0,c5,a0],0x10000000000),
([f2,m8,b0,c5,a0],0x10000000000),
([c6,m8,b0,c5,a0],0x10000000000),
([c6,a2y,b0,c5,a0],0x10000000000),
([i0,p5,b0,c5,a0],0x10000000000),
([d2,p5,b0,c5,a0],0x10000000000),
([g5,p5,b0,c5,a0],0x10000000000),
([c8,p5,b0,c5,a0],0x10000000000),
([e5,p5,b0,c5,a0],0x10000000000),
([m8,p5,b0,c5,a0],0x10000000000),
([c6,K8,b0,c5,a0],0x10000000000),
([c6,a5f,b0,c5,a0],0x10000000000),
([d2,l7,b0,c5,a0],0x10000000000),
([d6,l7,b0,c5,a0],0x10000000000),
([d4,l7,b0,c5,a0],0x10000000000),
([g8,l7,b0,c5,a0],0x10000000000),
([f2,l7,b0,c5,a0],0x10000000000),
([c6,l7,b0,c5,a0],0x10000000000),
([c6,a1G,b0,c5,a0],0x10000000000),
([i0,r7,b0,c5,a0],0x10000000000),
([d2,r7,b0,c5,a0],0x10000000000),
([g5,r7,b0,c5,a0],0x10000000000),
([c8,r7,b0,c5,a0],0x10000000000),
([e5,r7,b0,c5,a0],0x10000000000),
([l7,r7,b0,c5,a0],0x10000000000),
([c6,a1w,b0,c5,a0],0x10000000000),
([p5,e6,b0,c5,a0],0x10000000000),
([r7,e6,b0,c5,a0],0x10000000000),
([d2,d7,m9,c5,a0],0x10000000000),
([c6,b0,a4A,c5,a0],0x10000000000),
([c6,b0,a23,c5,a0],0x10000000000),
([c6,b0,a6h,c5,a0],0x10000000000),
([g5,c6,q8,c5,a0],0x10000000000),
([g0,c6,q8,c5,a0],0x10000000000),
([h7,c6,q8,c5,a0],0x10000000000),
([d0,c6,q8,c5,a0],0x10000000000),
([c6,f3,q8,c5,a0],0x10000000000),
([q6,b0,q8,c5,a0],0x10000000000),
([c6,b0,q8,c5,a0],0x10000000000),
([q5,b0,q8,c5,a0],0x10000000000),
([c6,b0,a4m,c5,a0],0x10000000000),
([i0,c6,p7,c5,a0],0x10000000000),
([d2,c6,p7,c5,a0],0x10000000000),
([g5,c6,p7,c5,a0],0x10000000000),
([c8,c6,p7,c5,a0],0x10000000000),
([e5,c6,p7,c5,a0],0x10000000000),
([c6,e6,p7,c5,a0],0x10000000000),
([c6,q8,p7,c5,a0],0x10000000000),
([c6,b0,M4,c5,a0],0x10000000000),
([c6,m8,m6,c5,a0],0x10000000000),
([c6,b0,a3v,c5,a0],0x10000000000),
([d4,d0,l4,c5,a0],0x10000000000),
([g5,c6,l4,c5,a0],0x10000000000),
([g0,c6,l4,c5,a0],0x10000000000),
([h7,c6,l4,c5,a0],0x10000000000),
([d0,c6,l4,c5,a0],0x10000000000),
([c6,f3,l4,c5,a0],0x10000000000),
([c6,b0,l4,c5,a0],0x10000000000),
([c6,b0,a1q,c5,a0],0x10000000000),
([d2,d7,n6,c5,a0],0x10000000000),
([i0,c6,n6,c5,a0],0x10000000000),
([d2,c6,n6,c5,a0],0x10000000000),
([g5,c6,n6,c5,a0],0x10000000000),
([c8,c6,n6,c5,a0],0x10000000000),
([e5,c6,n6,c5,a0],0x10000000000),
([c6,e6,n6,c5,a0],0x10000000000),
([c6,l4,n6,c5,a0],0x10000000000),
([c6,b0,a1g,c5,a0],0x10000000000),
([u5,b0,j2,c5,a0],0x10000000000),
([t7,c6,i8,c5,a0],0x10000000000),
([g6,e5,d8,c5,a0],0x10000000000),
([d7,e6,d8,c5,a0],0x10000000000),
([m8,b0,d8,c5,a0],0x10000000000),
([l7,b0,d8,c5,a0],0x10000000000),
([c6,q8,d8,c5,a0],0x10000000000),
([c6,l4,d8,c5,a0],0x10000000000),
([c6,b0,a0Y,c5,a0],0x10000000000),
([p5,b0,e8,c5,a0],0x10000000000),
([r7,b0,e8,c5,a0],0x10000000000),
([c6,p7,e8,c5,a0],0x10000000000),
([c6,n6,e8,c5,a0],0x10000000000),
([d2,d7,b0,n4,a0],0x10000000000),
([c8,c6,b0,J9,a0],0x10000000000),
([c6,b0,c5,a5y,a0],0x10000000000),
([c6,b0,c5,a0W,a0],0x10000000000),
([c6,b0,l4,k8,a0],0x10000000000),
([c6,b0,c5,a5j,a0],0x10000000000),
([c8,c6,b0,q4,a0],0x10000000000),
([h9,c6,b0,q4,a0],0x10000000000),
([g4,c6,b0,q4,a0],0x10000000000),
([d1,c6,b0,q4,a0],0x10000000000),
([c6,b0,f4,q4,a0],0x10000000000),
([q2,b0,c5,q4,a0],0x10000000000),
([c6,b0,c5,q4,a0],0x10000000000),
([q1,b0,c5,q4,a0],0x10000000000),
([c6,b0,c5,a4a,a0],0x10000000000),
([i0,c6,b0,r9,a0],0x10000000000),
([d2,c6,b0,r9,a0],0x10000000000),
([g5,c6,b0,r9,a0],0x10000000000),
([c8,c6,b0,r9,a0],0x10000000000),
([e5,c6,b0,r9,a0],0x10000000000),
([c6,e6,b0,r9,a0],0x10000000000),
([c6,b0,e8,r9,a0],0x10000000000),
([c6,b0,q4,r9,a0],0x10000000000),
([c6,l7,b0,l5,a0],0x10000000000),
([c6,b0,c5,a3z,a0],0x10000000000),
([d6,d1,b0,m5,a0],0x10000000000),
([c8,c6,b0,m5,a0],0x10000000000),
([h9,c6,b0,m5,a0],0x10000000000),
([g4,c6,b0,m5,a0],0x10000000000),
([d1,c6,b0,m5,a0],0x10000000000),
([c6,b0,f4,m5,a0],0x10000000000),
([c6,l9,c5,m5,a0],0x10000000000),
([c6,b0,c5,m5,a0],0x10000000000),
([c6,l8,c5,m5,a0],0x10000000000),
([c6,b0,c5,a2m,a0],0x10000000000),
([d2,d7,b0,n8,a0],0x10000000000),
([i0,c6,b0,n8,a0],0x10000000000),
([d2,c6,b0,n8,a0],0x10000000000),
([g5,c6,b0,n8,a0],0x10000000000),
([c8,c6,b0,n8,a0],0x10000000000),
([e5,c6,b0,n8,a0],0x10000000000),
([c6,e6,b0,n8,a0],0x10000000000),
([c6,b0,e8,n8,a0],0x10000000000),
([c6,b0,m5,n8,a0],0x10000000000),
([c6,b0,c5,a0z,a0],0x10000000000),
([v1,b0,c5,j6,a0],0x10000000000),
([t7,c6,b0,o0,a0],0x10000000000),
([c9,e5,b0,d9,a0],0x10000000000),
([d7,b0,e8,d9,a0],0x10000000000),
([m8,b0,c5,d9,a0],0x10000000000),
([l7,b0,c5,d9,a0],0x10000000000),
([c6,b0,q4,d9,a0],0x10000000000),
([c6,b0,m5,d9,a0],0x10000000000),
([c6,b0,c5,a1y,a0],0x10000000000),
([i3,c6,b0,c5,G2],0x10000000000),
([v1,c6,c5,j7,a0],0x10000000000),
([u5,c6,b0,j3,a0],0x10000000000),
([c9,c6,e6,e3,a0],0x10000000000),
([g6,c6,e8,e3,a0],0x10000000000),
([c6,q8,c5,e3,a0],0x10000000000),
([c6,l4,c5,e3,a0],0x10000000000),
([c6,b0,q4,e3,a0],0x10000000000),
([c6,b0,m5,e3,a0],0x10000000000),
([c6,b0,c5,a1i,a0],0x10000000000),
([i3,c6,b0,c5,I0],0x10000000000),
([c6,b0,r6,f8,a0],0x10000000000),
([c6,b0,n5,f8,a0],0x10000000000),
([c6,b0,k7,f8,a0],0x10000000000),
([c6,p4,c5,f8,a0],0x10000000000),
([c6,n0,c5,f8,a0],0x10000000000),
([c6,k6,c5,f8,a0],0x10000000000),
([p0,b0,c5,f8,a0],0x10000000000),
([r0,b0,c5,f8,a0],0x10000000000),
([k5,b0,c5,f8,a0],0x10000000000),
([c8,c6,b0,J3,a0],0x10000000000),
([d2,b0,c5,G8,a0],0x10000000000),
([c6,b0,c5,K3,a0],0x10000000000),
([c6,b0,c5,L1,a0],0x10000000000),
([t9,c6,b0,j1,a0],0x10000000000),
([c6,b0,o5,j1,a0],0x10000000000),
([t8,c6,c5,j1,a0],0x10000000000),
([c6,j0,c5,j1,a0],0x10000000000),
([d2,b0,c5,j1,a0],0x10000000000),
([d6,b0,c5,j1,a0],0x10000000000),
([d4,b0,c5,j1,a0],0x10000000000),
([g8,b0,c5,j1,a0],0x10000000000),
([f2,b0,c5,j1,a0],0x10000000000),
([c6,b0,c5,j1,a0],0x10000000000),
([b0,d8,c5,j1,a0],0x10000000000),
([b0,c5,d9,j1,a0],0x10000000000),
([c6,b0,c5,a2C,a0],0x10000000000),
([c6,b0,c5,a1K,a0],0x10000000000),
([c6,b0,c5,M7,a0],0x10000000000),
([u7,c6,b0,o8,a0],0x10000000000),
([c6,b0,j5,o8,a0],0x10000000000),
([g5,c6,c5,o8,a0],0x10000000000),
([g0,c6,c5,o8,a0],0x10000000000),
([h7,c6,c5,o8,a0],0x10000000000),
([d0,c6,c5,o8,a0],0x10000000000),
([c6,f3,c5,o8,a0],0x10000000000),
([u6,b0,c5,o8,a0],0x10000000000),
([j4,b0,c5,o8,a0],0x10000000000),
([c6,b0,c5,o8,a0],0x10000000000),
([c6,d8,c5,o8,a0],0x10000000000),
([c6,c5,e3,o8,a0],0x10000000000),
([c6,b0,c5,a4q,a0],0x10000000000),
([c6,b0,c5,a1u,a0],0x10000000000),
([c8,c6,b0,k1,a0],0x10000000000),
([h9,c6,b0,k1,a0],0x10000000000),
([g4,c6,b0,k1,a0],0x10000000000),
([d1,c6,b0,k1,a0],0x10000000000),
([c6,b0,c5,a1d,a0],0x10000000000),
([c6,b0,f4,k1,a0],0x10000000000),
([v3,c6,c5,k1,a0],0x10000000000),
([c6,k0,c5,k1,a0],0x10000000000),
([v2,b0,c5,k1,a0],0x10000000000),
([j9,b0,c5,k1,a0],0x10000000000),
([c6,b0,c5,k1,a0],0x10000000000),
([c6,b0,d9,k1,a0],0x10000000000),
([c6,b0,e3,k1,a0],0x10000000000),
([c6,b0,c5,a4e,a0],0x10000000000),
([c6,b0,c5,a2q,a0],0x10000000000),
([d6,d1,i7,c0,a0],0x10000000000),
([c6,b0,c5,a2d,a0],0x10000000000),
([v6,v7,c6,c0,a0],0x10000000000),
([t9,t8,c6,c0,a0],0x10000000000),
([w0,v9,c6,c0,a0],0x10000000000),
([s9,t0,c6,c0,a0],0x10000000000),
([n7,n9,c6,c0,a0],0x10000000000),
([d4,d0,i6,c0,a0],0x10000000000),
([z1,c6,e0,c0,a0],0x10000000000),
([H3,c6,e0,c0,a0],0x10000000000),
([A3,c6,e0,c0,a0],0x10000000000),
([z0,c6,e0,c0,a0],0x10000000000),
([c8,c6,p8,c0,a0],0x10000000000),
([h9,c6,p8,c0,a0],0x10000000000),
([g4,c6,p8,c0,a0],0x10000000000),
([d1,c6,p8,c0,a0],0x10000000000),
([g5,c6,s0,c0,a0],0x10000000000),
([g0,c6,s0,c0,a0],0x10000000000),
([h7,c6,s0,c0,a0],0x10000000000),
([d0,c6,s0,c0,a0],0x10000000000),
([c6,b0,c5,a41,a0],0x10000000000),
([d6,d1,l9,c0,a0],0x10000000000),
([c8,c6,l9,c0,a0],0x10000000000),
([h9,c6,l9,c0,a0],0x10000000000),
([g4,c6,l9,c0,a0],0x10000000000),
([d1,c6,l9,c0,a0],0x10000000000),
([c6,s0,f3,c0,a0],0x10000000000),
([t9,c6,j0,c0,a0],0x10000000000),
([c8,c6,k0,c0,a0],0x10000000000),
([h9,c6,k0,c0,a0],0x10000000000),
([g4,c6,k0,c0,a0],0x10000000000),
([d1,c6,k0,c0,a0],0x10000000000),
([v5,v7,b0,c0,a0],0x10000000000),
([u3,u4,b0,c0,a0],0x10000000000),
([d6,d1,b0,c0,a0],0x10000000000),
([z9,d1,b0,c0,a0],0x10000000000),
([B1,d1,b0,c0,a0],0x10000000000),
([y5,d1,b0,c0,a0],0x10000000000),
([y7,d1,b0,c0,a0],0x10000000000),
([d6,y3,b0,c0,a0],0x10000000000),
([d6,z0,b0,c0,a0],0x10000000000),
([d6,A1,b0,c0,a0],0x10000000000),
([u7,u6,b0,c0,a0],0x10000000000),
([w0,v8,b0,c0,a0],0x10000000000),
([d6,s2,b0,c0,a0],0x10000000000),
([d1,s2,b0,c0,a0],0x10000000000),
([d6,A8,b0,c0,a0],0x10000000000),
([w0,c6,k6,c0,a0],0x10000000000),
([y2,d5,b0,c0,a0],0x10000000000),
([F3,d5,b0,c0,a0],0x10000000000),
([B5,d5,b0,c0,a0],0x10000000000),
([s2,d5,b0,c0,a0],0x10000000000),
([c8,p6,b0,c0,a0],0x10000000000),
([h9,p6,b0,c0,a0],0x10000000000),
([g4,p6,b0,c0,a0],0x10000000000),
([d1,p6,b0,c0,a0],0x10000000000),
([d2,n9,b0,c0,a0],0x10000000000),
([d6,n9,b0,c0,a0],0x10000000000),
([d4,n9,b0,c0,a0],0x10000000000),
([g8,n9,b0,c0,a0],0x10000000000),
([c8,q2,b0,c0,a0],0x10000000000),
([h9,q2,b0,c0,a0],0x10000000000),
([g4,q2,b0,c0,a0],0x10000000000),
([d1,q2,b0,c0,a0],0x10000000000),
([n9,f2,b0,c0,a0],0x10000000000),
([d1,J2,b0,c0,a0],0x10000000000),
([u7,j4,b0,c0,a0],0x10000000000),
([c8,j9,b0,c0,a0],0x10000000000),
([h9,j9,b0,c0,a0],0x10000000000),
([g4,j9,b0,c0,a0],0x10000000000),
([d1,j9,b0,c0,a0],0x10000000000),
([a4G,c6,b0,c0,a0],0x10000000000),
([a2W,c6,b0,c0,a0],0x10000000000),
([a3s,c6,b0,c0,a0],0x10000000000),
([a5c,c6,b0,c0,a0],0x10000000000),
([v7,c6,b0,c0,a0],0x10000000000),
([w0,k5,b0,c0,a0],0x10000000000),
([a6C,c6,b0,c0,a0],0x10000000000),
([a24,c6,b0,c0,a0],0x10000000000),
([a5e,c6,b0,c0,a0],0x10000000000),
([a6G,c6,b0,c0,a0],0x10000000000),
([N2,c6,b0,c0,a0],0x10000000000),
([a3u,c6,b0,c0,a0],0x10000000000),
([a5o,c6,b0,c0,a0],0x10000000000),
([a3E,c6,b0,c0,a0],0x10000000000),
([a0I,c6,b0,c0,a0],0x10000000000),
([a2K,c6,b0,c0,a0],0x10000000000),
([t9,c6,b0,c0,a0],0x10000000000),
([a4y,c6,b0,c0,a0],0x10000000000),
([u7,c6,b0,c0,a0],0x10000000000),
([a1c,c6,b0,c0,a0],0x10000000000),
([w0,c6,b0,c0,a0],0x10000000000),
([a30,c6,b0,c0,a0],0x10000000000),
([a4K,c6,b0,c0,a0],0x10000000000),
([i4,c6,b0,c0,a0],0x10000000000),
([s4,c6,b0,c0,a0],0x10000000000),
([a19,c6,b0,c0,a0],0x10000000000),
([a3i,c6,b0,c0,a0],0x10000000000),
([a6u,c6,b0,c0,a0],0x10000000000),
([u4,c6,b0,c0,a0],0x10000000000),
([a4w,c6,b0,c0,a0],0x10000000000),
([a22,c6,b0,c0,a0],0x10000000000),
([A3,c6,b0,c0,a0],0x10000000000),
([M9,c6,b0,c0,a0],0x10000000000),
([a52,c6,b0,c0,a0],0x10000000000),
([a6q,c6,b0,c0,a0],0x10000000000),
([t0,c6,b0,c0,a0],0x10000000000),
([a2I,c6,b0,c0,a0],0x10000000000),
([s2,c6,b0,c0,a0],0x10000000000),
([a1X,c6,b0,c0,a0],0x10000000000),
([a1Y,c6,b0,c0,a0],0x10000000000),
([a0F,c6,b0,c0,a0],0x10000000000),
([K1,c6,b0,c0,a0],0x10000000000),
([a4B,c6,b0,c0,a0],0x10000000000),
([a6B,c6,b0,c0,a0],0x10000000000),
([n9,c6,b0,c0,a0],0x10000000000),
([a3c,c6,b0,c0,a0],0x10000000000),
([h8,o9,b0,c0,a0],0x10000000000),
([d6,o9,b0,c0,a0],0x10000000000),
([g0,o9,b0,c0,a0],0x10000000000),
([c9,o9,b0,c0,a0],0x10000000000),
([d5,o9,b0,c0,a0],0x10000000000),
([n9,o9,b0,c0,a0],0x10000000000),
([d6,J4,b0,c0,a0],0x10000000000),
([c6,a1Z,b0,c0,a0],0x10000000000),
([c6,L6,b0,c0,a0],0x10000000000),
([c6,a5d,b0,c0,a0],0x10000000000),
([d2,i6,b0,c0,a0],0x10000000000),
([d6,i6,b0,c0,a0],0x10000000000),
([d4,i6,b0,c0,a0],0x10000000000),
([g8,i6,b0,c0,a0],0x10000000000),
([f2,i6,b0,c0,a0],0x10000000000),
([c6,i6,b0,c0,a0],0x10000000000),
([c6,a1E,b0,c0,a0],0x10000000000),
([c6,a1A,b0,c0,a0],0x10000000000),
([h8,q5,b0,c0,a0],0x10000000000),
([d6,q5,b0,c0,a0],0x10000000000),
([g0,q5,b0,c0,a0],0x10000000000),
([c9,q5,b0,c0,a0],0x10000000000),
([d5,q5,b0,c0,a0],0x10000000000),
([i6,q5,b0,c0,a0],0x10000000000),
([o9,e0,b0,c0,a0],0x10000000000),
([q5,e0,b0,c0,a0],0x10000000000),
([c6,a2R,b0,c0,a0],0x10000000000),
([r8,s0,b0,c0,a0],0x10000000000),
([c6,a6F,b0,c0,a0],0x10000000000),
([c6,s0,b0,c0,a0],0x10000000000),
([r7,s0,b0,c0,a0],0x10000000000),
([c6,a4W,b0,c0,a0],0x10000000000),
([h8,c6,p3,c0,a0],0x10000000000),
([d6,c6,p3,c0,a0],0x10000000000),
([g0,c6,p3,c0,a0],0x10000000000),
([c9,c6,p3,c0,a0],0x10000000000),
([d5,c6,p3,c0,a0],0x10000000000),
([c6,e0,p3,c0,a0],0x10000000000),
([c6,s0,p3,c0,a0],0x10000000000),
([d6,d1,l8,c0,a0],0x10000000000),
([c6,b0,a3Q,c0,a0],0x10000000000),
([c6,b0,N6,c0,a0],0x10000000000),
([c6,b0,a3t,c0,a0],0x10000000000),
([d4,d0,k9,c0,a0],0x10000000000),
([g5,c6,k9,c0,a0],0x10000000000),
([g0,c6,k9,c0,a0],0x10000000000),
([h7,c6,k9,c0,a0],0x10000000000),
([d0,c6,k9,c0,a0],0x10000000000),
([c6,f3,k9,c0,a0],0x10000000000),
([c6,b0,k9,c0,a0],0x10000000000),
([c6,b0,a1o,c0,a0],0x10000000000),
([c6,b0,a1k,c0,a0],0x10000000000),
([d6,d1,m6,c0,a0],0x10000000000),
([h8,c6,m6,c0,a0],0x10000000000),
([d6,c6,m6,c0,a0],0x10000000000),
([g0,c6,m6,c0,a0],0x10000000000),
([c9,c6,m6,c0,a0],0x10000000000),
([d5,c6,m6,c0,a0],0x10000000000),
([c6,e0,m6,c0,a0],0x10000000000),
([c6,k9,m6,c0,a0],0x10000000000),
([n9,c6,n6,c0,a0],0x10000000000),
([c6,b0,a18,c0,a0],0x10000000000),
([u4,b0,j2,c0,a0],0x10000000000),
([t0,c6,i8,c0,a0],0x10000000000),
([g4,d5,d8,c0,a0],0x10000000000),
([d1,e0,d8,c0,a0],0x10000000000),
([c6,s0,d8,c0,a0],0x10000000000),
([n9,b0,d8,c0,a0],0x10000000000),
([i6,b0,d8,c0,a0],0x10000000000),
([c6,k9,d8,c0,a0],0x10000000000),
([o9,b0,e8,c0,a0],0x10000000000),
([q5,b0,e8,c0,a0],0x10000000000),
([c6,p3,e8,c0,a0],0x10000000000),
([c6,m6,e8,c0,a0],0x10000000000),
([c6,b0,a0Z,c0,a0],0x10000000000),
([c6,b0,a5n,c0,a0],0x10000000000),
([r0,b0,r6,c0,a0],0x10000000000),
([c6,b0,r6,c0,a0],0x10000000000),
([q9,b0,r6,c0,a0],0x10000000000),
([c6,b0,a4O,c0,a0],0x10000000000),
([c6,b0,a3D,c0,a0],0x10000000000),
([c6,n0,n5,c0,a0],0x10000000000),
([c6,b0,n5,c0,a0],0x10000000000),
([c6,m9,n5,c0,a0],0x10000000000),
([c6,b0,a34,c0,a0],0x10000000000),
([c6,b0,a0C,c0,a0],0x10000000000),
([c6,b0,a1C,c0,a0],0x10000000000),
([c6,b0,a1m,c0,a0],0x10000000000),
([c6,p8,f4,c0,a0],0x10000000000),
([c6,l9,f4,c0,a0],0x10000000000),
([c6,k0,f4,c0,a0],0x10000000000),
([p6,b0,f4,c0,a0],0x10000000000),
([q2,b0,f4,c0,a0],0x10000000000),
([j9,b0,f4,c0,a0],0x10000000000),
([d6,b0,G7,c0,a0],0x10000000000),
([c6,b0,K2,c0,a0],0x10000000000),
([t8,c6,o5,c0,a0],0x10000000000),
([c6,b0,L9,c0,a0],0x10000000000),
([c6,j0,o5,c0,a0],0x10000000000),
([d2,b0,o5,c0,a0],0x10000000000),
([d6,b0,o5,c0,a0],0x10000000000),
([d4,b0,o5,c0,a0],0x10000000000),
([g8,b0,o5,c0,a0],0x10000000000),
([f2,b0,o5,c0,a0],0x10000000000),
([c6,b0,o5,c0,a0],0x10000000000),
([c6,b0,a3g,c0,a0],0x10000000000),
([b0,d8,o5,c0,a0],0x10000000000),
([c6,b0,a1I,c0,a0],0x10000000000),
([g5,c6,j5,c0,a0],0x10000000000),
([g0,c6,j5,c0,a0],0x10000000000),
([h7,c6,j5,c0,a0],0x10000000000),
([d0,c6,j5,c0,a0],0x10000000000),
([c6,b0,N9,c0,a0],0x10000000000),
([c6,f3,j5,c0,a0],0x10000000000),
([u6,b0,j5,c0,a0],0x10000000000),
([j4,b0,j5,c0,a0],0x10000000000),
([c6,b0,j5,c0,a0],0x10000000000),
([c6,b0,a50,c0,a0],0x10000000000),
([c6,d8,j5,c0,a0],0x10000000000),
([c6,b0,a1s,c0,a0],0x10000000000),
([c6,b0,a1b,c0,a0],0x10000000000),
([v5,v6,c5,c0,a0],0x10000000000),
([u9,v0,c5,c0,a0],0x10000000000),
([d4,d0,c5,c0,a0],0x10000000000),
([z2,d0,c5,c0,a0],0x10000000000),
([y7,d0,c5,c0,a0],0x10000000000),
([B5,d0,c5,c0,a0],0x10000000000),
([B7,d0,c5,c0,a0],0x10000000000),
([d4,B6,c5,c0,a0],0x10000000000),
([d4,B3,c5,c0,a0],0x10000000000),
([d4,z0,c5,c0,a0],0x10000000000),
([d4,z5,c5,c0,a0],0x10000000000),
([v3,v2,c5,c0,a0],0x10000000000),
([v9,v8,c5,c0,a0],0x10000000000),
([d4,s1,c5,c0,a0],0x10000000000),
([d0,s1,c5,c0,a0],0x10000000000),
([B2,d3,c5,c0,a0],0x10000000000),
([B1,d3,c5,c0,a0],0x10000000000),
([E7,d3,c5,c0,a0],0x10000000000),
([s1,d3,c5,c0,a0],0x10000000000),
([g5,r8,c5,c0,a0],0x10000000000),
([g0,r8,c5,c0,a0],0x10000000000),
([h7,r8,c5,c0,a0],0x10000000000),
([d0,r8,c5,c0,a0],0x10000000000),
([d2,n7,c5,c0,a0],0x10000000000),
([d6,n7,c5,c0,a0],0x10000000000),
([d4,n7,c5,c0,a0],0x10000000000),
([g8,n7,c5,c0,a0],0x10000000000),
([g5,q6,c5,c0,a0],0x10000000000),
([g0,q6,c5,c0,a0],0x10000000000),
([h7,q6,c5,c0,a0],0x10000000000),
([d0,q6,c5,c0,a0],0x10000000000),
([d2,i7,c5,c0,a0],0x10000000000),
([d6,i7,c5,c0,a0],0x10000000000),
([d4,i7,c5,c0,a0],0x10000000000),
([g8,i7,c5,c0,a0],0x10000000000),
([v9,c6,k7,c0,a0],0x10000000000),
([n7,f2,c5,c0,a0],0x10000000000),
([i7,f2,c5,c0,a0],0x10000000000),
([d0,I4,c5,c0,a0],0x10000000000),
([g5,j4,c5,c0,a0],0x10000000000),
([g0,j4,c5,c0,a0],0x10000000000),
([h7,j4,c5,c0,a0],0x10000000000),
([d0,j4,c5,c0,a0],0x10000000000),
([v3,j9,c5,c0,a0],0x10000000000),
([a5E,c6,c5,c0,a0],0x10000000000),
([a2V,c6,c5,c0,a0],0x10000000000),
([a3q,c6,c5,c0,a0],0x10000000000),
([a6a,c6,c5,c0,a0],0x10000000000),
([v6,c6,c5,c0,a0],0x10000000000),
([a29,c6,c5,c0,a0],0x10000000000),
([a3m,c6,c5,c0,a0],0x10000000000),
([a6y,c6,c5,c0,a0],0x10000000000),
([v0,c6,c5,c0,a0],0x10000000000),
([a5u,c6,c5,c0,a0],0x10000000000),
([a6A,c6,c5,c0,a0],0x10000000000),
([a0U,c6,c5,c0,a0],0x10000000000),
([a6c,c6,c5,c0,a0],0x10000000000),
([v9,k5,c5,c0,a0],0x10000000000),
([a0T,c6,c5,c0,a0],0x10000000000),
([a6K,c6,c5,c0,a0],0x10000000000),
([N1,c6,c5,c0,a0],0x10000000000),
([a3y,c6,c5,c0,a0],0x10000000000),
([a6m,c6,c5,c0,a0],0x10000000000),
([a3C,c6,c5,c0,a0],0x10000000000),
([a1T,c6,c5,c0,a0],0x10000000000),
([a2J,c6,c5,c0,a0],0x10000000000),
([t8,c6,c5,c0,a0],0x10000000000),
([a5w,c6,c5,c0,a0],0x10000000000),
([v3,c6,c5,c0,a0],0x10000000000),
([a2c,c6,c5,c0,a0],0x10000000000),
([v9,c6,c5,c0,a0],0x10000000000),
([a2Y,c6,c5,c0,a0],0x10000000000),
([a5I,c6,c5,c0,a0],0x10000000000),
([q0,c6,c5,c0,a0],0x10000000000),
([A4,c6,c5,c0,a0],0x10000000000),
([A3,c6,c5,c0,a0],0x10000000000),
([M8,c6,c5,c0,a0],0x10000000000),
([a60,c6,c5,c0,a0],0x10000000000),
([a6o,c6,c5,c0,a0],0x10000000000),
([s9,c6,c5,c0,a0],0x10000000000),
([a2G,c6,c5,c0,a0],0x10000000000),
([a1Q,c6,c5,c0,a0],0x10000000000),
([s1,c6,c5,c0,a0],0x10000000000),
([a0N,c6,c5,c0,a0],0x10000000000),
([a0O,c6,c5,c0,a0],0x10000000000),
([K9,c6,c5,c0,a0],0x10000000000),
([a5z,c6,c5,c0,a0],0x10000000000),
([a6z,c6,c5,c0,a0],0x10000000000),
([n7,c6,c5,c0,a0],0x10000000000),
([a3a,c6,c5,c0,a0],0x10000000000),
([L7,c6,c5,c0,a0],0x10000000000),
([a6b,c6,c5,c0,a0],0x10000000000),
([i7,c6,c5,c0,a0],0x10000000000),
([a2w,c6,c5,c0,a0],0x10000000000),
([a2s,c6,c5,c0,a0],0x10000000000),
([g9,q9,c5,c0,a0],0x10000000000),
([d4,q9,c5,c0,a0],0x10000000000),
([g4,q9,c5,c0,a0],0x10000000000),
([g6,q9,c5,c0,a0],0x10000000000),
([d3,q9,c5,c0,a0],0x10000000000),
([n7,q9,c5,c0,a0],0x10000000000),
([g9,q1,c5,c0,a0],0x10000000000),
([d4,q1,c5,c0,a0],0x10000000000),
([g4,q1,c5,c0,a0],0x10000000000),
([g6,q1,c5,c0,a0],0x10000000000),
([d3,q1,c5,c0,a0],0x10000000000),
([i7,q1,c5,c0,a0],0x10000000000),
([c6,a0P,c5,c0,a0],0x10000000000),
([d4,I5,c5,c0,a0],0x10000000000),
([v8,b0,k7,c0,a0],0x10000000000),
([c6,k6,k7,c0,a0],0x10000000000),
([k5,b0,k7,c0,a0],0x10000000000),
([c6,b0,k7,c0,a0],0x10000000000),
([q9,e0,c5,c0,a0],0x10000000000),
([q1,e0,c5,c0,a0],0x10000000000),
([c6,a2T,c5,c0,a0],0x10000000000),
([p6,p8,c5,c0,a0],0x10000000000),
([c6,a6J,c5,c0,a0],0x10000000000),
([c6,p8,c5,c0,a0],0x10000000000),
([p5,p8,c5,c0,a0],0x10000000000),
([c6,a5U,c5,c0,a0],0x10000000000),
([c6,b0,a4S,c0,a0],0x10000000000),
([c6,b0,a38,c0,a0],0x10000000000),
([c6,O6,c5,c0,a0],0x10000000000),
([c6,a3x,c5,c0,a0],0x10000000000),
([c6,l9,c5,c0,a0],0x10000000000),
([c6,a2k,c5,c0,a0],0x10000000000),
([c6,a2g,c5,c0,a0],0x10000000000),
([c6,b0,a2Z,c0,a0],0x10000000000),
([c6,a28,c5,c0,a0],0x10000000000),
([c6,b0,a4J,c0,a0],0x10000000000),
([q9,e6,c5,c0,a0],0x10000000000),
([q1,e6,c5,c0,a0],0x10000000000),
([c6,a26,c5,c0,a0],0x10000000000),
([c6,a6l,c5,c0,a0],0x10000000000),
([p0,p4,c5,c0,a0],0x10000000000),
([c6,p4,c5,c0,a0],0x10000000000),
([o9,p4,c5,c0,a0],0x10000000000),
([c6,a5M,c5,c0,a0],0x10000000000),
([c6,a3B,c5,c0,a0],0x10000000000),
([c6,n0,c5,c0,a0],0x10000000000),
([c6,a32,c5,c0,a0],0x10000000000),
([c6,a1N,c5,c0,a0],0x10000000000),
([c6,a2u,c5,c0,a0],0x10000000000),
([c6,a2i,c5,c0,a0],0x10000000000),
([r8,f3,c5,c0,a0],0x10000000000),
([q6,f3,c5,c0,a0],0x10000000000),
([j4,f3,c5,c0,a0],0x10000000000),
([d4,G6,c5,c0,a0],0x10000000000),
([d2,j0,c5,c0,a0],0x10000000000),
([d6,j0,c5,c0,a0],0x10000000000),
([d4,j0,c5,c0,a0],0x10000000000),
([c6,L0,c5,c0,a0],0x10000000000),
([g8,j0,c5,c0,a0],0x10000000000),
([c6,L8,c5,c0,a0],0x10000000000),
([f2,j0,c5,c0,a0],0x10000000000),
([c6,j0,c5,c0,a0],0x10000000000),
([c6,a3e,c5,c0,a0],0x10000000000),
([c6,a2A,c5,c0,a0],0x10000000000),
([v2,k0,c5,c0,a0],0x10000000000),
([c6,O9,c5,c0,a0],0x10000000000),
([j9,k0,c5,c0,a0],0x10000000000),
([c6,k0,c5,c0,a0],0x10000000000),
([c6,a5Y,c5,c0,a0],0x10000000000),
([a5D,b0,c5,c0,a0],0x10000000000),
([a4F,b0,c5,c0,a0],0x10000000000),
([a5a,b0,c5,c0,a0],0x10000000000),
([a68,b0,c5,c0,a0],0x10000000000),
([v5,b0,c5,c0,a0],0x10000000000),
([a3X,b0,c5,c0,a0],0x10000000000),
([a56,b0,c5,c0,a0],0x10000000000),
([a6w,b0,c5,c0,a0],0x10000000000),
([u9,b0,c5,c0,a0],0x10000000000),
([a5s,b0,c5,c0,a0],0x10000000000),
([a64,b0,c5,c0,a0],0x10000000000),
([a6s,b0,c5,c0,a0],0x10000000000),
([u3,b0,c5,c0,a0],0x10000000000),
([a4u,b0,c5,c0,a0],0x10000000000),
([a3K,b0,c5,c0,a0],0x10000000000),
([c6,a2o,c5,c0,a0],0x10000000000),
([a6E,b0,c5,c0,a0],0x10000000000),
([a0R,b0,c5,c0,a0],0x10000000000),
([a6g,b0,c5,c0,a0],0x10000000000),
([v8,k6,c5,c0,a0],0x10000000000),
([a0Q,b0,c5,c0,a0],0x10000000000),
([a6I,b0,c5,c0,a0],0x10000000000),
([a20,b0,c5,c0,a0],0x10000000000),
([a5i,b0,c5,c0,a0],0x10000000000),
([a6k,b0,c5,c0,a0],0x10000000000),
([a5m,b0,c5,c0,a0],0x10000000000),
([a3N,b0,c5,c0,a0],0x10000000000),
([a4x,b0,c5,c0,a0],0x10000000000),
([u6,b0,c5,c0,a0],0x10000000000),
([a5v,b0,c5,c0,a0],0x10000000000),
([v2,b0,c5,c0,a0],0x10000000000),
([a40,b0,c5,c0,a0],0x10000000000),
([v8,b0,c5,c0,a0],0x10000000000),
([a4I,b0,c5,c0,a0],0x10000000000),
([a5G,b0,c5,c0,a0],0x10000000000),
([p9,b0,c5,c0,a0],0x10000000000),
([s3,b0,c5,c0,a0],0x10000000000),
([s2,b0,c5,c0,a0],0x10000000000),
([a1V,b0,c5,c0,a0],0x10000000000),
([s1,b0,c5,c0,a0],0x10000000000),
([c6,a2b,c5,c0,a0],0x10000000000),
([a0K,b0,c5,c0,a0],0x10000000000),
([a0L,b0,c5,c0,a0],0x10000000000),
([M5,b0,c5,c0,a0],0x10000000000),
([a5A,b0,c5,c0,a0],0x10000000000),
([a6D,b0,c5,c0,a0],0x10000000000),
([r8,b0,c5,c0,a0],0x10000000000),
([a4U,b0,c5,c0,a0],0x10000000000),
([N7,b0,c5,c0,a0],0x10000000000),
([a6f,b0,c5,c0,a0],0x10000000000),
([q6,b0,c5,c0,a0],0x10000000000),
([a4k,b0,c5,c0,a0],0x10000000000),
([a4g,b0,c5,c0,a0],0x10000000000),
([k5,k6,c5,c0,a0],0x10000000000),
([c6,k6,c5,c0,a0],0x10000000000),
([c6,a5Q,c5,c0,a0],0x10000000000),
([a4D,b0,c5,c0,a0],0x10000000000),
([a6H,b0,c5,c0,a0],0x10000000000),
([p6,b0,c5,c0,a0],0x10000000000),
([a5S,b0,c5,c0,a0],0x10000000000),
([O7,b0,c5,c0,a0],0x10000000000),
([c6,a36,c5,c0,a0],0x10000000000),
([a5h,b0,c5,c0,a0],0x10000000000),
([q2,b0,c5,c0,a0],0x10000000000),
([a48,b0,c5,c0,a0],0x10000000000),
([a44,b0,c5,c0,a0],0x10000000000),
([c6,a2X,c5,c0,a0],0x10000000000),
([a3W,b0,c5,c0,a0],0x10000000000),
([c6,a5H,c5,c0,a0],0x10000000000),
([a3U,b0,c5,c0,a0],0x10000000000),
([a6j,b0,c5,c0,a0],0x10000000000),
([p0,b0,c5,c0,a0],0x10000000000),
([a5K,b0,c5,c0,a0],0x10000000000),
([a5l,b0,c5,c0,a0],0x10000000000),
([r0,b0,c5,c0,a0],0x10000000000),
([a4M,b0,c5,c0,a0],0x10000000000),
([a3H,b0,c5,c0,a0],0x10000000000),
([a4i,b0,c5,c0,a0],0x10000000000),
([a46,b0,c5,c0,a0],0x10000000000),
([M6,b0,c5,c0,a0],0x10000000000),
([N8,b0,c5,c0,a0],0x10000000000),
([j4,b0,c5,c0,a0],0x10000000000),
([a4Y,b0,c5,c0,a0],0x10000000000),
([a4o,b0,c5,c0,a0],0x10000000000),
([O8,b0,c5,c0,a0],0x10000000000),
([j9,b0,c5,c0,a0],0x10000000000),
([a5W,b0,c5,c0,a0],0x10000000000),
([a4c,b0,c5,c0,a0],0x10000000000),
([a3Z,b0,c5,c0,a0],0x10000000000),
([k5,b0,c5,c0,a0],0x10000000000),
([a5O,b0,c5,c0,a0],0x10000000000),
([a4Q,b0,c5,c0,a0],0x10000000000),
([a4H,b0,c5,c0,a0],0x10000000000),
([a5F,b0,c5,c0,a0],0x10000000000),
([c6,b0,c5,c0,a0],0x10000000000),
([a4P,b0,c5,c0,a0],0x10000000000),
([a5N,b0,c5,c0,a0],0x10000000000),
([a4b,b0,c5,c0,a0],0x10000000000),
([a5V,b0,c5,c0,a0],0x10000000000),
([a4n,b0,c5,c0,a0],0x10000000000),
([a4X,b0,c5,c0,a0],0x10000000000),
([a45,b0,c5,c0,a0],0x10000000000),
([a4h,b0,c5,c0,a0],0x10000000000),
([a3G,b0,c5,c0,a0],0x10000000000),
([a4L,b0,c5,c0,a0],0x10000000000),
([q9,b0,c5,c0,a0],0x10000000000),
([a5J,b0,c5,c0,a0],0x10000000000),
([o9,b0,c5,c0,a0],0x10000000000),
([N3,b0,c5,c0,a0],0x10000000000),
([a3V,b0,c5,c0,a0],0x10000000000),
([c6,a35,c5,c0,a0],0x10000000000),
([c6,a5P,c5,c0,a0],0x10000000000),
([a43,b0,c5,c0,a0],0x10000000000),
([a47,b0,c5,c0,a0],0x10000000000),
([q1,b0,c5,c0,a0],0x10000000000),
([a5q,b0,c5,c0,a0],0x10000000000),
([a5R,b0,c5,c0,a0],0x10000000000),
([p5,b0,c5,c0,a0],0x10000000000),
([O3,b0,c5,c0,a0],0x10000000000),
([a4f,b0,c5,c0,a0],0x10000000000),
([a4j,b0,c5,c0,a0],0x10000000000),
([q5,b0,c5,c0,a0],0x10000000000),
([a4s,b0,c5,c0,a0],0x10000000000),
([a4T,b0,c5,c0,a0],0x10000000000),
([r7,b0,c5,c0,a0],0x10000000000),
([P1,b0,c5,c0,a0],0x10000000000),
([a3I,b0,c5,c0,a0],0x10000000000),
([c6,a2n,c5,c0,a0],0x10000000000),
([c6,a5X,c5,c0,a0],0x10000000000),
([c6,a2z,c5,c0,a0],0x10000000000),
([c6,a3d,c5,c0,a0],0x10000000000),
([c6,a2h,c5,c0,a0],0x10000000000),
([c6,a2t,c5,c0,a0],0x10000000000),
([c6,a1M,c5,c0,a0],0x10000000000),
([g7,m9,c5,c0,a0],0x10000000000),
([d0,m9,c5,c0,a0],0x10000000000),
([d1,m9,c5,c0,a0],0x10000000000),
([d7,m9,c5,c0,a0],0x10000000000),
([d3,m9,c5,c0,a0],0x10000000000),
([r8,m9,c5,c0,a0],0x10000000000),
([d5,m9,c5,c0,a0],0x10000000000),
([c6,a31,c5,c0,a0],0x10000000000),
([e5,m9,c5,c0,a0],0x10000000000),
([c6,m9,c5,c0,a0],0x10000000000),
([c6,a5L,c5,c0,a0],0x10000000000),
([p0,p3,c5,c0,a0],0x10000000000),
([c6,p3,c5,c0,a0],0x10000000000),
([o9,p3,c5,c0,a0],0x10000000000),
([c6,L3,c5,c0,a0],0x10000000000),
([c6,b0,a37,c0,a0],0x10000000000),
([c6,b0,a4R,c0,a0],0x10000000000),
([c6,a27,c5,c0,a0],0x10000000000),
([c6,a2f,c5,c0,a0],0x10000000000),
([g7,l8,c5,c0,a0],0x10000000000),
([d0,l8,c5,c0,a0],0x10000000000),
([d1,l8,c5,c0,a0],0x10000000000),
([d7,l8,c5,c0,a0],0x10000000000),
([d3,l8,c5,c0,a0],0x10000000000),
([q6,l8,c5,c0,a0],0x10000000000),
([c6,a2j,c5,c0,a0],0x10000000000),
([d5,l8,c5,c0,a0],0x10000000000),
([e5,l8,c5,c0,a0],0x10000000000),
([c6,l8,c5,c0,a0],0x10000000000),
([c6,a5p,c5,c0,a0],0x10000000000),
([c6,a5T,c5,c0,a0],0x10000000000),
([p6,p7,c5,c0,a0],0x10000000000),
([c6,p7,c5,c0,a0],0x10000000000),
([p5,p7,c5,c0,a0],0x10000000000),
([c6,M1,c5,c0,a0],0x10000000000),
([c6,a2r,c5,c0,a0],0x10000000000),
([c6,a2v,c5,c0,a0],0x10000000000),
([c6,m6,c5,c0,a0],0x10000000000),
([c6,a2E,c5,c0,a0],0x10000000000),
([c6,a39,c5,c0,a0],0x10000000000),
([c6,n6,c5,c0,a0],0x10000000000),
([c6,P0,c5,c0,a0],0x10000000000),
([b0,a0M,c5,c0,a0],0x10000000000),
([d0,G9,c5,c0,a0],0x10000000000),
([c6,a1O,c5,c0,a0],0x10000000000),
([b0,a3J,c5,c0,a0],0x10000000000),
([c6,b0,a1r,c0,a0],0x10000000000),
([c6,a1P,c5,c0,a0],0x10000000000),
([b0,a4t,c5,c0,a0],0x10000000000),
([c6,a2F,c5,c0,a0],0x10000000000),
([d3,x2,c5,c0,a0],0x10000000000),
([c6,a0V,c5,c0,a0],0x10000000000),
([b0,a0S,c5,c0,a0],0x10000000000),
([g9,j2,c5,c0,a0],0x10000000000),
([d4,j2,c5,c0,a0],0x10000000000),
([g4,j2,c5,c0,a0],0x10000000000),
([g6,j2,c5,c0,a0],0x10000000000),
([d3,j2,c5,c0,a0],0x10000000000),
([e0,j2,c5,c0,a0],0x10000000000),
([e6,j2,c5,c0,a0],0x10000000000),
([j0,j2,c5,c0,a0],0x10000000000),
([b0,j2,c5,c0,a0],0x10000000000),
([b0,a6r,c5,c0,a0],0x10000000000),
([b0,a63,c5,c0,a0],0x10000000000),
([g7,i8,c5,c0,a0],0x10000000000),
([d0,i8,c5,c0,a0],0x10000000000),
([d1,i8,c5,c0,a0],0x10000000000),
([d7,i8,c5,c0,a0],0x10000000000),
([d3,i8,c5,c0,a0],0x10000000000),
([d5,i8,c5,c0,a0],0x10000000000),
([e5,i8,c5,c0,a0],0x10000000000),
([j4,i8,c5,c0,a0],0x10000000000),
([c6,i8,c5,c0,a0],0x10000000000),
([c6,a6n,c5,c0,a0],0x10000000000),
([c6,a5Z,c5,c0,a0],0x10000000000),
([E6,d8,c5,c0,a0],0x10000000000),
([s1,d8,c5,c0,a0],0x10000000000),
([A8,d8,c5,c0,a0],0x10000000000),
([A9,d8,c5,c0,a0],0x10000000000),
([w5,d8,c5,c0,a0],0x10000000000),
([w7,d8,c5,c0,a0],0x10000000000),
([d3,d8,c5,c0,a0],0x10000000000),
([r8,d8,c5,c0,a0],0x10000000000),
([n7,d8,c5,c0,a0],0x10000000000),
([q6,d8,c5,c0,a0],0x10000000000),
([i7,d8,c5,c0,a0],0x10000000000),
([j4,d8,c5,c0,a0],0x10000000000),
([j0,d8,c5,c0,a0],0x10000000000),
([c6,b0,a4Z,c0,a0],0x10000000000),
([c6,b0,a1H,c0,a0],0x10000000000),
([c6,b0,a3f,c0,a0],0x10000000000),
([c6,b0,a1l,c0,a0],0x10000000000),
([c6,b0,a1B,c0,a0],0x10000000000),
([c6,b0,a0B,c0,a0],0x10000000000),
([c6,b0,a33,c0,a0],0x10000000000),
([c6,n0,n4,c0,a0],0x10000000000),
([g7,b0,n4,c0,a0],0x10000000000),
([d0,b0,n4,c0,a0],0x10000000000),
([d1,b0,n4,c0,a0],0x10000000000),
([d7,b0,n4,c0,a0],0x10000000000),
([d3,b0,n4,c0,a0],0x10000000000),
([d5,b0,n4,c0,a0],0x10000000000),
([p6,b0,n4,c0,a0],0x10000000000),
([e5,b0,n4,c0,a0],0x10000000000),
([c6,b0,n4,c0,a0],0x10000000000),
([c6,m9,n4,c0,a0],0x10000000000),
([g9,c6,r5,c0,a0],0x10000000000),
([d4,c6,r5,c0,a0],0x10000000000),
([g4,c6,r5,c0,a0],0x10000000000),
([g6,c6,r5,c0,a0],0x10000000000),
([d3,c6,r5,c0,a0],0x10000000000),
([c6,e0,r5,c0,a0],0x10000000000),
([c6,p8,r5,c0,a0],0x10000000000),
([c6,e6,r5,c0,a0],0x10000000000),
([c6,b0,a4N,c0,a0],0x10000000000),
([r0,b0,r5,c0,a0],0x10000000000),
([c6,b0,r5,c0,a0],0x10000000000),
([q9,b0,r5,c0,a0],0x10000000000),
([c6,b0,K5,c0,a0],0x10000000000),
([c6,b0,c5,a2p,a0],0x10000000000),
([c6,b0,c5,a4d,a0],0x10000000000),
([c6,b0,a17,c0,a0],0x10000000000),
([c6,b0,a1j,c0,a0],0x10000000000),
([d4,d0,k8,c0,a0],0x10000000000),
([c6,b0,a1n,c0,a0],0x10000000000),
([g7,b0,k8,c0,a0],0x10000000000),
([d0,b0,k8,c0,a0],0x10000000000),
([d1,b0,k8,c0,a0],0x10000000000),
([d7,b0,k8,c0,a0],0x10000000000),
([d3,b0,k8,c0,a0],0x10000000000),
([d5,b0,k8,c0,a0],0x10000000000),
([q2,b0,k8,c0,a0],0x10000000000),
([e5,b0,k8,c0,a0],0x10000000000),
([c6,b0,k8,c0,a0],0x10000000000),
([c6,b0,c5,a1t,a0],0x10000000000),
([c6,b0,a4r,c0,a0],0x10000000000),
([c6,b0,c5,a4p,a0],0x10000000000),
([c6,b0,a4V,c0,a0],0x10000000000),
([r8,b0,r9,c0,a0],0x10000000000),
([c6,b0,r9,c0,a0],0x10000000000),
([r7,b0,r9,c0,a0],0x10000000000),
([c6,b0,M0,c0,a0],0x10000000000),
([c6,c5,a3P,c0,a0],0x10000000000),
([c6,b0,a1z,c0,a0],0x10000000000),
([d4,d0,l5,c0,a0],0x10000000000),
([c6,b0,a1D,c0,a0],0x10000000000),
([g9,c6,l5,c0,a0],0x10000000000),
([d4,c6,l5,c0,a0],0x10000000000),
([g4,c6,l5,c0,a0],0x10000000000),
([g6,c6,l5,c0,a0],0x10000000000),
([d3,c6,l5,c0,a0],0x10000000000),
([c6,e0,l5,c0,a0],0x10000000000),
([c6,l9,l5,c0,a0],0x10000000000),
([c6,e6,l5,c0,a0],0x10000000000),
([c6,b0,l5,c0,a0],0x10000000000),
([c6,b0,a2D,c0,a0],0x10000000000),
([c6,b0,c5,a1J,a0],0x10000000000),
([c6,b0,c5,a2B,a0],0x10000000000),
([c6,b0,a3b,c0,a0],0x10000000000),
([n7,c6,n8,c0,a0],0x10000000000),
([c6,b0,n8,c0,a0],0x10000000000),
([c6,n6,n8,c0,a0],0x10000000000),
([c6,b0,O1,c0,a0],0x10000000000),
([b0,c5,a1W,c0,a0],0x10000000000),
([d1,b0,H0,c0,a0],0x10000000000),
([c6,b0,a0D,c0,a0],0x10000000000),
([c6,b0,a0E,c0,a0],0x10000000000),
([b0,c5,a5r,c0,a0],0x10000000000),
([c6,b0,a2H,c0,a0],0x10000000000),
([d5,b0,x5,c0,a0],0x10000000000),
([c6,b0,a25,c0,a0],0x10000000000),
([b0,c5,a21,c0,a0],0x10000000000),
([h8,b0,j6,c0,a0],0x10000000000),
([d6,b0,j6,c0,a0],0x10000000000),
([g0,b0,j6,c0,a0],0x10000000000),
([c9,b0,j6,c0,a0],0x10000000000),
([d5,b0,j6,c0,a0],0x10000000000),
([e0,b0,j6,c0,a0],0x10000000000),
([b0,e8,j6,c0,a0],0x10000000000),
([b0,o5,j6,c0,a0],0x10000000000),
([v0,c5,j6,c0,a0],0x10000000000),
([b0,c5,j6,c0,a0],0x10000000000),
([b0,c5,a6v,c0,a0],0x10000000000),
([b0,c5,a55,c0,a0],0x10000000000),
([s9,c6,o0,c0,a0],0x10000000000),
([g7,b0,o0,c0,a0],0x10000000000),
([d0,b0,o0,c0,a0],0x10000000000),
([d1,b0,o0,c0,a0],0x10000000000),
([d7,b0,o0,c0,a0],0x10000000000),
([d3,b0,o0,c0,a0],0x10000000000),
([d5,b0,o0,c0,a0],0x10000000000),
([e5,b0,o0,c0,a0],0x10000000000),
([j9,b0,o0,c0,a0],0x10000000000),
([c6,b0,o0,c0,a0],0x10000000000),
([c6,b0,a6p,c0,a0],0x10000000000),
([c6,b0,a51,c0,a0],0x10000000000),
([c6,i8,o0,c0,a0],0x10000000000),
([g0,d3,d9,c0,a0],0x10000000000),
([d0,e0,d9,c0,a0],0x10000000000),
([c6,p8,d9,c0,a0],0x10000000000),
([c6,l9,d9,c0,a0],0x10000000000),
([c6,k0,d9,c0,a0],0x10000000000),
([F2,b0,d9,c0,a0],0x10000000000),
([B3,b0,d9,c0,a0],0x10000000000),
([s2,b0,d9,c0,a0],0x10000000000),
([y0,b0,d9,c0,a0],0x10000000000),
([w5,b0,d9,c0,a0],0x10000000000),
([x3,b0,d9,c0,a0],0x10000000000),
([d5,b0,d9,c0,a0],0x10000000000),
([p6,b0,d9,c0,a0],0x10000000000),
([n9,b0,d9,c0,a0],0x10000000000),
([q2,b0,d9,c0,a0],0x10000000000),
([j9,b0,d9,c0,a0],0x10000000000),
([i6,b0,d9,c0,a0],0x10000000000),
([b0,o5,d9,c0,a0],0x10000000000),
([n7,c5,d9,c0,a0],0x10000000000),
([i7,c5,d9,c0,a0],0x10000000000),
([j0,c5,d9,c0,a0],0x10000000000),
([c6,c5,a5t,c0,a0],0x10000000000),
([c6,b0,a4v,c0,a0],0x10000000000),
([c6,e0,x8,c0,a0],0x10000000000),
([c6,b0,a3T,c0,a0],0x10000000000),
([c6,c5,a3S,c0,a0],0x10000000000),
([h8,c6,j7,c0,a0],0x10000000000),
([d6,c6,j7,c0,a0],0x10000000000),
([g0,c6,j7,c0,a0],0x10000000000),
([c9,c6,j7,c0,a0],0x10000000000),
([d5,c6,j7,c0,a0],0x10000000000),
([c6,e0,j7,c0,a0],0x10000000000),
([c6,e8,j7,c0,a0],0x10000000000),
([c6,j5,j7,c0,a0],0x10000000000),
([u9,c5,j7,c0,a0],0x10000000000),
([c6,c5,j7,c0,a0],0x10000000000),
([c6,c5,a6x,c0,a0],0x10000000000),
([c5,j6,j7,c0,a0],0x10000000000),
([c6,c5,a3l,c0,a0],0x10000000000),
([g9,c6,j3,c0,a0],0x10000000000),
([d4,c6,j3,c0,a0],0x10000000000),
([g4,c6,j3,c0,a0],0x10000000000),
([g6,c6,j3,c0,a0],0x10000000000),
([d3,c6,j3,c0,a0],0x10000000000),
([c6,e0,j3,c0,a0],0x10000000000),
([c6,e6,j3,c0,a0],0x10000000000),
([c6,k0,j3,c0,a0],0x10000000000),
([u3,b0,j3,c0,a0],0x10000000000),
([c6,b0,j3,c0,a0],0x10000000000),
([c6,b0,a6t,c0,a0],0x10000000000),
([b0,j2,j3,c0,a0],0x10000000000),
([c6,b0,a3h,c0,a0],0x10000000000),
([d6,d3,e3,c0,a0],0x10000000000),
([d4,d5,e3,c0,a0],0x10000000000),
([H2,c6,e3,c0,a0],0x10000000000),
([y7,c6,e3,c0,a0],0x10000000000),
([A3,c6,e3,c0,a0],0x10000000000),
([y8,c6,e3,c0,a0],0x10000000000),
([w5,c6,e3,c0,a0],0x10000000000),
([c6,x6,e3,c0,a0],0x10000000000),
([c6,e0,e3,c0,a0],0x10000000000),
([c6,p8,e3,c0,a0],0x10000000000),
([c6,s0,e3,c0,a0],0x10000000000),
([c6,l9,e3,c0,a0],0x10000000000),
([c6,k0,e3,c0,a0],0x10000000000),
([p6,b0,e3,c0,a0],0x10000000000),
([q2,b0,e3,c0,a0],0x10000000000),
([j9,b0,e3,c0,a0],0x10000000000),
([c6,k9,e3,c0,a0],0x10000000000),
([c6,j5,e3,c0,a0],0x10000000000),
([r8,c5,e3,c0,a0],0x10000000000),
([q6,c5,e3,c0,a0],0x10000000000),
([j4,c5,e3,c0,a0],0x10000000000),
([b0,c5,N4,c0,a0],0x10000000000),
([c6,c5,L4,c0,a0],0x10000000000),
([c6,b0,K6,c0,a0],0x10000000000),
([c6,e0,w8,c0,a0],0x10000000000),
([d5,b0,w8,c0,a0],0x10000000000),
([d3,c5,w8,c0,a0],0x10000000000),
([c6,b0,c5,a1h,a0],0x10000000000),
([c6,b0,c5,a1x,a0],0x10000000000),
([c6,b0,c5,a0y,a0],0x10000000000),
([d6,d1,b0,m0,a0],0x10000000000),
([c6,b0,c5,a2l,a0],0x10000000000),
([c6,l9,c5,m0,a0],0x10000000000),
([g7,b0,c5,m0,a0],0x10000000000),
([d0,b0,c5,m0,a0],0x10000000000),
([d1,b0,c5,m0,a0],0x10000000000),
([d7,b0,c5,m0,a0],0x10000000000),
([d3,b0,c5,m0,a0],0x10000000000),
([d5,b0,c5,m0,a0],0x10000000000),
([e5,b0,c5,m0,a0],0x10000000000),
([p0,b0,c5,m0,a0],0x10000000000),
([c6,b0,c5,m0,a0],0x10000000000),
([c6,l8,c5,m0,a0],0x10000000000),
([c6,b0,c5,a49,a0],0x10000000000),
([g9,c6,c5,q3,a0],0x10000000000),
([d4,c6,c5,q3,a0],0x10000000000),
([g4,c6,c5,q3,a0],0x10000000000),
([g6,c6,c5,q3,a0],0x10000000000),
([d3,c6,c5,q3,a0],0x10000000000),
([c6,e0,c5,q3,a0],0x10000000000),
([c6,e6,c5,q3,a0],0x10000000000),
([c6,p4,c5,q3,a0],0x10000000000),
([q2,b0,c5,q3,a0],0x10000000000),
([c6,b0,c5,q3,a0],0x10000000000),
([q1,b0,c5,q3,a0],0x10000000000),
([c6,b0,c5,K4,a0],0x10000000000),
([c6,b0,c0,a5x,a0],0x10000000000),
([c9,c6,b0,J5,a0],0x10000000000),
([c6,b0,c5,a0X,a0],0x10000000000),
([c6,b0,c5,a1f,a0],0x10000000000),
([c6,b0,k9,l0,a0],0x10000000000),
([c6,b0,c5,a1p,a0],0x10000000000),
([d4,d0,c5,l0,a0],0x10000000000),
([g7,b0,c5,l0,a0],0x10000000000),
([d0,b0,c5,l0,a0],0x10000000000),
([d1,b0,c5,l0,a0],0x10000000000),
([d7,b0,c5,l0,a0],0x10000000000),
([d3,b0,c5,l0,a0],0x10000000000),
([d5,b0,c5,l0,a0],0x10000000000),
([e5,b0,c5,l0,a0],0x10000000000),
([r0,b0,c5,l0,a0],0x10000000000),
([c6,b0,c5,l0,a0],0x10000000000),
([c6,b0,k8,l0,a0],0x10000000000),
([c6,b0,c5,a3F,a0],0x10000000000),
([h8,c6,b0,q7,a0],0x10000000000),
([d6,c6,b0,q7,a0],0x10000000000),
([g0,c6,b0,q7,a0],0x10000000000),
([c9,c6,b0,q7,a0],0x10000000000),
([d5,c6,b0,q7,a0],0x10000000000),
([c6,e0,b0,q7,a0],0x10000000000),
([c6,b0,c5,a4l,a0],0x10000000000),
([c6,b0,e8,q7,a0],0x10000000000),
([c6,b0,r6,q7,a0],0x10000000000),
([q6,b0,c5,q7,a0],0x10000000000),
([c6,b0,c5,q7,a0],0x10000000000),
([q5,b0,c5,q7,a0],0x10000000000),
([c6,b0,c5,L2,a0],0x10000000000),
([c6,c5,c0,a4z,a0],0x10000000000),
([i3,c6,b0,c5,I8],0x10000000000),
([c6,b0,c5,a1v,a0],0x10000000000),
([c6,i6,b0,l6,a0],0x10000000000),
([c6,b0,c5,a1F,a0],0x10000000000),
([d4,d0,c5,l6,a0],0x10000000000),
([g9,c6,c5,l6,a0],0x10000000000),
([d4,c6,c5,l6,a0],0x10000000000),
([g4,c6,c5,l6,a0],0x10000000000),
([g6,c6,c5,l6,a0],0x10000000000),
([d3,c6,c5,l6,a0],0x10000000000),
([c6,e0,c5,l6,a0],0x10000000000),
([c6,e6,c5,l6,a0],0x10000000000),
([c6,n0,c5,l6,a0],0x10000000000),
([c6,b0,c5,l6,a0],0x10000000000),
([c6,b0,l5,l6,a0],0x10000000000),
([c6,b0,c5,a1L,a0],0x10000000000),
([d6,d1,b0,m7,a0],0x10000000000),
([h8,c6,b0,m7,a0],0x10000000000),
([d6,c6,b0,m7,a0],0x10000000000),
([g0,c6,b0,m7,a0],0x10000000000),
([c9,c6,b0,m7,a0],0x10000000000),
([d5,c6,b0,m7,a0],0x10000000000),
([c6,e0,b0,m7,a0],0x10000000000),
([c6,b0,c5,a2x,a0],0x10000000000),
([c6,b0,e8,m7,a0],0x10000000000),
([c6,b0,n5,m7,a0],0x10000000000),
([i7,c6,c5,m7,a0],0x10000000000),
([c6,b0,c5,m7,a0],0x10000000000),
([c6,m6,c5,m7,a0],0x10000000000),
([c6,b0,c5,N0,a0],0x10000000000),
([b0,c5,c0,a2L,a0],0x10000000000),
([d7,b0,c5,H1,a0],0x10000000000),
([c6,b0,c5,a0A,a0],0x10000000000),
([c6,b0,c5,a0G,a0],0x10000000000),
([c6,b0,c5,a1R,a0],0x10000000000),
([e5,b0,c5,y6,a0],0x10000000000),
([c6,b0,c5,a2U,a0],0x10000000000),
([b0,c5,c0,a2P,a0],0x10000000000),
([i0,b0,c5,k2,a0],0x10000000000),
([d2,b0,c5,k2,a0],0x10000000000),
([g5,b0,c5,k2,a0],0x10000000000),
([c8,b0,c5,k2,a0],0x10000000000),
([e5,b0,c5,k2,a0],0x10000000000),
([e6,b0,c5,k2,a0],0x10000000000),
([b0,e8,c5,k2,a0],0x10000000000),
([b0,c5,j1,k2,a0],0x10000000000),
([v7,b0,c0,k2,a0],0x10000000000),
([v6,c5,c0,k2,a0],0x10000000000),
([b0,c5,c0,k2,a0],0x10000000000),
([b0,c5,c0,a67,a0],0x10000000000),
([b0,c5,c0,a59,a0],0x10000000000),
([t0,c6,b0,i9,a0],0x10000000000),
([c8,d5,b0,e4,a0],0x10000000000),
([s9,c6,c5,i9,a0],0x10000000000),
([g7,b0,c5,i9,a0],0x10000000000),
([d0,b0,c5,i9,a0],0x10000000000),
([d1,b0,c5,i9,a0],0x10000000000),
([d7,b0,c5,i9,a0],0x10000000000),
([d3,b0,c5,i9,a0],0x10000000000),
([d5,b0,c5,i9,a0],0x10000000000),
([e5,b0,c5,i9,a0],0x10000000000),
([k5,b0,c5,i9,a0],0x10000000000),
([c6,b0,c5,i9,a0],0x10000000000),
([c6,i8,c5,i9,a0],0x10000000000),
([c6,b0,c5,a61,a0],0x10000000000),
([c6,b0,c5,a53,a0],0x10000000000),
([d1,b0,e8,e4,a0],0x10000000000),
([c6,b0,r6,e4,a0],0x10000000000),
([c6,b0,n5,e4,a0],0x10000000000),
([c6,b0,o0,i9,a0],0x10000000000),
([g5,d3,c5,e4,a0],0x10000000000),
([c6,b0,k7,e4,a0],0x10000000000),
([d0,e6,c5,e4,a0],0x10000000000),
([c6,p4,c5,e4,a0],0x10000000000),
([c6,n0,c5,e4,a0],0x10000000000),
([F8,b0,c5,e4,a0],0x10000000000),
([B6,b0,c5,e4,a0],0x10000000000),
([y3,b0,c5,e4,a0],0x10000000000),
([s3,b0,c5,e4,a0],0x10000000000),
([w7,b0,c5,e4,a0],0x10000000000),
([c6,k6,c5,e4,a0],0x10000000000),
([x3,b0,c5,e4,a0],0x10000000000),
([e5,b0,c5,e4,a0],0x10000000000),
([p0,b0,c5,e4,a0],0x10000000000),
([r0,b0,c5,e4,a0],0x10000000000),
([k5,b0,c5,e4,a0],0x10000000000),
([m8,b0,c5,e4,a0],0x10000000000),
([l7,b0,c5,e4,a0],0x10000000000),
([b0,c5,j1,e4,a0],0x10000000000),
([n9,b0,c0,e4,a0],0x10000000000),
([i6,b0,c0,e4,a0],0x10000000000),
([b0,o5,c0,e4,a0],0x10000000000),
([n7,c5,c0,e4,a0],0x10000000000),
([i7,c5,c0,e4,a0],0x10000000000),
([j0,c5,c0,e4,a0],0x10000000000),
([c6,b0,c5,a3L,a0],0x10000000000),
([c6,e6,c5,z8,a0],0x10000000000),
([c6,b0,c5,a4E,a0],0x10000000000),
([c6,c5,c0,a4C,a0],0x10000000000),
([i0,c6,c5,k3,a0],0x10000000000),
([d2,c6,c5,k3,a0],0x10000000000),
([g5,c6,c5,k3,a0],0x10000000000),
([c8,c6,c5,k3,a0],0x10000000000),
([e5,c6,c5,k3,a0],0x10000000000),
([c6,e6,c5,k3,a0],0x10000000000),
([c6,e8,c5,k3,a0],0x10000000000),
([c6,c5,o8,k3,a0],0x10000000000),
([v7,c6,c0,k3,a0],0x10000000000),
([v5,c5,c0,k3,a0],0x10000000000),
([c6,c5,c0,k3,a0],0x10000000000),
([c5,c0,k2,k3,a0],0x10000000000),
([c6,c5,c0,a69,a0],0x10000000000),
([c6,c5,c0,a3p,a0],0x10000000000),
([u4,c6,b0,o6,a0],0x10000000000),
([c8,c6,e0,e7,a0],0x10000000000),
([g9,c6,c5,o6,a0],0x10000000000),
([d4,c6,c5,o6,a0],0x10000000000),
([g4,c6,c5,o6,a0],0x10000000000),
([g6,c6,c5,o6,a0],0x10000000000),
([d3,c6,c5,o6,a0],0x10000000000),
([c6,e0,c5,o6,a0],0x10000000000),
([c6,e6,c5,o6,a0],0x10000000000),
([u3,b0,c5,o6,a0],0x10000000000),
([c6,k6,c5,o6,a0],0x10000000000),
([c6,b0,c5,o6,a0],0x10000000000),
([b0,j2,c5,o6,a0],0x10000000000),
([c6,b0,c5,a65,a0],0x10000000000),
([c6,b0,c5,a3j,a0],0x10000000000),
([g4,c6,e8,e7,a0],0x10000000000),
([c6,b0,r6,e7,a0],0x10000000000),
([c6,b0,n5,e7,a0],0x10000000000),
([c6,b0,j3,o6,a0],0x10000000000),
([d2,d3,c5,e7,a0],0x10000000000),
([d4,e5,c5,e7,a0],0x10000000000),
([H8,c6,c5,e7,a0],0x10000000000),
([z2,c6,c5,e7,a0],0x10000000000),
([z3,c6,c5,e7,a0],0x10000000000),
([A4,c6,c5,e7,a0],0x10000000000),
([w7,c6,c5,e7,a0],0x10000000000),
([c6,b0,k7,e7,a0],0x10000000000),
([c6,x6,c5,e7,a0],0x10000000000),
([c6,e6,c5,e7,a0],0x10000000000),
([c6,p4,c5,e7,a0],0x10000000000),
([c6,n0,c5,e7,a0],0x10000000000),
([c6,k6,c5,e7,a0],0x10000000000),
([p0,b0,c5,e7,a0],0x10000000000),
([r0,b0,c5,e7,a0],0x10000000000),
([k5,b0,c5,e7,a0],0x10000000000),
([c6,q8,c5,e7,a0],0x10000000000),
([c6,l4,c5,e7,a0],0x10000000000),
([c6,c5,o8,e7,a0],0x10000000000),
([c6,s0,c0,e7,a0],0x10000000000),
([c6,k9,c0,e7,a0],0x10000000000),
([c6,j5,c0,e7,a0],0x10000000000),
([r8,c5,c0,e7,a0],0x10000000000),
([q6,c5,c0,e7,a0],0x10000000000),
([j4,c5,c0,e7,a0],0x10000000000),
([b0,c5,c0,O4,a0],0x10000000000),
([c6,c5,c0,M2,a0],0x10000000000),
([c6,b0,c5,K7,a0],0x10000000000),
([c6,e6,c5,w9,a0],0x10000000000),
([e5,b0,c5,w9,a0],0x10000000000),
([d3,c5,c0,w9,a0],0x10000000000),
([c6,b0,e8,A2,a0],0x10000000000),
([c6,b0,c5,a5C,a0],0x10000000000),
([c6,b0,c0,a5B,a0],0x10000000000),
([i0,c6,b0,k4,a0],0x10000000000),
([d2,c6,b0,k4,a0],0x10000000000),
([g5,c6,b0,k4,a0],0x10000000000),
([c8,c6,b0,k4,a0],0x10000000000),
([e5,c6,b0,k4,a0],0x10000000000),
([c6,e6,b0,k4,a0],0x10000000000),
([c6,b0,e8,k4,a0],0x10000000000),
([c6,b0,k1,k4,a0],0x10000000000),
([v6,c6,c0,k4,a0],0x10000000000),
([v5,b0,c0,k4,a0],0x10000000000),
([c6,b0,c0,k4,a0],0x10000000000),
([b0,c0,k2,k4,a0],0x10000000000),
([c6,c0,k3,k4,a0],0x10000000000),
([c6,b0,c0,a5b,a0],0x10000000000),
([c6,b0,c0,a3r,a0],0x10000000000),
([h8,c6,b0,j8,a0],0x10000000000),
([d6,c6,b0,j8,a0],0x10000000000),
([g0,c6,b0,j8,a0],0x10000000000),
([c9,c6,b0,j8,a0],0x10000000000),
([d5,c6,b0,j8,a0],0x10000000000),
([c6,e0,b0,j8,a0],0x10000000000),
([g5,c6,e0,e9,a0],0x10000000000),
([g0,c6,e6,e9,a0],0x10000000000),
([d2,d5,b0,e9,a0],0x10000000000),
([d6,e5,b0,e9,a0],0x10000000000),
([I6,c6,b0,e9,a0],0x10000000000),
([z9,c6,b0,e9,a0],0x10000000000),
([B9,c6,b0,e9,a0],0x10000000000),
([s4,c6,b0,e9,a0],0x10000000000),
([x3,c6,b0,e9,a0],0x10000000000),
([c6,x6,b0,e9,a0],0x10000000000),
([c6,b0,e8,j8,a0],0x10000000000),
([v0,c6,c5,j8,a0],0x10000000000),
([c6,b0,k7,j8,a0],0x10000000000),
([u9,b0,c5,j8,a0],0x10000000000),
([c6,b0,c5,j8,a0],0x10000000000),
([c6,b0,c5,a57,a0],0x10000000000),
([c6,b0,c5,a3n,a0],0x10000000000),
([b0,c5,j6,j8,a0],0x10000000000),
([c6,c5,j7,j8,a0],0x10000000000),
([c6,b0,e8,e9,a0],0x10000000000),
([c6,b0,r6,e9,a0],0x10000000000),
([c6,b0,n5,e9,a0],0x10000000000),
([c6,b0,k7,e9,a0],0x10000000000),
([c6,p4,c5,e9,a0],0x10000000000),
([c6,n0,c5,e9,a0],0x10000000000),
([c6,k6,c5,e9,a0],0x10000000000),
([p0,b0,c5,e9,a0],0x10000000000),
([r0,b0,c5,e9,a0],0x10000000000),
([k5,b0,c5,e9,a0],0x10000000000),
([c6,b0,q4,e9,a0],0x10000000000),
([c6,b0,m5,e9,a0],0x10000000000),
([c6,b0,k1,e9,a0],0x10000000000),
([c6,p8,c0,e9,a0],0x10000000000),
([c6,l9,c0,e9,a0],0x10000000000),
([c6,k0,c0,e9,a0],0x10000000000),
([p6,b0,c0,e9,a0],0x10000000000),
([q2,b0,c0,e9,a0],0x10000000000),
([j9,b0,c0,e9,a0],0x10000000000),
([b0,c5,c0,P2,a0],0x10000000000),
([c6,b0,c0,M3,a0],0x10000000000),
([c6,b0,c5,L5,a0],0x10000000000),
([c6,b0,e8,x4,a0],0x10000000000),
([e5,b0,c5,x4,a0],0x10000000000),
([d5,b0,c0,x4,a0],0x10000000000),
([c6,c5,c0,P3,a0],0x10000000000),
([c6,b0,c0,O5,a0],0x10000000000),
([c6,b0,c5,N5,a0],0x10000000000),
([c6,b0,e8,x7,a0],0x10000000000),
([c6,e6,c5,x7,a0],0x10000000000),
([c6,e0,c0,x7,a0],0x10000000000),
([h9,c6,b0,c0,F4],0x10000000000),
([h9,c6,b0,c0,H4],0x10000000000),
([h9,c6,b0,c0,J0],0x10000000000),
([h7,c6,c5,c0,E8],0x10000000000),
([h7,c6,c5,c0,H6],0x10000000000),
([h7,c6,c5,c0,I2],0x10000000000),
([g8,b0,c5,c0,F0],0x10000000000),
([g8,b0,c5,c0,F6],0x10000000000),
([g8,b0,c5,c0,G4],0x10000000000),
([c6,f3,c5,c0,x9],0x10000000000),
([f2,b0,c5,c0,x9],0x10000000000),
([d8,c5,c0,a0,x9],0x10000000000),
([c6,b0,f4,c0,y1],0x10000000000),
([f2,b0,c5,c0,y1],0x10000000000),
([b0,d9,c0,a0,y1],0x10000000000),
([u2,f2,b0,c5,f5],0x10000000000),
([t7,f2,b0,c5,f5],0x10000000000),
([c6,b0,c5,f8,y4],0x10000000000),
([f2,b0,c5,c0,y4],0x10000000000),
([b0,c5,e4,a0,y4],0x10000000000),
([f2,b0,c5,j1,f5],0x10000000000),
([t9,f2,b0,c0,f5],0x10000000000),
([t0,f2,b0,c0,f5],0x10000000000),
([f2,b0,o5,c0,f5],0x10000000000),
([t8,f2,c5,c0,f5],0x10000000000),
([s9,f2,c5,c0,f5],0x10000000000),
([f2,j0,c5,c0,f5],0x10000000000),
([p9,b0,c5,c0,f5],0x10000000000),
([f2,b0,c5,c0,f5],0x10000000000),
([b0,x2,c5,c0,f5],0x10000000000),
([f2,i8,c5,c0,f5],0x10000000000),
([b0,c5,x5,c0,f5],0x10000000000),
([f2,b0,o0,c0,f5],0x10000000000),
([b0,c5,c0,y6,f5],0x10000000000),
([f2,b0,c5,i9,f5],0x10000000000),
([m9,c5,c0,a0,f5],0x10000000000),
([l8,c5,c0,a0,f5],0x10000000000),
([i8,c5,c0,a0,f5],0x10000000000),
([b0,n4,c0,a0,f5],0x10000000000),
([b0,k8,c0,a0,f5],0x10000000000),
([b0,o0,c0,a0,f5],0x10000000000),
([b0,c5,m0,a0,f5],0x10000000000),
([b0,c5,l0,a0,f5],0x10000000000),
([b0,c5,i9,a0,f5],0x10000000000),
([c6,b0,f4,c0,y9],0x10000000000),
([c6,f3,c5,c0,y9],0x10000000000),
([c6,e3,c0,a0,y9],0x10000000000),
([u8,c6,f3,c5,f6],0x10000000000),
([u5,c6,f3,c5,f6],0x10000000000),
([c6,b0,c5,f8,z4],0x10000000000),
([c6,f3,c5,c0,z4],0x10000000000),
([c6,c5,e7,a0,z4],0x10000000000),
([c6,f3,c5,o8,f6],0x10000000000),
([u7,c6,f3,c0,f6],0x10000000000),
([u4,c6,f3,c0,f6],0x10000000000),
([c6,f3,j5,c0,f6],0x10000000000),
([q0,c6,c5,c0,f6],0x10000000000),
([u3,f3,c5,c0,f6],0x10000000000),
([u6,f3,c5,c0,f6],0x10000000000),
([j4,f3,c5,c0,f6],0x10000000000),
([c6,f3,c5,c0,f6],0x10000000000),
([c6,x2,c5,c0,f6],0x10000000000),
([f3,j2,c5,c0,f6],0x10000000000),
([c6,c5,x8,c0,f6],0x10000000000),
([c6,f3,j3,c0,f6],0x10000000000),
([c6,c5,c0,z8,f6],0x10000000000),
([c6,f3,c5,o6,f6],0x10000000000),
([q9,c5,c0,a0,f6],0x10000000000),
([q1,c5,c0,a0,f6],0x10000000000),
([j2,c5,c0,a0,f6],0x10000000000),
([c6,r5,c0,a0,f6],0x10000000000),
([c6,l5,c0,a0,f6],0x10000000000),
([c6,j3,c0,a0,f6],0x10000000000),
([c6,c5,q3,a0,f6],0x10000000000),
([c6,c5,l6,a0,f6],0x10000000000),
([c6,c5,o6,a0,f6],0x10000000000),
([c6,b0,c5,f8,A0],0x10000000000),
([c6,b0,f4,c0,A0],0x10000000000),
([v4,c6,b0,f4,f7],0x10000000000),
([v1,c6,b0,f4,f7],0x10000000000),
([c6,b0,e9,a0,A0],0x10000000000),
([c6,b0,f4,k1,f7],0x10000000000),
([i4,c6,b0,c0,f7],0x10000000000),
([v0,c6,f4,c0,f7],0x10000000000),
([v3,c6,f4,c0,f7],0x10000000000),
([c6,k0,f4,c0,f7],0x10000000000),
([u9,b0,f4,c0,f7],0x10000000000),
([v2,b0,f4,c0,f7],0x10000000000),
([j9,b0,f4,c0,f7],0x10000000000),
([c6,b0,f4,c0,f7],0x10000000000),
([c6,b0,x5,c0,f7],0x10000000000),
([b0,f4,j6,c0,f7],0x10000000000),
([c6,b0,x8,c0,f7],0x10000000000),
([c6,f4,j7,c0,f7],0x10000000000),
([c6,b0,c0,A2,f7],0x10000000000),
([c6,b0,f4,j8,f7],0x10000000000),
([o9,b0,c0,a0,f7],0x10000000000),
([q5,b0,c0,a0,f7],0x10000000000),
([c6,p3,c0,a0,f7],0x10000000000),
([c6,m6,c0,a0,f7],0x10000000000),
([b0,j6,c0,a0,f7],0x10000000000),
([c6,j7,c0,a0,f7],0x10000000000),
([c6,b0,q7,a0,f7],0x10000000000),
([c6,b0,m7,a0,f7],0x10000000000),
([c6,b0,j8,a0,f7],0x10000000000),
([i5,c6,b0,c5,f9],0x10000000000),
([v7,c6,b0,f8,f9],0x10000000000),
([w0,c6,b0,f8,f9],0x10000000000),
([v6,c6,c5,f8,f9],0x10000000000),
([v9,c6,c5,f8,f9],0x10000000000),
([c6,b0,k7,f8,f9],0x10000000000),
([v5,b0,c5,f8,f9],0x10000000000),
([v8,b0,c5,f8,f9],0x10000000000),
([c6,k6,c5,f8,f9],0x10000000000),
([k5,b0,c5,f8,f9],0x10000000000),
([c6,b0,c5,f8,f9],0x10000000000),
([c6,b0,c5,y6,f9],0x10000000000),
([b0,c5,f8,k2,f9],0x10000000000),
([c6,b0,c5,z8,f9],0x10000000000),
([c6,c5,f8,k3,f9],0x10000000000),
([c6,b0,c5,A2,f9],0x10000000000),
([c6,b0,f8,k4,f9],0x10000000000),
([p5,b0,c5,a0,f9],0x10000000000),
([r7,b0,c5,a0,f9],0x10000000000),
([c6,p7,c5,a0,f9],0x10000000000),
([c6,n6,c5,a0,f9],0x10000000000),
([c6,b0,r9,a0,f9],0x10000000000),
([c6,b0,n8,a0,f9],0x10000000000),
([b0,c5,k2,a0,f9],0x10000000000),
([c6,c5,k3,a0,f9],0x10000000000),
([c6,b0,k4,a0,f9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([a8s,i5,c6,b0],0x1000000),
([a8r,i5,c6,b0],0x1000000),
([v7,i5,c6,b0],0x1000000),
([i5,w0,c6,b0],0x1000000),
([a8m,i4,c6,b0],0x1000000),
([v4,i4,c6,b0],0x1000000),
([a8l,i4,c6,b0],0x1000000),
([v1,i4,c6,b0],0x1000000),
([a8q,i5,c6,c5],0x1000000),
([a8p,i5,c6,c5],0x1000000),
([v6,i5,c6,c5],0x1000000),
([i5,v9,c6,c5],0x1000000),
([u8,q0,c6,c5],0x1000000),
([u5,q0,c6,c5],0x1000000),
([i5,c6,b0,k7],0x1000000),
([a8o,i5,b0,c5],0x1000000),
([a8n,i5,b0,c5],0x1000000),
([v5,i5,b0,c5],0x1000000),
([i5,v8,b0,c5],0x1000000),
([a7O,p9,b0,c5],0x1000000),
([u2,p9,b0,c5],0x1000000),
([a7N,p9,b0,c5],0x1000000),
([t7,p9,b0,c5],0x1000000),
([i5,c6,k6,c5],0x1000000),
([i5,k5,b0,c5],0x1000000),
([i5,c6,b0,c5],0x1000000),
([p9,b0,c5,j1],0x1000000),
([i4,c6,b0,k1],0x1000000),
([a8k,i4,c6,c0],0x1000000),
([a8j,i4,c6,c0],0x1000000),
([v0,i4,c6,c0],0x1000000),
([i4,v3,c6,c0],0x1000000),
([a8d,q0,c6,c0],0x1000000),
([u7,q0,c6,c0],0x1000000),
([a8c,q0,c6,c0],0x1000000),
([u4,q0,c6,c0],0x1000000),
([i4,c6,k0,c0],0x1000000),
([a8i,i4,b0,c0],0x1000000),
([a8h,i4,b0,c0],0x1000000),
([u9,i4,b0,c0],0x1000000),
([i4,v2,b0,c0],0x1000000),
([t9,p9,b0,c0],0x1000000),
([t0,p9,b0,c0],0x1000000),
([i4,j9,b0,c0],0x1000000),
([i4,c6,b0,c0],0x1000000),
([q0,c6,j5,c0],0x1000000),
([a8b,q0,c5,c0],0x1000000),
([a8a,q0,c5,c0],0x1000000),
([u3,q0,c5,c0],0x1000000),
([q0,u6,c5,c0],0x1000000),
([a7M,p9,c5,c0],0x1000000),
([t8,p9,c5,c0],0x1000000),
([a7L,p9,c5,c0],0x1000000),
([s9,p9,c5,c0],0x1000000),
([q0,j4,c5,c0],0x1000000),
([q0,c6,c5,c0],0x1000000),
([p9,j0,c5,c0],0x1000000),
([p9,b0,c5,c0],0x1000000),
([q0,j2,c5,c0],0x1000000),
([p9,i8,c5,c0],0x1000000),
([i4,b0,j6,c0],0x1000000),
([i4,c6,j7,c0],0x1000000),
([q0,c6,j3,c0],0x1000000),
([i5,b0,c5,k2],0x1000000),
([p9,b0,c5,i9],0x1000000),
([i5,c6,c5,k3],0x1000000),
([i5,c6,b0,k4],0x1000000),
([i4,c6,b0,j8],0x1000000),
([O2,g4,c6,a0],0x1000000),
([z6,z3,c6,a0],0x1000000),
([c9,N1,c6,a0],0x1000000),
([N2,g6,c6,a0],0x1000000),
([B9,C0,c6,a0],0x1000000),
([g0,O0,c6,a0],0x1000000),
([z1,y8,c6,a0],0x1000000),
([c8,M8,c6,a0],0x1000000),
([g5,M9,c6,a0],0x1000000),
([s4,c6,D6,a0],0x1000000),
([s4,c6,p8,a0],0x1000000),
([c8,p5,p8,a0],0x1000000),
([s4,c6,p4,a0],0x1000000),
([c9,o9,p4,a0],0x1000000),
([s4,D5,b0,a0],0x1000000),
([s3,D2,b0,a0],0x1000000),
([s4,p6,b0,a0],0x1000000),
([s3,n9,b0,a0],0x1000000),
([s2,C8,b0,a0],0x1000000),
([s4,p0,b0,a0],0x1000000),
([s4,c6,b0,a0],0x1000000),
([a7r,c6,b0,a0],0x1000000),
([a7W,c6,b0,a0],0x1000000),
([a7P,c6,b0,a0],0x1000000),
([a7k,c6,b0,a0],0x1000000),
([s4,o9,b0,a0],0x1000000),
([s2,m8,b0,a0],0x1000000),
([s4,p5,b0,a0],0x1000000),
([s4,D3,b0,a0],0x1000000),
([c9,p0,p3,a0],0x1000000),
([s4,c6,p3,a0],0x1000000),
([c8,p6,p7,a0],0x1000000),
([s4,c6,p7,a0],0x1000000),
([s4,c6,D4,a0],0x1000000),
([d6,m8,m6,a0],0x1000000),
([d2,n9,n6,a0],0x1000000),
([D3,b0,e8,a0],0x1000000),
([P1,b0,e8,a0],0x1000000),
([c6,D4,e8,a0],0x1000000),
([c6,P0,e8,a0],0x1000000),
([c6,b0,a8g,a0],0x1000000),
([p5,b0,r6,a0],0x1000000),
([r7,b0,r6,a0],0x1000000),
([c6,p7,r6,a0],0x1000000),
([c6,n6,r6,a0],0x1000000),
([s3,b0,n5,a0],0x1000000),
([p5,b0,n5,a0],0x1000000),
([r7,b0,n5,a0],0x1000000),
([d7,m9,n5,a0],0x1000000),
([c6,p7,n5,a0],0x1000000),
([c6,n6,n5,a0],0x1000000),
([s3,D1,c5,a0],0x1000000),
([s3,n7,c5,a0],0x1000000),
([s1,C4,c5,a0],0x1000000),
([s1,l7,c5,a0],0x1000000),
([p5,b0,k7,a0],0x1000000),
([r7,b0,k7,a0],0x1000000),
([c6,p7,k7,a0],0x1000000),
([O3,e6,c5,a0],0x1000000),
([a84,e6,c5,a0],0x1000000),
([p5,p4,c5,a0],0x1000000),
([r7,p4,c5,a0],0x1000000),
([s3,n0,c5,a0],0x1000000),
([p5,n0,c5,a0],0x1000000),
([r7,n0,c5,a0],0x1000000),
([s3,b0,c5,a0],0x1000000),
([a6X,b0,c5,a0],0x1000000),
([a7q,b0,c5,a0],0x1000000),
([a7j,b0,c5,a0],0x1000000),
([a6P,b0,c5,a0],0x1000000),
([p5,k6,c5,a0],0x1000000),
([a7G,b0,c5,a0],0x1000000),
([a7u,b0,c5,a0],0x1000000),
([a75,b0,c5,a0],0x1000000),
([r7,k6,c5,a0],0x1000000),
([a7D,b0,c5,a0],0x1000000),
([a7g,b0,c5,a0],0x1000000),
([a74,b0,c5,a0],0x1000000),
([a7h,b0,c5,a0],0x1000000),
([s3,m9,c5,a0],0x1000000),
([m8,m9,c5,a0],0x1000000),
([l7,m9,c5,a0],0x1000000),
([m8,l8,c5,a0],0x1000000),
([l7,l8,c5,a0],0x1000000),
([q9,q8,c5,a0],0x1000000),
([q1,q8,c5,a0],0x1000000),
([c6,a7X,c5,a0],0x1000000),
([c6,a7e,c5,a0],0x1000000),
([c6,n6,k7,a0],0x1000000),
([c6,a82,c5,a0],0x1000000),
([p0,p7,c5,a0],0x1000000),
([r0,p7,c5,a0],0x1000000),
([k5,p7,c5,a0],0x1000000),
([e5,M1,c5,a0],0x1000000),
([s1,l4,c5,a0],0x1000000),
([q9,l4,c5,a0],0x1000000),
([q1,l4,c5,a0],0x1000000),
([c6,a78,c5,a0],0x1000000),
([c6,a77,c5,a0],0x1000000),
([s3,n6,c5,a0],0x1000000),
([c6,a79,c5,a0],0x1000000),
([p0,n6,c5,a0],0x1000000),
([r0,n6,c5,a0],0x1000000),
([k5,n6,c5,a0],0x1000000),
([s3,C9,c5,a0],0x1000000),
([e5,C9,c5,a0],0x1000000),
([q8,j2,c5,a0],0x1000000),
([l4,j2,c5,a0],0x1000000),
([m8,i8,c5,a0],0x1000000),
([l7,i8,c5,a0],0x1000000),
([K0,d8,c5,a0],0x1000000),
([C4,d8,c5,a0],0x1000000),
([d7,n0,n4,a0],0x1000000),
([s3,b0,n4,a0],0x1000000),
([m8,b0,n4,a0],0x1000000),
([l7,b0,n4,a0],0x1000000),
([c6,q8,r5,a0],0x1000000),
([c6,l4,r5,a0],0x1000000),
([m8,b0,k8,a0],0x1000000),
([l7,b0,k8,a0],0x1000000),
([d0,l4,k8,a0],0x1000000),
([o9,b0,q4,a0],0x1000000),
([q5,b0,q4,a0],0x1000000),
([c6,p3,q4,a0],0x1000000),
([c6,m6,q4,a0],0x1000000),
([c6,b0,a7Z,a0],0x1000000),
([c6,b0,a7B,a0],0x1000000),
([c6,b0,a80,a0],0x1000000),
([c6,p4,r9,a0],0x1000000),
([c6,n0,r9,a0],0x1000000),
([c6,k6,r9,a0],0x1000000),
([p0,b0,r9,a0],0x1000000),
([r0,b0,r9,a0],0x1000000),
([k5,b0,r9,a0],0x1000000),
([e5,b0,M0,a0],0x1000000),
([c6,e6,a85,a0],0x1000000),
([d4,l7,l5,a0],0x1000000),
([c6,q8,l5,a0],0x1000000),
([c6,l4,l5,a0],0x1000000),
([s2,b0,m5,a0],0x1000000),
([o9,b0,m5,a0],0x1000000),
([q5,b0,m5,a0],0x1000000),
([c6,p3,m5,a0],0x1000000),
([d1,l8,m5,a0],0x1000000),
([c6,m6,m5,a0],0x1000000),
([c6,b0,a7x,a0],0x1000000),
([c6,b0,a7w,a0],0x1000000),
([d2,n7,n8,a0],0x1000000),
([c6,b0,a7y,a0],0x1000000),
([c6,p4,n8,a0],0x1000000),
([c6,n0,n8,a0],0x1000000),
([s3,b0,n8,a0],0x1000000),
([c6,k6,n8,a0],0x1000000),
([p0,b0,n8,a0],0x1000000),
([r0,b0,n8,a0],0x1000000),
([k5,b0,n8,a0],0x1000000),
([c6,e6,O1,a0],0x1000000),
([s3,b0,D0,a0],0x1000000),
([e5,b0,D0,a0],0x1000000),
([b0,q4,j6,a0],0x1000000),
([b0,m5,j6,a0],0x1000000),
([m8,b0,o0,a0],0x1000000),
([l7,b0,o0,a0],0x1000000),
([C8,b0,d9,a0],0x1000000),
([K8,b0,d9,a0],0x1000000),
([c6,q4,j7,a0],0x1000000),
([c6,m5,j7,a0],0x1000000),
([c6,q8,j3,a0],0x1000000),
([c6,l4,j3,a0],0x1000000),
([c6,a7V,e3,a0],0x1000000),
([c6,M4,e3,a0],0x1000000),
([d8,c5,K3,a0],0x1000000),
([b0,d9,L1,a0],0x1000000),
([m9,c5,j1,a0],0x1000000),
([l8,c5,j1,a0],0x1000000),
([i8,c5,j1,a0],0x1000000),
([b0,n4,j1,a0],0x1000000),
([b0,k8,j1,a0],0x1000000),
([b0,o0,j1,a0],0x1000000),
([c6,e3,M7,a0],0x1000000),
([q9,c5,o8,a0],0x1000000),
([q1,c5,o8,a0],0x1000000),
([j2,c5,o8,a0],0x1000000),
([c6,r5,o8,a0],0x1000000),
([c6,l5,o8,a0],0x1000000),
([c6,j3,o8,a0],0x1000000),
([o9,b0,k1,a0],0x1000000),
([q5,b0,k1,a0],0x1000000),
([c6,p3,k1,a0],0x1000000),
([c6,m6,k1,a0],0x1000000),
([b0,j6,k1,a0],0x1000000),
([c6,j7,k1,a0],0x1000000),
([s2,C7,c0,a0],0x1000000),
([s2,i7,c0,a0],0x1000000),
([s1,C3,c0,a0],0x1000000),
([s1,i6,c0,a0],0x1000000),
([N3,e0,c0,a0],0x1000000),
([a7S,e0,c0,a0],0x1000000),
([o9,p8,c0,a0],0x1000000),
([q5,p8,c0,a0],0x1000000),
([q9,s0,c0,a0],0x1000000),
([q1,s0,c0,a0],0x1000000),
([c6,a7Q,c0,a0],0x1000000),
([s2,l9,c0,a0],0x1000000),
([o9,l9,c0,a0],0x1000000),
([q5,l9,c0,a0],0x1000000),
([c6,a7a,c0,a0],0x1000000),
([o9,k0,c0,a0],0x1000000),
([q5,k0,c0,a0],0x1000000),
([s2,b0,c0,a0],0x1000000),
([a7i,b0,c0,a0],0x1000000),
([a6W,b0,c0,a0],0x1000000),
([a7o,b0,c0,a0],0x1000000),
([a6M,b0,c0,a0],0x1000000),
([a7l,b0,c0,a0],0x1000000),
([a6Z,b0,c0,a0],0x1000000),
([a7p,b0,c0,a0],0x1000000),
([a7K,b0,c0,a0],0x1000000),
([a7c,b0,c0,a0],0x1000000),
([a6Y,b0,c0,a0],0x1000000),
([a7d,b0,c0,a0],0x1000000),
([n9,m9,c0,a0],0x1000000),
([i6,m9,c0,a0],0x1000000),
([c6,a89,c0,a0],0x1000000),
([p6,p3,c0,a0],0x1000000),
([q2,p3,c0,a0],0x1000000),
([j9,p3,c0,a0],0x1000000),
([d5,L3,c0,a0],0x1000000),
([s2,l8,c0,a0],0x1000000),
([n9,l8,c0,a0],0x1000000),
([i6,l8,c0,a0],0x1000000),
([s1,k9,c0,a0],0x1000000),
([q9,k9,c0,a0],0x1000000),
([q1,k9,c0,a0],0x1000000),
([c6,a72,c0,a0],0x1000000),
([c6,a71,c0,a0],0x1000000),
([c6,a73,c0,a0],0x1000000),
([s2,m6,c0,a0],0x1000000),
([p6,m6,c0,a0],0x1000000),
([q2,m6,c0,a0],0x1000000),
([j9,m6,c0,a0],0x1000000),
([s2,C5,c0,a0],0x1000000),
([d5,C5,c0,a0],0x1000000),
([s0,j2,c0,a0],0x1000000),
([k9,j2,c0,a0],0x1000000),
([n9,i8,c0,a0],0x1000000),
([i6,i8,c0,a0],0x1000000),
([K1,d8,c0,a0],0x1000000),
([C3,d8,c0,a0],0x1000000),
([d8,K2,c0,a0],0x1000000),
([m9,o5,c0,a0],0x1000000),
([l8,o5,c0,a0],0x1000000),
([i8,o5,c0,a0],0x1000000),
([q9,j5,c0,a0],0x1000000),
([q1,j5,c0,a0],0x1000000),
([j2,j5,c0,a0],0x1000000),
([s1,c5,c0,a0],0x1000000),
([a6O,c5,c0,a0],0x1000000),
([a6L,c5,c0,a0],0x1000000),
([a6T,c5,c0,a0],0x1000000),
([a6U,c5,c0,a0],0x1000000),
([a6Q,c5,c0,a0],0x1000000),
([a7s,c5,c0,a0],0x1000000),
([a7z,c5,c0,a0],0x1000000),
([a6N,c5,c0,a0],0x1000000),
([a6V,c5,c0,a0],0x1000000),
([a7J,c5,c0,a0],0x1000000),
([a7A,c5,c0,a0],0x1000000),
([a7H,c5,c0,a0],0x1000000),
([a7t,c5,c0,a0],0x1000000),
([a6S,c5,c0,a0],0x1000000),
([a6R,c5,c0,a0],0x1000000),
([b0,a7I,c0,a0],0x1000000),
([n7,n4,c0,a0],0x1000000),
([i7,n4,c0,a0],0x1000000),
([j0,n4,c0,a0],0x1000000),
([c6,a88,c0,a0],0x1000000),
([r8,r5,c0,a0],0x1000000),
([q6,r5,c0,a0],0x1000000),
([j4,r5,c0,a0],0x1000000),
([d3,K5,c0,a0],0x1000000),
([b0,a70,c0,a0],0x1000000),
([s1,k8,c0,a0],0x1000000),
([n7,k8,c0,a0],0x1000000),
([i7,k8,c0,a0],0x1000000),
([j0,k8,c0,a0],0x1000000),
([c6,a7b,c0,a0],0x1000000),
([s1,l5,c0,a0],0x1000000),
([r8,l5,c0,a0],0x1000000),
([q6,l5,c0,a0],0x1000000),
([j4,l5,c0,a0],0x1000000),
([s1,C1,c0,a0],0x1000000),
([d3,C1,c0,a0],0x1000000),
([b0,a7n,c0,a0],0x1000000),
([b0,a7m,c0,a0],0x1000000),
([p8,j6,c0,a0],0x1000000),
([l9,j6,c0,a0],0x1000000),
([k0,j6,c0,a0],0x1000000),
([n7,o0,c0,a0],0x1000000),
([i7,o0,c0,a0],0x1000000),
([j0,o0,c0,a0],0x1000000),
([K9,d9,c0,a0],0x1000000),
([C7,d9,c0,a0],0x1000000),
([L0,d9,c0,a0],0x1000000),
([c6,a7R,c0,a0],0x1000000),
([p6,j7,c0,a0],0x1000000),
([q2,j7,c0,a0],0x1000000),
([j9,j7,c0,a0],0x1000000),
([r8,j3,c0,a0],0x1000000),
([q6,j3,c0,a0],0x1000000),
([j4,j3,c0,a0],0x1000000),
([M5,e3,c0,a0],0x1000000),
([a7U,e3,c0,a0],0x1000000),
([M6,e3,c0,a0],0x1000000),
([e0,N4,c0,a0],0x1000000),
([d5,L4,c0,a0],0x1000000),
([d3,K6,c0,a0],0x1000000),
([w5,w8,c0,a0],0x1000000),
([b0,c5,a7v,a0],0x1000000),
([d1,l9,m0,a0],0x1000000),
([s2,b0,m0,a0],0x1000000),
([n9,b0,m0,a0],0x1000000),
([i6,b0,m0,a0],0x1000000),
([b0,o5,m0,a0],0x1000000),
([n7,c5,m0,a0],0x1000000),
([i7,c5,m0,a0],0x1000000),
([j0,c5,m0,a0],0x1000000),
([c6,c5,a7Y,a0],0x1000000),
([c6,s0,q3,a0],0x1000000),
([c6,k9,q3,a0],0x1000000),
([c6,j5,q3,a0],0x1000000),
([r8,c5,q3,a0],0x1000000),
([q6,c5,q3,a0],0x1000000),
([j4,c5,q3,a0],0x1000000),
([d3,c5,K4,a0],0x1000000),
([b0,c5,a76,a0],0x1000000),
([n9,b0,l0,a0],0x1000000),
([i6,b0,l0,a0],0x1000000),
([d0,k9,l0,a0],0x1000000),
([b0,o5,l0,a0],0x1000000),
([s1,c5,l0,a0],0x1000000),
([n7,c5,l0,a0],0x1000000),
([i7,c5,l0,a0],0x1000000),
([j0,c5,l0,a0],0x1000000),
([c6,b0,a81,a0],0x1000000),
([c6,p8,q7,a0],0x1000000),
([c6,l9,q7,a0],0x1000000),
([c6,k0,q7,a0],0x1000000),
([p6,b0,q7,a0],0x1000000),
([q2,b0,q7,a0],0x1000000),
([j9,b0,q7,a0],0x1000000),
([d5,b0,L2,a0],0x1000000),
([c6,e0,a7T,a0],0x1000000),
([c6,c5,a7f,a0],0x1000000),
([d4,i6,l6,a0],0x1000000),
([c6,s0,l6,a0],0x1000000),
([c6,k9,l6,a0],0x1000000),
([c6,j5,l6,a0],0x1000000),
([s1,c5,l6,a0],0x1000000),
([r8,c5,l6,a0],0x1000000),
([q6,c5,l6,a0],0x1000000),
([j4,c5,l6,a0],0x1000000),
([c6,b0,a7C,a0],0x1000000),
([d6,i7,m7,a0],0x1000000),
([c6,p8,m7,a0],0x1000000),
([c6,l9,m7,a0],0x1000000),
([c6,k0,m7,a0],0x1000000),
([s2,b0,m7,a0],0x1000000),
([p6,b0,m7,a0],0x1000000),
([q2,b0,m7,a0],0x1000000),
([j9,b0,m7,a0],0x1000000),
([c6,e0,N0,a0],0x1000000),
([s2,b0,C6,a0],0x1000000),
([d5,b0,C6,a0],0x1000000),
([s1,c5,C2,a0],0x1000000),
([d3,c5,C2,a0],0x1000000),
([b0,c5,a7F,a0],0x1000000),
([b0,c5,a7E,a0],0x1000000),
([b0,r6,k2,a0],0x1000000),
([b0,n5,k2,a0],0x1000000),
([b0,k7,k2,a0],0x1000000),
([p4,c5,k2,a0],0x1000000),
([n0,c5,k2,a0],0x1000000),
([k6,c5,k2,a0],0x1000000),
([n9,b0,i9,a0],0x1000000),
([i6,b0,i9,a0],0x1000000),
([D2,b0,e4,a0],0x1000000),
([L6,b0,e4,a0],0x1000000),
([b0,o5,i9,a0],0x1000000),
([n7,c5,i9,a0],0x1000000),
([i7,c5,i9,a0],0x1000000),
([j0,c5,i9,a0],0x1000000),
([b0,L9,e4,a0],0x1000000),
([D1,c5,e4,a0],0x1000000),
([L7,c5,e4,a0],0x1000000),
([L8,c5,e4,a0],0x1000000),
([c6,c5,a83,a0],0x1000000),
([c6,r6,k3,a0],0x1000000),
([c6,n5,k3,a0],0x1000000),
([c6,k7,k3,a0],0x1000000),
([p0,c5,k3,a0],0x1000000),
([r0,c5,k3,a0],0x1000000),
([k5,c5,k3,a0],0x1000000),
([c6,s0,o6,a0],0x1000000),
([c6,a87,e7,a0],0x1000000),
([c6,k9,o6,a0],0x1000000),
([c6,N6,e7,a0],0x1000000),
([c6,j5,o6,a0],0x1000000),
([r8,c5,o6,a0],0x1000000),
([q6,c5,o6,a0],0x1000000),
([j4,c5,o6,a0],0x1000000),
([c6,N9,e7,a0],0x1000000),
([a86,c5,e7,a0],0x1000000),
([N7,c5,e7,a0],0x1000000),
([N8,c5,e7,a0],0x1000000),
([e6,c5,O4,a0],0x1000000),
([e5,c5,M2,a0],0x1000000),
([d3,c5,K7,a0],0x1000000),
([w7,c5,w9,a0],0x1000000),
([c6,b0,a8f,a0],0x1000000),
([c6,b0,a8e,a0],0x1000000),
([c6,p4,k4,a0],0x1000000),
([c6,n0,k4,a0],0x1000000),
([c6,k6,k4,a0],0x1000000),
([p0,b0,k4,a0],0x1000000),
([r0,b0,k4,a0],0x1000000),
([k5,b0,k4,a0],0x1000000),
([c6,p8,j8,a0],0x1000000),
([c6,l9,j8,a0],0x1000000),
([c6,k0,j8,a0],0x1000000),
([p6,b0,j8,a0],0x1000000),
([q2,b0,j8,a0],0x1000000),
([j9,b0,j8,a0],0x1000000),
([c6,D6,e9,a0],0x1000000),
([c6,O6,e9,a0],0x1000000),
([c6,O9,e9,a0],0x1000000),
([D5,b0,e9,a0],0x1000000),
([O7,b0,e9,a0],0x1000000),
([O8,b0,e9,a0],0x1000000),
([b0,e8,P2,a0],0x1000000),
([e5,b0,M3,a0],0x1000000),
([d5,b0,L5,a0],0x1000000),
([x3,b0,x4,a0],0x1000000),
([c6,e8,P3,a0],0x1000000),
([c6,e6,O5,a0],0x1000000),
([c6,e0,N5,a0],0x1000000),
([c6,x6,x7,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([a8t,c6,a0],0x1000),
([D3,D6,a0],0x1000),
([D5,D4,a0],0x1000),
([D2,C9,a0],0x1000),
([C8,C5,a0],0x1000),
([D1,D0,a0],0x1000),
([C4,C1,a0],0x1000),
([C7,C6,a0],0x1000),
([C3,C2,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
theorem b0_C3x2:lv true b0_T b0_t 2 b0_D2 b0_D3 2:=lF (by decide +kernel)
theorem b0_C3x3:lv true b0_T b0_t 2 b0_D2 b0_D3 3:=lF (by decide +kernel)
theorem b0_C3x4:lv true b0_T b0_t 2 b0_D2 b0_D3 4:=lF (by decide +kernel)
theorem b0_C3x5:lv true b0_T b0_t 2 b0_D2 b0_D3 5:=lF (by decide +kernel)
theorem b0_C3x6:lv true b0_T b0_t 2 b0_D2 b0_D3 6:=lF (by decide +kernel)
theorem b0_C3x7:lv true b0_T b0_t 2 b0_D2 b0_D3 7:=lF (by decide +kernel)
theorem b0_C3x8:lv true b0_T b0_t 2 b0_D2 b0_D3 8:=lF (by decide +kernel)
theorem b0_C3x9:lv true b0_T b0_t 2 b0_D2 b0_D3 9:=lF (by decide +kernel)
theorem b0_C3x10:lv true b0_T b0_t 2 b0_D2 b0_D3 10:=lF (by decide +kernel)
theorem b0_C3x11:lv true b0_T b0_t 2 b0_D2 b0_D3 11:=lF (by decide +kernel)
theorem b0_C3x12:lv true b0_T b0_t 2 b0_D2 b0_D3 12:=lF (by decide +kernel)
theorem b0_C3x13:lv true b0_T b0_t 2 b0_D2 b0_D3 13:=lF (by decide +kernel)
theorem b0_C3x14:lv true b0_T b0_t 2 b0_D2 b0_D3 14:=lF (by decide +kernel)
theorem b0_C3x15:lv true b0_T b0_t 2 b0_D2 b0_D3 15:=lF (by decide +kernel)
theorem b0_C3x16:lv true b0_T b0_t 2 b0_D2 b0_D3 16:=lF (by decide +kernel)
theorem b0_C3x17:lv true b0_T b0_t 2 b0_D2 b0_D3 17:=lF (by decide +kernel)
theorem b0_C3x18:lv true b0_T b0_t 2 b0_D2 b0_D3 18:=lF (by decide +kernel)
theorem b0_C3x19:lv true b0_T b0_t 2 b0_D2 b0_D3 19:=lF (by decide +kernel)
theorem b0_C3x20:lv true b0_T b0_t 2 b0_D2 b0_D3 20:=lF (by decide +kernel)
theorem b0_C3x21:lv true b0_T b0_t 2 b0_D2 b0_D3 21:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 22 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  · exact b0_C3x2
  · exact b0_C3x3
  · exact b0_C3x4
  · exact b0_C3x5
  · exact b0_C3x6
  · exact b0_C3x7
  · exact b0_C3x8
  · exact b0_C3x9
  · exact b0_C3x10
  · exact b0_C3x11
  · exact b0_C3x12
  · exact b0_C3x13
  · exact b0_C3x14
  · exact b0_C3x15
  · exact b0_C3x16
  · exact b0_C3x17
  · exact b0_C3x18
  · exact b0_C3x19
  · exact b0_C3x20
  · exact b0_C3x21
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
theorem b0_C4x1:lv true b0_T b0_t 3 b0_D3 b0_D4 1:=lF (by decide +kernel)
theorem b0_C4x2:lv true b0_T b0_t 3 b0_D3 b0_D4 2:=lF (by decide +kernel)
theorem b0_C4x3:lv true b0_T b0_t 3 b0_D3 b0_D4 3:=lF (by decide +kernel)
theorem b0_C4x4:lv true b0_T b0_t 3 b0_D3 b0_D4 4:=lF (by decide +kernel)
theorem b0_C4x5:lv true b0_T b0_t 3 b0_D3 b0_D4 5:=lF (by decide +kernel)
theorem b0_C4x6:lv true b0_T b0_t 3 b0_D3 b0_D4 6:=lF (by decide +kernel)
theorem b0_C4x7:lv true b0_T b0_t 3 b0_D3 b0_D4 7:=lF (by decide +kernel)
theorem b0_C4x8:lv true b0_T b0_t 3 b0_D3 b0_D4 8:=lF (by decide +kernel)
theorem b0_C4x9:lv true b0_T b0_t 3 b0_D3 b0_D4 9:=lF (by decide +kernel)
theorem b0_C4x10:lv true b0_T b0_t 3 b0_D3 b0_D4 10:=lF (by decide +kernel)
theorem b0_C4x11:lv true b0_T b0_t 3 b0_D3 b0_D4 11:=lF (by decide +kernel)
theorem b0_C4x12:lv true b0_T b0_t 3 b0_D3 b0_D4 12:=lF (by decide +kernel)
theorem b0_C4x13:lv true b0_T b0_t 3 b0_D3 b0_D4 13:=lF (by decide +kernel)
theorem b0_C4x14:lv true b0_T b0_t 3 b0_D3 b0_D4 14:=lF (by decide +kernel)
theorem b0_C4x15:lv true b0_T b0_t 3 b0_D3 b0_D4 15:=lF (by decide +kernel)
theorem b0_C4x16:lv true b0_T b0_t 3 b0_D3 b0_D4 16:=lF (by decide +kernel)
theorem b0_C4x17:lv true b0_T b0_t 3 b0_D3 b0_D4 17:=lF (by decide +kernel)
theorem b0_C4x18:lv true b0_T b0_t 3 b0_D3 b0_D4 18:=lF (by decide +kernel)
theorem b0_C4x19:lv true b0_T b0_t 3 b0_D3 b0_D4 19:=lF (by decide +kernel)
theorem b0_C4x20:lv true b0_T b0_t 3 b0_D3 b0_D4 20:=lF (by decide +kernel)
theorem b0_C4x21:lv true b0_T b0_t 3 b0_D3 b0_D4 21:=lF (by decide +kernel)
theorem b0_C4x22:lv true b0_T b0_t 3 b0_D3 b0_D4 22:=lF (by decide +kernel)
theorem b0_C4x23:lv true b0_T b0_t 3 b0_D3 b0_D4 23:=lF (by decide +kernel)
theorem b0_C4x24:lv true b0_T b0_t 3 b0_D3 b0_D4 24:=lF (by decide +kernel)
theorem b0_C4x25:lv true b0_T b0_t 3 b0_D3 b0_D4 25:=lF (by decide +kernel)
theorem b0_C4x26:lv true b0_T b0_t 3 b0_D3 b0_D4 26:=lF (by decide +kernel)
theorem b0_C4x27:lv true b0_T b0_t 3 b0_D3 b0_D4 27:=lF (by decide +kernel)
theorem b0_C4x28:lv true b0_T b0_t 3 b0_D3 b0_D4 28:=lF (by decide +kernel)
theorem b0_C4x29:lv true b0_T b0_t 3 b0_D3 b0_D4 29:=lF (by decide +kernel)
theorem b0_C4x30:lv true b0_T b0_t 3 b0_D3 b0_D4 30:=lF (by decide +kernel)
theorem b0_C4x31:lv true b0_T b0_t 3 b0_D3 b0_D4 31:=lF (by decide +kernel)
theorem b0_C4x32:lv true b0_T b0_t 3 b0_D3 b0_D4 32:=lF (by decide +kernel)
theorem b0_C4x33:lv true b0_T b0_t 3 b0_D3 b0_D4 33:=lF (by decide +kernel)
theorem b0_C4x34:lv true b0_T b0_t 3 b0_D3 b0_D4 34:=lF (by decide +kernel)
theorem b0_C4x35:lv true b0_T b0_t 3 b0_D3 b0_D4 35:=lF (by decide +kernel)
theorem b0_C4x36:lv true b0_T b0_t 3 b0_D3 b0_D4 36:=lF (by decide +kernel)
theorem b0_C4x37:lv true b0_T b0_t 3 b0_D3 b0_D4 37:=lF (by decide +kernel)
theorem b0_C4x38:lv true b0_T b0_t 3 b0_D3 b0_D4 38:=lF (by decide +kernel)
theorem b0_C4x39:lv true b0_T b0_t 3 b0_D3 b0_D4 39:=lF (by decide +kernel)
theorem b0_C4x40:lv true b0_T b0_t 3 b0_D3 b0_D4 40:=lF (by decide +kernel)
theorem b0_C4x41:lv true b0_T b0_t 3 b0_D3 b0_D4 41:=lF (by decide +kernel)
theorem b0_C4x42:lv true b0_T b0_t 3 b0_D3 b0_D4 42:=lF (by decide +kernel)
theorem b0_C4x43:lv true b0_T b0_t 3 b0_D3 b0_D4 43:=lF (by decide +kernel)
theorem b0_C4x44:lv true b0_T b0_t 3 b0_D3 b0_D4 44:=lF (by decide +kernel)
theorem b0_C4x45:lv true b0_T b0_t 3 b0_D3 b0_D4 45:=lF (by decide +kernel)
theorem b0_C4x46:lv true b0_T b0_t 3 b0_D3 b0_D4 46:=lF (by decide +kernel)
theorem b0_C4x47:lv true b0_T b0_t 3 b0_D3 b0_D4 47:=lF (by decide +kernel)
theorem b0_C4x48:lv true b0_T b0_t 3 b0_D3 b0_D4 48:=lF (by decide +kernel)
theorem b0_C4x49:lv true b0_T b0_t 3 b0_D3 b0_D4 49:=lF (by decide +kernel)
theorem b0_C4x50:lv true b0_T b0_t 3 b0_D3 b0_D4 50:=lF (by decide +kernel)
theorem b0_C4x51:lv true b0_T b0_t 3 b0_D3 b0_D4 51:=lF (by decide +kernel)
theorem b0_C4x52:lv true b0_T b0_t 3 b0_D3 b0_D4 52:=lF (by decide +kernel)
theorem b0_C4x53:lv true b0_T b0_t 3 b0_D3 b0_D4 53:=lF (by decide +kernel)
theorem b0_C4x54:lv true b0_T b0_t 3 b0_D3 b0_D4 54:=lF (by decide +kernel)
theorem b0_C4x55:lv true b0_T b0_t 3 b0_D3 b0_D4 55:=lF (by decide +kernel)
theorem b0_C4x56:lv true b0_T b0_t 3 b0_D3 b0_D4 56:=lF (by decide +kernel)
theorem b0_C4x57:lv true b0_T b0_t 3 b0_D3 b0_D4 57:=lF (by decide +kernel)
theorem b0_C4x58:lv true b0_T b0_t 3 b0_D3 b0_D4 58:=lF (by decide +kernel)
theorem b0_C4x59:lv true b0_T b0_t 3 b0_D3 b0_D4 59:=lF (by decide +kernel)
theorem b0_C4x60:lv true b0_T b0_t 3 b0_D3 b0_D4 60:=lF (by decide +kernel)
theorem b0_C4x61:lv true b0_T b0_t 3 b0_D3 b0_D4 61:=lF (by decide +kernel)
theorem b0_C4x62:lv true b0_T b0_t 3 b0_D3 b0_D4 62:=lF (by decide +kernel)
theorem b0_C4x63:lv true b0_T b0_t 3 b0_D3 b0_D4 63:=lF (by decide +kernel)
theorem b0_C4x64:lv true b0_T b0_t 3 b0_D3 b0_D4 64:=lF (by decide +kernel)
theorem b0_C4x65:lv true b0_T b0_t 3 b0_D3 b0_D4 65:=lF (by decide +kernel)
theorem b0_C4x66:lv true b0_T b0_t 3 b0_D3 b0_D4 66:=lF (by decide +kernel)
theorem b0_C4x67:lv true b0_T b0_t 3 b0_D3 b0_D4 67:=lF (by decide +kernel)
theorem b0_C4x68:lv true b0_T b0_t 3 b0_D3 b0_D4 68:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 69 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  · exact b0_C4x5
  · exact b0_C4x6
  · exact b0_C4x7
  · exact b0_C4x8
  · exact b0_C4x9
  · exact b0_C4x10
  · exact b0_C4x11
  · exact b0_C4x12
  · exact b0_C4x13
  · exact b0_C4x14
  · exact b0_C4x15
  · exact b0_C4x16
  · exact b0_C4x17
  · exact b0_C4x18
  · exact b0_C4x19
  · exact b0_C4x20
  · exact b0_C4x21
  · exact b0_C4x22
  · exact b0_C4x23
  · exact b0_C4x24
  · exact b0_C4x25
  · exact b0_C4x26
  · exact b0_C4x27
  · exact b0_C4x28
  · exact b0_C4x29
  · exact b0_C4x30
  · exact b0_C4x31
  · exact b0_C4x32
  · exact b0_C4x33
  · exact b0_C4x34
  · exact b0_C4x35
  · exact b0_C4x36
  · exact b0_C4x37
  · exact b0_C4x38
  · exact b0_C4x39
  · exact b0_C4x40
  · exact b0_C4x41
  · exact b0_C4x42
  · exact b0_C4x43
  · exact b0_C4x44
  · exact b0_C4x45
  · exact b0_C4x46
  · exact b0_C4x47
  · exact b0_C4x48
  · exact b0_C4x49
  · exact b0_C4x50
  · exact b0_C4x51
  · exact b0_C4x52
  · exact b0_C4x53
  · exact b0_C4x54
  · exact b0_C4x55
  · exact b0_C4x56
  · exact b0_C4x57
  · exact b0_C4x58
  · exact b0_C4x59
  · exact b0_C4x60
  · exact b0_C4x61
  · exact b0_C4x62
  · exact b0_C4x63
  · exact b0_C4x64
  · exact b0_C4x65
  · exact b0_C4x66
  · exact b0_C4x67
  · exact b0_C4x68
  ))
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
theorem b0_C5x1:lv true b0_T b0_t 4 b0_D4 b0_D5 1:=lF (by decide +kernel)
theorem b0_C5x2:lv true b0_T b0_t 4 b0_D4 b0_D5 2:=lF (by decide +kernel)
theorem b0_C5x3:lv true b0_T b0_t 4 b0_D4 b0_D5 3:=lF (by decide +kernel)
theorem b0_C5x4:lv true b0_T b0_t 4 b0_D4 b0_D5 4:=lF (by decide +kernel)
theorem b0_C5x5:lv true b0_T b0_t 4 b0_D4 b0_D5 5:=lF (by decide +kernel)
theorem b0_C5x6:lv true b0_T b0_t 4 b0_D4 b0_D5 6:=lF (by decide +kernel)
theorem b0_C5x7:lv true b0_T b0_t 4 b0_D4 b0_D5 7:=lF (by decide +kernel)
theorem b0_C5x8:lv true b0_T b0_t 4 b0_D4 b0_D5 8:=lF (by decide +kernel)
theorem b0_C5x9:lv true b0_T b0_t 4 b0_D4 b0_D5 9:=lF (by decide +kernel)
theorem b0_C5x10:lv true b0_T b0_t 4 b0_D4 b0_D5 10:=lF (by decide +kernel)
theorem b0_C5x11:lv true b0_T b0_t 4 b0_D4 b0_D5 11:=lF (by decide +kernel)
theorem b0_C5x12:lv true b0_T b0_t 4 b0_D4 b0_D5 12:=lF (by decide +kernel)
theorem b0_C5x13:lv true b0_T b0_t 4 b0_D4 b0_D5 13:=lF (by decide +kernel)
theorem b0_C5x14:lv true b0_T b0_t 4 b0_D4 b0_D5 14:=lF (by decide +kernel)
theorem b0_C5x15:lv true b0_T b0_t 4 b0_D4 b0_D5 15:=lF (by decide +kernel)
theorem b0_C5x16:lv true b0_T b0_t 4 b0_D4 b0_D5 16:=lF (by decide +kernel)
theorem b0_C5x17:lv true b0_T b0_t 4 b0_D4 b0_D5 17:=lF (by decide +kernel)
theorem b0_C5x18:lv true b0_T b0_t 4 b0_D4 b0_D5 18:=lF (by decide +kernel)
theorem b0_C5x19:lv true b0_T b0_t 4 b0_D4 b0_D5 19:=lF (by decide +kernel)
theorem b0_C5x20:lv true b0_T b0_t 4 b0_D4 b0_D5 20:=lF (by decide +kernel)
theorem b0_C5x21:lv true b0_T b0_t 4 b0_D4 b0_D5 21:=lF (by decide +kernel)
theorem b0_C5x22:lv true b0_T b0_t 4 b0_D4 b0_D5 22:=lF (by decide +kernel)
theorem b0_C5x23:lv true b0_T b0_t 4 b0_D4 b0_D5 23:=lF (by decide +kernel)
theorem b0_C5x24:lv true b0_T b0_t 4 b0_D4 b0_D5 24:=lF (by decide +kernel)
theorem b0_C5x25:lv true b0_T b0_t 4 b0_D4 b0_D5 25:=lF (by decide +kernel)
theorem b0_C5x26:lv true b0_T b0_t 4 b0_D4 b0_D5 26:=lF (by decide +kernel)
theorem b0_C5x27:lv true b0_T b0_t 4 b0_D4 b0_D5 27:=lF (by decide +kernel)
theorem b0_C5x28:lv true b0_T b0_t 4 b0_D4 b0_D5 28:=lF (by decide +kernel)
theorem b0_C5x29:lv true b0_T b0_t 4 b0_D4 b0_D5 29:=lF (by decide +kernel)
theorem b0_C5x30:lv true b0_T b0_t 4 b0_D4 b0_D5 30:=lF (by decide +kernel)
theorem b0_C5x31:lv true b0_T b0_t 4 b0_D4 b0_D5 31:=lF (by decide +kernel)
theorem b0_C5x32:lv true b0_T b0_t 4 b0_D4 b0_D5 32:=lF (by decide +kernel)
theorem b0_C5x33:lv true b0_T b0_t 4 b0_D4 b0_D5 33:=lF (by decide +kernel)
theorem b0_C5x34:lv true b0_T b0_t 4 b0_D4 b0_D5 34:=lF (by decide +kernel)
theorem b0_C5x35:lv true b0_T b0_t 4 b0_D4 b0_D5 35:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 36 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  · exact b0_C5x2
  · exact b0_C5x3
  · exact b0_C5x4
  · exact b0_C5x5
  · exact b0_C5x6
  · exact b0_C5x7
  · exact b0_C5x8
  · exact b0_C5x9
  · exact b0_C5x10
  · exact b0_C5x11
  · exact b0_C5x12
  · exact b0_C5x13
  · exact b0_C5x14
  · exact b0_C5x15
  · exact b0_C5x16
  · exact b0_C5x17
  · exact b0_C5x18
  · exact b0_C5x19
  · exact b0_C5x20
  · exact b0_C5x21
  · exact b0_C5x22
  · exact b0_C5x23
  · exact b0_C5x24
  · exact b0_C5x25
  · exact b0_C5x26
  · exact b0_C5x27
  · exact b0_C5x28
  · exact b0_C5x29
  · exact b0_C5x30
  · exact b0_C5x31
  · exact b0_C5x32
  · exact b0_C5x33
  · exact b0_C5x34
  · exact b0_C5x35
  ))
theorem b0_C6x0:lv true b0_T b0_t 5 b0_D5 b0_D6 0:=lF (by decide +kernel)
theorem b0_C6x1:lv true b0_T b0_t 5 b0_D5 b0_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 24 b0_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  · exact b0_C6x1
  ))
theorem b0_C7x0:lv true b0_T b0_t 6 b0_D6 b0_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I7 : LevelN true b0_T 7 b0_D7 := levelStep b0_B b0_W b0_I6 (chunks 24 b0_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C7x0
  ))
theorem b0_L : LowN true b0_R b0_T 8 := lowSearch b0_B b0_I7 (by decide +kernel)
def b1_T : Nat := 0xfffffffffffe8000fffffffffffe8000
def b1_R : List Nat := [0, 1, 2, 3, 4, 5]
def b1_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,1,17),(5,0,32)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xffffffff,8,[0, 1, 2, 3, 4]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xffffffff,8,[0, 1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x17fff0000000000017fff0000000000000000000000000000000000000000000000017ffe0000000000017ffe00000000000000000000000000000000000000000000017e800000000000017e8000000000000000000000000000000000000000000000168000000000000016800000000000000000000000000000000000000000000004800000000000000480000000000000000000000000000000000000000000000280000000000000028000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D8 : List StD := ([
([c6,b0,c5,c0,a0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D7 : List StD := []
theorem b1_I7 : LevelN true b1_T 7 b1_D7 := by intro s h; cases h
theorem b1_C8x0:lv true b1_T b1_t 7 b1_D7 b1_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I8 : LevelN true b1_T 8 b1_D8 := levelStep b1_B b1_W b1_I7 (chunks 24 b1_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C8x0
  ))
theorem b1_L : LowN true b1_R b1_T 9 := lowSearch b1_B b1_I8 (by decide +kernel)
def b2_T : Nat := 0xeae8eac8eac8eac8eac8eac8eac8eac0
def b2_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,3,35),(6,3,67)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 4, 5, 6, 1, 3]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 4, 5, 6, 1, 3])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x200000000000080000000000000000000000000000000000000000000000000020000000000000000000080000000000000000000000000000000000000000002000000000000000000000000800000000000000000000000000000000000002002200220022002200220022002a0000000000000000000000000000000000406042404240424042404240424042c000000000000000000000000000000000404840c840c840c840c840c840c840c0000000000000000000000000000000002a282a482a482a482a482a482a482a40))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D9 : List StD := ([
([c6,b0,c5,c0,a0,c7,P4],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D8 : List StD := []
theorem b2_I8 : LevelN true b2_T 8 b2_D8 := by intro s h; cases h
theorem b2_C9x0:lv true b2_T b2_t 8 b2_D8 b2_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I9 : LevelN true b2_T 9 b2_D9 := levelStep b2_B b2_W b2_I8 (chunks 24 b2_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C9x0
  ))
theorem b2_L : LowN true b2_R b2_T 10 := lowSearch b2_B b2_I9 (by decide +kernel)
def b3_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [75]
def b3_P : List Nat := []
noncomputable def b3_D4 : List StD := ([
([c6,b0,c5,c0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([d2,b0,c5,c0],0x1000000),
([d0,b0,c5,c0],0x1000000),
([d1,b0,c5,c0],0x1000000),
([d3,b0,c5,c0],0x1000000),
([d5,b0,c5,c0],0x1000000),
([b0,c5,c0,e4],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D2 : List StD := ([
([i6,b0,c0],0x1000),
([b0,G0,c0],0x1000),
([i7,c5,c0],0x1000),
([F9,c5,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xfffffe0080000000fffffe0080000000
def b4_R : List Nat := [0, 1, 2, 3, 4, 5]
def b4_E : List (Nat × Nat × Nat) := [(0,30,31),(1,29,31),(2,27,31),(3,23,31),(4,15,31),(5,9,41)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN false b4_R b4_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) b4_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b4_S1 : SliceN false b4_R b4_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b4_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b4_S2 : SliceN false b4_R b4_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b4_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b4_S3 : SliceN false b4_R b4_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]) := mkSlice (w:=6) b4_B b3_B (lower_down b3_L) (by decide +kernel)
def b4_Z : List SliceD := [(0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN false b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,b4_S3,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,1,5)]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(0,0,1),(0,2,5)]),(0,[(0,0,1),(1,0,1)]),(0,[(0,0,1),(0,0,4)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,2),(1,0,2)]),(0,[(0,0,2),(0,0,4)]),(0,[(1,0,2),(0,4,5)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(1,2,5)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,4),(0,2,5)]),(0,[(1,0,4),(0,3,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(0,1,4)]),(0,[(1,1,2),(0,4,5)]),(0,[(0,1,4),(1,0,5)]),(0,[(0,1,4),(1,2,5)]),(0,[(0,1,4),(1,1,4)]),(0,[(1,1,4),(0,0,5)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(0,3,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4),(1,1,5)]),(0,[(1,2,4),(0,0,5)]),(0,[(1,2,4),(0,1,5)]),(0,[(1,2,4),(0,3,5)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(0,0,1),(1,0,1),(0,4,6)]),(0,[(0,0,2),(1,0,2),(0,4,6)]),(0,[(0,1,2),(1,1,2),(0,4,6)]),(0,[(0,1,4),(1,1,4),(0,2,6)])]
def b4_t : Tabs := (b4_C.map (mkCut false b4_Z),[],[(44,27,40,31,29,41),(41,23,39,31,15,48),(42,29,40,31,27,41),(41,30,40,31,27,42),(31,40,29,42,27,44),(31,40,30,41,29,42),(31,39,23,41,15,48),(44,27,40,31,15,42),(42,29,40,31,15,44),(41,23,39,31,27,48),(44,27,40,31,15,48),(41,23,39,31,29,48),(42,29,40,31,15,48),(42,23,39,31,30,48)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,14),(0,9),(0,26),(0,12),(0,27),(0,15)],0xffbe008000000000ffbe008000000000000000000000000000000000000000fbfffe0080000000fbfffe008000000000000000000000000000000000000000001ff60080000000001ff6008000000000000000000000000000000000000000fdfffe0080000000fdfffe0080000000000000000000000000000000000000000003fe00800000000003fe008000000000000000000000000000000000000000007fde0080000000007fde0080000000000000000000000000000000000000007ffffe00000000007ffffe00000000000000000000000000000000000000000001ff7e008000000001ff7e0080000000000000000000000000000000000000000001fe00800000000001fe00800000000000000000000000000000000000000000001e008000000000001e008000000000000000000000000000000000000000000006008000000000000600800000000000000000000000000000000000000000000200800000000000020080000000))
theorem b4_W : TabsP false b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [0,1,61,62,2,63,64,65,66,67,3,4,75]
def b4_P : List Nat := [71,70,72,19,73,24,44,45,68,69,13,23,6,7,8,9,14,15,16,17,18,5,26,27,28,29,30,31,32,38,41,42,46,52,53,54,10,11,12,20,21,22,25,56,57,33,34,35,36,37,39,40,43,47,48,49,50,51,55,74,58,59]
noncomputable def b4_D9 : List StD := ([
([c6,b0,c5,c0,a0,c7],0x1002e02e0002e0002e00002e00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D8 : List StD := ([
([d3,c6,b0,c5,c0,a0,c7],0x1001d00001d0001d00001d000001d000),
([d5,c6,b0,c5,c0,a0,c7],0x1001f00001f0001f00001f000001f000),
([f2,c6,b0,c5,c0,a0,c7],0x10000004d0004d00004d000004d000),
([s6,c6,b0,c5,c0,a0,c7],0x1000001a04f001904f00004f000004f000),
([c6,e0,b0,c5,c0,a0,c7],0x10029000029000290000290000029000),
([c6,f3,b0,c5,c0,a0,c7],0x1002b00002b0002b00002b00019002b000),
([c6,s7,b0,c5,c0,a0,c7],0x1002d00002d0002d00002d000002d000),
([c6,b0,d8,c5,c0,a0,c7],0x1001e00001e0001e00001e000001e000),
([c6,b0,f4,c5,c0,a0,c7],0x100000058000580000580001a0058000),
([c6,b0,s8,c5,c0,a0,c7],0x10000005a0005a00005a000005a000),
([c6,b0,c5,d9,c0,a0,c7],0x10028000028000280000280000028000),
([c6,b0,c5,e3,c0,a0,c7],0x1002a00002a0002a00002a000002a000),
([c6,b0,c5,c0,s5,a0,c7],0x1000060606000060000600000600),
([c6,b0,c5,c0,a0,f5,c7],0x1000004e000004e00004e000004e00),
([c6,b0,c5,c0,a0,f6,c7],0x100002c02c000002c00002c000002c00),
([c6,b0,c5,c0,a0,f7,c7],0x100000590000059000059000005900),
([c6,b0,c5,c0,a0,c7,P5],0x100001b0000001b00001b000001b00),
([c6,b0,c5,c0,a0,c7,P6],0x100004040000040000400000400),
([c6,b0,c5,c0,a0,c7,P7],0x100001c0000001c00001c000001c00),
([c6,b0,c5,c0,a0,c7,w6],0x100005b0000005b00005b000005b00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D7 : List StD := ([
([c6,b0,c5,c0,D9,c7],0x10000006a0006a00006a00),
([c6,b0,c5,c0,E2,c7],0x100490000490004900004900),
([c6,b0,c5,c0,E5,c7],0x10000007a0007a00007a00),
([c6,b0,c5,A5,a0,c7],0x100000000000001b00),
([c6,b0,c5,A6,a0,c7],0x100400000004000000),
([c6,b0,c5,A7,a0,c7],0x10000001c000000000),
([c6,b0,c5,w1,a0,c7],0x1000000000000000),
([c6,b0,Q1,c0,a0,c7],0x1000000690006900006900),
([c6,b0,Q4,c0,a0,c7],0x100180000180001800001800),
([c6,b0,w2,c0,a0,c7],0x10000007b0007b00007b00),
([c6,Q0,c5,c0,a0,c7],0x1000000680006800006800),
([c6,Q6,c5,c0,a0,c7],0x1000000790007900007900),
([c6,w4,c5,c0,a0,c7],0x1000000000000000),
([Q3,b0,c5,c0,a0,c7],0x10070000700070000700),
([Q5,b0,c5,c0,a0,c7],0x1000000780007800007800),
([w3,b0,c5,c0,a0,c7],0x1000000000000000),
([d3,d8,c5,c0,a0,c7],0x100380000380003800003800),
([c6,D7,c5,c0,a0,c7],0x10000005e0005e00005e00),
([b0,E0,c5,c0,a0,c7],0x1003f00003f0003f00003f00),
([c6,b0,D8,c0,a0,c7],0x10000005f0005f00005f00),
([d5,b0,d9,c0,a0,c7],0x1003b00003b0003b00003b00),
([b0,c5,E3,c0,a0,c7],0x10000006e0006e00006e00),
([c6,e0,e3,c0,a0,c7],0x1003e00003e0003e00003e00),
([c6,b0,E1,c0,a0,c7],0x100480000480004800004800),
([c6,c5,E4,c0,a0,c7],0x10000006f0006f00006f00),
([b0,c5,c0,a0,Q7,c7],0x1000004a000004a00004a0),
([c6,c5,c0,a0,Q8,c7],0x1000004b000004b00004b0),
([c6,b0,c0,a0,Q9,c7],0x1000004c000004c00004c0),
([f2,c6,b0,c5,c0,s5,c7],0x1000000000000000000000),
([c6,f3,b0,c5,c0,s5,c7],0x1000000000000000000000),
([c6,b0,f4,c5,c0,s5,c7],0x1000000000000000000000),
([d5,c6,b0,s8,c0,a0,c7],0x1000000000000000000000),
([c6,e0,b0,s8,c0,a0,c7],0x1000000000000000000000),
([d3,c6,s7,c5,c0,a0,c7],0x1000000000000000000000),
([w5,c6,b0,c5,c0,a0,c7],0x10000002f0002f00002f000002f000),
([d3,s6,b0,c5,c0,a0,c7],0x10000003900039000039000019039000),
([B0,c6,b0,c5,c0,a0,c7],0x1000000000001900000200000),
([a8u,c6,b0,c5,c0,a0,c7],0x1000000000000000000000),
([d5,s6,b0,c5,c0,a0,c7],0x10000003c0003c00003c00001a03c000),
([B4,c6,b0,c5,c0,a0,c7],0x1000000000001a00000300000),
([a8v,c6,b0,c5,c0,a0,c7],0x1000000000000000000000),
([f2,s6,b0,c5,c0,a0,c7],0x100000000000000000001a0190),
([a8w,c6,b0,c5,c0,a0,c7],0x1000000000000000000000),
([w3,c6,b0,c5,c0,a0,c7],0x1000000000000000000000),
([c6,e0,s7,c5,c0,a0,c7],0x10000006b00000006b000006b000),
([c6,B8,b0,c5,c0,a0,c7],0x1000000000007c0000000000),
([c6,a8A,b0,c5,c0,a0,c7],0x1000000000000000000000),
([c6,f3,s7,c5,c0,a0,c7],0x10000000000020000000000),
([c6,a8B,b0,c5,c0,a0,c7],0x1000000000000000000000),
([c6,w4,b0,c5,c0,a0,c7],0x1000000000000000000000),
([c6,b0,x2,c5,c0,a0,c7],0x1000000000000000000000),
([s6,c6,D7,c5,c0,a0,c7],0x1000000000000000000000),
([c6,b0,P8,c5,c0,a0,c7],0x10000003a0003a000103a0000103a000),
([s7,b0,E0,c5,c0,a0,c7],0x1000000000000000000000),
([c6,f3,d8,c5,c0,a0,c7],0x100000001000020000000000),
([f2,b0,d8,c5,c0,a0,c7],0x10000000100000000000000),
([c6,b0,f4,s8,c0,a0,c7],0x1000000000000000000000),
([c6,b0,a8F,c5,c0,a0,c7],0x1000000000000000000000),
([c6,b0,w2,c5,c0,a0,c7],0x1000000000000000000000),
([c6,b0,c5,x5,c0,a0,c7],0x1000000000000000000000),
([s6,c6,b0,D8,c0,a0,c7],0x1000000000000000000000),
([c6,b0,c5,P9,c0,a0,c7],0x10000003d00503d00003d0000503d000),
([b0,s8,c5,E3,c0,a0,c7],0x1000000000000000000000),
([c6,b0,f4,d9,c0,a0,c7],0x100005000300000000000000),
([f2,b0,c5,d9,c0,a0,c7],0x10000500000000000000000),
([c6,b0,c5,x8,c0,a0,c7],0x1000000000000000000000),
([c6,s7,b0,E1,c0,a0,c7],0x1000000000000000000000),
([c6,b0,c5,Q2,c0,a0,c7],0x10000000006c00006c000006c000),
([c6,s8,c5,E4,c0,a0,c7],0x1000000000000000000000),
([c6,b0,f4,e3,c0,a0,c7],0x10000000300000000000000),
([c6,f3,c5,e3,c0,a0,c7],0x1000000000000000000000),
([c6,b0,c5,c0,D9,a0,c7],0x1000000000000000000000),
([c6,b0,c5,c0,E2,a0,c7],0x1000000000000000000000),
([c6,b0,c5,c0,E5,a0,c7],0x1000000000000000000000),
([c6,b0,c5,c0,a0,a8y,c7],0x1000000000000000000000),
([b0,c5,c0,s5,a0,Q7,c7],0x100000000004a00000000000),
([c6,b0,c5,c0,a0,a8z,c7],0x1000000000000000000000),
([f2,b0,c5,c0,a0,f5,c7],0x1000000000000000000000),
([c6,b0,c5,c0,a0,a8D,c7],0x1000000000000000000000),
([c6,c5,c0,s5,a0,Q8,c7],0x100000000004b00000000000),
([c6,b0,c5,c0,a0,a8E,c7],0x1000000000000000000000),
([c6,f3,c5,c0,a0,f6,c7],0x1000000000000000000000),
([c6,b0,c5,c0,a0,a8H,c7],0x1000000000000000000000),
([c6,b0,c0,s5,a0,Q9,c7],0x100000000004c00000000000),
([c6,b0,c5,c0,a0,a8I,c7],0x1000000000000000000000),
([c6,b0,f4,c0,a0,f7,c7],0x1000000000000000000000),
([c6,b0,c5,c0,a0,c7,a8x],0x1000000000000000000000),
([s6,b0,c5,c0,a0,c7,P5],0x1000000000000000000000),
([c6,b0,c5,c0,a0,c7,a8C],0x100000000000020000000002),
([c6,s7,c5,c0,a0,c7,P6],0x100006d0000006d0000000006d00),
([c6,b0,c5,c0,a0,c7,a8G],0x100000000000000030000030),
([c6,b0,s8,c0,a0,c7,P7],0x1000000000000000000000),
([c6,b0,c5,c0,s5,c7,w6],0x1000000000000000000000),
([c6,b0,c5,w1,a0,c7,w6],0x1000000000000000000000),
([c6,b0,w2,c0,a0,c7,w6],0x1000000000000000000000),
([c6,w4,c5,c0,a0,c7,w6],0x1000000000000000000000),
([w3,b0,c5,c0,a0,c7,w6],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D6 : List StD := ([
([c6,b0,c5,w1,s5,c7],0x1000000000000000),
([c6,b0,w2,c0,s5,c7],0x1000000000000000),
([c6,w4,c5,c0,s5,c7],0x1000000000000000),
([w3,b0,c5,c0,s5,c7],0x1000000000000000),
([s6,b0,c5,c0,D9,c7],0x1000000000000000),
([c6,s7,c5,c0,E2,c7],0x1000000000000000),
([c6,b0,s8,c0,E5,c7],0x1000000000000000),
([c6,b0,a8N,A5,a0,c7],0x1000000000000000),
([c6,b0,a8S,A6,a0,c7],0x1001800000100000000),
([c6,b0,a90,w1,a0,c7],0x1000000000000000),
([c6,a8M,c5,A5,a0,c7],0x1000000000000000),
([c6,b0,c5,a8L,a0,c7],0x1000000000000000),
([s6,b0,c5,A5,a0,c7],0x1000000000000000),
([c6,b0,c5,a8Q,a0,c7],0x100000002000000002),
([a8R,b0,c5,A6,a0,c7],0x100700000100000000),
([c6,s7,c5,A6,a0,c7],0x100000010000000100),
([c6,b0,c5,a8V,a0,c7],0x100000000003000030),
([c6,a8X,c5,A7,a0,c7],0x1000000000000000),
([c6,b0,s8,A7,a0,c7],0x1000000000000000),
([a8W,b0,c5,A7,a0,c7],0x1000000000000000),
([c6,a8Z,c5,w1,a0,c7],0x1000000000000000),
([c6,b0,w2,w1,a0,c7],0x1000000000000000),
([a8Y,b0,c5,w1,a0,c7],0x1000000000000000),
([c6,w4,c5,w1,a0,c7],0x1000000000000000),
([w3,b0,c5,w1,a0,c7],0x1000000000000000),
([c6,Q6,s8,c0,a0,c7],0x1000000000000000),
([Q5,b0,s8,c0,a0,c7],0x1000000000000000),
([c6,b0,a8K,c0,a0,c7],0x1000000000000000),
([s6,b0,Q1,c0,a0,c7],0x1000000000000000),
([c6,b0,a8P,c0,a0,c7],0x1000000000000000),
([c6,s7,Q4,c0,a0,c7],0x10000007e00000007e00),
([c6,w4,w2,c0,a0,c7],0x1000000000000000),
([w3,b0,w2,c0,a0,c7],0x1000000000000000),
([c6,b0,w2,c0,a0,c7],0x1000000000000000),
([Q3,s7,c5,c0,a0,c7],0x1000000000000000),
([c6,a8J,c5,c0,a0,c7],0x1000000000000000),
([s6,Q0,c5,c0,a0,c7],0x1000000000000000),
([c6,a8U,c5,c0,a0,c7],0x1000000000000000),
([w3,w4,c5,c0,a0,c7],0x1000000000000000),
([a8O,b0,c5,c0,a0,c7],0x1000000000000000),
([a8T,b0,c5,c0,a0,c7],0x10000000000300000),
([d3,P8,c5,c0,a0,c7],0x10000005c0005c000105c00),
([B0,d8,c5,c0,a0,c7],0x100000001000020000),
([f2,D7,c5,c0,a0,c7],0x1000000000000000),
([f3,E0,c5,c0,a0,c7],0x10000000000020000),
([d5,b0,P9,c0,a0,c7],0x10000005d0005d000505d00),
([f2,b0,D8,c0,a0,c7],0x1000000000000000),
([B4,b0,d9,c0,a0,c7],0x100005000000030000),
([b0,f4,E3,c0,a0,c7],0x1000000000000000),
([c6,e0,Q2,c0,a0,c7],0x10000000007d00007d00),
([c6,B8,e3,c0,a0,c7],0x100000007c00000000),
([c6,f3,E1,c0,a0,c7],0x1000000000000000),
([c6,f4,E4,c0,a0,c7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D5 : List StD := []
theorem b4_I5 : LevelN false b4_T 5 b4_D5 := by intro s h; cases h
theorem b4_C6x0:lv false b4_T b4_t 5 b4_D5 b4_D6 0:=lF (by decide +kernel)
theorem b4_C6x1:lv false b4_T b4_t 5 b4_D5 b4_D6 1:=lF (by decide +kernel)
theorem b4_C6x2:lv false b4_T b4_t 5 b4_D5 b4_D6 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN false b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 24 b4_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  · exact b4_C6x1
  · exact b4_C6x2
  ))
theorem b4_C7x0:lv false b4_T b4_t 6 b4_D6 b4_D7 0:=lF (by decide +kernel)
theorem b4_C7x1:lv false b4_T b4_t 6 b4_D6 b4_D7 1:=lF (by decide +kernel)
theorem b4_C7x2:lv false b4_T b4_t 6 b4_D6 b4_D7 2:=lF (by decide +kernel)
theorem b4_C7x3:lv false b4_T b4_t 6 b4_D6 b4_D7 3:=lF (by decide +kernel)
theorem b4_C7x4:lv false b4_T b4_t 6 b4_D6 b4_D7 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I7 : LevelN false b4_T 7 b4_D7 := levelStep b4_B b4_W b4_I6 (chunks 24 b4_D7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C7x0
  · exact b4_C7x1
  · exact b4_C7x2
  · exact b4_C7x3
  · exact b4_C7x4
  ))
theorem b4_C8x0:lv false b4_T b4_t 7 b4_D7 b4_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I8 : LevelN false b4_T 8 b4_D8 := levelStep b4_B b4_W b4_I7 (chunks 24 b4_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C8x0
  ))
theorem b4_C9x0:lv false b4_T b4_t 8 b4_D8 b4_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I9 : LevelN false b4_T 9 b4_D9 := levelStep b4_B b4_W b4_I8 (chunks 24 b4_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C9x0
  ))
theorem b4_L : LowN false b4_R b4_T 10 := lowSearch b4_B b4_I9 (by decide +kernel)
def b5_T : Nat := 0xeae8eac8eac8eac8eac8eac8eac8eac0
def b5_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,3,35),(6,3,67)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN false b5_R b5_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 4, 5, 6, 1, 3]) := mkSlice (w:=1) b5_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b5_S1 : SliceN false b5_R b5_T (0xff00ff00ff00ff00ff00ff00ff00ff,10,[4, 5, 6, 0, 2, 1]) := mkSlice (w:=0) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 4, 5, 6, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,10,[4, 5, 6, 0, 2, 1])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN false b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b5_t : Tabs := (b5_C.map (mkCut false b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x200000000000080000000000000000000000000000000000000000000000000020000000000000000000080000000000000000000000000000000000000000002000000000000000000000000800000000000000000000000000000000000002002200220022002200220022002a0000000000000000000000000000000000406042404240424042404240424042c000000000000000000000000000000000404840c840c840c840c840c840c840c0000000000000000000000000000000002a282a482a482a482a482a482a482a40))
theorem b5_W : TabsP false b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [1,0]
noncomputable def b5_D10 : List StD := ([
([c6,b0,c5,c0,a0,c7,P4],0x1010101010101010101010101010101020202020202)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D9 : List StD := []
theorem b5_I9 : LevelN false b5_T 9 b5_D9 := by intro s h; cases h
theorem b5_C10x0:lv false b5_T b5_t 9 b5_D9 b5_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I10 : LevelN false b5_T 10 b5_D10 := levelStep b5_B b5_W b5_I9 (chunks 24 b5_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C10x0
  ))
theorem b5_L : LowN false b5_R b5_T 11 := lowSearch b5_B b5_I10 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b5_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b5_T
theorem graph_proper : proper graph := (baseOK_ok b5_B).prop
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
  have b := baseOK_ok b5_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b5_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b5_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (312248725886992537815198157923871681216 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [16, 12]⟩]
theorem wfits : FanInTwo ⟨wg, 17⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = ffun x := by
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
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 11 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b5_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 11 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 10 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b2_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.L_meta_114980

theorem PEqualNP.Outside.L_meta_114980 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248725886992537815198157923871681216 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248725886992537815198157923871681216 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro t ⟨C, hfan, hsize, heval⟩
  have hb := PEqualNP.Outside.L_meta_114980.lower C.gates C.output hfan heval
  have hsz : C.size = C.gates.length := rfl
  refine ⟨⟨PEqualNP.Outside.L_meta_114980.wg, 17⟩, ?_, ?_, fun x => PEqualNP.Outside.L_meta_114980.weval x⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_114980.wg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hw : PEqualNP.CircuitLowerBounds.Circuit.size ⟨PEqualNP.Outside.L_meta_114980.wg, 17⟩ = 11 := rfl
    omega
