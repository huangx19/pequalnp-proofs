import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104825__k12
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
  bif Nat.blt i 253 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 255 then (match t.seps[i-253]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 309 then (match t.kws[i-255]? with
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
  | i::l,c => bif Nat.blt i 253 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 255 then (match t.seps[i-253]? with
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
    cases h1 : Nat.blt i 253
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 255
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-253]? with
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
      cases h1 : Nat.blt i 253
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 255
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 309
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-255]? with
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
          cases hg : t.seps[i-253]? with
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
    (fun i _ ih c => bi (Nat.blt i 253)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 255)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 253))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 253)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 255)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 253))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 253 = i - 253 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-253]? <;> rfl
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
  bi (Nat.blt i 309) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 309
  · have g : ¬ i < 309 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 253 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 255 = false := by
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
def c7:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def b0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c0:=0xffff0000ffff0000ffff0000ffff0000
def a0:=0xffffffff00000000ffffffff00000000
def c5:=0xffffffffffffffff0000000000000000
def d3:=oA c7 c8
def k9:=oO c6 c8
def n9:=oD c8 c6
def f2:=oA c6 c7
def j6:=oO c6 c7
def o5:=oD c7 c6
def I8:=oO b0 c8
def I9:=oD c8 b0
def f3:=oA b0 c7
def J1:=oO b0 c7
def J2:=oD c7 b0
def i0:=oA b0 c6
def B9:=oO b0 c6
def C0:=oD c6 b0
def B8:=oA c0 c8
def J0:=oD c0 c8
def q0:=oA c0 c7
def d8:=oO c0 c7
def J3:=oD c0 c7
def k8:=oA c0 c6
def d0:=oO c0 c6
def n8:=oD c0 c6
def x4:=oD c6 c0
def d1:=oA c0 b0
def w9:=oO c0 b0
def u3:=oD c0 b0
def u2:=oD b0 c0
def d7:=oA a0 c8
def o0:=oD a0 c8
def g0:=oA a0 c7
def o6:=oD a0 c7
def h7:=oA a0 c6
def k1:=oO a0 c6
def C2:=oD a0 c6
def C1:=oD c6 a0
def e0:=oA a0 b0
def d5:=oA a0 c0
def g8:=oO a0 c0
def g5:=oD a0 c0
def x5:=oD c0 a0
def e9:=oA c5 c8
def d2:=oA c5 c7
def d6:=oA c5 c6
def y1:=oO c5 c6
def d9:=oA c5 b0
def e4:=oA c5 c0
def q3:=oO c5 c0
def c9:=oA c5 a0
def g6:=oO c5 a0
def f5:=oO d3 c6
def g4:=oO d3 c0
def k6:=oA d3 a0
def f4:=oA d3 c5
def i7:=oA k9 a0
def p5:=oD a0 n9
def i8:=oO f2 c0
def s4:=oO f2 a0
def i6:=oA j6 a0
def p6:=oD a0 o5
def E4:=oO f3 c0
def N4:=oA f3 a0
def j1:=oO f3 a0
def E6:=oA f3 c5
def N1:=oO i0 c0
def N5:=oA i0 a0
def y4:=oO i0 a0
def N8:=oA i0 c5
def M8:=oO B8 c7
def v0:=oO q0 c6
def M9:=oO q0 a0
def v1:=oO q0 f2
def x2:=oO q0 f3
def e3:=oA d8 c5
def n0:=oA d8 J1
def N2:=oO k8 a0
def x3:=oO k8 i0
def e5:=oA d0 b0
def e7:=oA d0 a0
def K0:=oD a0 d0
def d4:=oA d0 c5
def k3:=oA d0 B9
def K1:=oD d0 k8
def q1:=oD b0 n8
def C7:=oA n8 a0
def C4:=oD a0 n8
def I7:=oO x4 C0
def B7:=oD c7 d1
def v2:=oA d1 a0
def i3:=oO d1 a0
def M0:=oD a0 d1
def v3:=oA d1 c5
def s7:=oO d1 d3
def M2:=oD w9 x4
def I6:=oD w9 d1
def u8:=oA u2 a0
def M3:=oD a0 u2
def j2:=oO d7 c6
def i4:=oO d7 c0
def h8:=oA d7 c5
def y2:=oO d7 c5
def O4:=oO d7 i0
def k4:=oO d7 B8
def O5:=oO d7 k8
def n5:=oO d7 d1
def J4:=oO o0 c6
def C3:=oO g0 c6
def N0:=oO g0 c0
def z2:=oA g0 c5
def m8:=oO g0 f2
def P9:=oO g0 d1
def J5:=oO o6 c6
def o8:=oO h7 c0
def J6:=oD c0 h7
def v4:=oA h7 c5
def C8:=oO h7 k8
def R0:=oO h7 d1
def l5:=oA k1 c8
def m6:=oA k1 b0
def x6:=oA k1 c0
def C5:=oD k1 c0
def m9:=oA k1 c5
def N6:=oA k1 B9
def P4:=oA k1 d8
def j0:=oA k1 d0
def J9:=oD k1 n8
def K4:=oA k1 d1
def D7:=oA k1 u2
def J8:=oO C2 n8
def J7:=oO C1 c0
def C6:=oD c0 C1
def u9:=oO e0 c0
def m7:=oA e0 c5
def N7:=oO e0 c5
def w1:=oA e0 d0
def K2:=oD e0 n8
def j7:=oO e0 d1
def y8:=oO d5 c7
def f8:=oD b0 d5
def r5:=oA d5 c5
def E8:=oO d5 d3
def u4:=oA d5 k9
def C9:=oD d5 n9
def u6:=oA d5 j6
def D3:=oD d5 o5
def F3:=oO d5 f3
def j8:=oA g8 c5
def q2:=oD g8 d5
def u5:=oA g5 k9
def D1:=oD g5 n9
def u7:=oA g5 j6
def D5:=oD g5 o5
def s2:=oO e9 c6
def s3:=oO e9 c0
def y9:=oO e9 B8
def l4:=oA e9 d8
def z3:=oO e9 d7
def z6:=oA e9 g0
def S9:=oA e9 g8
def y3:=oO d2 c6
def e8:=oO d2 c0
def g7:=oO d2 a0
def E5:=oO d2 f2
def z0:=oO d2 q0
def Q1:=oO d2 k8
def A3:=oA d2 d0
def i9:=oO d2 d1
def z4:=oO d2 g0
def Q2:=oO d2 h7
def R4:=oA d2 k1
def w0:=oO d2 e0
def q6:=oO d2 d5
def e6:=oO d6 c0
def k2:=oO d6 a0
def P3:=oO d6 q0
def z1:=oO d6 k8
def p9:=oO d6 d1
def z9:=oO d6 d7
def z5:=oO d6 h7
def F8:=oO d6 e0
def s9:=oO d6 d5
def y5:=oA y1 c8
def y6:=oA y1 b0
def N3:=oA y1 c0
def y7:=oA y1 a0
def P5:=oA y1 d8
def k7:=oA y1 d0
def O0:=oA y1 k1
def R6:=oA y1 e0
def N9:=oO d9 c0
def p0:=oO d9 a0
def r6:=oA d9 d8
def j5:=oA d9 d0
def l0:=oO d9 d1
def O6:=oO d9 d7
def R3:=oA d9 k1
def f9:=oO d9 e0
def S7:=oA d9 g8
def s5:=oO e4 c7
def j3:=oO e4 a0
def E9:=oO e4 d3
def F4:=oO e4 f3
def n6:=oO e4 d7
def Q0:=oO e4 g0
def R1:=oO e4 h7
def S4:=oO e4 e0
def f6:=oO e4 d5
def k5:=oA q3 a0
def G1:=oA q3 d7
def A7:=oA q3 e0
def p3:=oA q3 g8
def h9:=oO c9 b0
def F5:=oO c9 f3
def v7:=oA c9 d8
def o9:=oA c9 d0
def p4:=oO c9 d1
def F6:=oO c9 d2
def G3:=oA g6 f3
def T9:=oA g6 i0
def v8:=oA g6 d8
def q8:=oA g6 d0
def E7:=oA f5 a0
def s6:=oA f5 c5
def l7:=oA f5 k1
def A2:=oA f5 y1
def j9:=oA g4 a0
def l6:=oA g4 c5
def q4:=oA g4 g8
def j4:=oA g4 q3
def U1:=oA g4 c9
def U2:=oA g4 g6
def l8:=oO k6 f2
def U5:=oO k6 d1
def U4:=oO k6 d6
def U6:=oO k6 e4
def v5:=oO f4 f2
def n7:=oO f4 B8
def w4:=oO f4 d1
def G6:=oO f4 d5
def r8:=oO i7 c0
def r9:=oD c0 i7
def O7:=oA i7 y1
def D0:=oO p5 c0
def D2:=oD c0 p5
def l9:=oA i8 b0
def O8:=oA i8 a0
def m0:=oA i8 c5
def R2:=oO i8 g0
def R5:=oO i8 d2
def B5:=oA i8 q3
def w5:=oO i8 k6
def H1:=oO i8 f4
def A0:=oA s4 b0
def A1:=oA s4 c5
def H6:=oA s4 d6
def X1:=oA s4 f5
def s0:=oO i6 c0
def s1:=oD c0 i6
def D4:=oO p6 c0
def D6:=oD c0 p6
def O9:=oA E4 a0
def F1:=oA E4 c5
def P7:=oO N4 d1
def S1:=oO N4 d2
def F2:=oA j1 c6
def p8:=oA j1 c5
def w6:=oA j1 d0
def f7:=oO E6 d1
def v9:=oO E6 e0
def Q3:=oA N1 a0
def Q4:=oA N1 c5
def K5:=oO N1 e0
def Q8:=oO N5 d1
def S2:=oO N5 d6
def Q5:=oA y4 c5
def g9:=oO N8 d1
def F7:=oO N8 e0
def P0:=oA v0 c5
def P1:=oA M9 b0
def P2:=oA M9 c5
def P6:=oO e3 c6
def s8:=oO e3 a0
def V2:=oA e3 d7
def V6:=oA e3 k1
def P8:=oA e3 g8
def W3:=oO e3 d6
def Q6:=oA N2 b0
def Q7:=oA N2 c5
def B3:=oA e5 g6
def w2:=oO e7 c7
def A6:=oA e7 B9
def H4:=oO e7 d2
def i5:=oA e7 q3
def q7:=oO d4 a0
def t7:=oO d4 d3
def F9:=oA d4 B9
def G9:=oO d4 d7
def S8:=oA d4 k1
def Q9:=oA d4 g8
def I3:=oO d4 f4
def R7:=oA k3 k1
def S5:=oA k3 y1
def K3:=oD a0 q1
def K8:=oA q1 k1
def L8:=oO q1 d5
def D9:=oD q1 d5
def K6:=oD b0 C7
def K7:=oD B9 C7
def R8:=oO v2 c5
def S3:=oO v2 e4
def U7:=oO v2 k6
def G0:=oA i3 c8
def w3:=oA i3 c5
def r7:=oA i3 g6
def W8:=oO i3 N8
def V4:=oO v3 d7
def T0:=oO v3 e0
def A8:=oO v3 d5
def y0:=oD i3 M3
def z8:=oA j2 c5
def U9:=oA j2 d8
def Y0:=oA j2 d2
def B0:=oA j2 y1
def F0:=oA i4 b0
def n4:=oA i4 c5
def p7:=oA i4 q3
def G8:=oA i4 g6
def U3:=oA i4 e3
def T1:=oO h8 b0
def T6:=oO h8 B8
def V0:=oO h8 d1
def v6:=oO h8 d5
def X8:=oO h8 d4
def V3:=oO h8 v3
def O1:=oA y2 c6
def O2:=oA y2 b0
def O3:=oA y2 c0
def V1:=oA y2 d8
def A9:=oA k4 g6
def T7:=oO N0 d2
def T2:=oA N0 q3
def T4:=oO z2 f2
def k0:=oO z2 d5
def w8:=oO z2 v2
def A5:=oA m8 g6
def T8:=oO o8 d6
def q9:=oA o8 q3
def W9:=oO v4 v2
def T3:=oA l5 y1
def A4:=oA l5 g6
def D8:=oD c0 m6
def G5:=oA m9 f5
def x7:=oD b0 j0
def T5:=oA j0 y1
def t0:=oO j0 e4
def U0:=oO j0 k6
def R9:=oA u9 c5
def G2:=oO m7 d1
def S6:=oO m7 d5
def S0:=oA N7 c8
def G4:=oO y8 e4
def L9:=oO f8 n8
def M1:=oO f8 C7
def U8:=oO E8 e4
def E0:=oD b0 u4
def K9:=oD a0 u4
def L0:=oD b0 C9
def L1:=oD a0 C9
def E1:=oD b0 u6
def L3:=oD a0 u6
def L5:=oD b0 D3
def L6:=oD a0 D3
def L2:=oD a0 D1
def L4:=oD a0 u7
def L7:=oD a0 D5
def V5:=oA s2 d8
def G7:=oA s2 C3
def I0:=oA s2 m8
def t8:=oA s3 N0
def V8:=oO l4 c6
def W2:=oO l4 d7
def H2:=oA z3 d8
def X0:=oA z3 i3
def m5:=oO z6 d5
def Y1:=oO z6 i8
def B6:=oA e8 e5
def q5:=oA g7 c6
def w7:=oA g7 d0
def H8:=oO A3 a0
def W6:=oO A3 g0
def X7:=oO A3 k6
def H5:=oA i9 c8
def W7:=oO R4 e4
def W4:=oA q6 c8
def H0:=oA z9 c7
def X2:=oO s9 k6
def V7:=oA p0 d8
def H7:=oA p0 d0
def B1:=oO r6 a0
def t9:=oO r6 e0
def W5:=oO j5 a0
def r0:=oO j5 e0
def X9:=oO j5 c9
def H3:=oA f9 d8
def B2:=oA h9 d8
def H9:=oA h9 d0
def W0:=oO v7 h7
def I5:=oO o9 d1
def B4:=oO o9 d2
def X5:=oO o9 k6
def X3:=oO U1 d6
def x8:=oA r8 b0
def M4:=oD r8 g0
def E2:=oD r8 u4
def M5:=oD D0 C9
def X4:=oO l9 d3
def I2:=oO m0 z6
def I4:=oO B5 v4
def Y2:=oO B5 z6
def x9:=oA s0 b0
def M6:=oD s0 d7
def E3:=oD s0 u6
def M7:=oD D4 D3
def V9:=oA P6 c8
def X6:=oA P6 j2
def I1:=oO B3 i0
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
([c8,c7,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xfac0c000fac0c000fac0c000fac0c000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x50505050,4,[1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ac000003ac000003ac000003ac00000000000000000000000000000000000003a00c0003a00c0003a00c0003a00c0000000000000000000000000000000000052c0c00052c0c00052c0c00052c0c0000000000000000000000000000000000010c0c00010c0c00010c0c00010c0c000000000000000000000000000000000000a4040000a4040000a4040000a404000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,309]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([u2,c8,c7,c6,b0,c0],0x1000000000000000),
([u3,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,c7,c6,d1,b0,c0],0x1000000000000000),
([c8,c7,c6,b0,c0,w9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([u2,u3,c8,c7,c6],0x10000000000),
([B7,c8,c6,b0,c0],0x10000000000),
([c8,c7,x3,b0,c0],0x10000000000),
([c8,x2,c6,b0,c0],0x10000000000),
([c8,c7,c6,d1,w9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([I6,c8,c7,c6],0x1000000),
([c8,c7,x3,d1],0x1000000),
([c8,x2,c6,d1],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
def b2_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b2_B b0_B b0_L (by decide +kernel)
def b2_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,309]
def b2_P : List Nat := []
noncomputable def b2_D6 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([u2,c8,c7,c6,b0,c0],0x1000000000000000),
([u3,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,c7,c6,d1,b0,c0],0x1000000000000000),
([c8,c7,c6,b0,c0,w9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([u2,u3,c8,c7,c6],0x10000000000),
([I7,c8,c7,b0,c0],0x10000000000),
([B7,c8,c6,b0,c0],0x10000000000),
([c8,c7,x3,b0,c0],0x10000000000),
([c8,x2,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_C5x0:lv true b2_T b2_t 4 b2_D4 b2_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  ))
theorem b2_C6x0:lv true b2_T b2_t 5 b2_D5 b2_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 24 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xffe8f000ffe8f000ffe8f000ffe8f000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0xff0000,4,[0, 1, 2]) := mkSlice (w:=16) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x22222222,4,[2, 3, 4]),(0xff0000,4,[0, 1, 2])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfe800000fe800000fe800000fe80000000000000000000000000000000000001708f0001708f0001708f0001708f000000000000000000000000000000000000160f0000160f0000160f0000160f00000000000000000000000000000000000004830000048300000483000004830000000000000000000000000000000000000281000002810000028100000281000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,309]
def b3_P : List Nat := []
noncomputable def b3_D7 : List StD := ([
([c8,c7,c6,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([J2,c8,c6,b0,c0],0x10000000000),
([J3,c8,c6,b0,c0],0x10000000000),
([I9,c7,c6,b0,c0],0x10000000000),
([J0,c7,c6,b0,c0],0x10000000000),
([c8,q0,c6,b0,c0],0x10000000000),
([B8,c7,c6,b0,c0],0x10000000000),
([c8,c6,b0,J1,c0],0x10000000000),
([c7,c6,b0,I8,c0],0x10000000000),
([C0,c8,c7,c6,b0,c0],0x1000000000000000),
([n8,c8,c7,c6,b0,c0],0x1000000000000000),
([c8,c7,k8,c6,b0,c0],0x1000000000000000),
([c8,c7,c6,b0,B9,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([n8,c8,c7,k8,c6,b0],0x1000000000000000),
([C0,c8,c7,c6,B9,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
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
([c8,c7,c6,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfefef800f0000000fefef800f0000000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,42,43),(1,41,43),(2,24,28),(3,20,28),(4,12,28),(5,11,43)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x5555555555555555,7,[1, 3, 2, 4, 5]) := mkSlice (w:=0) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0x3333333333333333,7,[0, 3, 2, 4, 5]) := mkSlice (w:=0) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0x1010101010101010,4,[3, 4, 5]) := mkSlice (w:=4) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0xff00ff00ff00ff00,8,[0, 1, 4, 2, 5]) := mkSlice (w:=8) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S6 : SliceN true b5_R b5_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S7 : SliceN true b5_R b5_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S8 : SliceN true b5_R b5_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S9 : SliceN true b5_R b5_T (0xf0f0f0f00000000,5,[3, 0, 1, 4]) := mkSlice (w:=32) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0x5555555555555555,7,[1, 3, 2, 4, 5]),(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0x3333333333333333,7,[0, 3, 2, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 3, 4, 5]),(0x1010101010101010,4,[3, 4, 5]),(0xff00ff00ff00ff00,8,[0, 1, 4, 2, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x2020202020202020,4,[3, 4, 5]),(0x4040404040404040,4,[3, 4, 5]),(0xf0f0f0f00000000,5,[3, 0, 1, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,b5_S6,b5_S7,b5_S8,b5_S9,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(4,[]),(9,[(2,0,3)]),(6,[]),(8,[]),(7,[]),(0,[]),(2,[]),(1,[]),(3,[]),(5,[]),(1,[(0,3,4)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(5,[(0,0,4)]),(5,[(3,0,4)]),(5,[(1,1,3)]),(5,[(2,1,3)]),(5,[(0,1,4)]),(5,[(3,1,4)]),(5,[(0,2,3)]),(5,[(1,2,3)]),(5,[(3,2,3)]),(5,[(2,2,3)]),(5,[(0,3,4)]),(5,[(1,3,4)]),(5,[(2,3,4)]),(5,[(3,3,4)]),(0,[(0,3,4)]),(2,[(0,3,4)]),(3,[(0,3,4)]),(5,[(0,2,4)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(5,[(1,2,4)]),(2,[(1,3,4)]),(3,[(1,3,4)]),(5,[(2,2,4)]),(0,[(2,3,4)]),(1,[(2,3,4)]),(2,[(2,3,4)]),(3,[(2,3,4)]),(0,[(3,3,4)]),(1,[(3,3,4)]),(2,[(3,3,4)]),(3,[(3,3,4)]),(5,[(3,2,4)]),(5,[(1,0,3),(1,1,3)]),(5,[(1,0,3),(2,1,3)]),(5,[(1,0,3),(0,1,4)]),(5,[(1,0,3),(3,1,4)]),(5,[(1,0,3),(0,4,5)]),(5,[(1,0,3),(0,2,4)]),(5,[(1,0,3),(3,2,4)]),(5,[(2,0,3),(2,4,5)]),(5,[(2,0,3),(1,1,3)]),(5,[(2,0,3),(2,1,3)]),(5,[(2,0,3),(0,1,4)]),(5,[(2,0,3),(3,1,4)]),(5,[(2,0,3),(0,2,4)]),(5,[(2,0,3),(3,2,4)]),(5,[(0,0,4),(1,3,5)]),(5,[(0,0,4),(1,1,3)]),(5,[(0,0,4),(2,1,3)]),(5,[(0,0,4),(0,1,4)]),(5,[(0,0,4),(3,1,4)]),(5,[(0,0,4),(0,2,4)]),(5,[(0,0,4),(3,2,4)]),(5,[(3,0,4),(1,3,5)]),(5,[(3,0,4),(1,1,3)]),(5,[(3,0,4),(2,1,3)]),(5,[(3,0,4),(0,1,4)]),(5,[(3,0,4),(3,1,4)]),(5,[(3,0,4),(0,2,4)]),(5,[(3,0,4),(3,2,4)]),(5,[(1,1,3),(0,4,5)]),(5,[(1,1,3),(0,2,4)]),(5,[(1,1,3),(3,2,4)]),(5,[(2,1,3),(2,4,5)]),(5,[(2,1,3),(0,2,4)]),(5,[(2,1,3),(3,2,4)]),(5,[(0,1,4),(1,3,5)]),(5,[(0,1,4),(0,2,4)]),(5,[(0,1,4),(3,2,4)]),(5,[(3,1,4),(1,3,5)]),(5,[(3,1,4),(0,2,4)]),(5,[(3,1,4),(3,2,4)]),(5,[(0,2,3),(1,2,3)]),(5,[(1,2,3),(0,4,5)]),(5,[(3,2,3),(2,2,3)]),(5,[(2,2,3),(2,4,5)]),(5,[(2,2,3),(0,3,4)]),(5,[(0,3,4),(1,2,5)]),(5,[(0,3,4),(2,2,5)]),(5,[(1,3,4),(0,2,5)]),(5,[(1,3,4),(3,2,5)]),(5,[(2,3,4),(1,2,5)]),(5,[(2,3,4),(2,2,5)]),(5,[(2,3,4),(3,3,4)]),(5,[(0,2,4),(1,3,5)]),(5,[(0,2,4),(3,3,5)]),(0,[(0,3,4),(2,1,5)]),(1,[(0,3,4),(2,2,5)]),(2,[(0,3,4),(2,1,5)]),(3,[(0,3,4),(2,2,5)]),(5,[(0,2,4),(2,4,5)]),(0,[(0,3,4),(1,3,4)]),(2,[(0,3,4),(1,3,4)]),(5,[(0,2,4),(1,2,4)]),(0,[(1,3,4),(0,2,5)]),(1,[(1,3,4),(0,1,5)]),(5,[(1,2,4),(0,3,5)]),(2,[(1,3,4),(0,2,5)]),(3,[(1,3,4),(0,1,5)]),(5,[(1,2,4),(3,3,5)]),(0,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(2,[(1,3,4),(0,1,5)]),(3,[(1,3,4),(0,2,5)]),(5,[(2,2,4),(2,2,5)]),(5,[(2,2,4),(3,2,4)]),(0,[(2,3,4),(3,3,4)]),(1,[(2,3,4),(3,3,4)]),(2,[(2,3,4),(3,3,4)]),(3,[(2,3,4),(3,3,4)]),(5,[(1,0,3),(0,1,4),(1,3,6)]),(5,[(1,0,3),(0,1,4),(0,4,5)]),(5,[(1,0,3),(0,4,5),(0,2,4)]),(5,[(1,0,3),(0,2,4),(1,3,6)]),(5,[(0,0,4),(1,3,5),(1,1,3)]),(5,[(0,0,4),(1,1,3),(0,4,6)]),(5,[(1,1,3),(0,4,5),(0,2,4)]),(5,[(1,1,3),(0,2,4),(1,3,6)]),(5,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,3,4),(1,3,4),(0,1,6)]),(2,[(0,3,4),(1,3,4),(0,1,6)]),(5,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(2,3,4),(3,3,4),(1,5,6)]),(2,[(2,3,4),(3,3,4),(1,5,6)]),(5,[(2,2,4),(3,2,4),(1,5,6)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,27),(0,26),(28,0),(12,0)],0x100070000000fef010007000000000000000000000000000000000000000000010000000fefef80010000000000000000000000000000000000000000000000fc3ef800f0000000fc3ef800f000000000000000000000000000000000000000f87ef800f0000000f87ef800f0000000000000000000000000000000000000000efef800000000000efef800000000000000000000000000000000000000000006fe0800f000000006fe0800f0000000000000000000000000000000000000000006f800f00000000006f800f00000000000000000000000000000000000000010107800f000000010107800f000000000000000000000000000000000000000040418003000000004041800300000000000000000000000000000000000000002020800100000000202080010000000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,309]
def b5_P : List Nat := [31,42,29,44,101,30,103,43,28,45,46,105,102,104,23,51,12,13,14,15,75,16,17,18,19,108,120,37,126,130,52,76,21,34,127,54,131,78,25,136,53,59,66,73,77,79,82,85,93,94,95,109,110,115,116,119,121,122,20,24,32,33,141,60,67,74,80,83,86,87,88,89,91,92,96,97,111,117,118,123,124,22,26,38,39,125,128,129,132,133,134,135,137,138,139,140,47,48,49,50,55,56,57,58,61,62,63,64,65,68,69,70,71,72,81,84,90,98,99,100,106,107,112,113,114,27,35,36,40,41]
noncomputable def b5_D9 : List StD := ([
([c8,c7,c6,b0,c0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D8 : List StD := ([
([o5,c8,c6,b0,c0,a0],0x1002f02f000000000000),
([o6,c8,c6,b0,c0,a0],0x10039039000000000000),
([n9,c7,c6,b0,c0,a0],0x1002a02a000000000000),
([o0,c7,c6,b0,c0,a0],0x1002c02c000000000000),
([c8,g0,c6,b0,c0,a0],0x10038038000000000000),
([d7,c7,c6,b0,c0,a0],0x1002b02b000000000000),
([c8,c6,j6,b0,c0,a0],0x1002e02e0000002e000000),
([c7,c6,k9,b0,c0,a0],0x1002902900000029000000),
([C1,c8,c7,c6,b0,c0,a0],0x10001ab0000000000000001ab000),
([x5,c8,c7,c6,b0,c0,a0],0x1003c03c0000028928a03c0001ac1ad03c001ac1ad0003c000),
([x4,c8,c7,c6,b0,c0,a0],0x10001aa0000000000000001aa000),
([g5,c8,c7,c6,b0,c0,a0],0x1001b01b0001b041a041a01b041a0218021801b021802180001b0041a0218),
([n8,c8,c7,c6,b0,c0,a0],0x1001f01f0001f0000000000001f000),
([C2,c8,c7,c6,b0,c0,a0],0x10001fe000000000000000000),
([c8,c7,k8,c6,b0,c0,a0],0x10007b0007b0007b000000000000),
([c8,c7,h7,c6,b0,c0,a0],0x10007c0007c0007c000000000000),
([c8,c7,c6,b0,d5,c0,a0],0x100001010100001036036036036036019019019019019019),
([c8,c7,c6,b0,c0,d0,a0],0x1000049049049000000000000000),
([c8,c7,c6,b0,c0,a0,k1],0x100004f004f000000000000000),
([c8,c7,c6,b0,c0,a0,g8],0x100004a004a00000001ff28804a00007d7e07d7e007d7e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([x5,g5,c8,c7,c6,b0],0x1003b003b00797a03b001a81a90797a00000),
([C1,C2,c8,c7,b0,c0],0x101ee00000000000000),
([x4,n8,c8,c7,b0,a0],0x1000000000000000),
([C5,c8,c7,c6,b0,a0],0x10000000000006b000),
([f8,c8,c7,c6,c0,a0],0x10100071e071e071e051d051d051d051d01010071e051d),
([n9,o5,c6,b0,c0,a0],0x10001ce000000000000),
([n9,o6,c6,b0,c0,a0],0x10001d8000000000000),
([J8,c8,c7,b0,c0,a0],0x10001fd000000000000),
([o5,o0,c6,b0,c0,a0],0x10001e8000000000000),
([o6,o0,c6,b0,c0,a0],0x10001ea000000000000),
([c8,c7,q1,c6,c0,a0],0x1000001f0000000000),
([o5,d7,c6,b0,c0,a0],0x10001db000000000000),
([o6,d7,c6,b0,c0,a0],0x10001dd000000000000),
([n9,g0,c6,b0,c0,a0],0x10001cf000000000000),
([o0,g0,c6,b0,c0,a0],0x10001e9000000000000),
([c8,c7,c6,b0,x6,a0],0x10006a000000000000),
([d7,g0,c6,b0,c0,a0],0x10001dc000000000000),
([c8,c7,c6,m6,c0,a0],0x1000000000000000),
([c8,c7,c6,j7,c0,a0],0x10004a0000019e19f019e19f0006e6f06e6f006e6f),
([c8,c7,C8,b0,c0,a0],0x100019d000001fb1fc019d0006c6d06c6d006c6d),
([o5,c6,k9,b0,c0,a0],0x10001ca000000000000),
([n9,c6,j6,b0,c0,a0],0x10001cd000000000000),
([o6,c6,k9,b0,c0,a0],0x10001cc000000000000),
([o0,c6,j6,b0,c0,a0],0x10001df000000000000),
([c8,c6,p6,b0,c0,a0],0x10004e0004e000000000),
([c8,c6,J5,b0,c0,a0],0x10001ec000000000000),
([c7,c6,p5,b0,c0,a0],0x10004c0004c000000000),
([c7,c6,J4,b0,c0,a0],0x10001de000000000000),
([c8,c6,i6,b0,c0,a0],0x10002d0002d0002d000000),
([d7,c6,j6,b0,c0,a0],0x10001da000000000000),
([c8,c6,C3,b0,c0,a0],0x10001eb000000000000),
([c7,c6,i7,b0,c0,a0],0x1000280002800028000000),
([g0,c6,k9,b0,c0,a0],0x10001cb000000000000),
([c7,c6,j2,b0,c0,a0],0x10001d9000000000000),
([c6,k9,j6,b0,c0,a0],0x10001c9000000000000),
([x5,g5,c8,c7,c6,b0,c0],0x103b0001a81a9000797a000003b000000000),
([x4,n8,c8,c7,b0,c0,a0],0x1000198000000000000000198000),
([g5,o5,c8,c6,b0,c0,a0],0x100018b000000000400400002f18b0004),
([g5,o6,c8,c6,b0,c0,a0],0x100018d00000000401a0000003918d000),
([g5,n9,c7,c6,b0,c0,a0],0x1000188000000000200200002a1880002),
([g5,o0,c7,c6,b0,c0,a0],0x100018a0000000020180000002c18a000),
([g5,c8,c7,c6,b0,d5,c0],0x1001c01c0000000000000001c000),
([g5,c8,g0,c6,b0,c0,a0],0x100018c000040400000000003818c000),
([g5,d7,c7,c6,b0,c0,a0],0x1000189000000002020000002b189000),
([g5,c8,c7,c6,b0,c0,a0],0x101c001c00000000000001c001c000),
([C5,c8,c7,c6,b0,c0,a0],0x10006b0000000000000006b000),
([n8,c8,c7,h7,b0,c0,a0],0x1000000199000000000000199000),
([J6,c8,c7,c6,b0,c0,a0],0x1000690006900000000000069000),
([f8,c8,c7,c6,d5,c0,a0],0x100000000071e000051d00010101000),
([c8,c7,c6,C4,b0,c0,a0],0x10000001ed000000000000000),
([g5,c8,c6,j6,b0,c0,a0],0x10005d001a01a0005d04000000002e5d01a00),
([g5,c7,c6,k9,b0,c0,a0],0x1000590018018000590200000000295901800),
([o5,c8,c6,b0,d5,c0,a0],0x100005e05e02f5e000000000003030030),
([o6,c8,c6,b0,d5,c0,a0],0x10000680680396800000000003060000),
([n9,c7,c6,b0,d5,c0,a0],0x100005a05a02a5a0000000000019019000),
([o0,c7,c6,b0,d5,c0,a0],0x100005c05c02c5c000000000000000),
([c8,g0,c6,b0,d5,c0,a0],0x100005f05f0385f00000303000000000),
([d7,c7,c6,b0,d5,c0,a0],0x100005b05b02b5b00000000000190000),
([c8,c7,c6,b0,d5,c0,a0],0x1000078078078000000000000000),
([c8,c7,c6,b0,C6,c0,a0],0x10000019c019c000000000000000),
([c8,c7,c6,b0,x6,c0,a0],0x1000006a06a000000000000000),
([c8,c7,c6,b0,c0,J7,a0],0x10000019b019b000000000000000),
([c8,c7,c6,b0,d5,c0,g8],0x100003a03a03a0000001fa000001f90000),
([c8,c7,k8,b0,c0,d0,a0],0x10000018e018e000000000000000),
([c8,c7,c6,b0,c0,e7,a0],0x1000018f018f0000000000000000),
([c8,c7,c6,b0,c0,o8,a0],0x10000019a019a000000000000000),
([c8,c6,j6,b0,d5,c0,a0],0x10000480480480606060600004803000000),
([c7,c6,k9,b0,d5,c0,a0],0x100003f03f03f000000003f0000000),
([K0,g5,c8,c7,c6,b0,c0,a0],0x10000000000000000000000000000),
([g5,n8,c8,c7,c6,b0,c0,a0],0x10000000000000000001b0000000000),
([g5,c8,c7,c6,J9,b0,c0,a0],0x10000001b0000000000000000000000),
([g5,c8,c7,c6,b0,d5,c0,a0],0x10000001c0000000000000000000000),
([g5,c8,c7,c6,b0,c0,d0,a0],0x10000000000000000000000000000),
([C7,c8,c7,c6,b0,d5,c0,a0],0x10000001f800000000000000000001000),
([n8,c8,c7,c6,b0,d5,c0,a0],0x10000001f00000000000000000001000),
([c8,c7,c6,b0,d5,c0,j0,a0],0x100000000001ef000000000000000000),
([c8,c7,c6,b0,d5,c0,d0,a0],0x1000000000049000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([d7,c6,i6,b0,c0],0x103e003e0000000),
([g0,c6,i7,b0,c0],0x103d003d0000000),
([k9,C3,b0,c0,a0],0x10001ae0000000),
([j2,j6,b0,c0,a0],0x10001b80000000),
([g5,q2,c8,c7,c6,b0],0x100000007f00007f001c801bf0),
([f8,o5,c8,c6,c0,a0],0x10000000007000000),
([f8,o6,c8,c6,c0,a0],0x10000000700000000),
([f8,n9,c7,c6,c0,a0],0x10000000005000000),
([f8,o0,c7,c6,c0,a0],0x10000000500000000),
([q2,c8,c7,c6,b0,c0],0x10580001be0001bd0000058000),
([f8,c8,g0,c6,c0,a0],0x10000700000000000),
([f8,d7,c7,c6,c0,a0],0x10000000500000000),
([D9,c8,c7,c6,c0,a0],0x1000000000000000),
([f8,c8,c7,c6,c0,a0],0x1000000000000000),
([K1,c8,c7,b0,c0,a0],0x10001ba000000000000),
([c8,c7,q1,h7,c0,a0],0x1000000000000000),
([f8,c8,c6,j6,c0,a0],0x1000000700000001e00),
([f8,c7,c6,k9,c0,a0],0x1000000500000001d00),
([c8,c7,c6,j7,d5,c0],0x1003a03a00001bc00001bb0000),
([c8,c6,i6,b0,d5,c0],0x1004d04d0000004d000000),
([c7,c6,i7,b0,d5,c0],0x1004b04b0000004b000000),
([g5,q2,c8,c7,c6,b0,c0],0x1000000000000000000000),
([u8,f8,c8,c7,c6,d5,c0],0x10000000000000000010000),
([f8,g5,c8,c7,c6,d5,c0],0x1000000000000000000000),
([x7,f8,c8,c7,c6,c0,a0],0x1000000000000000000000),
([u8,f8,c8,c7,c6,c0,a0],0x1000000000000000000000),
([f8,g5,c8,c7,c6,c0,a0],0x1000000000000000000000),
([f8,C7,c8,c7,c6,c0,a0],0x1000000000000000000000),
([f8,n8,c8,c7,c6,c0,a0],0x1000000000000000000000),
([g5,c8,c7,K8,c6,c0,a0],0x1000000000000000000000),
([g5,c8,c7,q1,c6,c0,a0],0x1000000000000000000000),
([K3,c8,c7,q1,c6,c0,a0],0x1000000000000000000000),
([f8,c8,c7,c6,K7,c0,a0],0x1000000000000000000000),
([g5,o5,c8,c6,b0,d5,c0],0x1000000000000000000000),
([f8,o5,c8,c6,d5,c0,a0],0x10000000000000000002f000),
([g5,o6,c8,c6,b0,d5,c0],0x1000000000000000000000),
([f8,o6,c8,c6,d5,c0,a0],0x100000000000000000039000),
([c8,c7,K2,q1,c6,c0,a0],0x1000000000000000000000),
([g5,n9,c7,c6,b0,d5,c0],0x1000000000000000000000),
([f8,n9,c7,c6,d5,c0,a0],0x10000000000000000002a000),
([g5,o0,c7,c6,b0,d5,c0],0x1000000000000000000000),
([f8,o0,c7,c6,d5,c0,a0],0x10000000000000000002c000),
([g5,c8,g0,c6,b0,d5,c0],0x1000000000000000000000),
([g5,d7,c7,c6,b0,d5,c0],0x1000000000000000000000),
([g5,c8,c7,c6,b0,d5,c0],0x1000000000000000000000),
([q2,c8,c7,c6,b0,d5,c0],0x100058000000000000000000),
([g5,c8,c7,c6,b0,c0,e7],0x1000000000000000000000),
([D7,c8,c7,c6,m6,c0,a0],0x1000000000000000000000),
([u8,c8,c7,c6,j7,c0,a0],0x1000000000000000000000),
([D8,c8,c7,c6,m6,c0,a0],0x1000000000000000000000),
([f8,c8,g0,c6,d5,c0,a0],0x100000000000000000038000),
([f8,d7,c7,c6,d5,c0,a0],0x10000000000000000002b000),
([f8,c8,c7,c6,d5,c0,a0],0x1000000000000000000000),
([D9,c8,c7,c6,C6,c0,a0],0x1000000000000000000000),
([f8,c8,c7,c6,d5,c0,g8],0x1000000000000000000000),
([f8,c8,c7,c6,c0,j0,a0],0x1000000000000000000000),
([f8,c8,c7,c6,c0,d0,a0],0x1000000000000000000000),
([D5,c8,c6,p6,b0,c0,a0],0x1000000000000000000000),
([D6,c8,c6,p6,b0,c0,a0],0x1000000000000000000000),
([n8,c8,c7,b0,c0,o8,a0],0x1000000000000000000000),
([D1,c7,c6,p5,b0,c0,a0],0x1000000000000000000000),
([D2,c7,c6,p5,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,C4,b0,d5,c0],0x1000000000000000000000),
([g5,c8,c6,j6,b0,d5,c0],0x1000000000000000000000),
([u7,c8,c6,i6,b0,c0,a0],0x1000000000000000000000),
([s1,c8,c6,i6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,q1,c6,d5,c0,a0],0x1000000000000000000000),
([c8,c7,K6,c6,d5,c0,a0],0x1000000000000000000000),
([g5,c7,c6,k9,b0,d5,c0],0x1000000000000000000000),
([u5,c7,c6,i7,b0,c0,a0],0x1000000000000000000000),
([r9,c7,c6,i7,b0,c0,a0],0x1000000000000000000000),
([f8,c8,c6,j6,d5,c0,a0],0x10000000000000000002e000),
([f8,c7,c6,k9,d5,c0,a0],0x100000000000000000029000),
([c8,c6,D3,p6,b0,c0,a0],0x10000000004e000000000000),
([c7,c6,C9,p5,b0,c0,a0],0x10000000004c000000000000),
([c8,c7,c6,K4,m6,c0,a0],0x1000000000000000000000),
([c8,c7,c6,m6,c0,K5,a0],0x104f00000000000000000000),
([c7,c6,u4,i7,b0,c0,a0],0x100000000028000000000000),
([c8,c6,u6,i6,b0,c0,a0],0x10000000002d000000000000),
([c8,c6,p6,b0,c0,D4,a0],0x1000000000000000000000),
([c7,c6,p5,b0,c0,D0,a0],0x1000000000000000000000),
([c8,c6,i6,b0,c0,s0,a0],0x1000002d0000000000000000),
([c7,c6,i7,b0,c0,r8,a0],0x100000280000000000000000),
([c8,j6,b0,d5,c0,j0,a0],0x100000000001b900000000000),
([c7,k9,b0,d5,c0,j0,a0],0x100000000001af00000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([y0,g5,q2,c8,c7,c6],0x1000000000000000),
([y0,q2,c8,c7,c6,c0],0x1000000000000000),
([f8,q2,c8,c7,c6,c0],0x1000000000000000),
([D7,D8,c8,c7,c6,a0],0x1000000000000000),
([u7,s1,c8,c6,b0,a0],0x1000000000000000),
([D5,D6,c8,c6,b0,a0],0x1000000000000000),
([u5,r9,c7,c6,b0,a0],0x1000000000000000),
([D1,D2,c7,c6,b0,a0],0x1000000000000000),
([x7,f8,c8,j6,c0,a0],0x1000000000000000),
([x7,f8,c7,k9,c0,a0],0x1000000000000000),
([u8,c8,c7,c6,j7,d5],0x1000000000000000),
([M0,c8,c7,c6,m6,c0],0x1000000000000000),
([y0,c8,c7,c6,d5,c0],0x1000000000000000),
([f8,c8,c7,c6,M2,a0],0x1000000000000000),
([f8,c8,c7,c6,u9,a0],0x1000000000000000),
([M1,c8,c7,c6,c0,a0],0x1000000000000000),
([L9,c8,c7,c6,c0,a0],0x1000000000000000),
([L6,c8,c6,p6,b0,c0],0x1000000000000000),
([L5,c8,c6,p6,c0,a0],0x1000000000000000),
([L1,c7,c6,p5,b0,c0],0x1000000000000000),
([u7,d7,c6,i6,b0,c0],0x1000000000000000),
([s1,c8,c6,i6,b0,d5],0x1000000000000000),
([s1,d7,c6,i6,b0,c0],0x1000000000000000),
([L3,c8,c6,i6,b0,c0],0x1000000000000000),
([L0,c7,c6,p5,c0,a0],0x1000000000000000),
([c8,c7,q1,c6,u9,a0],0x1000000000000000),
([u5,g0,c6,i7,b0,c0],0x1000000000000000),
([r9,c7,c6,i7,b0,d5],0x1000000000000000),
([r9,g0,c6,i7,b0,c0],0x1000000000000000),
([K9,c7,c6,i7,b0,c0],0x1000000000000000),
([f8,c8,c6,i6,d5,c0],0x1000000000000000),
([E1,c8,c6,i6,c0,a0],0x1000000000000000),
([f8,c7,c6,i7,d5,c0],0x1000000000000000),
([E0,c7,c6,i7,c0,a0],0x1000000000000000),
([f8,c8,j6,c0,j0,a0],0x1000000000000000),
([f8,c7,k9,c0,j0,a0],0x1000000000000000),
([c8,c7,c6,j7,c0,M3],0x1000000000000000),
([c8,c7,c6,c0,L8,a0],0x1000000000000000),
([g0,c6,u4,i7,b0,c0],0x1000003d0000000000),
([d7,c6,u6,i6,b0,c0],0x1000003e0000000000),
([c8,c6,p6,b0,c0,L7],0x1000000000000000),
([c8,c6,D3,b0,D4,a0],0x1000000000000000),
([c7,c6,p5,b0,c0,L2],0x1000000000000000),
([c7,c6,C9,b0,D0,a0],0x1000000000000000),
([c8,c6,i6,b0,c0,L4],0x1000000000000000),
([c8,c6,i6,b0,d5,s0],0x1000000000000000),
([d7,c6,i6,b0,c0,s0],0x1003e0000000000000),
([c8,c6,i6,x9,c0,a0],0x1000000000000000),
([c8,c6,u6,b0,s0,a0],0x1000000000000000),
([c7,c6,i7,b0,d5,r8],0x1000000000000000),
([g0,c6,i7,b0,c0,r8],0x1003d0000000000000),
([c7,c6,i7,x8,c0,a0],0x1000000000000000),
([c7,c6,u4,b0,r8,a0],0x1000000000000000),
([c8,i6,b0,d5,c0,j0],0x1000000000000000),
([c7,i7,b0,d5,c0,j0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([u7,s1,d7,c6,b0],0x10000000000),
([u5,r9,g0,c6,b0],0x10000000000),
([E1,d7,c6,i6,c0],0x10000000000),
([E0,g0,c6,i7,c0],0x10000000000),
([E3,c8,c6,b0,a0],0x10000000000),
([M7,c8,c6,b0,a0],0x10000000000),
([E2,c7,c6,b0,a0],0x10000000000),
([M5,c7,c6,b0,a0],0x10000000000),
([M4,c6,i7,b0,c0],0x10000000000),
([M6,c6,i6,b0,c0],0x10000000000),
([c8,c6,i6,x9,d5],0x10000000000),
([d7,c6,i6,x9,c0],0x10000000000),
([d7,c6,u6,b0,s0],0x10000000000),
([c7,c6,i7,x8,d5],0x10000000000),
([g0,c6,i7,x8,c0],0x10000000000),
([g0,c6,u4,b0,r8],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([E3,d7,c6,b0],0x1000000),
([E2,g0,c6,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D2 : List StD := []
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := by intro s h; cases h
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
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  · exact b5_C5x2
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
theorem b5_C6x1:lv true b5_T b5_t 5 b5_D5 b5_D6 1:=lF (by decide +kernel)
theorem b5_C6x2:lv true b5_T b5_t 5 b5_D5 b5_D6 2:=lF (by decide +kernel)
theorem b5_C6x3:lv true b5_T b5_t 5 b5_D5 b5_D6 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  · exact b5_C6x1
  · exact b5_C6x2
  · exact b5_C6x3
  ))
theorem b5_C7x0:lv true b5_T b5_t 6 b5_D6 b5_D7 0:=lF (by decide +kernel)
theorem b5_C7x1:lv true b5_T b5_t 6 b5_D6 b5_D7 1:=lF (by decide +kernel)
theorem b5_C7x2:lv true b5_T b5_t 6 b5_D6 b5_D7 2:=lF (by decide +kernel)
theorem b5_C7x3:lv true b5_T b5_t 6 b5_D6 b5_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  · exact b5_C7x1
  · exact b5_C7x2
  · exact b5_C7x3
  ))
theorem b5_C8x0:lv true b5_T b5_t 7 b5_D7 b5_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 24 b5_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  ))
theorem b5_C9x0:lv true b5_T b5_t 8 b5_D8 b5_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I9 : LevelN true b5_T 9 b5_D9 := levelStep b5_B b5_W b5_I8 (chunks 24 b5_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C9x0
  ))
theorem b5_L : LowN true b5_R b5_T 10 := lowSearch b5_B b5_I9 (by decide +kernel)
def b6_T : Nat := 0xfffff8f8ff00c000ff00000000000000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b6_E : List (Nat × Nat × Nat) := [(0,98,99),(1,76,78),(2,74,78),(3,48,56),(4,40,56),(5,24,56),(6,14,78)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 4, 3, 5, 6]) := mkSlice (w:=1) b6_B b5_B b5_L (by decide +kernel)
def b6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 4, 3, 5, 6])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xfff8f8ff00c00000000000000000000000000000000000000000000000000000ff38f80000c000ff0000000000000000000000000000000000000000000000070700f83f000000ff000000000000000000000000000000000000000000000000070000ff00c000ff0000000000000000000000000000000000000000000000000070700f00c0000f0000000000000000000000000000000000000000000000000018180300c00003000000000000000000000000000000000000000000000000000808010040000100000000000000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D10 : List StD := ([
([c8,c7,c6,b0,c0,a0,c5],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
([c8,c7,c6,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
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
def b8_T : Nat := 0xfefefc00f0000000fefefc00f0000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,48,49),(1,40,42),(2,24,28),(3,20,28),(4,12,28),(5,10,42)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN false b8_R b8_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b8_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b8_S1 : SliceN false b8_R b8_T (0x3333333333333333,7,[0, 3, 2, 4, 5]) := mkSlice (w:=0) b8_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b8_S2 : SliceN false b8_R b8_T (0x1010101010101010,4,[3, 4, 5]) := mkSlice (w:=4) b8_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b8_S3 : SliceN false b8_R b8_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b8_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b8_S4 : SliceN false b8_R b8_T (0x5500550055005500,4,[1, 4, 2, 5]) := mkSlice (w:=8) b8_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b8_S5 : SliceN false b8_R b8_T (0x5555000055550000,4,[1, 3, 2, 5]) := mkSlice (w:=16) b8_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b8_S6 : SliceN false b8_R b8_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b8_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b8_S7 : SliceN false b8_R b8_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) b8_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b8_S8 : SliceN false b8_R b8_T (0x3333000033330000,4,[0, 3, 2, 5]) := mkSlice (w:=16) b8_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b8_S9 : SliceN false b8_R b8_T (0xf0f0f0f00000000,4,[0, 3, 1, 4]) := mkSlice (w:=32) b8_B b7_B (lower_down b7_L) (by decide +kernel)
def b8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0x3333333333333333,7,[0, 3, 2, 4, 5]),(0x1010101010101010,4,[3, 4, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x5500550055005500,4,[1, 4, 2, 5]),(0x5555000055550000,4,[1, 3, 2, 5]),(0x4040404040404040,4,[3, 4, 5]),(0x3300330033003300,5,[0, 4, 5, 2]),(0x3333000033330000,4,[0, 3, 2, 5]),(0xf0f0f0f00000000,4,[0, 3, 1, 4])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN false b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(9,[]),(7,[]),(5,[]),(0,[]),(8,[]),(1,[]),(4,[]),(6,[]),(0,[(0,1,2)]),(1,[(0,3,4)]),(3,[])]
def b8_t : Tabs := (b8_C.map (mkCut false b8_Z),[],[(44,27,41,28,15,42),(52,27,56,28,23,49),(50,41,56,42,39,49)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,15)],0x80fe8400f000000080fe8400f0000000000000000000000000000000000000000efefc00000000000efefc00000000000000000000000000000000000000000002fe0c00f000000002fe0c00f0000000000000000000000000000000000000000002fc00f00000000002fc00f00000000000000000000000000000000000000010103c00f000000010103c00f00000000000000000000000000000000000000004040c003000000004040c00300000000000000000000000000000000000000002020400100000000202040010000000))
theorem b8_W : TabsP false b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [0,1,255,2,3,4,5,6,256,257,7,8,309]
def b8_P : List Nat := [11,9,10]
noncomputable def b8_D8 : List StD := ([
([c8,c7,c6,b0,c0,a0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D7 : List StD := ([
([B8,c7,c6,b0,c0,a0],0x1000000000000000),
([d7,c7,c6,b0,c0,a0],0x1000000000000000),
([c8,c6,j6,b0,c0,a0],0x1000000000000000),
([c8,c7,i0,c6,b0,c0,a0],0x10000000000000000000200),
([c8,c7,k8,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,h7,c6,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,d1,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,e0,b0,c0,a0],0x1000000000000000000000),
([c8,c7,c6,b0,d5,c0,a0],0x10000000000030000000000),
([c8,c7,c6,b0,c0,a0,g8],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D6 : List StD := ([
([M8,c6,b0,c0,a0],0x10000000000),
([c8,c7,c6,j7,c0,a0],0x1000000000000000),
([c8,c7,C8,b0,c0,a0],0x1000000000000000),
([c8,i0,j6,b0,c0,a0],0x1000000000000000),
([c8,k8,j6,b0,c0,a0],0x1000000000000000),
([c8,c6,i6,b0,c0,a0],0x10000000000000010),
([c8,c6,j6,b0,d5,c0,a0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D5 : List StD := ([
([c8,c6,i6,b0,d5,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D4 : List StD := []
theorem b8_I4 : LevelN false b8_T 4 b8_D4 := by intro s h; cases h
theorem b8_C5x0:lv false b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN false b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_C6x0:lv false b8_T b8_t 5 b8_D5 b8_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN false b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 24 b8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  ))
theorem b8_C7x0:lv false b8_T b8_t 6 b8_D6 b8_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN false b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 24 b8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  ))
theorem b8_C8x0:lv false b8_T b8_t 7 b8_D7 b8_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN false b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 24 b8_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  ))
theorem b8_L : LowN false b8_R b8_T 9 := lowSearch b8_B b8_I8 (by decide +kernel)
def b9_T : Nat := 0xfefef800fefef800fefef800fefef800
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN false b9_R b9_T (0x55555555,4,[1, 3, 2, 4]) := mkSlice (w:=0) b9_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b9_S1 : SliceN false b9_R b9_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b9_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b9_S2 : SliceN false b9_R b9_T (0xf0f0f0f,5,[3, 0, 1, 4]) := mkSlice (w:=0) b9_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b9_S3 : SliceN false b9_R b9_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b9_B b0_B (lower_down b0_L) (by decide +kernel)
def b9_Z : List SliceD := [(0x55555555,4,[1, 3, 2, 4]),(0x33333333,4,[0, 3, 2, 4]),(0xf0f0f0f,5,[3, 0, 1, 4]),(0xf000f00,4,[0, 1, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN false b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def b9_t : Tabs := (b9_C.map (mkCut false b9_Z),[],[(20,9,24,12,7,17),(17,10,24,11,7,18)],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x6fe000006fe000006fe000006fe0000000000000000000000000000000000000006f8000006f8000006f8000006f800000000000000000000000000000000001010780010107800101078001010780000000000000000000000000000000000040418000404180004041800040418000000000000000000000000000000000002020800020208000202080002020800))
theorem b9_W : TabsP false b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0,1,255,2,3,256]
noncomputable def b9_D6 : List StD := ([
([c8,c7,c6,b0,c0],0x10201010560201034020103)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D5 : List StD := []
theorem b9_I5 : LevelN false b9_T 5 b9_D5 := by intro s h; cases h
theorem b9_C6x0:lv false b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN false b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN false b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b10_R : List Nat := [0, 1, 2, 3]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D4 : List StD := ([
([c8,c7,c6,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
theorem b10_C4x0:lv true b10_T b10_t 3 b10_D3 b10_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 24 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_L : LowN true b10_R b10_T 5 := lowSearch b10_B b10_I4 (by decide +kernel)
def b11_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) b11_B b4_B b4_L (by decide +kernel)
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
([c8,c7,c6,b0,c0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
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
def b12_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b4_B b4_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa00000000000000000000000000000000000005f20c0005f20c0005f20c0005f20c0000000000000000000000000000000000005a0c00005a0c00005a0c00005a0c000000000000000000000000000000000000120c0000120c0000120c0000120c0000000000000000000000000000000000000a0400000a0400000a0400000a04000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D5 : List StD := ([
([c8,c7,c6,b0,c0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv true b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_L : LowN true b12_R b12_T 6 := lowSearch b12_B b12_I5 (by decide +kernel)
def b13_T : Nat := 0xfffff8f8ff00c000ff00000000000000
def b13_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b13_E : List (Nat × Nat × Nat) := [(0,98,99),(1,76,78),(2,74,78),(3,48,56),(4,40,56),(5,24,56),(6,14,78)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN false b13_R b13_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 4, 3, 5, 6]) := mkSlice (w:=1) b13_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b13_S1 : SliceN false b13_R b13_T (0x11111111111111111111111111111111,7,[2, 3, 4, 5, 6]) := mkSlice (w:=0) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S2 : SliceN false b13_R b13_T (0xcccccccccccccccccccccccccccccccc,9,[0, 2, 4, 3, 5, 6]) := mkSlice (w:=2) b13_B b8_B b8_L (by decide +kernel)
theorem b13_S3 : SliceN false b13_R b13_T (0x50505050505050505050505050505050,7,[1, 4, 3, 5, 6]) := mkSlice (w:=4) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S4 : SliceN false b13_R b13_T (0x1010000010100000101000001010000,4,[3, 5, 6]) := mkSlice (w:=16) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S5 : SliceN false b13_R b13_T (0x22222222222222222222222222222222,7,[2, 3, 4, 5, 6]) := mkSlice (w:=1) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S6 : SliceN false b13_R b13_T (0x88888888888888888888888888888888,7,[2, 4, 3, 5, 6]) := mkSlice (w:=3) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S7 : SliceN false b13_R b13_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 3, 4, 5, 6]) := mkSlice (w:=1) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S8 : SliceN false b13_R b13_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 4, 3, 5, 6]) := mkSlice (w:=5) b13_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b13_S9 : SliceN false b13_R b13_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,8,[1, 2, 5, 4, 6]) := mkSlice (w:=9) b13_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b13_S10 : SliceN false b13_R b13_T (0x2020000020200000202000002020000,4,[3, 5, 6]) := mkSlice (w:=17) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S11 : SliceN false b13_R b13_T (0x11111111000000001111111100000000,4,[2, 3, 4, 6]) := mkSlice (w:=32) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S12 : SliceN false b13_R b13_T (0xaaaaaaaaaaaaaaaa0000000000000000,7,[1, 2, 4, 3, 5]) := mkSlice (w:=65) b13_B b9_B b9_L (by decide +kernel)
theorem b13_S13 : SliceN false b13_R b13_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 5, 6]) := mkSlice (w:=2) b13_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b13_S14 : SliceN false b13_R b13_T (0x40404040404040404040404040404040,5,[4, 3, 5, 6]) := mkSlice (w:=6) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S15 : SliceN false b13_R b13_T (0x11001100110011001100110011001100,5,[2, 5, 6, 4]) := mkSlice (w:=8) b13_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b13_S16 : SliceN false b13_R b13_T (0x4040000040400000404000004040000,4,[3, 5, 6]) := mkSlice (w:=18) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S17 : SliceN false b13_R b13_T (0x11111111111111110000000000000000,4,[2, 3, 4, 5]) := mkSlice (w:=64) b13_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b13_S18 : SliceN false b13_R b13_T (0x50005000500050005000500050005000,5,[1, 4, 5, 6]) := mkSlice (w:=12) b13_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b13_S19 : SliceN false b13_R b13_T (0x10100000101000001010000010100000,4,[3, 5, 6]) := mkSlice (w:=20) b13_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b13_S20 : SliceN false b13_R b13_T (0xff00ff00ff00ff000000000000000000,6,[0, 1, 5, 2, 4]) := mkSlice (w:=72) b13_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b13_S21 : SliceN false b13_R b13_T (0xffff0000ffff0000000000000000,6,[0, 3, 1, 2, 5]) := mkSlice (w:=64) b13_B b12_B (lower_down b12_L) (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 2, 4, 3, 5, 6]),(0x11111111111111111111111111111111,7,[2, 3, 4, 5, 6]),(0xcccccccccccccccccccccccccccccccc,9,[0, 2, 4, 3, 5, 6]),(0x50505050505050505050505050505050,7,[1, 4, 3, 5, 6]),(0x1010000010100000101000001010000,4,[3, 5, 6]),(0x22222222222222222222222222222222,7,[2, 3, 4, 5, 6]),(0x88888888888888888888888888888888,7,[2, 4, 3, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,7,[1, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 4, 3, 5, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,8,[1, 2, 5, 4, 6]),(0x2020000020200000202000002020000,4,[3, 5, 6]),(0x11111111000000001111111100000000,4,[2, 3, 4, 6]),(0xaaaaaaaaaaaaaaaa0000000000000000,7,[1, 2, 4, 3, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 5, 6]),(0x40404040404040404040404040404040,5,[4, 3, 5, 6]),(0x11001100110011001100110011001100,5,[2, 5, 6, 4]),(0x4040000040400000404000004040000,4,[3, 5, 6]),(0x11111111111111110000000000000000,4,[2, 3, 4, 5]),(0x50005000500050005000500050005000,5,[1, 4, 5, 6]),(0x10100000101000001010000010100000,4,[3, 5, 6]),(0xff00ff00ff00ff000000000000000000,6,[0, 1, 5, 2, 4]),(0xffff0000ffff0000000000000000,6,[0, 3, 1, 2, 5])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,b13_S5,b13_S6,b13_S7,b13_S8,b13_S9,b13_S10,b13_S11,b13_S12,b13_S13,b13_S14,b13_S15,b13_S16,b13_S17,b13_S18,b13_S19,b13_S20,b13_S21,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(21,[]),(3,[]),(1,[]),(12,[]),(11,[]),(18,[]),(21,[(0,0,4)]),(0,[]),(2,[]),(9,[]),(6,[]),(13,[]),(2,[(0,0,4)]),(2,[(0,0,5)]),(5,[]),(15,[]),(19,[]),(0,[(1,0,2)]),(9,[(1,0,3)]),(0,[(0,0,5)]),(9,[(0,0,4)]),(7,[]),(9,[(0,1,3)]),(0,[(1,1,2)]),(2,[(1,1,2)]),(9,[(1,1,3)]),(9,[(0,1,2)]),(8,[]),(0,[(0,1,5)]),(9,[(0,1,4)]),(2,[(0,2,3)]),(2,[(0,3,4)]),(2,[(0,3,5)]),(20,[]),(0,[(0,2,4)]),(2,[(0,2,4)]),(9,[(0,2,3)]),(0,[(1,2,4)]),(16,[]),(9,[(1,2,3)]),(0,[(0,2,5)]),(2,[(0,2,5)]),(9,[(0,3,4)]),(0,[(0,4,5)]),(2,[(0,4,5)]),(9,[(0,2,4)]),(2,[(1,4,5)]),(6,[(0,0,4)]),(6,[(0,1,2)]),(6,[(0,1,3)]),(6,[(0,1,4)]),(6,[(0,3,4)]),(3,[(0,3,4)]),(13,[(0,3,4)]),(3,[(1,3,4)]),(2,[(0,0,4),(0,3,4)]),(2,[(0,0,4),(0,3,5)]),(2,[(0,0,4),(0,4,5)]),(1,[(0,3,4)]),(2,[(0,0,4),(1,4,5)]),(9,[(1,3,4)]),(12,[(1,0,2)]),(12,[(0,1,4)]),(2,[(0,0,5),(0,3,5)]),(2,[(0,0,5),(0,4,5)]),(14,[]),(10,[]),(17,[]),(2,[(1,3,4)]),(9,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(9,[(1,0,3),(1,1,3)]),(0,[(1,0,2),(0,1,5)]),(9,[(1,0,3),(0,1,4)]),(13,[(0,1,3)]),(13,[(0,1,4)]),(0,[(1,0,2),(0,2,4)]),(0,[(1,0,2),(0,2,5)]),(0,[(1,0,2),(0,5,6)]),(9,[(1,0,3),(0,4,5)]),(0,[(1,0,2),(0,4,5)]),(13,[(1,3,4)]),(12,[(1,0,1)]),(9,[(0,0,4),(1,3,5)]),(0,[(0,0,5),(1,2,6)]),(0,[(0,0,5),(1,1,2)]),(9,[(0,0,4),(1,1,3)]),(9,[(0,0,4),(0,1,2)]),(0,[(0,0,5),(0,2,4)]),(21,[(0,1,3)]),(0,[(1,1,2),(0,2,4)]),(0,[(1,1,2),(0,2,5)]),(0,[(1,1,2),(0,5,6)]),(0,[(1,1,2),(0,4,5)]),(12,[(1,1,2)]),(2,[(1,1,2),(0,2,3)]),(2,[(1,1,2),(0,3,5)]),(2,[(1,1,2),(0,2,4)]),(2,[(1,1,2),(0,5,6)]),(9,[(1,1,3),(0,4,5)]),(2,[(1,1,2),(0,4,5)]),(9,[(0,1,2),(1,3,5)]),(8,[(0,1,2)]),(12,[(1,1,4)]),(8,[(0,1,3)]),(8,[(0,1,4)]),(0,[(0,1,5),(1,2,6)]),(0,[(0,1,5),(0,2,4)]),(9,[(0,1,4),(1,3,5)]),(2,[(0,2,3),(1,1,6)]),(2,[(0,2,3),(0,4,6)]),(2,[(0,2,3),(1,4,6)]),(2,[(0,2,3),(0,3,5)]),(2,[(0,2,3),(0,2,4)]),(2,[(0,2,3),(0,2,5)]),(9,[(1,2,4)]),(2,[(0,3,5),(0,4,5)]),(0,[(0,2,4),(1,0,6)]),(9,[(0,2,3),(1,0,5)]),(0,[(0,2,4),(1,1,6)]),(2,[(0,2,4),(1,1,6)]),(0,[(0,2,4),(0,5,6)]),(0,[(0,2,4),(0,2,5)]),(2,[(0,2,4),(0,4,5)]),(0,[(0,2,4),(0,4,5)]),(0,[(1,2,4),(0,5,6)]),(0,[(0,2,5),(1,0,6)]),(9,[(0,3,4),(1,0,5)]),(0,[(0,2,5),(1,1,6)]),(2,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(1,4,6)]),(2,[(0,2,5),(1,4,6)]),(9,[(0,3,4),(1,2,5)]),(2,[(0,4,5),(0,0,6)]),(2,[(0,4,5),(1,3,6)]),(2,[(1,4,5),(0,3,6)]),(2,[(1,4,5),(0,2,6)]),(6,[(0,2,3)]),(6,[(0,2,4)]),(6,[(1,3,4)]),(2,[(0,0,4),(1,1,6)]),(6,[(1,0,1)]),(2,[(1,1,2),(0,3,4)]),(2,[(1,1,2),(1,4,5)]),(2,[(0,2,4),(0,2,5)]),(3,[(1,3,4),(0,2,5)]),(3,[(1,3,4),(0,1,5)]),(18,[(1,0,1)]),(2,[(0,0,4),(1,4,5),(0,3,7)]),(2,[(0,0,4),(1,4,5),(0,2,7)]),(5,[(0,3,4)]),(14,[(0,0,1)]),(9,[(1,0,2),(1,1,3)]),(2,[(1,3,4),(0,2,3)]),(2,[(1,3,4),(0,5,6)]),(9,[(1,0,2),(0,4,5)]),(0,[(1,0,2),(1,1,2),(0,2,4)]),(0,[(1,0,2),(1,1,2),(0,5,6)]),(0,[(1,0,2),(1,1,2),(0,5,7)]),(0,[(1,0,2),(0,1,5),(1,2,7)]),(9,[(1,0,3),(0,1,4),(1,3,6)]),(0,[(1,0,2),(0,1,5),(0,5,6)]),(9,[(1,0,3),(0,1,4),(0,4,5)]),(0,[(1,0,2),(0,5,6),(0,4,7)]),(0,[(1,0,2),(0,5,6),(1,4,7)]),(0,[(1,0,2),(0,5,6),(0,4,5)]),(13,[(0,3,4),(1,1,5)]),(13,[(1,3,4),(0,1,5)]),(13,[(1,3,4),(0,2,5)]),(15,[(1,0,3)]),(15,[(0,0,2)]),(12,[(1,0,4)]),(2,[(1,4,5),(0,4,5)]),(2,[(0,2,3),(1,5,6)]),(2,[(0,2,4),(1,5,6)]),(9,[(0,0,4),(1,3,5),(1,1,3)]),(0,[(0,0,5),(1,2,6),(1,1,2)]),(18,[(0,0,3)]),(0,[(0,0,5),(1,1,2),(0,5,7)]),(9,[(0,0,4),(1,1,3),(0,4,6)]),(0,[(0,0,5),(0,2,4),(1,6,7)]),(7,[(0,3,4)]),(9,[(1,1,3),(1,0,3)]),(8,[(0,3,4)]),(0,[(1,1,2),(0,5,6),(0,4,5)]),(2,[(1,1,2),(0,2,3),(0,3,5)]),(2,[(1,1,2),(0,2,3),(0,5,6)]),(8,[(0,2,3)]),(8,[(0,2,4)]),(8,[(1,3,4)]),(8,[(1,0,3)]),(0,[(1,1,2),(0,5,6),(1,4,7)]),(0,[(1,1,2),(0,5,6),(0,4,7)]),(2,[(1,1,2),(0,5,6),(0,4,5)]),(2,[(1,1,2),(0,4,5),(1,3,7)]),(12,[(0,1,4),(1,2,5)]),(0,[(0,1,5),(0,2,4),(1,6,7)]),(9,[(1,2,4),(0,3,5)]),(2,[(0,4,5),(0,0,6),(1,2,7)]),(9,[(1,0,3),(1,0,2)]),(6,[(0,1,2),(1,0,5)]),(6,[(0,1,2),(0,2,4)]),(6,[(1,3,4),(0,2,5)]),(6,[(1,3,4),(0,1,5)]),(2,[(0,0,4),(1,1,6),(0,3,4)]),(2,[(0,0,4),(1,1,6),(0,3,5)]),(2,[(0,0,4),(1,1,6),(0,4,5)]),(2,[(0,0,4),(1,1,6),(1,4,5)]),(6,[(1,0,1),(0,1,2)]),(6,[(1,0,1),(0,4,5)]),(2,[(1,1,2),(1,4,5),(0,3,7)]),(2,[(1,1,2),(1,4,5),(0,2,7)]),(2,[(1,1,2),(1,4,5),(0,6,7)]),(6,[(0,0,4),(1,1,5)]),(6,[(0,1,4),(1,0,5)]),(2,[(0,4,5),(0,0,6),(1,1,7)]),(2,[(1,4,5),(0,2,6),(1,1,7)]),(9,[(0,1,4),(1,2,5)]),(2,[(1,3,4),(1,1,2),(0,2,3)]),(0,[(1,0,2),(1,1,2),(0,5,6),(0,5,7)]),(12,[(1,0,2),(1,1,2)]),(0,[(1,0,2),(0,1,5),(0,5,6),(0,4,8)]),(0,[(1,0,2),(0,1,5),(0,5,6),(1,4,8)]),(0,[(1,0,2),(0,5,6),(1,4,7),(0,4,5)]),(2,[(0,4,5),(0,0,6),(1,3,6)]),(2,[(1,1,2),(0,2,3),(1,5,7)]),(18,[(0,0,3),(1,1,4)]),(15,[(0,0,1)]),(9,[(0,0,4),(1,1,3),(1,3,5)]),(0,[(0,0,5),(1,1,2),(0,5,7),(0,4,8)]),(0,[(0,0,5),(1,1,2),(0,5,7),(1,4,8)]),(12,[(1,0,4),(0,1,5)]),(18,[(1,0,2)]),(8,[(1,3,4),(0,2,5)]),(8,[(1,3,4),(0,1,5)]),(0,[(1,1,2),(0,5,6),(1,4,7),(0,3,8)]),(0,[(1,1,2),(0,5,6),(1,4,7),(0,4,5)]),(15,[(1,0,3),(0,2,4)]),(2,[(1,1,2),(0,4,5),(1,3,7),(0,6,8)]),(12,[(1,1,2),(0,3,5)]),(6,[(1,2,3),(0,1,2)]),(2,[(0,0,4),(1,1,6),(1,4,5),(0,3,8)]),(2,[(0,0,4),(1,1,6),(1,4,5),(0,2,8)]),(2,[(1,3,4),(1,1,2),(0,2,3),(0,6,7)]),(9,[(1,0,3),(0,1,4),(1,3,6),(0,4,5)]),(2,[(0,4,5),(0,0,6),(1,2,7),(1,3,6)]),(9,[(0,0,4),(1,1,3),(1,3,5),(0,4,6)]),(0,[(0,0,5),(1,1,2),(0,5,7),(1,4,8),(0,3,9)]),(12,[(1,0,4),(0,1,5),(1,2,6)]),(6,[(1,0,1),(0,2,5)]),(0,[(1,1,2),(0,5,6),(1,4,7),(0,3,8),(0,4,5)]),(6,[(1,0,1),(0,4,5),(1,1,6),(0,2,7)])]
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(100,106),(99,31)],[(100,75,105,78,77,99),(78,105,77,99,75,100),(88,47,105,56,31,78),(112,47,105,56,55,99),(78,55,87,56,31,99),(56,75,47,88,31,99),(99,77,105,78,75,100),(78,55,87,56,47,99),(99,31,87,56,47,78),(88,47,77,56,31,78),(56,77,47,88,31,100),(112,75,105,88,87,99),(88,47,75,56,31,78),(88,55,87,56,31,99),(99,31,75,56,47,78),(78,105,106,100,77,99),(88,47,106,56,31,78),(112,47,106,56,55,99),(100,31,77,56,47,78),(112,77,105,88,87,100),(100,75,105,78,87,99),(112,47,105,56,55,100),(56,87,55,78,31,99),(99,77,105,78,87,100),(56,87,55,78,31,100),(78,55,87,56,47,100),(78,105,75,100,47,99),(88,105,77,56,31,100),(78,55,87,56,106,100),(56,75,106,88,31,99),(88,47,75,56,31,100),(88,47,77,56,31,100),(78,105,77,99,75,112),(88,47,75,56,31,99),(100,31,77,56,55,78),(56,106,47,88,31,99),(88,106,75,56,31,99),(88,106,77,99,75,78),(99,77,106,88,87,100),(112,77,105,78,87,100),(100,47,105,78,77,99),(78,55,77,99,87,56),(78,105,77,99,47,100),(56,105,55,88,31,112),(56,106,55,78,31,100),(99,47,105,78,75,100),(78,105,75,100,31,99),(100,75,106,78,87,99),(88,106,77,56,31,78),(100,31,105,56,47,78),(78,55,106,56,47,99),(78,105,77,99,31,100),(88,106,87,78,77,112),(56,105,31,99,106,100)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,31),(50,0),(28,0),(17,0),(0,12),(0,45),(0,44),(0,47),(49,0),(9,0),(0,13),(0,6),(0,52),(0,24),(18,0),(0,9),(0,57)],0xfe01f8f8ff00c000fe0000000000000000000000000000000000000000000000000e0800fe00c000ff00000000000000000000000000000000000000000000000000040300033c000000000000000000000000000000000000000000000000000700f838ff00c000ff0000000000000000000000000000000000000000000000fff008f8ff00c000ff00000000000000000000000000000000000000000000000001c0c03f00c0003f000000000000000000000000000000000000000000000000e0e018e700c000ff000000000000000000000000000000000000000000000000000106008001fe00000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000009fff8078ff00c000ff0000000000000000000000000000000000000000000000f3fff008ff00c000ff0000000000000000000000000000000000000000000000e7ffe018ff00c000ff000000000000000000000000000000000000000000000000707008f300c000ff00000000000000000000000000000000000000000000000000060100013e000000000000000000000000000000000000000000000000000000040000f000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000807f98f88000c000ff000000000000000000000000000000000000000000000000fff8f8ff00c00000000000000000000000000000000000000000000000000000ff38f80000c000ff0000000000000000000000000000000000000000000000070700f83f000000ff000000000000000000000000000000000000000000000000070000ff00c000ff0000000000000000000000000000000000000000000000000070700f00c0000f0000000000000000000000000000000000000000000000000018180300c00003000000000000000000000000000000000000000000000000000808010040000100000000000000))
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,255,2,256,257,3,4,258,5,6,7,309]
def b13_P : List Nat := [261,17,264,259,66,90,39,270,262,12,53,10,265,260,16,68,54,9,67,275,59,267,263,22,34,266,277,11,55,45,147,104,28,25,268,26,146,278,30,96,21,99,19,100,180,109,284,274,106,46,103,282,31,152,24,42,269,272,273,13,32,49,105,14,33,36,15,178,83,48,93,47,137,40,299,279,75,283,63,72,87,184,240,8,286,135,18,95,37,136,276,148,35,281,76,130,43,306,38,303,294,62,142,172,179,110,182,167,199,134,101,44,176,52,82,121,132,185,298,210,168,227,191,194,65,183,79,98,116,171,50,51,291,187,196,124,84,150,190,58,120,80,287,29,302,214,301,229,285,290,292,288,60,297,159,112,117,94,27,107,129,41,247,295,253,169,141,280,293,296,193,220,57,97,113,114,151,177,102,197,71,86,236,161,289,308,149,186,166,192,163,235,81,56,118,160,61,271,85,244,219,153,154,300,230,304,234,170,70,127,162,133,131,249,209,225,232,248,251,204,140,156,216,221,224,231,305,233,237,307,64,143,111,115,155,157,158,74,164,165,88,188,189,69,73,23,91,92,108,126,20,252,241,242,243,245,246,254,250,200,201,202,203,205,206,207,208,211,212,213,215,217,218,222,223,226,228,238,239,138,139,144,145,173,174,175,181,195,198,77,78,89,119,122,123,125,128]
noncomputable def b13_D11 : List StD := ([
([c8,c7,c6,b0,c0,a0,c5],0x100001c01c01c00001c02a02a02a02a02a01ac01ac01ac01ac01ac01ac)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D10 : List StD := ([
([d3,c7,c6,b0,c0,a0,c5],0x100001c01c01c01a01a01a01a02a02a02a02a003c03c03c01c00),
([d7,c7,c6,b0,c0,a0,c5],0x100001c01c01c000007c07c07c01c000001c00),
([c8,c7,d6,b0,c0,a0,c5],0x1000004f04f00380380384f001a01a04f01a002a802a802a802a802a8),
([c8,d2,c6,b0,c0,a0,c5],0x1000005905900005900005900003fb003fb0),
([e9,c7,c6,b0,c0,a0,c5],0x1000001c01c000000188018801c0000000),
([c8,c7,b0,c0,d0,a0,c5],0x100000004c04c004c04a04a004a04a06f06f06f06f06f06f),
([c8,c6,b0,c0,d8,a0,c5],0x1002a02a00005b05b02a05b01a01a02a01a01a5b01af01af02a01af01af01af),
([c8,f2,c7,c6,b0,c0,a0,c5],0x100001f01f001a01a000002a002a00001c0000018b001a001ac),
([c8,f3,c7,c6,b0,c0,a0,c5],0x100001c01c01c0202001c0002a02a02a00000000018b0018b00),
([c8,q0,c7,c6,b0,c0,a0,c5],0x1000001f0002001f0002a0000001c0000018b0018b001ac),
([c8,g0,c7,c6,b0,c0,a0,c5],0x100001f01f00202001f002a02a0000001c0000018b0018b00),
([c8,d2,c7,c6,b0,c0,a0,c5],0x1000001f0002001f002a02a02a02a00001c0000018b0018b00),
([c8,c7,i0,c6,b0,c0,a0,c5],0x100001c01c01c01a01a001c01a01a01a0001a01a01a0002a01c01c01c001c01c01a),
([c8,c7,k8,c6,b0,c0,a0,c5],0x1000003ee003800003803800381c0001a01a01a002a38003803803801a01ac1a01a),
([c8,c7,h7,c6,b0,c0,a0,c5],0x100002bf02bf00380003803800380381c001a01a01a01a03802a3803803803803803801ac3801a),
([c8,c7,d6,c6,b0,c0,a0,c5],0x1000004f000380380384f00380380381c0001a01a01a01a02a0002a800382a801ac3801a),
([c8,c7,c6,d1,b0,c0,a0,c5],0x100001c01c01c000000001c038006d06d01c02a6d06d01c01c01c01c01c01c01c),
([c8,c7,c6,e0,b0,c0,a0,c5],0x100001c01c01c000000001c03807d07d07d01c07d07d01c01c01c01c01c01c01c),
([c8,c7,c6,d9,b0,c0,a0,c5],0x1000001c01c0039039000001c0383900189018901c01890189001c01c01c01c01c01c),
([c8,c7,c6,b0,d5,c0,a0,c5],0x1000000001b901b901b900003801b90018a018a02a18a018a018a01bd01bd01bd01bd01bd01bd01bd),
([c8,c7,c6,b0,e4,c0,a0,c5],0x1000000001c901c901c900003801c9007807802a78078078002ca02ca02ca02ca02ca02ca),
([c8,c7,c6,b0,c0,d0,a0,c5],0x100000000000000001a01a00000001ac06f006f0),
([c8,c7,c6,b0,c0,c9,a0,c5],0x1000000006a01c6a06a00038006a003e03e03e03e03e001e801e801e801e801e801e8),
([c8,c7,c6,b0,c0,a0,k1,c5],0x10000200200000000001a2001a202020000049000),
([c8,c7,c6,b0,c0,a0,g8,c5],0x1000000019a01c019a002038020020702a07007001cb001cb01cb01cb01cb0),
([c8,c7,c6,b0,c0,a0,c5,y1],0x100000020000000000001a201a0200000000),
([c8,c7,c6,b0,c0,a0,c5,q3],0x1000000000390038002002000700700000000),
([c8,c7,c6,b0,c0,a0,c5,g6],0x1000000000390390380000390001980198019801980000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D9 : List StD := ([
([d3,f2,c6,b0,c0,a0,c5],0x100000003803800000000000001ac),
([d3,f3,c6,b0,c0,a0,c5],0x100001c01c01c000000000000000),
([k6,c7,c6,b0,c0,a0,c5],0x10000000000007c07c00000000),
([d3,c7,d6,b0,c0,a0,c5],0x1000004f0001a004f001a01a018e0380018e004f01a0),
([f4,d2,c6,b0,c0,a0,c5],0x100000590002005900000000000),
([d3,d2,c6,b0,c0,a0,c5],0x100000590002005900000000000),
([f4,c7,c6,b0,c0,a0,c5],0x1000000000000188018800000000),
([c8,c7,c6,e5,c0,a0,c5],0x1000000000005050000004904900),
([d7,c7,d6,b0,c0,a0,c5],0x1000004f000004f007004f000004f00),
([d7,d2,c6,b0,c0,a0,c5],0x100000590002005900000000000),
([h8,c7,c6,b0,c0,a0,c5],0x101e800000000000000000000),
([c8,m8,c6,b0,c0,a0,c5],0x100000000000000000018b000),
([l5,c7,c6,b0,c0,a0,c5],0x100000000000000000049000),
([k4,c7,c6,b0,c0,a0,c5],0x10000000000000000001cb000),
([c8,d2,d6,b0,c0,a0,c5],0x1000003900000390000390000000),
([e9,c7,d6,b0,c0,a0,c5],0x1000004f000004f007004f0000000),
([e9,d2,c6,b0,c0,a0,c5],0x100000590002005900000000000),
([c8,E5,c6,b0,c0,a0,c5],0x1000000000000000000000),
([y5,c7,c6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,c6,b0,c0,k5,c5],0x1000003900020020070070000000),
([c8,c7,c6,l0,c0,a0,c5],0x1000003900020020070070000000),
([c8,c7,z1,b0,c0,a0,c5],0x10000039000380038001a01a01a00000001a),
([c8,z0,c6,b0,c0,a0,c5],0x1000001f0002001f00000000000),
([y9,c7,c6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,c6,b0,f6,a0,c5],0x1000003903900003900199019901990199000000),
([c8,c7,c6,f9,c0,a0,c5],0x10000039039000039001ba01ba01ba01ba000000),
([c8,c7,z5,b0,c0,a0,c5],0x10000039000380038001a01a01a00000001a),
([c8,z4,c6,b0,c0,a0,c5],0x1000001f0002001f00000000000),
([z3,c7,c6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,v0,b0,c0,a0,c5],0x100000000000004a0000018b000),
([d3,c7,b0,c0,d0,a0,c5],0x1000000000004a04a004a0000000),
([c8,c7,d1,b0,d0,a0,c5],0x100004c04c000000058004c058004c04c004c058),
([c8,c7,b0,k3,c0,a0,c5],0x1000200004c04c000201da201da004c00049000),
([c8,c7,e5,c0,d0,a0,c5],0x1000000000005050000000490490),
([c8,c7,b0,c0,j0,a0,c5],0x1000002000000201ec2001ec02000029d00),
([d7,c7,b0,c0,d0,a0,c5],0x100000000000707000000000),
([c8,c7,b0,c0,d4,a0,c5],0x1000000005c05c05c005a05a05a05a0018f018f018f018f018f),
([c8,c7,b0,c0,k7,a0,c5],0x1000002000000201c82001c80200002c900),
([c8,d2,b0,c0,d0,a0,c5],0x1000000001a900000001a9002ee02ee02ee02ee0),
([e9,c7,b0,c0,d0,a0,c5],0x10000000000007000000000),
([c8,c7,b0,c0,e6,a0,c5],0x1000000005e00001a001a05e002c802c802c802c80),
([c7,c6,f5,b0,c0,a0,c5],0x1000000000001a0001a003c03c03c001ac0),
([c7,c6,j2,b0,c0,a0,c5],0x1000000001ac000000007070000),
([c7,c6,s2,b0,c0,a0,c5],0x10000000000000000070000),
([d7,c6,b0,c0,d8,a0,c5],0x1007c07c00005b05b07c002020005b0007c005b0),
([c8,c6,b0,c0,e3,a0,c5],0x10000000029e029e029e01a01a01a001a29e01ff01ff01ff01ff01ff03c1a1ff),
([c8,d6,b0,c0,d8,a0,c5],0x1001a01a000003de01a0001a001a01a003ed01a03ed018e01a),
([e9,c6,b0,c0,d8,a0,c5],0x1001880188000005b018800020005b001ce0188005b0),
([c8,c6,b0,c0,e8,a0,c5],0x1002a000000299000020002990038f0038f038f038f),
([c7,c6,b0,c0,g4,a0,c5],0x1003c03c00005b05b03c00000003c03c01af01af03c0),
([c7,c6,b0,c0,i4,a0,c5],0x10001cb000019a019a0000000070700019a0),
([c7,c6,b0,c0,s3,a0,c5],0x10000000038d000000000700070),
([c8,b0,c0,d8,d0,a0,c5],0x100004a04a00000001a8004a0002ed02ed04a02ed02ed),
([c8,f3,c7,c6,d1,c0,a0,c5],0x10000000000200006d000006d0000001c000),
([c8,f3,c7,d6,b0,c0,a0,c5],0x1000000000000004f00000000000000),
([c8,q0,c7,d6,b0,c0,a0,c5],0x1000000000000000007004f000000000),
([c8,g0,c7,d6,b0,c0,a0,c5],0x1000028000000001a00000004f000000000),
([c8,d2,c7,d6,b0,c0,a0,c5],0x10000000000001a001a000004f000000000),
([c8,c7,i0,c6,d1,c0,a0,c5],0x1060006060000000000000070000001c000),
([d7,c7,i0,c6,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,i0,c6,b0,c0,a0,c5],0x1039000590590000059000000000000000000),
([e9,c7,i0,c6,b0,c0,a0,c5],0x1039000000000000000000000000000),
([d7,c7,k8,c6,b0,c0,a0,c5],0x100000000000020000000007c0000000),
([c8,d2,k8,c6,b0,c0,a0,c5],0x10000000000002005900000000000000),
([e9,c7,k8,c6,b0,c0,a0,c5],0x100000000000020000000001880000000),
([d7,c7,h7,c6,b0,c0,a0,c5],0x10000000000000000000007c0000001ac0),
([c8,d2,h7,c6,b0,c0,a0,c5],0x1019f0001e03a3e90000000005900000000000000),
([e9,c7,h7,c6,b0,c0,a0,c5],0x1019f0001e000000000000000001880000000),
([d7,c7,d6,c6,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,d6,c6,b0,c0,a0,c5],0x1000001000003900005900000000000000),
([e9,c7,d6,c6,b0,c0,a0,c5],0x100000100000000000000000000000),
([c8,f2,c7,b0,c0,d0,a0,c5],0x103190000001d030000000005000000000006f),
([c8,f3,c7,b0,c0,d0,a0,c5],0x1030000000004c000000000000000000),
([c8,q0,c7,b0,c0,d0,a0,c5],0x1000000000000000007000000000006f),
([c8,v1,c7,b0,c0,d0,a0,c5],0x103190000001d030000000005000000000006f),
([c8,g0,c7,b0,c0,d0,a0,c5],0x103190000001d0300004a0000000000000000),
([c8,d2,c7,b0,c0,d0,a0,c5],0x10000000000004a0004a0000000000000),
([c8,d2,c6,y3,b0,c0,a0,c5],0x1018d0001e01f3a00020059000000000000000000),
([d3,c7,c6,d1,b0,c0,a0,c5],0x1000001c0000000000006d06d01c06d0007e07e003c00),
([d3,c7,c6,e0,b0,c0,a0,c5],0x1000001c0000000000007d07d01c07d0000003c00),
([d3,c7,c6,d9,b0,c0,a0,c5],0x100000000000000000189018901c02a0000003c00),
([c8,c7,c6,d1,b0,d5,a0,c5],0x1000001b900001c00018001b90002e800002e80000001b90),
([c8,c7,c6,v2,b0,c0,a0,c5],0x1000001b900000003a18001b9000683d90002a03a0000001b90),
([d7,c7,c6,d1,b0,c0,a0,c5],0x1000001c00000000000070007c7000001c000),
([c8,c7,c6,d1,b0,e4,a0,c5],0x1000001c900000002f001c90007b3da00002f0000001c90),
([c8,c7,c6,d1,d9,c0,a0,c5],0x1000000000000180010002df00002df0000001c0),
([c8,c7,c6,v3,b0,c0,a0,c5],0x1000000000000000000002a00000001c90),
([c8,c7,d6,d1,b0,c0,a0,c5],0x1000004f0000000180000070001a00000004f0),
([c8,d2,c6,d1,b0,c0,a0,c5],0x10000059000000020002002c0000000000590),
([e9,c7,c6,d1,b0,c0,a0,c5],0x1000001c000000000000700018800000000),
([c8,c7,c6,e5,b0,c0,a0,c5],0x1030101000000000000000000000490000),
([c8,c7,c6,d9,b0,c0,c9,a0],0x100006a06a003906a000003000002bd0000006a0006a0),
([d7,c7,c6,e0,b0,c0,a0,c5],0x1000001c000000000001f0038a007c000001c01ac00),
([c8,c7,c6,e0,b0,c0,c9,c5],0x100006a06a0001c0001001000000000006a0006a0),
([c8,c7,c6,e0,d9,c0,a0,c5],0x100000000000001000000000001c0001c0),
([c8,c7,c6,m7,b0,c0,a0,c5],0x10000000000000400000002a00006a0006a0),
([c8,c7,d6,e0,b0,c0,a0,c5],0x1000004f000000001000000018e00004f0004f0),
([c8,d2,c6,e0,b0,c0,a0,c5],0x10000059000000103a1801059021001f3a00003a00059000590),
([e9,c7,c6,e0,b0,c0,a0,c5],0x1000001c000000100000000018800000000),
([c8,c7,c6,m6,b0,c0,a0,c5],0x100101000001c0000000020019d000000490000),
([d7,c7,c6,d9,b0,c0,a0,c5],0x100000000000000001f002dd007c00000000),
([c8,c7,c6,j7,b0,c0,a0,c5],0x10000019a00019a0000000000002a000019a00019a0),
([c8,c7,d6,d9,b0,c0,a0,c5],0x1000000003900000104f04f0000018e00000000),
([c8,d2,c6,d9,b0,c0,a0,c5],0x1000000003900001e1d01059039001f3a005902a01e0000000),
([e9,c7,c6,d9,b0,c0,a0,c5],0x1000000003900001e00039001f3cf00018801f0000000),
([c8,c7,c6,y6,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,l0,b0,c0,a0,c5],0x10000038d00039000020038d00070038d02a00000000),
([c8,c7,c6,f9,b0,c0,a0,c5],0x10000028902890028900000102890000028902a00000000),
([c8,c7,c6,d1,b0,d0,a0,c5],0x1030000000000000000700070000004c04c0),
([d3,c7,c6,b0,d5,c0,a0,c5],0x1000000000000200200018a018a018a000028b003c000),
([d3,c7,c6,b0,e4,c0,a0,c5],0x10000040000000200200078078078000028c003c000),
([d3,c7,c6,b0,c0,c9,a0,c5],0x10000000001c00290001b003e03e03e03e000003c01ea000),
([d3,c7,c6,b0,c0,a0,g8,c5],0x1000000000000000002a070000000000),
([d3,c7,c6,b0,c0,a0,c5,q3],0x1000000000001a000000070000000000),
([d3,c7,c6,b0,c0,a0,c5,g6],0x1000000000001a0003d00001980198000000000),
([c8,c7,i0,b0,c0,d0,a0,c5],0x1031000000000000000000000000006f0),
([d7,c7,c6,b0,d5,c0,a0,c5],0x100000000000020020007007c70000001bd000),
([c8,c7,c6,b0,d5,c0,c9,c5],0x10000000000001800010029800002980000004d80),
([c8,c7,c6,b0,d5,e4,a0,c5],0x100000000000040001004000040000004cf0),
([c8,c7,c6,b0,r5,c0,a0,c5],0x100000000001c0000000002a000000004ce0),
([c8,c7,d6,b0,d5,c0,a0,c5],0x100000000004f004b000007001a000000003f90),
([c8,d2,c6,b0,d5,c0,a0,c5],0x10000000000590020020002c00000000004cc0),
([e9,c7,c6,b0,d5,c0,a0,c5],0x1000000000000200000700188000000000),
([c8,c7,c6,b0,x6,c0,a0,c5],0x100000380000000000005002a000000000),
([d7,c7,c6,b0,e4,c0,a0,c5],0x100000000000020020007007c7000000000),
([c8,c7,d6,b0,e4,c0,a0,c5],0x100000000004f0018000007001a000000000),
([c8,d2,c6,b0,e4,c0,a0,c5],0x10000000000590020020002c002a000000000),
([e9,c7,c6,b0,e4,c0,a0,c5],0x1000000000000200000700188000000000),
([c8,c7,c6,b0,N3,c0,a0,c5],0x10000020000000000005002a000000000),
([c8,c7,c6,b0,f6,c0,a0,c5],0x10000000003900040001004019902a0040000000),
([d7,c7,c6,b0,c0,i4,a0,c5],0x10001ac0000000000000000000000019a00),
([c8,c7,c6,b0,c0,i8,a0,c5],0x10190000001f01f00000000002a0004a0000000),
([c8,c7,c6,b0,c0,E4,a0,c5],0x102e000000002a0000000002a005b00000000),
([c8,c7,c6,b0,c0,N0,a0,c5],0x1038e19002a00001f7a01f38e000000000702a0000000000),
([c8,d2,c6,b0,c0,e8,a0,c5],0x1002a00000000000000000029900000000),
([c8,c7,c6,b0,c0,e8,a0,c5],0x1002a000000000000000702a00700000000),
([c8,c7,k8,b0,c0,d0,a0,c5],0x100000000000020000000004a0000006f0),
([c8,c7,c6,b0,c0,N1,a0,c5],0x1031000000000000000000000000000),
([c8,c7,c6,b0,c0,e7,a0,c5],0x101901900404040000000000002a00000049049000),
([c8,c7,h7,b0,c0,d0,a0,c5],0x103190000000300000000000004a0000006f0),
([c8,c7,c6,b0,c0,o8,a0,c5],0x10190000002eb02eb00000000002a0000000000),
([c8,c7,c6,b0,c0,d4,a0,c5],0x10003b4e0000101010000000050500000018f018f0018f0),
([c8,c7,d6,b0,c0,e6,a0,c5],0x1000000010100000005e00001a000000002c80),
([c8,c7,d6,b0,c0,d0,a0,c5],0x1000000010100000000000000000006f0),
([c8,d2,c6,b0,c0,d0,a0,c5],0x100000001010000200020000000000002ee0),
([c8,c7,c6,b0,c0,e6,a0,c5],0x1000000010100002000200001a000000002c80),
([c8,c7,c6,b0,c0,u9,a0,c5],0x10001c00000019a0000000000000000000),
([c8,c7,c6,b0,c0,N9,a0,c5],0x1001c00000000000000000000000000),
([h8,c7,c6,b0,c0,c9,a0,c5],0x1000000000000001b002d001de01de000000000),
([d7,c7,c6,b0,c0,c9,a0,c5],0x10000000001c000001b002d007c029c0001e8001e80000),
([c8,c7,d6,b0,c0,c9,a0,c5],0x10000000004f0002918029180029002902902900290000000),
([c8,d2,c6,b0,c0,c9,a0,c5],0x10000000005900018021800002d02d2a002d02d0000000),
([e9,c7,c6,b0,c0,c9,a0,c5],0x10000000001c000001b000018801fd00001e801e80000),
([c8,c7,c6,b0,c0,y7,a0,c5],0x10000000000000000002a029000000000),
([c8,c7,c6,b0,c0,k5,a0,c5],0x10000000039000020200007070000000000),
([c8,c7,c6,b0,c0,a0,s4,c5],0x1050004050400002f038038005000001a0038000018b0018b0),
([c8,c7,c6,b0,c0,a0,j1,c5],0x101e0007904b04b002a003a9003800000003ec003ec000018b0018b0),
([c8,c7,c6,b0,c0,a0,M9,c5],0x1000000000007000700000700000018b0018b0),
([c8,d2,c6,b0,c0,a0,g7,c5],0x102a3a0002c02c02c03a0593a03a02c02020001f000000000018b0018b0),
([c8,c7,c6,b0,c0,a0,g7,c5],0x101980001901901900002c0038000000019800198000018b0018b0),
([c8,c7,c6,b0,c0,a0,y4,c5],0x1000018004b000003803800000001a00000038000),
([c8,c7,c6,b0,c0,a0,N2,c5],0x10000000000038000200202a001a00020202038003801a),
([c8,c7,c6,b0,c0,a0,m9,c5],0x1001801838018021d01801d01d0180180000004820292029202020000049000),
([c8,c7,d6,b0,c0,a0,k2,c5],0x1018018001804b04b04804f0018000000018e001a00000038003801a),
([c8,c7,d6,b0,c0,a0,k1,c5],0x100180018004b00001800002000001a0000003800380),
([c8,d2,c6,b0,c0,a0,k1,c5],0x102018002020201d0201802050002050020020200202020202b0202),
([c8,c7,c6,b0,c0,a0,k2,c5],0x101800019019019000018038038000002a001a00000038003801a),
([c8,c7,c6,b0,c0,a0,i3,c5],0x10000019a00019a019a0000040002a002bc00000019a0019a0),
([c8,c7,c6,b0,c0,a0,p0,c5],0x10289039000390028903900039038390010039039000003903900289002890),
([d7,c7,c6,b0,c0,a0,g8,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,c5,y2],0x1001ac00000000000000000000000000),
([d7,c7,c6,b0,c0,a0,c5,q3],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,c5,g6],0x1000000000000003d000002b9000000000),
([k4,c7,c6,b0,c0,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,j8,c5],0x1000000000000202000070700000003fa003fa0),
([c8,c7,d6,b0,c0,a0,g8,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,a0,g8,c5],0x10000000000000000000000000000),
([e9,c7,c6,b0,c0,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,p3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,j3,c5],0x10000000003ac0000040002a001ed0000003ad003ad0),
([c8,c7,c6,c0,c9,a0,h9,c5],0x106a03906a000006a00006a0003006a001ae1f01ae0006a001c06a06a0),
([c8,c7,d1,b0,k3,c0,a0,c5],0x10000004c004c00000000021da002020500004c00490),
([c8,c7,d1,b0,c0,d0,a0,c5],0x1000000004c000000000580058004a0004c04c006f0),
([c8,c7,e5,b0,c0,d0,a0,c5],0x10310001010000000004c005050000000049006f0),
([c8,c7,e0,b0,c0,d0,a0,c5],0x100103000004c004c00000003030004a0004c04c006f0),
([c8,c7,d9,b0,c0,d0,a0,c5],0x1001000000004c000100001d2de01d0004a0004c04c006f0),
([c8,c7,b0,d5,c0,j0,a0,c5],0x1000400000000001000021ec02005000029d0029d00),
([c8,c7,b0,d5,c0,d0,a0,c5],0x100040000000000100002880028804a00003ef006f00),
([c8,c7,b0,e4,c0,k7,a0,c5],0x1000400000000001000021c80200500002c9002c900),
([c8,c7,b0,e4,c0,d0,a0,c5],0x1000400000000001000070004a00003f8006f00),
([c8,c7,b0,c0,e7,d0,a0,c5],0x103190001900040400400300300505004a50000004904900),
([c8,c7,b0,c0,d4,d0,a0,c5],0x1000003b4e00000010100100050050000018f018f018f00),
([c8,c7,b0,c0,d0,c9,a0,c5],0x10000030300000004c03000301df30301df030006f02be02be002be),
([c8,c7,b0,c0,d0,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,b0,c0,d0,a0,c5,q3],0x10000000000000000000000000000),
([c8,c7,b0,c0,d0,a0,c5,g6],0x1000000190000000010000190190000001b8000),
([c8,c6,d1,b0,n0,c0,a0,c5],0x1000006d0005b006d00000002f006d070500006d003c05b),
([c8,c6,d1,b0,c0,d8,a0,c5],0x10006d000005b06d000000002000050006d05b001af05b),
([c8,c6,e0,b0,c0,d8,a0,c5],0x10007d000005b07d00007d00019d02e07d0105b0510007d05b001af05b),
([c8,c6,d9,b0,c0,d8,a0,c5],0x100018900000018900001890001bf01bf1801890105b051bf00018905b001af05b),
([c8,c6,b0,d5,c0,y8,a0,c5],0x100018a0000000000004cd004018a0050700018a0038b0038b),
([c8,c6,b0,d5,c0,d8,a0,c5],0x100018a000000000018a005b0020005000018a001af004ca),
([c8,c6,b0,e4,c0,s5,a0,c5],0x1000780000000000004d90040780050700078003aa003aa),
([c8,c6,b0,e4,c0,d8,a0,c5],0x100078000000000078005b0020005000078001af004cb),
([c8,c6,b0,c0,d8,d0,a0,c5],0x100000000000101000005000050001af00002ed),
([c8,c6,b0,c0,d8,c9,a0,c5],0x100003e03e03e00000005b03e002902e02e503e00290001af03e038900389),
([c8,c6,b0,c0,d8,a0,k1,c5],0x10502e19001a0501a02050200180502e01a0201a0000501a05050501a0202b01a),
([c8,c6,b0,c0,d8,a0,g8,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,d8,a0,c5,y1],0x100001a001a000000001a00001a000000501a0001ce),
([c8,c6,b0,c0,d8,a0,c5,q3],0x100000000000000001a000000000000),
([c8,c6,b0,c0,d8,a0,c5,g6],0x100001980019800000000198001a00190198001eb00001980001ce),
([c8,f2,c7,c6,d1,b0,c0,a0,c5],0x1002f0001f002803a00000002000006d06d002f00052f000000018b2b0001c),
([c8,f2,c7,c6,e0,b0,c0,a0,c5],0x1000000028003a000030001f007d0007d00000500000000001c),
([c8,f2,c7,c6,d9,b0,c0,a0,c5],0x100001f0000000001d0001f001890001890000050001f0000000),
([c8,N4,c7,c6,e0,b0,c0,a0,c5],0x1000000000000000000007d0000000000000000),
([c8,E6,c7,c6,d9,b0,c0,a0,c5],0x1000000000000000000001890000000000000000),
([c8,g0,c7,c6,d1,b0,c0,a0,c5],0x1007b0001f002806800000002006d0006d000001c07b00000002b000),
([c8,d2,c7,c6,d1,b0,c0,a0,c5],0x10000000000000002006d0002a0002c0000000000000),
([c8,q0,c7,c6,e0,b0,c0,a0,c5],0x100000000000000000000000000700000000001c),
([c8,q0,c7,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000070000000000),
([c8,g0,c7,c6,e0,b0,c0,a0,c5],0x10000000280068000030001f007d002a000038e01c02a0000000000),
([c8,d2,c7,c6,e0,b0,c0,a0,c5],0x10000000000000005007d1f0002a07d1f0000000001f000000),
([c8,g0,c7,c6,d9,b0,c0,a0,c5],0x100001f0000000001d0001f0018900001f007a00390001f0000000),
([c8,d2,c7,c6,d9,b0,c0,a0,c5],0x101bb00000000000000001891f0002a01891f001f001c02a00001f000000),
([c8,f2,c7,c6,b0,d5,c0,a0,c5],0x100400280000003a000020000018a0018a004005400000002b00001bd),
([c8,f2,c7,c6,b0,e4,c0,a0,c5],0x100040000002f00000200000780078004005400000002b0000),
([c8,f2,c7,c6,b0,c0,c9,a0,c5],0x1028000000001f00290003002d0003e003e02d005000000000000),
([c8,f2,c7,c6,b0,c0,a0,c5,g6],0x10002804000000000019000001980019800001900000000000),
([c8,f3,c7,c6,b0,d5,c0,a0,c5],0x1000000000000002000002a00004b00000000018b0000),
([c8,f3,c7,c6,b0,e4,c0,a0,c5],0x1000000000000002000002a00007900000000018b0000),
([c8,g0,c7,c6,b0,d5,c0,a0,c5],0x10040028000000680000200018a0018a00000018a00000002b0000),
([c8,d2,c7,c6,b0,d5,c0,a0,c5],0x100000000000000200018a002a0000190000000000000),
([c8,g0,c7,c6,b0,e4,c0,a0,c5],0x100040000007b000002000780078000000400000002b0000),
([c8,d2,c7,c6,b0,e4,c0,a0,c5],0x100000000000000200078002a000019002a00000000000),
([c8,f3,c7,c6,b0,c0,c9,a0,c5],0x10000000001c000003002d0003e0002d0002e00000000000),
([c8,f3,c7,c6,b0,c0,a0,c5,g6],0x1000000000000000000000000000000000000),
([c8,q0,c7,c6,b0,c0,c9,a0,c5],0x10000000001f0000000000000007000000000000),
([c8,z2,c7,c6,b0,c0,c9,a0,c5],0x1028000000001f000003002d003e03e00000006a0000000000),
([c8,g0,c7,c6,b0,c0,c9,a0,c5],0x1028000000001f000003002d03e02a03e00000038e00000000000),
([c8,d2,c7,c6,b0,c0,c9,a0,c5],0x100000001bb00590000500002d3e03e2d03e02d02d3e002d03e002d02d0002d02d00002d02d),
([c8,g0,c7,c6,b0,c0,a0,c5,g6],0x10002804000000000019000001980000001900000000000),
([c8,c7,N5,c6,e0,b0,c0,a0,c5],0x100000000000000000000000000007d00000001c0),
([c8,c7,N8,c6,d9,b0,c0,a0,c5],0x100004f0010000000100390001000039001bf00000390000000),
([c8,c7,h7,c6,d1,b0,c0,a0,c5],0x1002f0002bf0019f03a00000002f00001c02f0000007006d000002bf001c0),
([c8,c7,d6,c6,d1,b0,c0,a0,c5],0x1000004f00000001800000180000000001a000000004f01c0),
([c8,c7,k8,c6,e0,b0,c0,a0,c5],0x1000000000000000000002000000007d00000001c0),
([c8,c7,k8,c6,d9,b0,c0,a0,c5],0x10000000000000000000020000000018900000000),
([c8,c7,h7,c6,e0,b0,c0,a0,c5],0x1000000019f003a000030000001c0003a0019d00007d00000001c0),
([c8,c7,d6,c6,e0,b0,c0,a0,c5],0x1010000000000001000001000010019d000001000004f01c0),
([c8,c7,h7,c6,d9,b0,c0,a0,c5],0x100002bf000000000000000039001e001bf000018901e0000000),
([c8,c7,d6,c6,d9,b0,c0,a0,c5],0x10000000000000100000101c000001bf000000000000),
([c8,c7,i0,c6,b0,d5,c0,a0,c5],0x101010039000001b901b90000101b9004b001000000700000001b90001bd0),
([c8,c7,i0,c6,b0,e4,c0,a0,c5],0x100010000001c900000101c90018004000000700000001c90000),
([c8,c7,i0,c6,b0,c0,c9,a0,c5],0x10390000100000029000306a02900030000002900000000000),
([c8,c7,i0,c6,b0,c0,a0,c5,g6],0x1000390100000060000103900001000039001eb0000039000000),
([c8,c7,h7,c6,b0,d5,c0,a0,c5],0x10040019f0000003a00004000004000000700018a00002b0001bd0),
([c8,c7,d6,c6,b0,d5,c0,a0,c5],0x10000000000004b0000019000000001a0000000003f901bd0),
([c8,c7,h7,c6,b0,e4,c0,a0,c5],0x100040000002f00000400000400000070007800002b0000),
([c8,c7,d6,c6,b0,e4,c0,a0,c5],0x1000000000000180000019000000001a00000000000),
([c8,c7,k8,c6,b0,c0,c9,a0,c5],0x10000000003ee000000000200000000003e00000000),
([c8,c7,v4,c6,b0,c0,c9,a0,c5],0x1019f00000000002900030000006a00000290003e00000000),
([c8,c7,h7,c6,b0,c0,c9,a0,c5],0x1019f000000002bf0029000300000000000290003e00000000),
([c8,c7,d6,c6,b0,c0,c9,a0,c5],0x100000000104f0002918029180029002901800290000029002902d0000000029),
([c8,c7,h7,c6,b0,c0,a0,c5,g6],0x100019f040000000000190000019000019f001eb0001980019f000000),
([c8,c7,c6,v2,e0,b0,c0,a0,c5],0x100000000000000000000100000007d00000001c00),
([c8,c7,c6,v3,d9,b0,c0,a0,c5],0x1000000000000000000000000000189000000000),
([c8,c7,c6,m7,e0,b0,c0,a0,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,m7,d9,b0,c0,a0,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,d1,b0,k3,c0,a0,c5],0x1000000000000000002f000000000050200001c004904c0),
([c8,c7,c6,e0,b0,N6,c0,a0,c5],0x10000000000010010000000001001000000000000),
([c8,c7,c6,e0,b0,d5,c0,a0,c5],0x100000000001c00001c00000007f00007d00000001c0000),
([c8,c7,c6,d9,b0,d5,c0,a0,c5],0x100000000000000390000000000018900000000000),
([c8,c7,c6,e0,b0,e4,c0,a0,c5],0x10000000000000000000006900007d00000001c0000),
([c8,c7,c6,d9,b0,e4,c0,a0,c5],0x100000000001c00001c0000000000018900000000000),
([c8,c7,c6,d1,b0,c0,d0,a0,c5],0x100000000000040000000000000004a00001c04c006f04c0),
([c8,c7,c6,e0,b0,c0,d0,a0,c5],0x1010100000100004000001030000010001004a030001c04c0004c0),
([c8,c7,c6,d9,b0,c0,d0,a0,c5],0x1030100000010000100001000001010001004a01d00004c0004c0),
([c8,c7,c6,d1,b0,c0,c9,a0,c5],0x10000000001c00000000003001b0006d0003e000000000),
([c8,c7,c6,d1,b0,c0,a0,k1,c5],0x10180002f001801800004800180001800000020002001a2f000006b00386b00),
([c8,c7,c6,d1,b0,c0,a0,i3,c5],0x1000000001c0000000000000006d0000000000019a00),
([c8,c7,c6,d1,b0,c0,a0,g8,c5],0x10000000000000000000002000000700000001cb00),
([c8,c7,c6,e0,b0,c0,u9,a0,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,m7,b0,c0,c9,a0,c5],0x10000000006a000000000000000000000000000),
([c8,c7,c6,e0,b0,c0,c9,a0,c5],0x1000000006a01c00006a00000000000000000000000),
([c8,c7,c6,d9,b0,c0,c9,a0,c5],0x10000000001c0003906a000000002901bb001f0002d000000000),
([c8,c7,c6,e0,b0,c0,a0,k1,c5],0x10180000000000480001800000000180002e00000000000),
([c8,c7,c6,d9,b0,c0,a0,k1,c5],0x101d000000000180000000000001d0001800000000000),
([c8,c7,c6,e0,b0,c0,a0,g8,c5],0x100000000019a000000000000000000000000000),
([c8,c7,c6,e0,b0,c0,a0,c5,y1],0x1000000000000000000000000000000000000),
([c8,c7,c6,e0,b0,c0,a0,c5,N7],0x1001c00000000000000000001000000000000000),
([c8,c7,c6,e0,b0,c0,a0,c5,q3],0x10000000000000000000002000000000000000),
([c8,c7,c6,e0,b0,c0,a0,c5,g6],0x1000000000000000000000000000000000000),
([c8,c7,c6,j7,b0,c0,a0,g8,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,d9,b0,c0,a0,g8,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,b0,d5,c0,j0,a0,c5],0x1000400000000001000040000100018a005002002029d0029d007f29d02),
([c8,c7,c6,b0,d5,c0,d0,a0,c5],0x1000400000000001000020000000004a000001bd006f003ef0),
([c8,c7,c6,b0,e4,c0,k7,a0,c5],0x1000400000400000100004000010007800500200202c9002c900692c902),
([c8,c7,c6,b0,e4,c0,d0,a0,c5],0x10004000004000001000020000000004a00000006f003f80),
([c8,c7,c6,b0,r5,c0,c9,a0,c5],0x10000000000000006a000000000003e0000000000),
([c8,c7,c6,b0,d5,c0,c9,a0,c5],0x100000000000001b900001807f00000298018a003e0000000000),
([c8,c7,c6,b0,e4,c0,c9,a0,c5],0x100000000000001c90000069001b000078003e0000000000),
([c8,c7,c6,b0,d5,c0,a0,k1,c5],0x101801800400048000001001801804b0007f07f00207f00201a4000207f0207f0387f00202),
([c8,c7,c6,b0,e4,c0,a0,k1,c5],0x101800006904006900001002f00180006906900206900201a40002069020690386900202),
([c8,c7,c6,b0,d5,c0,a0,g8,c5],0x1000000000000000000002000000700000001cb000),
([c8,c7,c6,b0,e4,c0,a0,j3,c5],0x100000000000000000690004000780001ed00000003ad0004),
([c8,c7,c6,b0,e4,c0,a0,g8,c5],0x1000000000000000000002000000700000001cb000),
([c8,c7,c6,b0,c0,d0,c9,a0,c5],0x100001b01b01b0003003010303030030300030004a03e000301b01b01b02be02be001b2be01b),
([c8,c7,c6,b0,c0,d0,a0,c5,g6],0x100003d00190000010003d00001900010000198000190003d03d0003d1b803d),
([c8,c7,c6,b0,c0,c9,a0,O0,c5],0x1018048000000018020000001800001b001800002e0000000000),
([c8,c7,c6,b0,c0,c9,a0,k1,c5],0x101804800000001800000001800001b001800002e0000000000),
([c8,c7,c6,b0,c0,c9,a0,p3,c5],0x1000000000000000000020300000700000000000),
([c8,c7,c6,b0,c0,c9,a0,g8,c5],0x10000000000000019a0000000000000000000000),
([c8,c7,c6,b0,c0,a0,k1,c5,g6],0x1003804800480040000000003800003d0020000190000000000),
([c8,c7,c6,b0,c0,a0,j8,g8,c5],0x1000000000000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,g8,c5,g6],0x1000000000000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D8 : List StD := ([
([c8,d2,b0,c0,d4,a0],0x100005d05d000005d01d901d901d901d90),
([e9,c7,b0,c0,d4,a0],0x10000000505000018f000),
([c8,d6,b0,c0,e3,a0],0x100002ff02ff001a01a01a01a03ab03ab03ab018e01a),
([l8,c6,b0,c0,a0,c5],0x1000000000000000),
([v5,c6,b0,c0,a0,c5],0x1000000000000000),
([f2,f5,b0,c0,a0,c5],0x1000000000000000),
([c8,b0,d8,e6,a0,c5],0x100001a01a0002f8001a0038c038c01a038c),
([c8,b0,e8,d0,a0,c5],0x1000000001e900002ea02ea002ea),
([c7,l7,b0,c0,a0,c5],0x10000000000002cf02cf00),
([c8,f3,c7,d1,d0,a0,c5],0x10300000000058000058000004c00),
([c8,d2,c7,b0,c0,d4,a0],0x103b19e00001d005a05a005a00000002b0000),
([c8,c7,c6,e0,d9,c0,c9],0x1006a00000010000000006a0006a0),
([d3,f3,c6,d1,c0,a0,c5],0x10000000000200006d0000000),
([d3,f3,d6,b0,c0,a0,c5],0x1000000000000000000000),
([k6,c7,d6,b0,c0,a0,c5],0x10000000000007000000000),
([f4,d2,d6,b0,c0,a0,c5],0x1000000000000000000000),
([d3,d2,d6,b0,c0,a0,c5],0x1000000000000000000000),
([f4,c7,d6,b0,c0,a0,c5],0x10000000000007000000000),
([d3,c7,c6,b0,c0,k5,c5],0x10000000000007000000000),
([d3,c7,c6,l0,c0,a0,c5],0x10000000000007000000000),
([d3,c7,c6,b0,f6,a0,c5],0x10000000003f000199019900000000),
([d3,c7,c6,f9,c0,a0,c5],0x10000000004d0001ba01ba00000000),
([c8,c7,i0,d1,d0,a0,c5],0x10630006060000000007000006b00),
([c8,d2,d6,b0,e4,c0,a0],0x100000000000001a00000000),
([e9,c7,d6,b0,e4,c0,a0],0x1000000000000000000000),
([c8,d2,c6,b0,c0,d4,a0],0x103b4e0001010020200200000001d90001d90),
([c8,c7,c6,l9,c0,a0,c5],0x100002f000000500005000002b00),
([c8,d2,c6,f7,c0,a0,c5],0x1000005f0000000000000000),
([c8,c7,c6,f7,c0,a0,c5],0x1000007900000000070000000),
([c8,c7,h7,e5,c0,a0,c5],0x1030000000000000000004900),
([c8,c7,d6,g9,c0,a0,c5],0x106000101000000000000002b00),
([c8,c7,d6,e5,c0,a0,c5],0x100000000000000000004900),
([c8,d2,c6,e5,c0,a0,c5],0x1060001018c10000020000000002b00),
([c8,c7,c6,g9,c0,a0,c5],0x1060001017b0000020000000002b00),
([c8,d2,q5,b0,c0,a0,c5],0x100001e03a0000000000000000),
([d7,d2,d6,b0,c0,a0,c5],0x1000000000000000000000),
([h8,c7,d6,b0,c0,a0,c5],0x1000000000000000000000),
([d7,c7,O1,b0,c0,a0,c5],0x1000000000000000000000),
([G1,c7,c6,b0,c0,k5,c5],0x1000000000000000000000),
([d7,c7,c6,b0,c0,k5,c5],0x1000000000000000000000),
([d7,c7,c6,l0,c0,a0,c5],0x1000000000000000000000),
([d7,c7,z1,b0,c0,a0,c5],0x1000000000000000000000),
([d7,c7,c6,b0,f6,a0,c5],0x10000000003f000029a00000000),
([d7,c7,c6,f9,c0,a0,c5],0x10000000004d00002fb00000000),
([d7,c7,z5,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,c6,b0,A8,a0,c5],0x1000000000000000000004c90),
([c8,A5,d6,b0,c0,a0,c5],0x101800028a00000000000000000),
([c8,m8,d6,b0,c0,a0,c5],0x101800000000000000000000),
([A4,c7,d6,b0,c0,a0,c5],0x1000000000000000000000),
([l5,c7,d6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,d6,b0,c0,a0,j8],0x1000000000000000000000),
([c8,d2,c6,b0,c0,a0,j8],0x1000000000000000000000),
([k4,c7,d6,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,c6,b0,c0,r7,c5],0x1000000000000000000003ac0),
([h8,c7,c6,c0,a0,h9,c5],0x1000000000001f0001f0000000),
([d3,c7,d1,b0,d0,a0,c5],0x103000000000005800058000000),
([c8,c7,P0,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c7,P3,b0,c0,a0,c5],0x1000000000000000000000),
([d3,f3,b0,c0,d0,a0,c5],0x10300000000000000000000),
([d3,c7,b0,c0,d4,a0,c5],0x10003b0000001d0005a05a05a0000000),
([f4,d2,b0,c0,d0,a0,c5],0x1000000000000000000000),
([d3,d2,b0,c0,d0,a0,c5],0x1000000000000000000000),
([d3,c7,b0,c0,e6,a0,c5],0x10000000000001a001a0000000),
([c8,c7,d1,e5,d0,a0,c5],0x10630000006060006e06e0006e000006b0),
([c8,c7,d1,b0,j0,a0,c5],0x10000000000000020000000),
([d7,c7,d1,b0,d0,a0,c5],0x100000000000070007000000),
([c8,c7,d1,b0,d4,a0,c5],0x100018005c05c0000001d28e01d000005c000),
([c8,c7,d1,d9,d0,a0,c5],0x100000010000001d2fc01d000004c000),
([c8,c7,d1,b0,k7,a0,c5],0x10000000000006e20020000000),
([c8,d2,d1,b0,d0,a0,c5],0x10001ad001a901a90000002c0000001a9000),
([e9,c7,d1,b0,d0,a0,c5],0x10000000000007000000000),
([c8,c7,d1,b0,e6,a0,c5],0x1000005e05e00000070001a0005e000),
([c8,c7,b0,F9,c0,a0,c5],0x100000000000000000004900),
([c8,d2,b0,k3,c0,a0,c5],0x10000020000020020050002001a9002),
([c8,c7,b0,p9,c0,a0,c5],0x1000002f0005e005e007007000005e00),
([c8,d2,b0,c0,d4,d0,a0],0x1003b4e000001001000000001d901d9000),
([c8,c7,e5,c0,e7,a0,c5],0x10319019004040400303005050500000490490490),
([c8,c7,e5,c0,d4,a0,c5],0x106003b4e0606060101010605050500000490490490),
([c8,d2,e5,c0,d0,a0,c5],0x1060000001018c10000000000002b0),
([c8,c7,g9,c0,e6,a0,c5],0x1060000001012f90000000000002b0),
([c8,c7,b0,c0,d4,c9,a0],0x10031803180000000030301fc6c01fc030001ee01ee001ee),
([c8,c7,b0,c0,S8,a0,c5],0x10004b0000001e000520520000049000),
([c8,d2,b0,c0,j0,a0,c5],0x1000200000018c00020500002020002),
([c8,c7,b0,c0,s9,a0,c5],0x10004b0000001000707000002ec000),
([d7,c7,b0,c0,d4,a0,c5],0x1000180000001d00050500000000),
([d7,d2,b0,c0,d0,a0,c5],0x1000000000000000000000),
([d7,c7,b0,c0,e6,a0,c5],0x1000000000000000000000),
([c8,d2,b0,c0,d4,a0,c5],0x10003b1800000010002c01d000001d9000),
([e9,c7,b0,c0,d4,a0,c5],0x10003b1800000010005050000018f000),
([c8,c7,b0,c0,d4,a0,c5],0x10003b1800000010005050000049000),
([c8,c7,b0,e4,e6,a0,c5],0x1000400000010007001a00001b8000),
([c8,d2,b0,c0,k7,a0,c5],0x10020200000018c0002050000201b80002),
([e9,d2,b0,c0,d0,a0,c5],0x1000000000000000000000),
([c8,d2,b0,c0,e6,a0,c5],0x1000000000000000000000),
([e9,c7,b0,c0,e6,a0,c5],0x1000000000000000000000),
([c8,c7,b0,c0,d0,k5,c5],0x1000000000000000000000),
([c8,c7,b0,c0,e6,a0,c5],0x1000000000000001a0000000),
([c8,c7,l0,c0,d0,a0,c5],0x1000000000000000000000),
([c8,z0,b0,c0,d0,a0,c5],0x1000000000000000000000),
([c8,c7,b0,c0,q8,a0,c5],0x100019000000100019019000001b8000),
([c8,c7,b0,f6,t0,a0,c5],0x100040000001000404000001b8000),
([c8,c7,b0,f6,d0,a0,c5],0x100040000001000404000001b8000),
([c8,c7,f9,c0,d0,a0,c5],0x100019000000100019019000001b8000),
([c8,z4,b0,c0,d0,a0,c5],0x1000000000000000000000),
([c8,c7,b0,c0,T8,a0,c5],0x1000000000000000000000),
([c8,d2,b0,e8,d0,a0,c5],0x10000000000000001e9000000),
([c8,c7,b0,e8,d0,a0,c5],0x100000000000070007000000),
([c8,c7,b0,d0,a0,p3,c5],0x1000000000000000000000),
([c8,c7,b0,e6,a0,g8,c5],0x1000000000000000000000),
([f3,c6,f5,b0,c0,a0,c5],0x1000000000000000000000),
([c7,c6,E7,b0,c0,a0,c5],0x1000000000000000003c0000),
([c7,c6,s6,b0,c0,a0,c5],0x1018d0001e03a0000000000003c0000),
([d2,c6,A2,b0,c0,a0,c5],0x1018d0001e01f3a00000002000000000),
([d2,c6,f5,b0,c0,a0,c5],0x1018d0001e01f3a00000002000000000),
([c8,c6,Q1,b0,c0,a0,c5],0x1000000000000000000000),
([c8,c6,Q2,b0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,b0,c0,i8,a0,c5],0x10190000001f01f00000000003c000),
([d3,c6,b0,c0,E4,a0,c5],0x102e000000002a000000000000),
([f4,c6,b0,c0,e8,a0,c5],0x1001880000000000000000000),
([d3,c6,b0,c0,e8,a0,c5],0x1002a0000000000000000000),
([d3,c6,b0,c0,a0,s4,c5],0x1050004050400002f038038005000000038),
([d3,c6,b0,c0,a0,j1,c5],0x101e0007904b04b002a003a90038000000000),
([f4,c6,b0,c0,a0,g7,c5],0x101883a0002c02c02c03a0002c00000000000),
([d3,c6,b0,c0,a0,g7,c5],0x101980001901901900002c0038000000000),
([c7,c6,O4,b0,c0,a0,c5],0x1000000000000000000000),
([c7,c6,O5,b0,c0,a0,c5],0x1000000000000000000000),
([c7,c6,O7,b0,c0,a0,c5],0x1000000000000000000000),
([c7,h7,j2,b0,c0,a0,c5],0x10000000000000000000002cf),
([c7,c6,z8,b0,c0,a0,c5],0x10480001d0680000000000000000),
([c7,d6,z9,b0,c0,a0,c5],0x100004800000000000000000),
([c7,c6,z9,b0,c0,a0,c5],0x1000000000000000000000),
([c7,d6,j2,b0,c0,a0,c5],0x1000000000000000000000),
([d2,c6,j2,b0,c0,a0,c5],0x10480001d01f680000000000000000),
([c8,c6,b0,i9,c0,a0,c5],0x1000003a000299000020020000000299),
([c8,c6,f7,c0,e8,a0,c5],0x1000000005f0000000000000),
([c8,c6,e5,c0,d8,a0,c5],0x106000000101bc100000005000002b0),
([l4,c6,b0,c0,e3,a0,c5],0x100019c2c00000000050500002c0000),
([n7,c6,b0,c0,e8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,e3,c9,a0],0x1003e1be03e000000002e02e0292e00290002fd02fd002fd),
([c8,c6,b0,c0,q6,a0,c5],0x10004b000000000202000000004bf),
([c8,c6,b0,c0,P4,a0,c5],0x101905002020501d000201a0005005050502001a),
([d7,c6,b0,c0,e3,a0,c5],0x100019c0000000005050000019c000),
([d7,d6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([h8,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([d7,c6,b0,c0,e8,a0,c5],0x1007c0000000000000000000),
([l5,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,R2,a0,c5],0x1018000000180180000000000000),
([k4,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,d6,b0,c0,e3,a0,c5],0x100019c2c0000000001a01a01a00000001ce),
([e9,c6,b0,c0,e3,a0,c5],0x100019c2c000000000505000001ff0001ce),
([c8,c6,b0,c0,P5,a0,c5],0x100050000000001a01a00005050001ce),
([e9,d6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,d6,b0,c0,e8,a0,c5],0x1001a0000000000000000000),
([e9,c6,b0,c0,e8,a0,c5],0x1000000000000000000000),
([y5,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,d8,k5,c5],0x1000000000000000000000),
([c8,c6,b0,c0,e8,a0,c5],0x1000000000000000000000),
([c8,c6,l0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,R5,a0,c5],0x1000000000000000000000),
([y9,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,v8,a0,c5],0x100019800000000019019001eb0000001ce),
([c8,c6,b0,f6,G4,a0,c5],0x100019900000019900040199002ce0001990001ce),
([c8,c6,b0,f6,d8,a0,c5],0x100019900000019900040199002ce0001990001ce),
([c8,c6,f9,c0,d8,a0,c5],0x10001ba0000001ba0001901ba001f90001ba0001ce),
([z3,c6,b0,c0,d8,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,T7,a0,c5],0x1000000000000000000000),
([c8,c6,b0,e8,d0,a0,c5],0x10000000101000020001e90000002ea),
([c7,c6,d1,b0,g4,a0,c5],0x102e007e005b0000000000007e07e05b07e0),
([f2,c6,b0,c0,g4,a0,c5],0x102e190000001e02e00000000001af000),
([c7,c6,b0,n5,c0,a0,c5],0x1000000000000000000000),
([f3,c6,b0,c0,g4,a0,c5],0x102e0000000005b00000000000),
([c7,c6,b0,c0,j9,a0,c5],0x10190190040404000000000003c03c03c00),
([c7,c6,b0,c0,q4,a0,c5],0x1019003c0000000000000070000),
([c7,c6,b0,c0,l6,a0,c5],0x10007b2c00000000020200003c03c01ff00),
([c7,d6,b0,c0,g4,a0,c5],0x10000000000000000018e0000),
([d2,c6,b0,c0,j4,a0,c5],0x1000000000000000000000),
([d2,c6,b0,c0,g4,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,j4,a0,c5],0x1003c00000000000000070000),
([c7,c6,b0,c0,v6,a0,c5],0x10000000000002020000707000),
([c7,c6,b0,c0,n4,a0,c5],0x10000000000002020000707000),
([c7,c6,b0,c0,n6,a0,c5],0x1000000000000000000000),
([c7,d6,b0,c0,i4,a0,c5],0x1000000000000000000000),
([d2,c6,b0,c0,i4,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,p7,a0,c5],0x1000000000000000000000),
([c8,d1,b0,n0,d0,a0,c5],0x10006e0058058001fe01fe058000000001fe05800),
([c8,d1,b0,d8,d0,a0,c5],0x100000580001a801a8058000000001a805800),
([c8,b0,n0,k3,c0,a0,c5],0x100000000000000501da005001a801da0),
([c8,b0,k3,c0,d8,a0,c5],0x10001da00000501da00001da00500501da001a80),
([c8,e5,c0,d8,d0,a0,c5],0x1060000000000101bc10000000002b),
([c8,b0,c0,y8,j0,a0,c5],0x10000000000000000050501ec00),
([c8,b0,d5,d8,d0,a0,c5],0x1000400288000000001028800003dc028800),
([c8,b0,c0,d8,j0,a0,c5],0x10005001ec01ec0000000501ec00050501ec00),
([d7,b0,c0,d8,d0,a0,c5],0x1000000000000000000000),
([c8,b0,c0,d8,d4,a0,c5],0x10003b1805a05a05a0001a0000105a00002bb05a00),
([c8,b0,c0,e3,d0,a0,c5],0x10000019c2c03b00000001000003dd000),
([c8,b0,c0,s5,k7,a0,c5],0x10005001c801c800000005000050501c800),
([c8,b0,c0,d8,k7,a0,c5],0x10005001c801c80000000501c800050501c800),
([e9,b0,c0,d8,d0,a0,c5],0x1000000000000000000000),
([c8,b0,c0,d8,e6,a0,c5],0x10000000000000000000038c0),
([c8,b0,c0,e8,d0,a0,c5],0x1000000000000000000002ea0),
([c8,b0,d8,d0,a0,c5,q3],0x100001a00000000000000000),
([c7,b0,c0,g4,d0,a0,c5],0x10000000000000000070000),
([c7,b0,c0,i4,d0,a0,c5],0x1000006f0000000000000000),
([c7,b0,c0,s3,d0,a0,c5],0x1000000000000000000000),
([c6,j2,b0,c0,d8,a0,c5],0x102e190000007a1bc02e0000000000000),
([c6,s2,b0,c0,d8,a0,c5],0x1001ce0000000000000000000),
([c6,b0,c0,i4,d8,a0,c5],0x1000001af0000000000000000),
([c6,b0,c0,s3,d8,a0,c5],0x1000000000000000000000),
([c8,f2,c7,c6,b0,f6,a0,c5],0x102800000000400001990019900040000000000),
([c8,f2,c7,c6,f9,c0,a0,c5],0x1028000000001900001ba001ba000190000000000),
([c8,f3,c7,c6,d1,d5,a0,c5],0x10000000002000000004b00000000000),
([c8,f3,c7,c6,d1,e4,a0,c5],0x10000000002000000007900000000000),
([c8,f3,c7,c6,b0,f6,a0,c5],0x10000000000000000000000000000),
([c8,G3,c7,c6,f9,c0,a0,c5],0x10000000000000000000000000000),
([c8,f3,c7,c6,f9,c0,a0,c5],0x10000000000000000000000000000),
([c8,g0,c7,c6,b0,f6,a0,c5],0x102800000000400001990000040000000000),
([c8,g0,c7,c6,f9,c0,a0,c5],0x1028000000001900001ba00000190000000000),
([c8,c7,i0,c6,d1,d5,a0,c5],0x106000060000606004b06060000707000001b901b9000),
([c8,c7,i0,c6,d1,e4,a0,c5],0x100000000060600180060000707000001c901c9000),
([c8,c7,i0,c6,b0,f6,a0,c5],0x10390000060001039000400039002ce000039000000),
([c8,c7,T9,c6,f9,c0,a0,c5],0x10390000060001039000100039001f9000039000000),
([c8,c7,i0,c6,f9,c0,a0,c5],0x103900000600010000100039001f9000039000000),
([c8,c7,h7,c6,b0,f6,a0,c5],0x1019f0000000040000400019f002ce000199019f000000),
([c8,c7,h7,c6,f9,c0,a0,c5],0x1019f000000001900001900019f001f90001ba019f000000),
([c8,f2,c7,d1,b0,d0,a0,c5],0x1001d001d0000000000058006e0006e0000006b006b),
([c8,v1,c7,d1,b0,d0,a0,c5],0x1001d001d0000000000058006e000580000006b006b),
([c8,g0,c7,d1,b0,d0,a0,c5],0x1001d001d03a800000005800058000007b0000002b00),
([c8,d2,c7,d1,b0,d0,a0,c5],0x10000000000005800000300000000000),
([c8,c7,v4,c6,c0,a0,h9,c5],0x100000001dc0003000079001e0001dc001ae0000001c0),
([c8,f2,c7,b0,c0,e7,a0,c5],0x100000000000002a0000050000000000),
([c8,f2,c7,b0,c0,d4,a0,c5],0x1030000000001d0005a00005000000049000018f),
([c8,f3,c7,b0,c0,d4,a0,c5],0x1030000000000005a0000010000000000),
([c8,v1,c7,b0,c0,e7,a0,c5],0x100000000000004a000004a0000000000),
([c8,A3,c7,b0,c0,d4,a0,c5],0x106c001e00000001d0005a000000000002b000018f),
([c8,v1,c7,b0,c0,d4,a0,c5],0x1030000000001d0005a00005000000049000018f),
([c8,g0,c7,b0,c0,d4,a0,c5],0x1030000000001d005a0000001d0000002b0000),
([c8,d2,c7,b0,c0,d4,a0,c5],0x106c000000000005a05a00002c00000000000),
([d3,f2,c6,d1,b0,c0,a0,c5],0x1002f000002803a0000000002f00052f0000003c2f001c),
([d3,f2,c6,e0,b0,c0,a0,c5],0x1000000028003a00000000000500002e00001c),
([d3,f2,c6,d9,b0,c0,a0,c5],0x10000000000000000000000001e0000),
([d3,E6,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([d3,c7,c6,d1,b0,d5,a0,c5],0x1000000000000000002e800000007e0000),
([d3,c7,c6,v2,b0,c0,a0,c5],0x1000000000000000003d90002a03a00680003c03a0),
([k6,c7,c6,d1,b0,c0,a0,c5],0x1007b0000028068000000000700070000007b00),
([d3,c7,c6,d1,b0,e4,a0,c5],0x1000000000000000003da00002f007b07e0002f0),
([d3,c7,c6,d1,d9,c0,a0,c5],0x1000000000000000002df00000000000),
([d3,c7,c6,v3,b0,c0,a0,c5],0x1000000000000000000002a0000003c00),
([d3,c7,d6,d1,b0,c0,a0,c5],0x100000000000000000700018e00000018e00),
([f4,d2,c6,d1,b0,c0,a0,c5],0x10000000000000002002c00000000000),
([d3,d2,c6,d1,b0,c0,a0,c5],0x10000000000000002002c0000000003c00),
([f4,c7,c6,d1,b0,c0,a0,c5],0x100000000000000000700018800000000),
([d3,c7,c6,d9,b0,c0,c9,a0],0x100000000000003000002bd0000002e0000),
([k6,c7,c6,e0,b0,c0,a0,c5],0x1000000028006800000001f0038a007c00000000),
([d3,c7,c6,e0,b0,c0,c9,c5],0x10000000000000000000000000000),
([d3,c7,c6,e0,d9,c0,a0,c5],0x10000000000000000000000000000),
([d3,c7,c6,m7,b0,c0,a0,c5],0x1000000000000000000002a00000000),
([d3,c7,d6,e0,b0,c0,a0,c5],0x10000000000000000000018e00000000),
([f4,d2,c6,e0,b0,c0,a0,c5],0x100000000000000050000001f001f00003a0),
([d3,d2,c6,e0,b0,c0,a0,c5],0x10000000000000005000000001f00003a0),
([f4,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000018800000000),
([k6,c7,c6,d9,b0,c0,a0,c5],0x100000000000000001f002dd0000000000),
([d3,c7,c6,j7,b0,c0,a0,c5],0x1000000000000000000002a00000000),
([d3,c7,d6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([f4,d2,c6,d9,b0,c0,a0,c5],0x101bb00000000000000003a00001f001f00001e0),
([d3,d2,c6,d9,b0,c0,a0,c5],0x101bb00000000000000000000001f00001e0),
([f4,c7,c6,d9,b0,c0,a0,c5],0x1000000000000000003cf00000000000),
([d3,c7,c6,l0,b0,c0,a0,c5],0x100000000000000000700000000000),
([d3,c7,c6,f9,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d9,b0,d5,c0,c9],0x1000000000390000000000000000000),
([c8,c7,c6,d1,e5,c0,a0,c5],0x1006060600060600000000000070000006b00),
([c8,c7,c6,d1,d9,c0,c9,a0],0x1000001c000000003000000000000000),
([d7,c7,c6,d1,b0,d5,a0,c5],0x10000000000000000000000000004e0),
([d7,c7,c6,v2,b0,c0,a0,c5],0x1000000000000000000007c000000068068),
([c8,c7,c6,d1,m6,c0,a0,c5],0x100101010000000100000200200100006b006b00),
([d7,c7,c6,d1,b0,e4,a0,c5],0x10000000000000000000000000002f07b),
([d7,c7,c6,d1,d9,c0,a0,c5],0x10000000000000000000000000004e0),
([d7,c7,c6,v3,b0,c0,a0,c5],0x1000000000000000000007c00000000),
([d7,c7,d6,d1,b0,c0,a0,c5],0x100000000000000000000700000000),
([d7,d2,c6,d1,b0,c0,a0,c5],0x100000000000000020000000000000),
([h8,c7,c6,d1,b0,c0,a0,c5],0x100000000000000000000500000000),
([c8,m8,c6,d1,b0,c0,a0,c5],0x1002f0180180002801800000000000052f0000006b00),
([l5,c7,c6,d1,b0,c0,a0,c5],0x10000000000000000000050000004900),
([G0,c7,c6,d1,b0,c0,a0,c5],0x100000000000000000000500000019a00),
([k4,c7,c6,d1,b0,c0,a0,c5],0x10000000000000000000050000001cb00),
([d7,c7,c6,F0,b0,c0,a0,c5],0x1000000000000000000000000019a019a00),
([c8,c7,c6,l9,b0,c0,a0,c5],0x100001f000000000000000000000000),
([c8,c7,c6,w1,e5,c0,a0,c5],0x1010000006006000000010010050000004900),
([c8,c7,c6,j5,e5,c0,a0,c5],0x1000000600000000001001000000004900),
([c8,c7,c6,P7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,f7,b0,c0,a0,c5],0x10000000000000000000299000000000),
([c8,c7,c6,f7,b0,c0,a0,c5],0x10000000000000000000299000000000),
([c8,c7,c6,e5,e0,c0,a0,c5],0x1010006006000000000010010000000000),
([c8,c7,c6,w1,b0,c0,a0,c5],0x1000000000000000000002a00000000),
([c8,c7,h7,e5,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,Q8,b0,c0,a0,c5],0x1000000000000000000002a00000000),
([c8,c7,c6,e5,d9,c0,a0,c5],0x1000000000000000010010000000000),
([c8,c7,c6,j5,b0,c0,a0,c5],0x10000006000000000010010000000000),
([c8,c7,d6,g9,b0,c0,a0,c5],0x1001001010000000005e05e000000000005e00),
([c8,c7,d6,e5,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,e5,b0,c0,a0,c5],0x1000010100100000001a901a9000000000001a900),
([c8,c7,c6,g9,b0,c0,a0,c5],0x1001001010000000005e02000000000005e00),
([c8,c7,c6,e0,d9,c0,c9,a0],0x1000001c00000000000000000000000),
([h8,c7,c6,d9,b0,c0,c9,a0],0x10000000000000000000000000000),
([d7,c7,c6,d9,b0,c0,c9,a0],0x10000000000000000000000000000),
([c8,c7,d6,d9,b0,c0,c9,a0],0x100000003904f00000000000000000000),
([c8,d2,c6,d9,b0,c0,c9,a0],0x100000590039059000000003a0189000000000001bb),
([e9,c7,c6,d9,b0,c0,c9,a0],0x10000000000000000000000000000),
([c8,c7,c6,d9,b0,c0,a0,m9],0x10000001800000000001d00180000000000),
([h8,c7,c6,e0,b0,c0,c9,c5],0x10000000000000000000000000000),
([d7,c7,c6,e0,b0,c0,c9,c5],0x10000000000000000000000000000),
([d7,c7,c6,e0,d9,c0,a0,c5],0x10000000000000000000000000000),
([h8,c7,c6,m7,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,m7,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,d6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,d2,c6,e0,b0,c0,a0,c5],0x10000000000000005000001f00000006801f),
([h8,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,m8,c6,e0,b0,c0,a0,c5],0x1000000028001800000001f00180000000000),
([l5,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([k4,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,d9,c0,c9,c5],0x10000000000000000000000000000),
([c8,c7,d6,e0,b0,c0,c9,c5],0x100000000000000010000000000000),
([c8,d2,c6,e0,b0,c0,c9,c5],0x10000000000000000000000000000),
([e9,c7,c6,e0,b0,c0,c9,c5],0x10000000000000000000000000000),
([c8,c7,d6,e0,d9,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,e0,d9,c0,a0,c5],0x10000000000000000000000000000),
([e9,c7,c6,e0,d9,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,b0,c0,y7,c5],0x10000000000000000000000000000),
([c8,c7,d6,m7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,m7,b0,c0,a0,c5],0x100000000000000050000000000000),
([e9,c7,c6,m7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,d6,e0,b0,c0,a0,c5],0x100000000000000010000000000000),
([e9,c7,d6,e0,b0,c0,a0,c5],0x100000000000000010000000000000),
([c8,c7,c6,e0,y6,c0,a0,c5],0x10000000000000000000000000000),
([e9,d2,c6,e0,b0,c0,a0,c5],0x100000000000000050000000000000),
([c8,c7,c6,R6,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,b0,S3,a0,c5],0x100000000000000010000000000000),
([c8,E5,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([y5,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,S2,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,A7,b0,c0,k5,c5],0x100000000000000020000000000000),
([c8,c7,c6,e0,b0,c0,k5,c5],0x100000000000000020000000000000),
([c8,S1,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([S0,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,A7,l0,c0,a0,c5],0x100000000000000020000000000000),
([c8,c7,c6,e0,l0,c0,a0,c5],0x100000000000000020000000000000),
([c8,c7,c6,A7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,z1,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,z0,c6,e0,b0,c0,a0,c5],0x100000000000000020000000000000),
([y9,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,b0,f6,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,f9,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,z5,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,z4,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([z3,c7,c6,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,e0,b0,c0,a0,R8],0x100000000000000010000000000000),
([c8,c7,c6,A0,b0,c0,a0,c5],0x10000002f000000050001f0019d0000000000),
([c8,c7,c6,P1,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,v9,b0,c0,a0,c5],0x1000000000000000000000001f00000),
([c8,c7,c6,v9,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,Q6,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,m6,d9,c0,a0,c5],0x100000000000000001e001e0000000000),
([c8,c7,c6,R3,b0,c0,a0,c5],0x1000000100000000001e001e0000000000),
([c8,c7,d6,F7,b0,c0,a0,c5],0x1010000010000000100010019d00001000000),
([c8,c7,d6,m6,b0,c0,a0,c5],0x10000001000000020001e0019d0000000000),
([c8,d2,c6,m6,b0,c0,a0,c5],0x100001e00201e00001e0018c05050002000018c018c0200018c018c),
([c8,c7,c6,F7,b0,c0,a0,c5],0x100000010000000100010019d0000000000),
([d7,c7,c6,j7,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,d6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,d2,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000001d01f),
([h8,c7,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,O2,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,l0,b0,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,f9,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,m8,c6,d9,b0,c0,a0,c5],0x10000001800000000001f00180000000000),
([l5,c7,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d9,b0,c0,a0,j8],0x10000000000000000000000000000),
([k4,c7,c6,j7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,j7,d9,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,S7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d6,j7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,j7,b0,c0,a0,c5],0x10000000000000000000000000000),
([e9,c7,c6,j7,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,G2,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,T0,b0,c0,a0,c5],0x10000000000000000000000000000),
([k4,c7,c6,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d9,b0,c0,r7,c5],0x10000000000000000000000000000),
([c8,c7,c6,d1,b0,i8,a0,c5],0x1000001f002803a000000020000058058000002b00),
([c8,c7,c6,d1,b0,e7,a0,c5],0x10000000002f002b8000002ad00002e00000000),
([c8,c7,h7,d1,b0,d0,a0,c5],0x10029f0029f000000000002f000007058000006b06b0),
([c8,c7,c6,d1,b0,o8,a0,c5],0x1002f0002eb0028f03a000000020000070000002eb00),
([c8,c7,c6,d1,b0,d4,a0,c5],0x10300000100000029f0000000001d0006b0005c0),
([c8,c7,c6,d1,d9,d0,a0,c5],0x10300001000000029f00100000001d0000004c0),
([c8,c7,d6,d1,b0,e6,a0,c5],0x1000005e000000018000000001a00000005e0),
([c8,c7,d6,d1,b0,d0,a0,c5],0x10002b800000000030000000000000006b0),
([c8,d2,c6,d1,b0,d0,a0,c5],0x10002ad001a9000000018c0000000000000001a90),
([c8,c7,c6,d1,b0,e6,a0,c5],0x1000005e00000002000000001a00000005e0),
([d3,f2,c6,b0,d5,c0,a0,c5],0x100400280000003a00002000400540000003c40001bd),
([d3,f2,c6,b0,e4,c0,a0,c5],0x100040000002f000002000400540000003c4000),
([d3,f2,c6,b0,c0,c9,a0,c5],0x10280000000000290001b002d00500000002e000),
([d3,f2,c6,b0,c0,a0,c5,g6],0x1000280400000000003d000001900000019000),
([d3,f3,c6,b0,d5,c0,a0,c5],0x1000000000000000004b000000003c000),
([d3,f3,c6,b0,e4,c0,a0,c5],0x10000000000000000079000000003c000),
([d3,f3,c6,b0,c0,c9,a0,c5],0x1000000000000003002d0002e0000002e000),
([d3,f3,c6,b0,c0,a0,c5,g6],0x10000000000000000000000000000),
([k6,c7,c6,b0,d5,c0,a0,c5],0x10040028000000680000200070070000003c4000),
([d3,c7,c6,b0,d5,c0,c9,c5],0x10000000000000000029800000000000),
([d3,c7,c6,b0,d5,e4,a0,c5],0x1000000000000000004bb00004004000040),
([d3,c7,c6,b0,r5,c0,a0,c5],0x100000000000000000002a0000003c000),
([d3,c7,d6,b0,d5,c0,a0,c5],0x10000000000000000070018e00000018e000),
([f4,d2,c6,b0,d5,c0,a0,c5],0x10000000000000020002c00000000000),
([d3,d2,c6,b0,d5,c0,a0,c5],0x100000000000000200019000000003c000),
([f4,c7,c6,b0,d5,c0,a0,c5],0x100000000000000000700188000000000),
([k6,c7,c6,b0,e4,c0,a0,c5],0x100040000007b00000200070070000004000),
([d3,c7,d6,b0,e4,c0,a0,c5],0x10000000000000000070018e00000018e000),
([f4,d2,c6,b0,e4,c0,a0,c5],0x10000000000000020002c00188000000000),
([d3,d2,c6,b0,e4,c0,a0,c5],0x100000000000000200019002a0000003c000),
([f4,c7,c6,b0,e4,c0,a0,c5],0x1000000000000000007001880000003c000),
([d3,c7,c6,b0,f6,c0,a0,c5],0x100000000000003f0000199019902a004004003c0040),
([z6,c7,c6,b0,c0,c9,a0,c5],0x102800000000000001b002d001de01de000000000),
([k6,c7,c6,b0,c0,c9,a0,c5],0x102800000000000001b002d007c029c000000000),
([d3,c7,d6,b0,c0,c9,a0,c5],0x10000000004f0002900000290290290029000000290),
([f4,d2,c6,b0,c0,c9,a0,c5],0x100000001bb00590000500002d0188002d02d002d02d0000),
([d3,d2,c6,b0,c0,c9,a0,c5],0x100000001bb00590000500002d03e002d02d002d02d0000),
([f4,c7,c6,b0,c0,c9,a0,c5],0x1000000000000001b000018801fd000000000),
([d3,c7,c6,b0,c0,k5,a0,c5],0x1000000000000000007070000000000),
([d3,c7,c6,b0,c0,a0,i3,c5],0x10000000000000040002a002bc0000004000),
([d3,c7,c6,b0,c0,a0,p0,c5],0x10000000000000000000000000000),
([k6,c7,c6,b0,c0,a0,c5,g6],0x1000280400000000003d000002b900000019000),
([d3,c7,c6,b0,c0,a0,j8,c5],0x1000000000000000007070000000000),
([d3,c7,c6,b0,c0,a0,j3,c5],0x10000000000000040002a001ed0000004000),
([d7,c7,c6,b0,n5,c0,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,O6,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,P9,c0,a0,c5],0x100007b000000000000000000000000),
([c8,d2,c6,b0,i9,c0,a0,c5],0x100000680000000000003a00000000000),
([c8,c7,c6,b0,i9,c0,a0,c5],0x100000680000000000004bd00000000000),
([c8,d2,c6,b0,w0,c0,a0,c5],0x1000000000000000000000001f00000),
([c8,c7,c6,b0,w0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,i0,d1,k3,c0,a0,c5],0x1006060604b0060600000000000070000006b00),
([c8,c7,i0,b0,c0,e7,a0,c5],0x10000000000000000000000000000),
([c8,c7,i0,b0,c0,d4,a0,c5],0x103000000000000000000000004900018f0),
([d3,c7,c6,c0,c9,a0,h9,c5],0x1000000000000000300001ae01ae0000002e00),
([c8,c7,c6,b0,R0,c0,a0,c5],0x100000000000000000002a000000000),
([c8,c7,d6,b0,p9,c0,a0,c5],0x1000003a0005e00001800000000000005e005e0),
([c8,c7,c6,b0,p9,c0,a0,c5],0x1000003a0005e00002f00000000000005e005e0),
([c8,c7,d6,b0,F8,c0,a0,c5],0x101000000000000100010019d00001000000),
([c8,c7,c6,b0,F8,c0,a0,c5],0x10000000000000100010019d0000000000),
([c8,c7,c6,e5,d5,c0,a0,c5],0x106060060000060600007f07f000070000007f07f00),
([c8,c7,c6,e5,e4,c0,a0,c5],0x10006006000060000069069000070000006906900),
([c8,c7,d6,b0,e4,c0,c9,a0],0x100000000000180180000000000000000),
([c8,d2,c6,b0,e4,c0,c9,a0],0x100000000000000002c078003e000000000),
([c8,c7,c6,b0,e4,c0,a0,m9],0x100040000002f0018006906900200204000202069069006902),
([h8,c7,c6,b0,d5,c0,c9,c5],0x10000000000000000000000000004e0),
([d7,c7,c6,b0,d5,c0,c9,c5],0x10000000000000000000000000004e0),
([d7,c7,c6,b0,d5,e4,a0,c5],0x1000000000000000000000000000404),
([h8,c7,c6,b0,r5,c0,a0,c5],0x100000000000000000001de000000000),
([d7,c7,c6,b0,r5,c0,a0,c5],0x100000000000000000007c000000000),
([d7,c7,d6,b0,d5,c0,a0,c5],0x100000000000000000007000000000),
([d7,d2,c6,b0,d5,c0,a0,c5],0x100000000000000200000000000000),
([h8,c7,c6,b0,d5,c0,a0,c5],0x100000000000000000005000000000),
([c8,m8,c6,b0,d5,c0,a0,c5],0x1018040028000001801800007f000001a40000007f000),
([l5,c7,c6,b0,d5,c0,a0,c5],0x10000000000000000000500000038000),
([k4,c7,c6,b0,d5,c0,a0,c5],0x1000000000000000000050000001cb000),
([d7,c7,d6,b0,e4,c0,a0,c5],0x100000000000000000007000000000),
([d7,d2,c6,b0,e4,c0,a0,c5],0x1000000000000002000007c000000000),
([h8,c7,c6,b0,e4,c0,a0,c5],0x100000000000000000005000000000),
([d7,c7,c6,b0,O3,c0,a0,c5],0x100000000000000000007c000000000),
([d7,c7,c6,b0,f6,c0,a0,c5],0x100000000000003f0000029a07c00000000404),
([c8,m8,c6,b0,e4,c0,a0,c5],0x100040000002f0000069000005400000069000),
([l5,c7,c6,b0,e4,c0,a0,c5],0x10000000000000000000500000049000),
([A9,c7,c6,b0,e4,c0,a0,c5],0x100000000000000000005000000000),
([k4,c7,c6,b0,e4,c0,a0,c5],0x1000000000000000000050000001cb000),
([d7,c7,c6,b0,c0,n4,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,n6,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,O8,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,d5,i8,a0,c5],0x10000280000003a00002000002880028800002b000),
([c8,c7,c6,b0,c0,m0,a0,c5],0x100000000000005000005a0005a0002b0000),
([c8,c7,c6,b0,c0,O9,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,F3,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,F1,a0,c5],0x102e000000000000000000000000000),
([c8,c7,c6,b0,c0,F4,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,k0,a0,c5],0x1001d0000000000000001904b0000000000),
([c8,c7,c6,b0,c0,k0,a0,c5],0x1000000000000000007070000000000),
([c8,d2,c6,b0,c0,q6,a0,c5],0x1000000000000000004b00000000000),
([c8,c7,c6,b0,c0,q6,a0,c5],0x1000000000000000004be00000000000),
([c8,c7,c6,b0,c0,P8,a0,c5],0x1000000000000000007070000000000),
([c8,c7,c6,b0,c0,Q0,a0,c5],0x1000000000000000001ed01ed0000000000),
([c8,c7,c6,d1,c0,a0,j1,c5],0x100007904b04b0039b000000020000039b0000003a900),
([c8,c7,c6,d1,c0,a0,y4,c5],0x101800018004b0000000000000070000002b00),
([c8,c7,c6,d1,c0,a0,p0,c5],0x101c000000390000000100000000000000),
([c8,c7,c6,b0,c0,Q3,a0,c5],0x10000000000000000002a0000000000),
([c8,c7,c6,b0,c0,Q4,a0,c5],0x103000000000000000000000005c0000),
([c8,c7,c6,b0,c0,d4,c9,a0],0x1004e00000103003030301b01ee03000000301b01b01ee01ee001b1ee01b),
([c8,c7,c6,b0,c0,e7,c9,c5],0x1000000000000001b000002e000000000),
([c8,c7,c6,b0,c0,o9,a0,c5],0x1000000000001e0001b001e002a04000000000),
([c8,c7,d6,b0,c0,i5,a0,c5],0x1001e000000000004b0000070000002b0000),
([c8,c7,d6,b0,c0,e7,a0,c5],0x1001e000000002b8000000007000000490000),
([c8,d2,c6,b0,c0,e7,a0,c5],0x1001e000000002ad0002000000000002b0000),
([c8,c7,c6,b0,c0,i5,a0,c5],0x10000400000000020000070000002b0000),
([c8,c7,c6,b0,d5,o8,a0,c5],0x10040028f0000003a000020000070000002b000),
([c8,c7,d6,b0,c0,s9,a0,c5],0x100000000010004b0000000000002ec0002ec0),
([c8,c7,c6,b0,c0,s9,a0,c5],0x100000000010004b0000000000002ec0002ec0),
([c8,c7,h7,b0,c0,d4,a0,c5],0x10300000000029f000000000005a0004900018f0),
([c8,c7,c6,b0,c0,Q9,a0,c5],0x1000004000002f00020000070000002b0000),
([c8,c7,c6,b0,c0,R1,a0,c5],0x1000004000002f00040000070000002b0000),
([c8,c7,d6,b0,c0,d4,a0,c5],0x10001e000000000180000000000004900018f0),
([c8,d2,c6,b0,c0,d4,a0,c5],0x10001e0000100100020000000000002b0001b80),
([c8,c7,d6,b0,e4,e6,a0,c5],0x100000000010001800000001a000000001b80),
([c8,c7,c6,b0,e4,e6,a0,c5],0x100040000001000200000001a000000001b80),
([c8,c7,c6,b0,c0,q8,a0,c5],0x100000000010001900010002a00019003d01b80001b803d),
([c8,c7,c6,b0,f6,t0,a0,c5],0x100040000003f000400010001990004003f03f0001b803f),
([c8,c7,c6,b0,f6,d0,a0,c5],0x100040000003f000400010001990004003f03f0001b803f),
([c8,c7,c6,f9,c0,d0,a0,c5],0x1000190000004d0001900010001ba00019004d04d0001b804d),
([c8,c7,c6,e5,c0,c9,a0,c5],0x1060000606001000030301b01b00000001b01b01b01aa01aa01b01b),
([c8,c7,c6,e5,c0,a0,c5,g6],0x100060600000000003d000600600003d00000),
([c8,c7,c6,b0,c0,S6,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,R9,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,S4,a0,c5],0x10000000000000000000000000000),
([h8,c7,d6,b0,c0,c9,a0,c5],0x10000000000001800000050000000000),
([d7,c7,d6,b0,c0,c9,a0,c5],0x10000000004f000180000000000000000),
([h8,d2,c6,b0,c0,c9,a0,c5],0x10000000001f0000500002d02d00000000002d),
([d7,d2,c6,b0,c0,c9,a0,c5],0x1000000000590000500002d02d00000000002d),
([G1,c7,c6,b0,c0,k5,a0,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,k5,a0,c5],0x10000000000000000000000000000),
([c8,T4,c6,b0,c0,c9,a0,c5],0x1028000018000000180001b002d00018000000000),
([c8,m8,c6,b0,c0,c9,a0,c5],0x1028000018000000180001b002d00018000000000),
([T3,c7,c6,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([l5,c7,c6,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([T6,c7,c6,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([k4,c7,c6,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,A1,c5],0x100004000000029029005002d02d02d029002902d02d02d02e9002902d),
([c8,c7,F2,b0,c0,a0,j1,c5],0x101e000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,p8,c5],0x100007900003be0001e01e00002d02d02d03db003db02d02d02d02e9002e902d),
([c8,c7,c6,b0,c0,a0,F5,c5],0x102d0000000007901e0003002d0001ae000000000),
([c8,c7,d6,b0,c0,a0,j1,c5],0x101e000000000000000000000000000),
([c8,d2,q5,b0,c0,a0,g7,c5],0x101a03a0000003a00000000000000000000),
([c8,c7,q5,b0,c0,a0,g7,c5],0x101a000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,P2,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,c9,g7,c5],0x100002c0003a00001d803a002c000002c0002d02d02d02e9002e902d),
([c8,c7,c6,b0,c0,c9,g7,c5],0x1000000000001d80003002d0004bc000000000),
([c8,d2,d6,b0,c0,a0,g7,c5],0x101d801d800000000000000000000000000),
([c8,c7,d6,b0,c0,a0,g7,c5],0x1018e01d800000000000000000000000000),
([c8,c7,c6,b0,c0,a0,Q5,c5],0x10000180000001801db01db00001d01d00290000001db000),
([c8,d2,c6,b0,c0,a0,y4,c5],0x101d0000000200000000000000000000),
([d7,c7,d6,b0,c0,a0,k2,c5],0x1001800000000000000000000000000),
([d7,c7,c6,b0,c0,a0,k2,c5],0x10000000000000000000000000000),
([c8,R4,c6,b0,c0,a0,m9,c5],0x1000180202001d01d0001d01d002000002000202020200202),
([c8,A5,d6,b0,c0,a0,k2,c5],0x101d01800000000000000000000000000),
([c8,A5,c6,b0,c0,a0,k2,c5],0x102000000000000000000000000000),
([A4,c7,d6,b0,c0,a0,k2,c5],0x1001800000000000000000000000000),
([A4,c7,c6,b0,c0,a0,k2,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,Q7,c5],0x10000000000000000000000000000),
([c8,c7,d6,b0,c0,a0,m9,c5],0x100001800000000002004801d00290000001db001db0),
([c8,d2,c6,b0,c0,a0,m9,c5],0x1000020001d01e000480480020002002000480202048004802),
([c8,c7,d6,b0,c0,c9,k2,c5],0x1000018000010180000018004801800290004801801801db001db029),
([c8,c7,c6,b0,c0,c9,k2,c5],0x1000000000001db0003004800029000000000),
([c8,d2,d6,b0,c0,a0,k2,c5],0x1048048000000100000000000000000000),
([c8,d2,d6,b0,c0,a0,k1,c5],0x104800000001e00000000000000000000),
([e9,c7,d6,b0,c0,a0,k2,c5],0x10048000000100000000000000000000),
([c8,d2,c6,b0,c0,a0,k2,c5],0x1048048000000100000000000000000000),
([e9,c7,c6,b0,c0,a0,k2,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,f6,a0,k1,c5],0x10480480000000000003f000004000000000),
([c8,c7,c6,f9,c0,a0,k1,c5],0x10480480000000000004d0000019000000000),
([c8,c7,c6,b0,c0,a0,m9,g6],0x1000480400000000003d0000019000000000),
([c8,c7,c6,e0,c0,a0,p0,c5],0x101c000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,i3,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,p0,c5],0x10000000000000000000000000000),
([G0,c7,c6,b0,c0,a0,i3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,w3,c5],0x10000000000000000000000000000),
([c8,c7,d6,b0,c0,a0,i3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,p4,c5],0x100000000000000300000000000000),
([c8,d2,c6,b0,c0,a0,i3,c5],0x10000000000000000000000000000),
([e9,c7,c6,b0,c0,a0,i3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,r7,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([d7,c7,c6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([c8,m8,c6,b0,c0,a0,c5,g6],0x1000280400000000003d0000019000000000),
([l5,c7,c6,b0,c0,a0,c5,g6],0x10000000000000000000000000000),
([S9,c7,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([k4,c7,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([A9,c7,c6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([c8,c7,d6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([e9,c7,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,j8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,c9,j3,c5],0x10000000003ac0000000000000000000),
([c8,c7,d6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([e9,c7,c6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,f6,a0,j3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,j3,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,f6,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,c6,f9,c0,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,a0,q7,c5],0x100180000000000003d0000019000000000),
([k4,c7,c6,b0,c0,a0,c5,g6],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,p0,g8,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,q9,c9,a0,c5],0x1028f00000000001db00030000029000000000),
([h8,c7,c6,T1,c0,c9,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d5,c0,c9,h9,c5],0x100000003900390000000000000000000),
([c8,c7,c6,r5,c0,a0,h9,c5],0x1000000000000000000001ae0000001c00),
([c8,c7,v0,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,v0,d9,b0,c0,a0,c5],0x10000000000000000000000000000),
([h8,c7,c6,c0,c9,a0,h9,c5],0x10000000000000000000000000000),
([d7,c7,c6,c0,c9,a0,h9,c5],0x10000000000000000000000000000),
([c8,c7,d6,c0,c9,a0,h9,c5],0x10039000000000001801dc1d000001dc28a000000000),
([c8,d2,c6,c0,c9,a0,h9,c5],0x1003900000000000018c1e000001f1e0000001f000),
([e9,c7,c6,c0,c9,a0,h9,c5],0x10000000000000000000000000000),
([c8,c7,c6,c0,a0,h9,p3,c5],0x10000039000000000030000000000000),
([d3,c7,d1,b0,k3,c0,a0,c5],0x1000000000000000001da000201da0000000),
([d3,c7,d1,b0,c0,d0,a0,c5],0x1000000000000400000580058004a0000001cf0),
([d3,c7,e0,b0,c0,d0,a0,c5],0x1000000000000000003d800004a0000000),
([d3,c7,d9,b0,c0,d0,a0,c5],0x10300000000000000002de00000000000),
([c8,c7,v0,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([d3,c7,b0,d5,c0,j0,a0,c5],0x1000000000000000001ec02001ec000207f0000),
([d3,c7,b0,d5,c0,d0,a0,c5],0x1000000000000000002880028804a0000001cf00),
([d3,c7,b0,e4,c0,k7,a0,c5],0x10000000040000000001c802001c800020690000),
([d3,c7,b0,e4,c0,d0,a0,c5],0x100000000400000000070004a0000001cf00),
([d3,c7,b0,c0,d0,c9,a0,c5],0x100001b01b01b000300300301b03001df01df01b01df0301b01b01b01b000),
([d3,c7,b0,c0,d0,a0,c5,g6],0x100003d00000000003d00004ba03d000003d03d000),
([c8,c7,d1,e5,k3,c0,a0,c5],0x100606060006000060600002002000560006b0006b0),
([d7,c7,d1,b0,k3,c0,a0,c5],0x100000000000000000000050000000),
([c8,c7,e0,b0,R7,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d9,b0,S5,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d1,e5,c0,d0,a0,c5],0x10060060600600006064000000000700006b006b0),
([d7,c7,d1,b0,c0,d0,a0,c5],0x100000000000000000000050000000),
([c8,c7,w1,e5,c0,d0,a0,c5],0x10101030000100006400060010001005100003ea00493ea0),
([c8,c7,j5,e5,c0,d0,a0,c5],0x103010000001006004006001000100500003eb00493eb0),
([c8,c7,e5,b0,c0,e7,a0,c5],0x10302f00000030300000001ad00300000049049000),
([c8,c7,e5,e0,c0,d0,a0,c5],0x1010103000064000601000001000105000004c000),
([c8,c7,w1,b0,c0,d0,a0,c5],0x10000000000000000000004a0000006f0),
([c8,c7,j5,b0,c0,d4,a0,c5],0x1000000105c0105c05c6001800001d0001000101d05c05c005c01d),
([c8,c7,e5,b0,c0,d4,a0,c5],0x103002f0000101010605c005c0001000100000490490018f0),
([c8,c7,e5,d9,c0,d0,a0,c5],0x1030100000010060000001000105000004c000),
([c8,c7,j5,b0,c0,d0,a0,c5],0x10305c000000100600180000100010000005c005c0),
([c8,d2,e5,b0,c0,d0,a0,c5],0x100101ad0000101001a901018c001a900000000000001a90),
([c8,c7,g9,b0,c0,e6,a0,c5],0x1001001000101005e01018005e00000000000005e0),
([c8,c7,d9,b0,c0,d0,c9,a0],0x100300000003000030000000000000003),
([c8,c7,e0,b0,c0,j0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d9,b0,c0,j0,a0,c5],0x10000000000000000000000000000),
([d7,c7,e0,b0,c0,d0,a0,c5],0x10000000000000000000001cf0000000),
([c8,c7,e0,b0,c0,d0,c9,c5],0x1001000000010000000000000000000),
([c8,c7,e0,b0,c0,d4,a0,c5],0x1000000000100001000000000000000),
([c8,c7,e0,d9,c0,d0,a0,c5],0x100000000010000000000000000000),
([c8,c7,e0,b0,c0,k7,a0,c5],0x10000000000000000000000000000),
([c8,c7,m7,b0,c0,d0,a0,c5],0x100000000040000000000000000000),
([c8,d2,e0,b0,c0,d0,a0,c5],0x1001000000010000000000000000000),
([e9,c7,e0,b0,c0,d0,a0,c5],0x10000000000000000000000000000),
([c8,c7,e0,b0,c0,e6,a0,c5],0x100000000010000000000000000000),
([d7,c7,d9,b0,c0,d0,a0,c5],0x10000000000000000000000000000),
([c8,c7,j7,b0,c0,d0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d9,b0,c0,d4,a0,c5],0x100000000000005c000000000000000),
([c8,c7,d9,b0,c0,k7,a0,c5],0x10000000000000000000000000000),
([c8,d2,d9,b0,c0,d0,a0,c5],0x10010000000100001000000000000000),
([e9,c7,d9,b0,c0,d0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d9,b0,c0,e6,a0,c5],0x1000000000100001000000000000000),
([c8,c7,l0,b0,c0,d0,a0,c5],0x10000000000000000000000000000),
([c8,c7,f9,b0,c0,d0,a0,c5],0x1000000000100001000000000000000),
([c8,c7,d1,b0,e7,d0,a0,c5],0x1030002f00000000002f001ad0005830000006b006b0),
([c8,c7,d1,b0,d4,d0,a0,c5],0x10300002f18000001000000001d058000005c06b000),
([c8,c7,d1,b0,d0,c9,a0,c5],0x1000030302f000030000000058003000000003),
([c8,c7,d1,b0,d0,a0,i3,c5],0x1000002f0000000000005800000000000),
([c8,c7,d1,b0,d0,a0,g8,c5],0x10000000000000000000000000000),
([c7,c6,f5,d1,b0,c0,a0,c5],0x1002f0000018d03a0000000000000007e0007e01c0),
([c7,c6,f5,e0,b0,c0,a0,c5],0x1000000018d003a003a000000000003a0019d003c01c0),
([c7,c6,f5,d9,b0,c0,a0,c5],0x1000000000001e000000000001e001bf0000),
([c7,c6,j2,d1,b0,c0,a0,c5],0x1002f04e04e00048068000000000000000000700),
([c7,c6,s2,d1,b0,c0,a0,c5],0x100000000000000000000000000500),
([c7,c6,j2,e0,b0,c0,a0,c5],0x1000000048006800680000000000068002e0000),
([c7,c6,s2,e0,b0,c0,a0,c5],0x10000000000000000000000000000),
([c7,c6,j2,d9,b0,c0,a0,c5],0x10000004e000001d000000000001d007a0000),
([c8,c7,b0,k3,c0,c9,a0,c5],0x1000000001b00000001b00000000000001b),
([c8,c7,b0,k3,c0,a0,i3,c5],0x10000000000000000000000000000),
([c8,c7,e5,d5,c0,d0,a0,c5],0x106060406000600000006060000070000007f07f0),
([c8,c7,e5,e4,c0,d0,a0,c5],0x1006040060004000000606000007000000690690),
([d7,c7,b0,d5,c0,j0,a0,c5],0x1000200000000000000000500007f0029d002),
([d7,c7,b0,d5,c0,d0,a0,c5],0x10000000000000000000050000006f00),
([d7,c7,b0,e4,c0,k7,a0,c5],0x100000000000000000000500006900002),
([d7,c7,b0,e4,c0,d0,a0,c5],0x100000000000000000000500000000),
([c8,c7,b0,c0,d4,d0,c9,a0],0x10030304e01b0003000103030303000300001b01b01ee01ee01ee001b),
([c8,c7,b0,c0,e7,d0,c9,c5],0x1001b000000300030303003000030001b01b01b01aa01aa001b),
([c8,c7,b0,c0,o9,d4,a0,c5],0x10300000000403b00005c3b003b001e05a3b03b003b002db02db02db003b),
([c8,c7,b0,c0,e7,d4,a0,c5],0x1030003b003b1900000000000005a000004904904900),
([c8,c7,b0,c0,o9,d0,a0,c5],0x1003b0000000040002f0402f03b0004a404001b01b01b01aa01aa001b),
([c8,d2,b0,c0,e7,d0,a0,c5],0x100003b0000000001ad001ad0000190000002b000),
([c8,c7,b0,c0,i5,e6,a0,c5],0x100004000400000000000070000002b000),
([c8,d2,b0,c0,d4,d0,a0,c5],0x1000003b1800000010010100000000001d901d9000),
([c8,c7,b0,c0,d4,e6,a0,c5],0x10000041800000000101000000000018f02b000),
([c8,c7,b0,c0,q8,d0,a0,c5],0x100019003d0000000010100001904a00003d01b8029b0003d),
([c8,c7,e5,c0,d0,c9,a0,c5],0x1060001b0303006030030103003000500001b01b01b01b01aa01aa01b),
([c8,c7,e5,c0,d0,a0,c5,g6],0x1000603d60601906000010000606060006003d03d03d03d029b029b03d),
([c8,c7,b0,c0,T5,c9,a0,c5],0x10000000000000000000000000000),
([c8,c7,b0,c0,j0,c9,a0,c5],0x10000000000000000000000000000),
([h8,c7,b0,c0,d0,c9,a0,c5],0x100001b01b01b000000001b0000500000001b0001b),
([d7,c7,b0,c0,d0,c9,a0,c5],0x100001b01b01b000000001b00001cf00000001b0001b),
([c8,c7,b0,c0,d4,c9,a0,c5],0x1000001803b00000005c0006c005a0000000000),
([c8,c7,b0,c0,k7,c9,a0,c5],0x100001b001b0000000000001c800000000001b),
([c8,d2,b0,c0,d0,c9,a0,c5],0x10000003b00000001a900002c04a0000000000),
([e9,c7,b0,c0,d0,c9,a0,c5],0x100001b01b01b000000001b00001cf00000000001b),
([c8,c7,b0,c0,e6,c9,a0,c5],0x1000000400000005e000001a002900000000),
([c8,c7,b0,c0,d0,k5,a0,c5],0x10000000000000000000000000000),
([c8,c7,b0,c0,d0,a0,j1,c5],0x100000000000000039a0000000000000),
([c8,d2,b0,c0,d0,a0,g7,c5],0x104a02c002c02c00000000002c0000000000000),
([c8,c7,b0,c0,d0,a0,g7,c5],0x104a03002c0000000000030000000000000),
([c8,c7,b0,c0,e6,a0,k2,c5],0x102018001804b001800000100018000001a00000000),
([c8,c7,b0,c0,d0,a0,k2,c5],0x1003001800000000100030000000000000),
([c8,c7,b0,d5,d0,a0,g8,c5],0x10000000000000000000000000000),
([c8,c7,b0,c0,d0,a0,i3,c5],0x1000004040000000040004a000000000004),
([c8,c7,b0,c0,d0,a0,p0,c5],0x1000001000000000100000000000000),
([d7,c7,b0,c0,d0,a0,c5,g6],0x100003d003d000000003d000000000003d0003d),
([c8,c7,b0,c0,d0,a0,j8,c5],0x10000000000000000000000000000),
([c8,c7,b0,c0,d4,a0,g8,c5],0x1000003b00000000000000000000000),
([c8,c7,b0,c0,k7,a0,j3,c5],0x10000040000000000001c8000000000004),
([c8,c7,b0,c0,d0,a0,j3,c5],0x100000400000000040004a000000000004),
([c8,c7,b0,c0,d4,a0,q7,c5],0x1018018000000180018001800018019e1801800018001801801802fe02fe00),
([c8,c7,b0,c0,d0,a0,q7,c5],0x103d018002fe019000190000119003d01801801900019003d03d03d03d029b003d),
([c8,c7,b0,d0,c9,a0,p3,c5],0x100000003030304000003000070000000003),
([c8,c7,c0,d0,c9,a0,h9,c5],0x1000000030303030000000003a84c80000000003),
([c7,c6,f5,b0,d5,c0,a0,c5],0x10040018d0000003a000028b0007f007f000028b0028b001bd0),
([c7,c6,f5,b0,e4,c0,a0,c5],0x100040000002f0000028c000690069000028c0028c000),
([c7,c6,f5,b0,c0,c9,a0,c5],0x1018d00000000000001b00290001b000003c01ea000),
([c7,c6,f5,b0,c0,a0,c5,g6],0x100018d040000000018d003d000003d000018d001eb000),
([c8,c6,y3,b0,c0,a0,g7,c5],0x101a000000000000000000000000000),
([d7,c6,d1,b0,n0,c0,a0,c5],0x1000000000070000000070005000070007),
([c8,c6,d1,b0,n0,d0,a0,c5],0x10002e000001fe06e05800000006e70058070006e01fe0580006e1fe),
([c7,c6,d1,b0,s7,c0,a0,c5],0x10000007e000000000000000007e00003c02f),
([c7,c6,j2,b0,d5,c0,a0,c5],0x104e040048000004e06800007f000007f0000007000),
([c7,c6,s2,b0,d5,c0,a0,c5],0x100000000000000000000000005000),
([c7,c6,j2,b0,e4,c0,a0,c5],0x100040000002f000006900000690000007000),
([c7,c6,B0,b0,c0,c9,a0,c5],0x104800004e000000000000001b0000002e000),
([c7,c6,j2,b0,c0,c9,a0,c5],0x104800004e000000000000001b0000002e000),
([c7,c6,j2,b0,c0,a0,c5,g6],0x10004804000000004800000003d0000480019000),
([d7,c6,d1,b0,c0,d8,a0,c5],0x100000000000000000000050000000),
([c8,c6,r6,b0,c0,e3,a0,c5],0x100000000029e00000001bf001e00050000000),
([c8,c6,f7,b0,c0,e8,a0,c5],0x10000000000005f0000000000000000),
([c8,c6,e5,b0,c0,d8,a0,c5],0x1001000100101000101bc000000001a801a80000001a80),
([c8,c6,d9,b0,c0,d8,c9,a0],0x1002bd00000002bd0005b02bd000000000002bd0000),
([d7,c6,e0,b0,c0,d8,a0,c5],0x100000000038a000000000000500038a00002e),
([c8,c6,e0,b0,c0,d8,c9,c5],0x10000000000000000000000000000),
([c8,c6,e0,b0,c0,e3,a0,c5],0x1000000000000000019d0000050000000),
([c8,c6,e0,d9,c0,d8,a0,c5],0x10000000000000000000000000000),
([c8,c6,m7,b0,c0,d8,a0,c5],0x100000000000000000000050000000),
([c8,d6,e0,b0,c0,d8,a0,c5],0x1000000000000000000019d0019d0000000),
([e9,c6,e0,b0,c0,d8,a0,c5],0x100000000000000000000050000000),
([c8,c6,e0,b0,c0,e8,a0,c5],0x1000000000000000000010020000000),
([d7,c6,d9,b0,c0,d8,a0,c5],0x10000000002dd00002dd000000000002dd00007a),
([c8,c6,m6,b0,c0,d8,a0,c5],0x1001e000001e01bc019d0201e0019d00019d00050019d0505019d0200019d),
([c8,c6,j7,b0,c0,d8,a0,c5],0x10000000000000000000000000000),
([c8,c6,d9,b0,c0,e3,a0,c5],0x100000000000000001bf000000000000),
([c8,d6,d9,b0,c0,d8,a0,c5],0x100000000000000000001bf000000000),
([e9,c6,d9,b0,c0,d8,a0,c5],0x10000000000000000000000000000),
([c8,c6,d9,b0,c0,e8,a0,c5],0x100000000000000000001000000000),
([c8,c6,y6,b0,c0,d8,a0,c5],0x10000000000000000000000000000),
([c8,c6,l0,b0,c0,d8,a0,c5],0x10000000000000000000000000000),
([c8,c6,f9,b0,c0,d8,a0,c5],0x1000000000000000000001f900000000),
([c8,c6,d1,b0,d8,d0,a0,c5],0x10002e000001a80000000006e00000007e00001a8),
([c7,c6,d1,b0,n5,c0,a0,c5],0x10000000000000000000000000000),
([c8,c6,b0,n0,c0,a0,i3,c5],0x100000000000000000000000500000),
([d7,c6,b0,d5,c0,y8,a0,c5],0x1000000000000000000005000070038b007),
([d7,c6,b0,d5,c0,d8,a0,c5],0x10000000000000000000050000001af00),
([d7,c6,b0,e4,c0,s5,a0,c5],0x10000000000000000000050000700007),
([d7,c6,b0,e4,c0,d8,a0,c5],0x100000000000000000000500000000),
([c8,c6,b0,c0,v7,e3,a0,c5],0x103e002d80000007b0000029e19c0019c002905019c0019c019c019c019c03df003df),
([c8,c6,b0,c0,k0,e8,a0,c5],0x100007b000000000000000000000000),
([c8,c6,b0,c0,e3,e8,a0,c5],0x1000007b2c00000000000000000000000),
([c8,c6,b0,c0,d8,e7,a0,c5],0x102e0400000000000002e00050000002b0000),
([c8,c6,b0,d5,d8,d0,a0,c5],0x10000000000000100002000000000003dc),
([c8,c6,b0,c0,d8,d4,a0,c5],0x100019000000000010000500000002bb00002bb),
([c8,c6,b0,c0,e3,d0,a0,c5],0x10000003b0000000100005005000001ff00003dd),
([c8,c6,b0,c0,e3,P6,a0,c5],0x102e01a000190000000001e001a0001a0500505050502001a),
([h8,c6,b0,c0,d8,c9,a0,c5],0x100001de01de01de000000001de0000500000001de0002e),
([d7,c6,b0,c0,d8,c9,a0,c5],0x1000029c029c029c00000005b029c00005000000029c0002e),
([c8,c6,b0,c0,e3,c9,a0,c5],0x1000002c03e000000029e000290050000000000),
([c8,d6,b0,c0,d8,c9,a0,c5],0x100002902902900000003de0290002902900290000029000),
([e9,c6,b0,c0,d8,c9,a0,c5],0x100001fd01fd01fd00000005b01fd0000500000001fd000),
([c8,c6,b0,c0,e8,c9,a0,c5],0x100003e007b00000002990000020000000000),
([c8,c6,b0,c0,d8,y7,a0,c5],0x10000029029000000002900029029000000029000),
([c8,c6,b0,c0,d8,k5,a0,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,e8,a0,g7,c5],0x10702c0019804b0190000000000000000000000),
([c8,c6,b0,c0,d8,a0,m9,c5],0x100190029180291d00200001801e0029002902900050050505029020029),
([c8,c6,b0,c0,e3,a0,k1,c5],0x101802e0003b00000001e00001a0000500505050502001a),
([c8,c6,b0,c0,d8,a0,i3,c5],0x1000002bc02bc000000002bc0005000000002bc000),
([c8,c6,b0,c0,d8,a0,p0,c5],0x105b000000000000000000000000000),
([d7,c6,b0,c0,d8,a0,c5,y2],0x10000000000000000000000000000),
([d7,c6,b0,c0,d8,a0,c5,g6],0x100002b900000000002b9000000000002b900019),
([c8,c6,b0,c0,d8,a0,j8,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,e3,a0,g8,c5],0x1000003b00000000000000000000000),
([c8,c6,b0,c0,s5,a0,j3,c5],0x1000001ed00000000000050000005001ed000),
([c8,c6,b0,c0,d8,a0,j3,c5],0x1000001ed0000000001ed0005000000001ed000),
([c8,c6,b0,c0,e3,a0,s8,c5],0x1019802c1be00002d8002c002c002c00001eb2c01a2c001902c002c02c002c03e8003e8),
([c8,c6,b0,c0,e7,w2,a0,c5],0x1000019000000700000070005050005003c000),
([c7,c6,d1,b0,c0,g4,a0,c5],0x10000000000004000000000007e007e003c0),
([c7,c6,e0,b0,c0,g4,a0,c5],0x1000000000000000000000004b800003c02e),
([c7,c6,d9,b0,c0,g4,a0,c5],0x102e00000000000000000000004b9000001e),
([c7,c6,d1,b0,c0,i4,a0,c5],0x100000000000000000000000000070),
([c7,c6,F0,b0,c0,i4,a0,c5],0x10000000000000000000000000000),
([c7,c6,e0,b0,c0,i4,a0,c5],0x10000000000000000000000000000),
([c7,c6,e0,b0,c0,s3,a0,c5],0x10000000000000000000000000000),
([c7,c6,d9,b0,c0,i4,a0,c5],0x10000000000000000000000000000),
([c8,c6,c0,d8,c9,a0,h9,c5],0x100000001ae01ae01ae01ae0000000001bc1dc00000001ae00),
([c7,c6,b0,d5,c0,E8,a0,c5],0x1000400000000000000028b0000028b00038b004),
([c7,c6,b0,d5,c0,g4,a0,c5],0x100040000000000000000000028b0003c00),
([c7,c6,b0,e4,c0,E9,a0,c5],0x10004000004000000000028c00200028c0003aa004),
([c7,c6,b0,e4,c0,g4,a0,c5],0x1000400000400000000000000028c0003c00),
([c7,c6,b0,d5,c0,i4,a0,c5],0x100000000000000000000000000700),
([c7,c6,b0,e4,c0,n6,a0,c5],0x100000000000000000069002000000700),
([c7,c6,b0,e4,c0,i4,a0,c5],0x100000000000000000000000000700),
([c7,c6,b0,c0,n4,i4,a0,c5],0x10000000000000000000000000000),
([c7,c6,b0,c0,g4,c9,a0,c5],0x1000001ea01ea0002e002e005b2e002e00001b00001ea01ea0389038902e02e),
([c7,c6,b0,c0,g4,a0,c5,g6],0x10000001900000000000003d000003bd000019),
([c7,c6,b0,c0,p7,c9,a0,c5],0x1000000000000000000001b00001dd001dd00),
([c7,c6,b0,c0,i4,c9,a0,c5],0x1000000000000019a000000000000000),
([c7,c6,b0,c0,i4,a0,c5,y2],0x10000000000000000000000000000),
([c7,c6,b0,c0,i4,a0,c5,g6],0x10000000000000000000000000000),
([c8,e5,b0,c0,d8,d0,a0,c5],0x1001001000010001010001a80101bc0001a8000000001a8),
([c8,e0,b0,c0,d8,d0,a0,c5],0x100000000000001000000000000000),
([c8,d9,b0,c0,d8,d0,a0,c5],0x1000000000000010000010000000000),
([c8,b0,c0,d8,e7,d0,a0,c5],0x100004000000004004000000000002b000),
([c8,b0,c0,d8,d4,d0,a0,c5],0x100000190000000000000101000002bb02bb000),
([c8,b0,c0,d8,d0,c9,a0,c5],0x1000000401df01df01df0000000001a8001df0000001df00),
([c8,b0,c0,e7,d0,w2,a0,c5],0x103001fb00001900000000700003030305050501fb01cf1fb070),
([c8,f2,c7,c6,d1,b0,d5,a0,c5],0x10000000000000000000002e8000000000000000),
([c8,f2,c7,c6,d1,d9,c0,a0,c5],0x10000000280000001d000000002df000000000000000),
([c8,g0,c7,c6,d1,b0,d5,a0,c5],0x1000000000000000000000000000000000000),
([c8,g0,c7,c6,d1,d9,c0,a0,c5],0x10000000280000001d00000000000000000000000),
([c8,f2,c7,c6,b0,d5,c0,c9,c5],0x100002800000000000000000298000000000000000),
([c8,d2,c7,c6,b0,e4,c0,c9,a0],0x10000000000000000000000078003e00000000000),
([c8,z2,c7,c6,b0,d5,c0,c9,c5],0x100002800000000000000000000000000000000),
([c8,g0,c7,c6,b0,d5,c0,c9,c5],0x100002800000000000000000000000000000000),
([c8,f3,c7,c6,d1,c0,c9,a0,c5],0x1000000000000003000000000079003e0000000000),
([c8,f3,c7,c6,d1,c0,a0,i3,c5],0x100000000000000000000000790000000000000),
([c8,f3,c7,d6,b0,c0,c9,a0,c5],0x10000000000000000000000001e000000000000),
([c8,z2,c7,d6,b0,c0,c9,a0,c5],0x10280000000028a00000000029000000000000000000),
([c8,g0,c7,d6,b0,c0,c9,a0,c5],0x100000000028a00000000290000000000000000000),
([c8,c7,h7,c6,d1,b0,d5,a0,c5],0x100000000000000000000000000002e800000000),
([c8,c7,h7,c6,d1,d9,c0,a0,c5],0x1000000019f00000029f0000000000000002df00000000),
([c8,d2,c7,c6,c0,c9,a0,h9,c5],0x100000000000000000001ae1f0000001ae00000001f0000),
([c8,c7,i0,c6,d1,c0,c9,a0,c5],0x1000006000000000301b000001b0000000000000000),
([c8,c7,i0,c6,d1,c0,a0,i3,c5],0x100000060006000000000000000000000000000),
([c8,d2,i0,c6,b0,c0,c9,a0,c5],0x1039000000005900000000018c000000000000000000),
([c8,c7,d6,c6,b0,e4,c0,c9,a0],0x10000000000000000069001b00000000000000000),
([c8,c7,v4,c6,b0,d5,c0,c9,c5],0x1000019f00000000000000000000000029800000000),
([c8,c7,h7,c6,b0,d5,c0,c9,c5],0x1000019f00000000000000000000000029800000000),
([c8,d2,v4,c6,b0,c0,c9,a0,c5],0x1019f000000001e00000000000000000003e00000000),
([c8,d2,h7,c6,b0,c0,c9,a0,c5],0x1019f000000003e9000000000000000000000000000),
([h8,c7,d6,c6,b0,c0,c9,a0,c5],0x1000000000000000000000000000000000000),
([d7,c7,d6,c6,b0,c0,c9,a0,c5],0x1000000000000000000000000000000000000),
([c8,c7,d6,c6,c0,c9,a0,h9,c5],0x100390000000000001dc0000000000000000000000),
([c8,d2,c7,b0,c0,d0,c9,a0,c5],0x100006c000000000000004a00000304a0000000000001b),
([c8,d2,c6,y3,b0,c0,c9,a0,c5],0x1018d000000001f0000000000000001a00002d0000002d00),
([d3,c7,c6,d1,b0,c0,c9,a0,c5],0x100000000000000000003001b0006d0003e000002e001ea00),
([d3,c7,c6,d1,b0,c0,a0,i3,c5],0x1000000000000000000000006d0000000000000),
([d3,c7,c6,d9,b0,c0,c9,a0,c5],0x100000000000000000000001bb000002d000000000),
([c8,c7,c6,d1,b0,A6,c0,a0,c5],0x1000000000000000000004b000006d00000000000),
([c8,c7,c6,e0,b0,c0,i8,a0,c5],0x1000000000000003a000000000000003d800000000),
([c8,c7,c6,d9,b0,c0,i8,a0,c5],0x100000000000000000000000000002de00000000),
([c8,c7,c6,d1,b0,c0,e7,a0,c5],0x100000000000004000000000006d02e005000000000),
([c8,c7,c6,d9,b0,c0,e7,a0,c5],0x1000000000000000000000000189000000000000),
([c8,c7,c6,e0,b0,c0,o8,a0,c5],0x1000000000000003a00000000007d000000000000),
([c8,c7,h7,d9,b0,c0,d0,a0,c5],0x1000000000029f0000000000000000002de00000000),
([c8,c7,c6,d9,b0,c0,o8,a0,c5],0x1000000000000000000000000189000000000000),
([c8,c7,c6,d1,b0,d0,a0,i3,c5],0x1000002f0000000000000000000000000000000),
([d3,c7,c6,b0,d5,c0,c9,a0,c5],0x100000000000000000000000298018a000000000000),
([d3,c7,c6,b0,e4,c0,c9,a0,c5],0x1000000000000000000001b000078003e00000001ea000),
([d3,c7,c6,b0,c0,c9,a0,p3,c5],0x1000000000000000000003000007000000002e000),
([c8,c7,c6,b0,c0,i8,c9,a0,c5],0x100000000000001f0000000000000001df00000000),
([c8,c7,c6,b0,c0,T2,c9,a0,c5],0x100000000000001f0000000300007000000000000),
([c8,d2,c6,b0,c0,e8,c9,a0,c5],0x100003e003e000000000000000002c07000000002d0000),
([c8,c7,c6,b0,c0,e8,c9,a0,c5],0x100003e000000000000000000007000000000000),
([c8,c7,c6,b0,c0,q9,c9,a0,c5],0x100000000000007900000003000003e0290000000000),
([c8,c7,c6,b0,c0,o8,c9,a0,c5],0x100000000000002eb0000000000003e00000000000),
([c8,c7,c6,b0,c0,d4,c9,a0,c5],0x100000180000000000000000000000001b0000000),
([c8,c7,d6,b0,c0,e6,c9,a0,c5],0x10000001e00000005e0000180200000000290000000000),
([c8,c7,d6,b0,c0,d0,c9,a0,c5],0x10000001e0000000000030000000000000000000),
([c8,d2,c6,b0,c0,d0,c9,a0,c5],0x10000001e00000001a9000005000000000000000000),
([c8,c7,c6,b0,c0,e6,c9,a0,c5],0x100001b0000000005e00000200000000290000000000),
([c8,d2,c6,b0,c0,c9,a0,F6,c5],0x1001d802d000000000001e000000000002d00000002d0000),
([c8,d2,c6,b0,c0,c9,a0,g7,c5],0x1000000000000001f000000000000000002d00000),
([c8,c7,d1,b0,A6,k3,c0,a0,c5],0x10000000002000000000000000001da0000000000),
([c8,c7,d1,b0,c0,e7,d0,a0,c5],0x1000000000000000004004000000580005000006b00490),
([c8,c7,d9,b0,c0,e7,d0,a0,c5],0x1030000000000000000000000002de00000000000),
([c8,c7,b0,c0,d4,d0,c9,a0,c5],0x10000003b001801b000000000000000000001b0000000),
([c8,c6,b0,c0,d8,d0,c9,a0,c5],0x1000002e040000000000001a80000005000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D7 : List StD := ([
([d3,f3,d1,d0,a0,c5],0x1030000000005800000),
([f4,d2,b0,c0,d4,a0],0x103b19e00001d0000000000),
([d3,d2,b0,c0,d4,a0],0x103b19e00001d0000000000),
([c8,d2,d1,b0,d4,a0],0x10181cc05d05d00002c01d00005d000),
([e9,c7,d1,b0,d4,a0],0x103180000006e06e00005c000),
([c8,d2,e5,c0,d4,a0],0x103b4e00018c10100000002b002b0),
([d7,d2,b0,c0,d4,a0],0x10182da00001d0000000000),
([e9,d2,b0,c0,d4,a0],0x103b180000100000001d9000),
([c8,d2,b0,c0,d4,a0],0x103b180000100000002b000),
([c8,d2,f7,d0,a0,c5],0x1000005f0000000000),
([c8,c7,f7,d0,a0,c5],0x1000007900000700000),
([d3,c6,l9,c0,a0,c5],0x100002f000000500000),
([f4,c6,f7,c0,a0,c5],0x1000005f0000000000),
([d3,c6,f7,c0,a0,c5],0x100000790000000000),
([f4,q5,b0,c0,a0,c5],0x100001e00000000000),
([l4,d6,b0,c0,e3,a0],0x1019c2c00000000000000),
([d7,d6,b0,c0,e3,a0],0x1019c7a00007a0000000000),
([e9,d6,b0,c0,e3,a0],0x1019c2c00000000000000),
([n7,c6,f7,c0,a0,c5],0x1000005f0000000000),
([f4,b0,e8,d0,a0,c5],0x1000000000000000),
([d3,b0,e8,d0,a0,c5],0x1000000000000000),
([l8,h7,b0,c0,a0,c5],0x1000000000000000),
([H0,d6,b0,c0,a0,c5],0x1000028a00000000000),
([l8,d6,b0,c0,a0,c5],0x1000000000000000),
([f3,c6,d1,g4,a0,c5],0x102e000000000200007e0),
([c7,d6,b0,c0,l6,a0],0x107b2c000000000018e018e000),
([c7,d6,b0,c0,n4,a0],0x1000000000000000),
([f2,E7,b0,c0,a0,c5],0x1000000000000000),
([f2,s6,b0,c0,a0,c5],0x10280001e03a0000000000),
([c8,b0,i9,d0,a0,c5],0x10001ad003a07b002ac02ac00002ac00),
([c8,b0,c0,e3,d4,a0],0x103b18019c2c05a00000100002dc000),
([e9,b0,c0,d8,d4,a0],0x103b180000000100002bb000),
([c8,f7,e8,d0,a0,c5],0x1000000005f0000000),
([c8,g9,d8,e6,a0,c5],0x1060000001012f900000002b),
([c8,e5,e8,d0,a0,c5],0x106000000101fa100000002b),
([n7,b0,e8,d0,a0,c5],0x1000000000000000),
([d7,b0,d8,e6,a0,c5],0x1000000000000000),
([d7,b0,e8,d0,a0,c5],0x1000000000000000),
([c8,b0,e3,e6,a0,c5],0x10000019c2c03b000100003c800),
([e9,b0,d8,e6,a0,c5],0x1000000000000000),
([e9,b0,e8,d0,a0,c5],0x1000000000000000),
([c8,b0,d8,d0,k5,c5],0x1000000000000000),
([c8,b0,e8,e6,a0,c5],0x1000000000000000),
([c8,b0,e8,d0,a0,c5],0x1000000000000000),
([c8,l0,d8,d0,a0,c5],0x1000000000000000),
([c7,G5,b0,c0,a0,c5],0x10280001d06800000007000),
([c7,U4,b0,c0,a0,c5],0x10000000000007000),
([d2,b0,j4,d0,a0,c5],0x102af00000000000000),
([c7,b0,g4,e6,a0,c5],0x102af000000000007000),
([c7,b0,i4,e6,a0,c5],0x1000000000000000),
([c6,U9,b0,c0,a0,c5],0x1000000000000000),
([c6,V5,b0,c0,a0,c5],0x1000000000000000),
([c6,b0,c0,w5,a0,c5],0x10190000004e01f4e0000000),
([c6,b0,c0,H1,a0,c5],0x1003c0000000000000),
([c6,b0,i4,e8,a0,c5],0x1000000000000000),
([c6,b0,p7,d8,a0,c5],0x1000000000000000),
([f5,b0,c0,i8,a0,c5],0x10190000001f01f0000000),
([f5,b0,c0,a0,s4,c5],0x1050004050400002f005001fb0),
([b0,s3,d8,d0,a0,c5],0x1000000000000000),
([c8,d2,c7,d1,b0,d4,a0],0x10001d000028e028e0000000000000),
([c8,f3,c7,d1,d4,a0,c5],0x1030000000028e000000000000),
([d3,c7,c6,e0,d9,c0,c9],0x1000000000000000000000),
([h8,c7,c6,e0,d9,c0,c9],0x1000000000000000000000),
([d7,c7,c6,e0,d9,c0,c9],0x1000000000000000000000),
([c8,c7,d6,e0,d9,c0,c9],0x1000000000000000000000),
([c8,d2,c6,e0,d9,c0,c9],0x1000000000000000000000),
([e9,c7,c6,e0,d9,c0,c9],0x1000000000000000000000),
([c8,d2,c6,d1,b0,d4,a0],0x1005d01000018c00000000005d0005d0),
([d3,f2,c6,b0,f6,a0,c5],0x1028000000003f00004000004000),
([d3,f2,c6,f9,c0,a0,c5],0x1028000000004d0000190000019000),
([d3,f3,c6,d1,d5,a0,c5],0x10000000000004b0000007e000),
([d3,f3,c6,d1,e4,a0,c5],0x1000000000000790000007e000),
([d3,f3,c6,b0,f6,a0,c5],0x1000000000000000000000),
([d3,G3,c6,f9,c0,a0,c5],0x1000000000000000000000),
([d3,f3,c6,f9,c0,a0,c5],0x1000000000000000000000),
([k6,c7,c6,b0,f6,a0,c5],0x1028000000003f000029a000004000),
([k6,c7,c6,f9,c0,a0,c5],0x1028000000004d00002fb0000019000),
([d3,c7,c6,b0,A8,a0,c5],0x1000000000000000000000),
([d3,c7,c6,b0,c0,r7,c5],0x1000000000000000000000),
([c8,c7,i0,d1,e7,a0,c5],0x10000002f0000000070000000),
([c8,c7,i0,d1,d4,a0,c5],0x103000600600000000700006b06b00),
([c8,c7,c6,l9,d5,a0,c5],0x101ef0000000020000700000000),
([c8,c7,d6,g9,e4,a0,c5],0x101ca0001ab000001ab060007000002b02b00),
([c8,c7,c6,g9,e4,a0,c5],0x10000000001ab020007000002b02b00),
([c8,c7,c6,I1,f6,a0,c5],0x101ab000000003f001ab0060003f00000),
([c8,c7,c6,e5,f6,a0,c5],0x106000000003f0060060003f00000),
([c8,c7,c6,B3,c0,a0,c5],0x106000000004d0060060004d00000),
([c8,c7,c6,b0,f6,a0,m9],0x1048000000003f0000400000000),
([c8,c7,c6,f9,c0,a0,m9],0x1048000000004d00001900000000),
([c8,c7,d6,b0,c0,a0,w3],0x1000000000000000000000),
([c8,d2,c6,b0,c0,a0,w3],0x1000000000000000000000),
([c8,c7,c6,d9,c0,a0,p4],0x10000000003000000000000),
([d7,c7,c6,b0,A8,a0,c5],0x1000000000000000000000),
([c8,m8,c6,b0,f6,a0,c5],0x1028000000003f0000400000000),
([c8,m8,c6,f9,c0,a0,c5],0x1028000000004d00001900000000),
([l5,c7,c6,b0,f6,a0,c5],0x1000000000000000000000),
([l5,c7,c6,f9,c0,a0,c5],0x1000000000000000000000),
([c8,c7,d6,b0,c0,c9,j3],0x1000000000000000000000),
([c8,d2,c6,b0,c0,c9,j3],0x1000000000000000000000),
([c8,c7,c6,r0,c0,a0,c5],0x101000000004d0000100000000),
([A9,c7,c6,b0,f6,a0,c5],0x1000000000000000000000),
([k4,c7,c6,b0,f6,a0,c5],0x1000000000000000000000),
([k4,c7,c6,f9,c0,a0,c5],0x1000000000000000000000),
([d7,c7,c6,b0,c0,r7,c5],0x1000000000000000000000),
([X0,c7,c6,b0,c0,r7,c5],0x1000000000000000000000),
([h8,c7,d6,c0,a0,h9,c5],0x1000000000000000000001d0),
([c8,c7,c6,q9,a0,h9,c5],0x100000001dc000301e0001dc0000000),
([d3,c7,d1,b0,d4,a0,c5],0x103000001d00000028e01d000001d000),
([d3,c7,d1,d9,d0,a0,c5],0x103000000000002fc000000000),
([f4,d2,d1,b0,d0,a0,c5],0x10000000000003000000000),
([d3,d2,d1,b0,d0,a0,c5],0x10000000000003000000000),
([d3,c7,d1,b0,e6,a0,c5],0x100000000000070002aa000002aa0),
([d3,f3,b0,c0,d4,a0,c5],0x103000000000000000001d000),
([d3,c7,b0,p9,c0,a0,c5],0x1000000000000700000002f00),
([d3,A3,b0,c0,d4,a0,c5],0x106c001e00000001d000000001d00018f),
([d3,c7,b0,c0,d4,c9,a0],0x1002cc000000300301fc01fc06c01fc0301b01b03000),
([d3,c7,b0,c0,s9,a0,c5],0x100000000000070000004b000),
([f4,d2,b0,c0,d4,a0,c5],0x106c000000000002c0000001d000),
([d3,d2,b0,c0,d4,a0,c5],0x106c000000000002c0000001d000),
([d3,c7,b0,e4,e6,a0,c5],0x10000000000007002aa000002aa00),
([d3,c7,b0,c0,q8,a0,c5],0x10000000001900049e01900003d019000),
([d3,c7,b0,f6,t0,a0,c5],0x10000000003f0004a803f00003f03f000),
([d3,c7,b0,f6,d0,a0,c5],0x10000000003f00049d03f00003f03f000),
([d3,c7,f9,c0,d0,a0,c5],0x10000000004d00049c04d00004d04d000),
([c8,d2,j5,b0,c0,d4,a0],0x101cc000105d05d601800000005d001d05d05d005d01d),
([e9,c7,j5,b0,c0,d4,a0],0x1030001006018000000100005c0005c0),
([c8,d2,e5,b0,c0,d4,a0],0x1000010105d018c05d05d000000005d0005d0),
([c8,c7,e0,b0,c0,d4,c9],0x100000100010000000000000),
([c8,c7,e0,d9,c0,d0,c9],0x10000010000000000000000),
([c8,d2,e0,b0,c0,d4,a0],0x100000100010000000000000),
([e9,c7,e0,b0,c0,d4,a0],0x100000100010000000000000),
([c8,d2,d9,b0,c0,d4,a0],0x1000000005d0000000000000),
([e9,c7,d9,b0,c0,d4,a0],0x1000000000000000000000),
([c8,d2,d1,b0,d4,d0,a0],0x101ad0005d05d01000000000005d05d000),
([c8,c7,d1,e5,e7,a0,c5],0x10302f00000039e02f001ad003000006b006b0),
([c8,c7,d1,j5,d4,a0,c5],0x100000180060060601d000060601d05c05c05c01d),
([c8,c7,d1,e5,d4,a0,c5],0x103002f05c005c06006006000060006b006b0),
([c8,c7,d1,j5,d0,a0,c5],0x10305c00018006000060000600005c05c0),
([c8,d2,d1,e5,d0,a0,c5],0x100601ad06018c0000000000600001a901a90),
([c8,c7,d1,g9,e6,a0,c5],0x1006006018006040000000700005e05e0),
([c8,c7,d1,b0,d4,c9,a0],0x10018000000000000300000003),
([c8,c7,d1,d9,d0,c9,a0],0x1003000030000000000000003),
([d7,c7,d1,b0,d4,a0,c5],0x10000001d0000000000001d000),
([d7,c7,d1,d9,d0,a0,c5],0x1000000000000000000000),
([d7,d2,d1,b0,d0,a0,c5],0x1000000000000000000000),
([d7,c7,d1,b0,e6,a0,c5],0x10000000000000007000000),
([c8,d2,f7,b0,d0,a0,c5],0x1000000000000001e90000000),
([c8,c7,f7,b0,d0,a0,c5],0x1000000000000001e90000000),
([c8,c7,j7,b0,e6,a0,c5],0x1000000000000000000000),
([c8,c7,G2,b0,d0,a0,c5],0x1000000000000000000000),
([c8,d2,b0,i9,d0,a0,c5],0x10000000000003a000000000),
([c8,c7,b0,i9,d0,a0,c5],0x10000000000004ac000000000),
([c8,c7,g9,p9,c0,a0,c5],0x100600203ce006018000000000005e05e0),
([c8,c7,b0,F9,c0,c9,a0],0x1000000000000000000000),
([d7,c7,b0,p9,c0,a0,c5],0x100000000000000000002f00),
([c8,c7,b0,c0,e7,d4,c9],0x10000300030300300030001b01aa01aa01aa001b),
([c8,d2,b0,c0,o9,d4,a0],0x10000003b001cc05d3b01cc0005a3b0002da039d039d039d003b),
([e9,c7,b0,c0,o9,d4,a0],0x1000000300303030005303b001b02db02db0001b),
([c8,d2,b0,c0,e7,d4,a0],0x10003b00000001ad00000002b02b000),
([c8,d2,b0,c0,d4,W3,a0],0x101cc0000000001d02a900000002b000),
([c8,c7,e5,c0,d4,c9,a0],0x1004e006030010300300002ba001b01b01aa01aa01aa01b),
([c8,c7,e5,c0,e7,c9,c5],0x10000030030003019b003019b001b01b01aa01aa01aa01b),
([c8,c7,e5,c0,o9,a0,c5],0x10000004000402f03b00404001b01b01aa01aa01aa01b),
([c8,d2,e5,c0,e7,a0,c5],0x1019b03b00000018c01a901ad00019000002b002b0),
([c8,c7,g9,c0,i5,a0,c5],0x1019b0400400002f905e00007000002b002b0),
([c8,d2,e5,c0,d4,a0,c5],0x106003b00001001a906000000002b002b0),
([c8,c7,g9,c0,d4,a0,c5],0x101ca004060060600606000000002b002b0),
([c8,c7,g9,e4,e6,a0,c5],0x1001ab0400400000600007000002b02b0),
([c8,c7,B3,c0,q8,a0,c5],0x101ab01ab0190001ab0000601ab0006001ab01901ab01ab01ab019),
([c8,c7,e5,c0,q8,a0,c5],0x106000006000606060006003d03d029b029b029b03d),
([c8,c7,I1,f6,t0,a0,c5],0x101ab01ab040000000601ab0006003f03f03f0388038803f),
([c8,c7,e5,f6,d0,a0,c5],0x106060400000006060006003f03f03f0388038803f),
([c8,c7,B3,c0,d0,a0,c5],0x1060601900000006060006004d04d04d039f039f04d),
([h8,c7,b0,c0,d4,c9,a0],0x1001801b00000000050000000001b),
([d7,c7,b0,c0,d4,c9,a0],0x1001800000000000000002ba0001b),
([c8,d2,b0,c0,d4,c9,a0],0x1001803b000005d0002c05a0000000006c),
([e9,c7,b0,c0,d4,c9,a0],0x1001801b0000000001f80000000001b),
([c8,c7,b0,c0,d4,c9,a0],0x1001800000000000000000001b),
([c8,d2,b0,c0,d4,a0,g7],0x1005a000000002c0002a9000002b000),
([c8,c7,b0,c0,w6,a0,c5],0x1001e0000000000000000000),
([c8,d2,b0,c0,w7,a0,c5],0x102c01e000000002c000000002b000),
([c8,c7,b0,c0,w7,a0,c5],0x10050000000000000000000),
([d7,c7,b0,c0,s9,a0,c5],0x10000000000000000004b000),
([d7,d2,b0,c0,d4,a0,c5],0x10000000000000000001d000),
([d7,c7,b0,e4,e6,a0,c5],0x10000000000000070000000),
([d7,c7,b0,c0,q8,a0,c5],0x10003d00000019000000000190003d),
([d7,c7,b0,f6,t0,a0,c5],0x10003f0000003f0000000003f0003f),
([d7,c7,b0,f6,d0,a0,c5],0x10003f0000003f0000000003f0003f),
([d7,c7,f9,c0,d0,a0,c5],0x10004d0000004d0000000004d0004d),
([c8,c7,b0,c0,H7,a0,c5],0x10000000001000000000000),
([c8,c7,b0,c0,d4,a0,j8],0x1000000000000000000000),
([c8,c7,b0,c0,d4,c9,q7],0x10000180018018018001801800018001801803cd03cd002cc),
([c8,d2,b0,c0,d4,a0,q7],0x10000180001800018018000001801803ca03ca0019e),
([e9,c7,b0,c0,d4,a0,q7],0x1000018000180001801800018003d03d02fe0003d),
([c8,c7,r0,c0,d4,a0,c5],0x101800000100001019e1000100101802ef02ef00),
([c8,c7,r0,c0,d0,a0,c5],0x10102ef00000004d01010001004d04d04d039f004d),
([c8,W6,b0,c0,d4,a0,c5],0x1030000000001d000000002b000),
([c8,c7,b0,B5,d4,a0,c5],0x106c00400000001d0007000002b000),
([c8,c7,d1,d0,a0,j1,c5],0x10000000039900000003990000039a0),
([c8,c7,d1,d0,a0,p0,c5],0x10000010000000000000000),
([c8,c7,b0,q9,d4,a0,c5],0x103000000000000000002b000),
([c8,c7,b0,d0,a0,p4,c5],0x10000302f03000030000030000003),
([c8,c7,b0,e6,a0,i3,c5],0x1000004040000400000000000),
([c8,c7,b0,e6,a0,j8,c5],0x1000000000000000000000),
([c8,c7,b0,e6,a0,j3,c5],0x100000400000400000000000),
([c8,c7,c0,d4,c9,a0,h9],0x10000018000000004ae000000003),
([c8,c7,c0,H9,c9,a0,c5],0x100003030400000003a84af000000003),
([c8,c7,d0,a0,h9,p3,c5],0x100000003030403000000000003),
([d3,c6,l9,b0,c0,a0,c5],0x100001f00000000000000003c0),
([f4,c6,f7,b0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,f7,b0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,A0,b0,c0,a0,c5],0x10000002f00000005000001e000),
([f4,c6,v9,b0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,v9,b0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,d1,b0,i8,a0,c5],0x1001cd001cd01f002803a00000006e0007e002f0),
([c7,c6,f5,b0,f6,a0,c5],0x1018d00000018d003f00003f00018d002ce000),
([c7,c6,f5,f9,c0,a0,c5],0x1018d00000018d004d00004d00018d001f9000),
([f4,c6,b0,i9,c0,a0,c5],0x1000000000000000000000),
([d3,c6,b0,i9,c0,a0,c5],0x1000000000000000000000),
([f4,c6,b0,w0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,b0,w0,c0,a0,c5],0x1000000000000000000000),
([d3,c6,b0,d5,i8,a0,c5],0x10000280000003a0000200000400),
([d3,c6,b0,c0,m0,a0,c5],0x100000000001cd0005000003c3b000),
([d3,c6,b0,c0,F3,a0,c5],0x1000000000000000000000),
([d3,c6,b0,c0,F1,a0,c5],0x102e00000000000000000000),
([d3,c6,b0,c0,F4,a0,c5],0x1000000000000000000000),
([f4,c6,b0,c0,q6,a0,c5],0x1000000000000000000000),
([d3,c6,b0,c0,q6,a0,c5],0x1000000000000000000000),
([d3,c6,d1,c0,a0,j1,c5],0x100007904b04b0039b00000002000004b0),
([d3,c6,b0,c0,a0,A1,c5],0x10000400000001db01db005002d02d02d03b005),
([d3,F2,b0,c0,a0,j1,c5],0x101e00000000000000000000),
([d3,c6,b0,c0,a0,p8,c5],0x100007900003be0001e01e00002d02d02d01e001e),
([d3,c6,b0,c0,a0,F5,c5],0x102d0000000007901e0003000001e00),
([d3,d6,b0,c0,a0,j1,c5],0x101e00000000000000000000),
([f4,q5,b0,c0,a0,g7,c5],0x10700000000000000000000),
([d3,q5,b0,c0,a0,g7,c5],0x101a00000000000000000000),
([f4,c6,b0,c0,c9,g7,c5],0x1000000000001d80003000002c00),
([d3,c6,b0,c0,c9,g7,c5],0x1000000000001d80003000002e00),
([f4,d6,b0,c0,a0,g7,c5],0x101d801d80000000000000000000),
([d3,d6,b0,c0,a0,g7,c5],0x1018e01d80000000000000000000),
([c7,c6,j2,b0,f6,a0,c5],0x1048000000480000003f00048004000),
([c7,c6,j2,f9,c0,a0,c5],0x1048000000480000004d000480019000),
([c8,d6,r6,b0,c0,e3,a0],0x107a0000007a000001bf01bf001bf07a00000),
([c8,c6,e0,b0,c0,e3,c9],0x1000000000000000000000),
([c8,c6,e0,d9,c0,d8,c9],0x1000000000000000000000),
([c8,d6,e0,b0,c0,e3,a0],0x1000000000000019d0019d000000),
([c8,d6,d9,b0,c0,e3,a0],0x100000000000001bf00000000),
([l4,c6,r6,b0,c0,a0,c5],0x102e00000000000000001bb0000),
([n7,c6,f7,b0,c0,a0,c5],0x1000000000000000000000),
([H5,c6,b0,i9,c0,a0,c5],0x1000000000000000000000),
([c8,c6,f7,i9,c0,a0,c5],0x1000000005f0000000000000),
([d7,c6,b0,i9,c0,a0,c5],0x1000000000000000000000),
([c8,c6,b0,i9,d0,a0,c5],0x1000000002ac00001fa001fa00000002ac),
([f2,c6,d1,b0,g4,a0,c5],0x1001e001e00000000000002f07e002f0),
([c8,d6,b0,c0,v7,e3,a0],0x107a00000007a02ff19c0000290290019c019c019c04aa0029),
([c8,c6,b0,c0,e3,d4,a0],0x1040000000000500500002dc00002dc),
([c8,c6,f7,c0,k0,a0,c5],0x1007b0000005f0000000000000),
([c8,c6,f7,c0,e3,a0,c5],0x102ab007b000000000000000000),
([c8,c6,H3,c0,v8,a0,c5],0x10001ba0000000000190000190000),
([c8,c6,e5,d5,d8,a0,c5],0x1060600000000000020200002b02b0),
([c8,c6,e5,c0,e3,a0,c5],0x100000600000000005000002b0),
([l4,c6,b0,c0,e3,c9,a0],0x1002c0000002e02e00000002e02e00002e),
([W4,c6,b0,c0,q6,a0,c5],0x1000000000000000000000),
([V2,c6,b0,c0,e3,a0,c5],0x102e000000001bb000000000000),
([l4,d6,b0,c0,e3,a0,c5],0x10003a000000000000000000),
([n7,c6,b0,c0,e3,a0,c5],0x102e00000000000000000000),
([H2,c6,b0,c0,v8,a0,c5],0x10000000000000000019000019),
([h8,c6,b0,c0,e3,c9,a0],0x1001be00000000000000001de0002e),
([d7,c6,b0,c0,e3,c9,a0],0x1001be00000000000000002e0002e),
([c8,d6,b0,c0,e3,c9,a0],0x1002c029000002ff0002902900290000000),
([e9,c6,b0,c0,e3,c9,a0],0x1002c00000000000000002fd000),
([V9,c6,b0,c0,e3,a0,c5],0x102e00000000000000000000),
([c8,c6,b0,c0,e3,a0,m9],0x1000000000002900050050505020029),
([d7,c6,b0,c0,q6,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,V6,a0,c5],0x1000000000002900050050505020029),
([d7,d6,b0,c0,e3,a0,c5],0x1000000000000000000000),
([h8,c6,b0,c0,e3,a0,c5],0x1000000000000000000000),
([d7,c6,b0,c0,V1,a0,c5],0x1000000000000000000000),
([d7,c6,b0,c0,v8,a0,c5],0x1000000000190000000002b900019),
([d7,c6,b0,f6,G4,a0,c5],0x100000000029a00000000029a0004),
([d7,c6,b0,f6,d8,a0,c5],0x100000000029a00000000029a0004),
([d7,c6,f9,c0,d8,a0,c5],0x10000000002fb0000000002fb00019),
([c8,c6,b0,c0,V7,a0,c5],0x1000000000000000000000),
([l5,c6,b0,c0,e3,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,e3,a0,j8],0x1000000000000000000000),
([c8,c6,b0,c0,e3,c9,s8],0x100002c002c02c01be0002c0002c002c01be02c03c9003c9),
([c8,d6,b0,c0,e3,a0,s8],0x10007a07a0007a00001eb001eb01eb007a07a02c04ab001eb),
([c8,c6,b0,c0,W7,a0,c5],0x101800000000000000000000),
([c8,c6,t9,c0,e3,a0,c5],0x101be002d8000000001f9001900000000),
([k4,c6,b0,c0,e3,a0,c5],0x1000000000000000000000),
([W2,c6,b0,c0,e3,a0,c5],0x1000000000000000000000),
([c8,c6,b0,c0,H4,a0,c5],0x1002a0000000000000000000),
([l4,c6,b0,c0,a0,s8,c5],0x1003a0000000003a0002c000001900),
([l8,c6,d1,b0,c0,a0,c5],0x1002f04e04e0002806800000000000052f0),
([v5,c6,d1,b0,c0,a0,c5],0x10000000000000000000050),
([l8,c6,e0,b0,c0,a0,c5],0x1000000028006800000001f004e000),
([v5,c6,e0,b0,c0,a0,c5],0x1000000000000000000000),
([l8,c6,d9,b0,c0,a0,c5],0x10000004e00000000001f004e000),
([c7,c6,d1,b0,j9,a0,c5],0x1000000000002b80000302ad00007e0),
([c7,c6,d1,b0,q4,a0,c5],0x1007b0000028068000000000700070),
([c7,c6,d1,b0,l6,a0,c5],0x1000000000000000007e00001e),
([c7,c6,d1,d9,g4,a0,c5],0x102e000000000000000048e00001e),
([c7,d6,d1,b0,g4,a0,c5],0x10002b80000000000000070000),
([d2,c6,d1,b0,j4,a0,c5],0x10000000000000002002c0000),
([d2,c6,d1,b0,g4,a0,c5],0x10002ad000000000000002e0000),
([c7,c6,d1,b0,j4,a0,c5],0x10000000000000000070000),
([c8,c6,c0,e3,c9,a0,h9],0x1000001be01ae00000001dc0000002e00),
([c8,c6,c0,B2,c9,a0,c5],0x100002e02e01ae00000001dc1bc0000002e00),
([h8,c6,c0,d8,a0,h9,c5],0x1000003b8000000000000001f001bc),
([d3,b0,c0,d0,a0,j1,c5],0x100000000000000039a000000),
([f4,b0,c0,d0,a0,g7,c5],0x10503002c000000000003000000),
([d3,b0,c0,d0,a0,g7,c5],0x104a03002c000000000003000000),
([f2,f5,d1,b0,c0,a0,c5],0x1002f000002803a0000000002f00052f0),
([f2,f5,e0,b0,c0,a0,c5],0x1000000028003a003a00000000050),
([f2,f5,d9,b0,c0,a0,c5],0x1000000000001e0000000000),
([f3,c6,d1,s7,c0,a0,c5],0x1000004b0000000000004b0003c0),
([c7,c6,b0,U5,c0,a0,c5],0x100007b00000000000000000),
([d2,c6,b0,w4,c0,a0,c5],0x100000680000000000003a0000),
([c7,c6,b0,w4,c0,a0,c5],0x1000006800000000000070000),
([f2,c6,b0,c0,j9,a0,c5],0x10000000000000000005000),
([f2,c6,b0,c0,l6,a0,c5],0x100000000001e000200003b01ce000),
([c7,c6,b0,V3,c0,a0,c5],0x1000000000000000000000),
([c7,c6,b0,V4,c0,a0,c5],0x1000000000000000000000),
([c7,d6,b0,n5,c0,a0,c5],0x1000000000000000000000),
([d2,c6,b0,n5,c0,a0,c5],0x1000000000000000000000),
([c7,c6,b0,V0,c0,a0,c5],0x1000000000000000000000),
([l8,c6,b0,d5,c0,a0,c5],0x104e040028000004e06800007f000005400),
([v5,c6,b0,d5,c0,a0,c5],0x10000000000000000000500),
([l8,c6,b0,e4,c0,a0,c5],0x100040000002f0000069000005400),
([I0,c6,b0,c0,c9,a0,c5],0x102800004e0000000001b002d00000),
([l8,c6,b0,c0,c9,a0,c5],0x102800004e0000000001b002d00000),
([l8,c6,b0,c0,a0,c5,g6],0x1000280400000000003d000001900),
([c7,l7,d1,b0,c0,a0,c5],0x1002f0000028068000000000700070),
([c7,l7,e0,b0,c0,a0,c5],0x100000002800680068000001f00498002cf0),
([c7,l7,d9,b0,c0,a0,c5],0x1000000000001d000001f00499000),
([f3,c6,b0,c0,j9,a0,c5],0x1000000000000000000000),
([f3,c6,b0,c0,l6,a0,c5],0x1000000000000000001e0000),
([c7,c6,b0,c0,j9,c9,c5],0x1000000000002ae0003002ae0001ea00),
([c7,c6,b0,c0,U1,a0,c5],0x1000000000001d0003001d0001ea00),
([c7,d6,b0,c0,j9,a0,c5],0x102ae01d000000002b8000000018e018e000),
([d2,c6,b0,c0,m5,a0,c5],0x1001d00000000000200001904b000),
([d2,c6,b0,c0,j9,a0,c5],0x102ae01d000000002ad000200000000),
([c7,c6,b0,c0,m5,a0,c5],0x10000400000000020000707000),
([d2,c6,b0,c0,G6,a0,c5],0x100000000000000000190000),
([c7,c6,b0,c0,G6,a0,c5],0x10000000000000000070000),
([c7,c6,b0,d5,q4,a0,c5],0x102d902d800280000006800002000700700),
([c7,c6,b0,c0,U3,a0,c5],0x1000002d8000007b00020000707000),
([c7,c6,b0,c0,U6,a0,c5],0x1000004000002f00020000707000),
([c7,d6,b0,c0,l6,a0,c5],0x1028d001d0000000000000018e0000),
([d2,c6,b0,c0,l6,a0,c5],0x1028d001d000000000000002c0000),
([d2,c6,b0,e4,j4,a0,c5],0x1000000000000002000190000),
([c7,c6,b0,e4,j4,a0,c5],0x100040000000000000070000),
([c7,c6,b0,c0,U2,a0,c5],0x1000000000000000003bd00004),
([c7,c6,b0,f6,U8,a0,c5],0x1000400000000003f00003bc00004),
([c7,c6,b0,f6,g4,a0,c5],0x1000400000000003f00003bc00004),
([c7,c6,f9,c0,g4,a0,c5],0x10001900000000004d000048f000019),
([c7,d6,b0,c0,n4,a0,c5],0x1000000000000000000000),
([d2,c6,b0,c0,n4,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,n4,a0,c5],0x1000000000000000000000),
([c7,d6,b0,c0,n6,a0,c5],0x1000000000000000000000),
([d2,c6,b0,c0,n6,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,n6,a0,c5],0x1000000000000000000000),
([c7,c6,b0,f6,G8,a0,c5],0x1000000000000000000000),
([c7,c6,b0,c0,G8,a0,c5],0x1000000000000000000000),
([c7,c6,b0,f6,i4,a0,c5],0x1000000000000000000000),
([c7,c6,f9,c0,i4,a0,c5],0x1000000000000000000000),
([c7,c6,b0,t8,c9,a0,c5],0x102800000000000001b002d001dd01dd00),
([c8,d1,e5,n0,d0,a0,c5],0x1006006000601bc006e060600006e06e01fe06e01fe01fe),
([d7,d1,b0,n0,d0,a0,c5],0x10006e0000006e06e000000006e06e00),
([c8,d1,e5,d8,d0,a0,c5],0x1006006000601bc000606000000001a801a8),
([d7,d1,b0,d8,d0,a0,c5],0x1000000000000000000000),
([c8,f7,b0,e8,d0,a0,c5],0x10000000000005f000000000),
([c8,g9,b0,d8,e6,a0,c5],0x100100100010100010180000000002f8),
([c8,e5,b0,e8,d0,a0,c5],0x100101ad0000101000101fa0000000001e9),
([c8,e0,b0,d8,e6,a0,c5],0x10000000001000000000000),
([c8,e0,b0,e8,d0,a0,c5],0x10000000001000000000000),
([c8,d9,b0,d8,e6,a0,c5],0x100000000010000100000000),
([c8,d9,b0,e8,d0,a0,c5],0x100000000010000100000000),
([c8,l0,b0,d8,d0,a0,c5],0x1000000000000000000000),
([c7,c6,c0,p7,a0,h9,c5],0x1000000000000000000001f0),
([f2,f5,b0,d5,c0,a0,c5],0x100400280000003a000028b0004005400),
([f2,f5,b0,e4,c0,a0,c5],0x100040000002f0000028c0004005400),
([f2,f5,b0,c0,c9,a0,c5],0x102800000000000001b002d005000),
([f2,f5,b0,c0,a0,c5,g6],0x100028040000000028003d000001900),
([c8,b0,c0,e3,d4,d0,a0],0x1019e040005a00000001000002dc02dc000),
([c8,e5,c0,d8,e7,a0,c5],0x1019b040000004040001bc01a8000002b0002b),
([c8,e5,d5,d8,d0,a0,c5],0x1060604060006000000006000002b02b),
([c8,e5,c0,d8,d4,a0,c5],0x102ba0040600006000001a80060002b0002b),
([c8,e5,c0,e3,d0,a0,c5],0x10060000006000000060000002b),
([l4,b0,c0,e3,d0,a0,c5],0x1000002c0000000000000000),
([c8,b0,c0,d8,d4,c9,a0],0x10018001fc01fc0000000001fc000001fc00),
([c8,b0,c0,e3,d0,c9,a0],0x10039c0402c00000000000000000),
([d7,b0,d5,d8,d0,a0,c5],0x1000000000000000000000),
([d7,b0,c0,d8,d4,a0,c5],0x10000000000000000003b000),
([d7,b0,c0,e3,d0,a0,c5],0x1000000000000000000000),
([c8,b0,k0,e8,d0,a0,c5],0x100000001d00000000000000),
([c8,b0,e3,e8,d0,a0,c5],0x1000000001d2c0000000000000),
([c8,e5,c0,e7,w2,a0,c5],0x103001fb04000000003cc003cc0305050501fb01fb01fb),
([c8,b0,c0,d0,H4,a0,c5],0x10304a002a9000000000003000000),
([c8,b0,d8,i5,e6,a0,c5],0x1000040000000000000002b00),
([c8,b0,e8,e7,d0,a0,c5],0x1000040000000001ad0000002b00),
([c8,b0,d8,d4,e6,a0,c5],0x10000041800000000101000002b00),
([c8,b0,e8,d4,d0,a0,c5],0x1000004180000000010100003c802b00),
([c8,b0,d8,e6,c9,a0,c5],0x1000000402902902900002f8002900000290),
([c8,b0,e8,d0,c9,a0,c5],0x100000040001d00001e900000000),
([c8,b0,d8,d0,k5,a0,c5],0x1000000000000000000000),
([c8,b0,e8,d0,a0,g7,c5],0x10702c0000000000000000000),
([c7,l7,b0,d5,c0,a0,c5],0x100400280000006800007f000700700),
([c7,l7,b0,e4,c0,a0,c5],0x100040000002f0000069000700700),
([c7,G7,b0,c0,c9,a0,c5],0x102800000000000001b002d003bf03bf00),
([c7,l7,b0,c0,c9,a0,c5],0x102800000000000001b002d002cf049a00),
([c7,l7,b0,c0,a0,c5,g6],0x100028040000000028003d0000049b00),
([c7,d1,b0,s7,d0,a0,c5],0x10000030000000000003af0000),
([c7,d1,b0,n5,d0,a0,c5],0x1000000000000000000000),
([c7,d1,b0,k3,g4,a0,c5],0x100030000000000000048d00020),
([c7,d1,b0,g4,d0,a0,c5],0x100000300000000000070000),
([c7,d1,b0,i4,d0,a0,c5],0x1000000000000000000000),
([c7,b0,s7,k3,c0,a0,c5],0x1000000000000000000000),
([c7,b0,n5,k3,c0,a0,c5],0x1000000000000000000000),
([c7,b0,n5,c0,d0,a0,c5],0x1000000000000000000000),
([c7,b0,c0,j9,d0,a0,c5],0x1030003000000000003001cf001cf00),
([c7,b0,c0,E8,j0,a0,c5],0x1000000000000000000000),
([c7,b0,d5,g4,d0,a0,c5],0x10000000000000000070000),
([c7,b0,c0,g4,d4,a0,c5],0x10000000000000000070000),
([c7,b0,c0,l6,d0,a0,c5],0x10000030000000000001cf0000),
([c7,b0,c0,E9,k7,a0,c5],0x100000400000000000049f02000),
([c7,b0,c0,j9,U0,a0,c5],0x1000019000000200000020005020),
([c7,b0,c0,v6,d0,a0,c5],0x1000000000000000000000),
([c7,b0,d5,i4,d0,a0,c5],0x1000000000000000000000),
([c7,b0,c0,i4,d4,a0,c5],0x1000000000000000000000),
([c7,b0,c0,n4,d0,a0,c5],0x1000000000000000000000),
([c7,b0,c0,n6,k7,a0,c5],0x1000000000000000000000),
([c7,b0,c0,n6,d0,a0,c5],0x1000000000000000000000),
([c7,b0,c0,d4,t7,a0,c5],0x1030000190000000001d01d01d01f8018f1f801d01f801d),
([c7,b0,c0,d4,G9,a0,c5],0x102ba00001900000000001d01d001d0503b0),
([c7,b0,p7,d0,c9,a0,c5],0x100001b01b01b000000001b00005000),
([c6,f5,b0,c0,a0,j1,c5],0x101e00000000000000000000),
([c6,A2,b0,c0,a0,g7,c5],0x10500000000000000000000),
([c6,f5,b0,c0,a0,g7,c5],0x103c00000000000000000000),
([c6,V8,b0,c0,e3,a0,c5],0x102e000000000000000050000),
([c6,j2,b0,c0,e3,a0,c5],0x102e000000000000000005000),
([c6,d1,b0,i4,d8,a0,c5],0x1000000000000000000000),
([c6,b0,n5,n0,c0,a0,c5],0x1000000000000000000000),
([c6,b0,n5,c0,d8,a0,c5],0x1000000000000000000000),
([c6,b0,c0,j4,e3,a0,c5],0x100019000000000000000000),
([c6,b0,c0,v6,d8,a0,c5],0x1000000000000000000000),
([c6,b0,d5,i4,d8,a0,c5],0x1000000000000000000000),
([c6,b0,c0,i4,e3,a0,c5],0x10000003b000000000000000),
([c6,b0,c0,n4,d8,a0,c5],0x1000000000000000000000),
([c6,b0,c0,n6,s5,a0,c5],0x100000070000000000000500),
([c6,b0,c0,n6,d8,a0,c5],0x1000000000000000000000),
([c6,b0,c0,g4,a0,s4,c5],0x103b0003b000000001e0002f00001fb00),
([c6,b0,c0,g4,a0,j1,c5],0x101e0001e0000000000048c000000),
([c6,b0,c0,j4,a0,g7,c5],0x10702c002c019019019000000002c000000),
([c6,b0,c0,g4,a0,g7,c5],0x103c02e002c000000000002e000000),
([c6,b0,p7,d8,c9,a0,c5],0x100001dd01dd01dd00001dd00001dd00005000),
([c8,f3,c7,c6,c0,a0,p4,c5],0x100000000003000000000000000000),
([c8,c7,i0,c6,c0,a0,p4,c5],0x100000000003000000000000000000),
([c8,f3,c7,d1,d0,a0,i3,c5],0x1000000000000000007900000000000),
([d3,f2,c6,d1,b0,d5,a0,c5],0x10000000000000000000000000000),
([d3,f2,c6,d1,d9,c0,a0,c5],0x1000000028000000000001cd0000001e0000),
([d3,c7,c6,d1,d9,c0,c9,a0],0x100000000000003000000000002e0000),
([k6,c7,c6,d1,b0,d5,a0,c5],0x10000000000000000000000000000),
([k6,c7,c6,d1,d9,c0,a0,c5],0x1000000028000000000000000000000),
([c8,c7,c6,d1,b0,m0,a0,c5],0x10000000001f00000000000028e00000001cd),
([c8,c7,c6,d1,d9,i8,a0,c5],0x1000000028000000000000002fc00000001cd),
([c8,c7,c6,d1,d9,e7,a0,c5],0x10000000000000000000000000000),
([c8,c7,d6,d1,b0,i5,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d1,b0,i5,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,d1,d9,o8,a0,c5],0x1000000028f000000000000000000000),
([d3,f2,c6,b0,d5,c0,c9,c5],0x1000028000000000000000000000000),
([d3,f3,c6,d1,c0,c9,a0,c5],0x1000000000000003000079003e000002e000),
([d3,f3,c6,d1,c0,a0,i3,c5],0x1000000000000000007900000000000),
([d3,f3,d6,b0,c0,c9,a0,c5],0x10000000000000000001e0000000000),
([d3,c7,d6,b0,e4,c0,c9,a0],0x1000000000000001b00000000000000),
([f4,d2,c6,b0,e4,c0,c9,a0],0x1000000000000000007001fd00000028d000),
([d3,d2,c6,b0,e4,c0,c9,a0],0x10000000000000000078003e000000000),
([z6,c7,c6,b0,d5,c0,c9,c5],0x1000028000000000000000000002d90000),
([k6,c7,c6,b0,d5,c0,c9,c5],0x1000028000000000000000000002d90000),
([z6,c7,d6,b0,c0,c9,a0,c5],0x10280000000000000000050000000000),
([k6,c7,d6,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([d3,c7,c6,b0,c0,a0,w3,c5],0x10000000000000000000000000000),
([d3,c7,c6,b0,c0,a0,p4,c5],0x1000000000000003000000000002e000),
([d3,c7,c6,b0,c0,c9,j3,c5],0x10000000000000000000000000000),
([c8,c7,i0,d1,d0,a0,i3,c5],0x1000002f000060000000000000000000),
([d3,c7,d6,c0,c9,a0,h9,c5],0x100000000000000000001dc000000000),
([f4,d2,c6,c0,c9,a0,h9,c5],0x100000000000000000001e0000001f000),
([d3,d2,c6,c0,c9,a0,h9,c5],0x100000000000000000001ae0000001f000),
([d3,c7,c6,c0,a0,h9,p3,c5],0x10000000000000003000000000002e00),
([c8,c7,c6,b0,c0,m0,c9,a0],0x10000000000000000000002cd0000000),
([c8,c7,c6,b0,d5,i8,c9,c5],0x1000028000001ef0000000000002cd0000000),
([c8,c7,c6,b0,d5,m0,a0,c5],0x10000000000000000000002cd0000000),
([c8,d2,c6,b0,c0,k0,c9,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,k0,c9,c5],0x10000000000000000000000000000),
([c8,c7,c6,d1,c0,a0,p8,c5],0x100007900005f00000000000000000000),
([c8,c7,d6,b0,c0,d4,c9,a0],0x100000000000300000000000000000),
([c8,d2,c6,b0,c0,d4,c9,a0],0x1000000005d000050000000000000000),
([c8,c7,d6,b0,e4,e6,c9,a0],0x10000000001ca00020000000000000000),
([c8,c7,d6,b0,c0,i5,c9,c5],0x10000000000000000000000000000),
([c8,c7,d6,b0,c0,e7,c9,c5],0x10000000000000000000000000000),
([c8,d2,c6,b0,c0,e7,c9,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,c0,i5,c9,c5],0x10000000000000000000000000000),
([c8,c7,d6,b0,e4,i5,a0,c5],0x10000000000000000000000000000),
([c8,c7,c6,b0,d5,q9,c9,c5],0x1000028f000000000000000000000000),
([c8,c7,c6,b0,d5,o8,c9,c5],0x1000028f000000000000000000000000),
([c8,c7,c6,l9,c0,c9,a0,c5],0x1000001ef00000000000000000000000),
([c8,d2,c6,f7,c0,c9,a0,c5],0x10000000005f0000000000000000000),
([c8,c7,c6,f7,c0,c9,a0,c5],0x10000000005f0000000000000000000),
([c8,c7,d6,g9,c0,c9,a0,c5],0x101ab0001ca00000180000000000000000000),
([c8,c7,d6,e5,c0,c9,a0,c5],0x10000000000000000000000000000),
([c8,d2,c6,e5,c0,c9,a0,c5],0x1060000000018c0000000000000000000),
([c8,c7,c6,g9,c0,c9,a0,c5],0x101ab00000000180000000000000000000),
([c8,c7,d6,g9,c0,a0,W8,c5],0x1000005e0000000000180000000000000),
([c8,d2,H6,b0,c0,c9,a0,c5],0x103b9000000001e0000000000000000000),
([c8,d2,q5,b0,c0,c9,a0,c5],0x10000000004ad0000000000000000000),
([c8,c7,c6,b0,i5,q9,c9,c5],0x1000028f000000000000000000000000),
([c8,d2,c6,b0,q9,c9,a0,c5],0x1028f000000001e0000000000000000000),
([c8,d2,c6,c0,c9,g7,h9,c5],0x100000000000000000000000001f000),
([d3,c7,d1,b0,d0,a0,i3,c5],0x1000000000000000005800000000000),
([d3,c7,b0,c0,d4,c9,a0,c5],0x100000000000000006c005a00001b000000),
([f4,d2,b0,c0,d0,c9,a0,c5],0x100006c0000000000000305000000002af00),
([d3,d2,b0,c0,d0,c9,a0,c5],0x100006c0000000000000304a0000000000),
([d3,c7,b0,c0,e6,c9,a0,c5],0x100001b000000000000002aa00290000002af00),
([d3,c7,b0,c0,d4,a0,q7,c5],0x1002cc0000000000000019e0000003d00019000),
([c8,c7,d1,e5,A6,c0,a0,c5],0x10000000000000000000000000000),
([c8,c7,d1,e5,c0,e7,a0,c5],0x100000000000040400000000500006b00490),
([c8,c7,j5,e5,c0,e7,a0,c5],0x103000000000003cb0100000000000000490),
([c8,c7,j5,b0,c0,d4,c9,a0],0x10000000100001800000000000000000),
([c8,c7,j5,b0,c0,o9,a0,c5],0x100000000000000001cc0000003000000),
([c8,c7,e5,d9,c0,e7,a0,c5],0x103000000000000000000000000000),
([c8,c7,j5,b0,c0,e7,a0,c5],0x103000000000000000000000000000),
([c8,c7,g9,b0,c0,i5,a0,c5],0x10000000000000000000000000000),
([c8,c7,d1,b0,o9,d4,a0,c5],0x100000000000000001cc00028e0003000000),
([c8,c7,d1,b0,e7,d4,a0,c5],0x1030000000000000001ad00028e000000000),
([c8,c7,d1,d9,e7,d0,a0,c5],0x1030000000000000000002fc000000000),
([c8,c7,d1,b0,i5,e6,a0,c5],0x100000000000040040000070070000000),
([c8,c7,d1,b0,e7,d0,i3,c5],0x100000000039e0000000000000000000),
([c8,c7,d1,e5,d0,a0,i3,c5],0x1000002f039e00000006000000000000000),
([c7,c6,f5,d1,b0,d5,a0,c5],0x10000000000000000000000000000),
([c7,c6,f5,d1,d9,c0,a0,c5],0x1000000018d000000000000000000000),
([c8,c7,b0,W9,p9,c0,a0,c5],0x1000000000000003ce000000700000000),
([c8,d2,b0,c0,d4,d0,c9,a0],0x10003b018000000005d0000000000000000),
([c8,c7,b0,c0,d4,e6,c9,a0],0x10000180000000001ca000000000000000),
([d7,c7,b0,c0,o9,d4,a0,c5],0x100000000000000002da00050001b00190000),
([c8,c7,b0,c0,e7,d4,c9,c5],0x100000000000000000000001b000000),
([c8,d2,b0,c0,e7,d0,c9,c5],0x1000000000000019b0000003000000000),
([c8,c7,b0,c0,i5,e6,c9,c5],0x1000000000000019b000000000000000),
([c8,d2,b0,c0,e7,d4,a0,c5],0x100003b0000000000000002a9000000000),
([c8,c7,b0,c0,i5,d4,a0,c5],0x100000000000000000005a000000000),
([c8,c7,e5,c0,d4,c9,a0,c5],0x106000001b00000000000000001b000000),
([c8,d2,e5,c0,d0,c9,a0,c5],0x106000019b03b000000018c000000000000000),
([c8,c7,g9,c0,e6,c9,a0,c5],0x101ab0001ca019b04000000018000000000000000),
([c8,c7,e5,c0,d0,a0,W5,c5],0x100000103cb00600006000180000000000000),
([c8,c7,b0,c0,d0,a0,p8,c5],0x100006c01e00000000000000000000000),
([c8,c7,b0,c0,d4,a0,j1,c5],0x106c00001e00000000000000000000000),
([c8,c7,b0,c0,d4,a0,H8,c5],0x105030005a00000000000000000000000),
([c8,d2,b0,e8,d0,c9,a0,c5],0x1000000000000000002c070000000000),
([c8,c7,b0,e8,d0,c9,a0,c5],0x100000000000000000070000000000),
([d3,c6,e0,b0,c0,i8,a0,c5],0x1000000000000003a00000000000000),
([d3,c6,d9,b0,c0,i8,a0,c5],0x100000000001cd000000000000000000),
([c7,c6,f5,b0,d5,c0,c9,c5],0x1000018d000000000000000000000000),
([c7,c6,s6,b0,c0,c9,a0,c5],0x1018d000000000000000000000003c0000),
([d2,c6,A2,b0,c0,c9,a0,c5],0x1018d000000001f0000000005000000500002d),
([d2,c6,f5,b0,c0,c9,a0,c5],0x1018d000000001f00000000050000003c00002d),
([d3,c6,b0,c0,i8,c9,a0,c5],0x100000000000001f000000000000000),
([f4,c6,b0,c0,e8,c9,a0,c5],0x100001fd000000000000000000000000),
([d3,c6,b0,c0,e8,c9,a0,c5],0x100003e000000000000000000000000),
([f4,c6,b0,c0,c9,a0,F6,c5],0x1001d80000000000001e000000000002d000),
([c7,c6,d1,b0,U7,c0,a0,c5],0x10000000000000000003000000004b00),
([c7,d6,z8,b0,c0,c9,a0,c5],0x1048000000001d0000000000000000000),
([c7,c6,z8,b0,c0,c9,a0,c5],0x1048000000000000000000000000002d0),
([c7,d6,z9,b0,c0,c9,a0,c5],0x10000000004a90000000000000000000),
([c7,d6,B0,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([c7,d6,j2,b0,c0,c9,a0,c5],0x10000000000000000000000000000),
([d2,c6,B0,b0,c0,c9,a0,c5],0x1048000000001f0000000000000000002d0),
([d2,c6,j2,b0,c0,c9,a0,c5],0x1048000000001f0000000000000000002d0),
([c8,c6,r6,b0,c0,e3,c9,a0],0x1000000000001be01e0000000000002e0000),
([c8,c6,r6,b0,c0,v7,a0,c5],0x100000000000000007a000000001bb0000),
([c8,c6,f7,b0,c0,k0,a0,c5],0x10000000000005f0000000000000000),
([d7,c6,r6,b0,c0,e3,a0,c5],0x100000000000000007a000000001bb0000),
([c8,c6,b0,w8,i9,c0,a0,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,e3,e8,c9,a0],0x100002c0000000002ab000000000002e0000),
([c8,c6,b0,c0,k0,e8,c9,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,k0,e3,a0,c5],0x10000000000000000000000000000),
([c8,c6,b0,c0,d8,d4,c9,a0],0x10000000000000000000000000000),
([c8,c6,b0,c0,e3,d0,c9,a0],0x1002e040000000000000000000000000),
([c8,c6,b0,c0,e3,e7,a0,c5],0x102e040000190000000000000000000000),
([c8,c6,b0,c0,e3,W0,a0,c5],0x100290001900000000000290002cd000000000),
([c8,c6,f7,c0,e8,c9,a0,c5],0x100002ab007b00000005f000000000000000),
([c8,c6,e5,c0,d8,c9,a0,c5],0x1000000006000001bc000000000000000),
([l4,c6,b0,c0,e3,c9,a0,c5],0x1000003a00000000000000000000000),
([n7,c6,b0,c0,e8,c9,a0,c5],0x100002e000000000000000000000000),
([c8,c6,b0,c0,e3,a0,B1,c5],0x101e01be000000000000007a000000000000),
([d7,c6,b0,c0,e3,a0,s8,c5],0x1001be000000000000007a000000000000),
([c8,c6,b0,c0,e7,B4,a0,c5],0x1000019000000000000000500005003c000),
([c8,c6,b0,e8,d0,c9,a0,c5],0x100000000000001e90000020000000000),
([c7,c6,d1,b0,c0,j9,a0,c5],0x10000000000000000000300200007e003c0),
([c7,c6,d9,b0,c0,j9,a0,c5],0x10000000000000000000000000000),
([c7,c6,e0,b0,c0,q4,a0,c5],0x10000000000000068000000000000050),
([c7,c6,d9,b0,c0,q4,a0,c5],0x10000000000000000000000000000),
([c7,c6,d1,b0,g4,a0,i3,c5],0x1000000000000000000000007e00000),
([c7,c6,b0,c0,t8,c9,a0,c5],0x1000000002d9000000000001b01b00001dd001dd00),
([c7,c6,b0,c0,q4,c9,a0,c5],0x1000000002d9000000000001b0000050000),
([c7,c6,b0,c0,l6,c9,a0,c5],0x1000000000000000028d00000028d003c0000),
([c7,d6,b0,c0,g4,c9,a0,c5],0x1000028d02ae01d000000000000002af000018e0000),
([d2,c6,b0,c0,j4,c9,a0,c5],0x1000028d001d000000000000002af0002c070000),
([d2,c6,b0,c0,g4,c9,a0,c5],0x1000028d02ae01d000000000000000002e03c0000),
([c7,c6,b0,c0,j4,c9,a0,c5],0x1000000000000000000001b000050000),
([c8,d1,b0,n0,e7,d0,a0,c5],0x100000000005800000000000006e00000),
([c8,e5,b0,c0,d8,e7,a0,c5],0x10000000000000000000000000000),
([c8,d1,b0,d8,e7,d0,a0,c5],0x10000000000000000000000000000),
([c8,b0,c0,d8,d4,d0,c9,a0],0x10000000000000000002ba0000000000),
([c8,b0,c0,d8,e7,d0,c9,c5],0x1000000039c0000000000019b0000000000),
([c8,b0,c0,d8,e7,d4,a0,c5],0x1000000019e000000000000000000000),
([c8,b0,c0,e3,e7,d0,a0,c5],0x1039c019e00400000019000000000000000000),
([c8,e5,c0,d8,d0,c9,a0,c5],0x100002ba019b0400000060000001bc0000000000),
([c8,b0,c0,e7,d0,B4,a0,c5],0x100002da00019000000000000000050001cf00),
([c8,b0,c0,e7,d4,w2,a0,c5],0x10302da00000000190000000000005050001f800),
([c7,b0,c0,g4,d0,c9,a0,c5],0x1000000003030000000000000001cf0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([f4,f7,d0,a0,c5],0x1000005f00000),
([d3,f7,d0,a0,c5],0x1000007900000),
([n7,f7,d0,a0,c5],0x1000005f00000),
([d2,b0,j4,d4,a0],0x103b19e00001d00000),
([f5,l9,c0,a0,c5],0x100002f0000005),
([X1,b0,c0,a0,c5],0x10000000000),
([f4,d2,d1,b0,d4,a0],0x10001d00003000001d000),
([d3,d2,d1,b0,d4,a0],0x10001d0000000001d000),
([d3,f3,d1,d4,a0,c5],0x1030000000000001d00),
([c8,d2,d1,j5,d4,a0],0x101cc018000600000601d05d05d05d01d),
([e9,c7,d1,j5,d4,a0],0x1030180006000006005c05c060),
([c8,d2,d1,e5,d4,a0],0x10018c05d00000006005d05d05d0),
([d7,d2,d1,b0,d4,a0],0x10001d0000000001d000),
([c8,c7,r0,c0,d4,c9],0x100010180010001001803bb03bb002cc),
([c8,d2,r0,c0,d4,a0],0x10000001000001803ba03ba0019e),
([e9,c7,r0,c0,d4,a0],0x100000010001004d02ef0004d),
([c8,c7,d1,w6,a0,c5],0x1001e0000398000039800000),
([c8,c7,d1,H7,a0,c5],0x1000000000000000),
([c8,c7,B6,d4,a0,c5],0x106c00406c002f0007070002b02b0),
([c8,c7,d9,d0,a0,p4],0x100048a00030000000003),
([c8,c7,H9,a0,p3,c5],0x1000002f00000000004),
([d3,c6,l9,d5,a0,c5],0x101ef0000000020000400),
([c8,c6,t9,c0,e3,c9],0x100001be00000001be0000),
([c8,d6,t9,c0,e3,a0],0x107a00000001f901f9007a0000),
([H2,c6,H3,c0,a0,c5],0x1000000000000000),
([l4,c6,t9,c0,a0,c5],0x1000000000000000),
([c7,d6,d1,b0,l6,a0],0x10000000000070000),
([f4,f7,b0,d0,a0,c5],0x1000000000000000),
([d3,f7,b0,d0,a0,c5],0x1000000000000000),
([h8,c6,c0,B2,a0,c5],0x100000000000003b8001bc),
([f4,b0,i9,d0,a0,c5],0x1000000000000000),
([d3,b0,i9,d0,a0,c5],0x1000000000000000),
([f4,b0,c0,d4,a0,g7],0x100500000000300000),
([d3,b0,c0,w6,a0,c5],0x1001e0000000000000),
([f4,b0,c0,w7,a0,c5],0x10050000000000000),
([d3,b0,c0,w7,a0,c5],0x10050000000000000),
([d3,b0,B5,d4,a0,c5],0x106c00400000001d0001d00),
([d3,d1,d0,a0,j1,c5],0x10000000039900000004b),
([l8,c6,b0,f6,a0,c5],0x1028000000003f0000400),
([l8,c6,f9,c0,a0,c5],0x1028000000004d00001900),
([f3,c6,d1,j9,a0,c5],0x10000000000200007e0),
([f3,c6,d1,l6,a0,c5],0x10000000000001e000),
([n7,f7,b0,d0,a0,c5],0x1000000000000000),
([f2,f5,b0,f6,a0,c5],0x102800000028003f0000400),
([f2,f5,f9,c0,a0,c5],0x102800000028004d00001900),
([H5,b0,i9,d0,a0,c5],0x1000000000000000),
([c8,b0,i9,d4,d0,a0],0x101ad00007b002cb02cb010002cb02b00),
([c8,f7,i9,d0,a0,c5],0x1000000005f0000000),
([c8,e5,i9,d0,a0,c5],0x100601ad0000601fa00000002ac),
([d7,b0,i9,d0,a0,c5],0x1000000000000000),
([c8,e5,c0,e3,d4,a0],0x10400060000006002b0002b),
([l4,b0,c0,e3,d4,a0],0x1002c00000000003b000),
([d7,b0,c0,e3,d4,a0],0x10000000000003b000),
([c8,b0,e3,d4,e6,a0],0x1019e040000001000002b00),
([c8,f7,k0,d0,a0,c5],0x102fa0001d00005f0000000),
([c8,f7,e3,d0,a0,c5],0x102ab00001d0000000000),
([c8,g9,d8,i5,a0,c5],0x1019b040000002f902f800002b002b),
([c8,e5,e8,e7,a0,c5],0x1019b040000001fa01e900002b002b),
([c8,e5,e8,d4,a0,c5],0x101ca00400001fa001e900002b002b),
([c8,g9,d8,d4,a0,c5],0x101ca00406000600600002b002b),
([c8,g9,e3,e6,a0,c5],0x1006000006000000002b),
([l4,b0,e3,e6,a0,c5],0x1000003a0000000000),
([c8,b0,e3,e6,c9,a0],0x1000402c00004880000000),
([d7,b0,e3,e6,a0,c5],0x1000000000000000),
([c7,l7,b0,f6,a0,c5],0x102800000028003f00003ff00),
([c7,l7,f9,c0,a0,c5],0x102800000028004d00003fe00),
([f3,d1,s7,d0,a0,c5],0x100000300000004b000),
([d2,b0,w4,d0,a0,c5],0x10000000000003000),
([c7,b0,n5,e6,a0,c5],0x1000000000000000),
([c7,b0,p9,g4,a0,c5],0x10000000000007000),
([c7,b0,c0,l6,d4,a0],0x10030000000001f80000),
([c7,b0,c0,n4,d4,a0],0x1000000000000000),
([d2,b0,c0,d4,I3,a0],0x101cc019e00000001d01d00000),
([d2,b0,c0,d4,t7,a0],0x1019e0000000001d00000),
([d2,b0,c0,d4,G9,a0],0x10019000000001d00000),
([X7,b0,c0,d4,a0,c5],0x1030000000001d00000),
([A3,b0,c0,t7,a0,c5],0x10004b00000001e0019000),
([c7,b0,c0,X2,a0,c5],0x1000000000000000),
([d2,b0,j4,d4,a0,c5],0x106c000000000002c000),
([c7,b0,l6,e6,a0,c5],0x10000000000002aa000),
([c7,b0,n4,e6,a0,c5],0x1000000000000000),
([c7,b0,n6,e6,a0,c5],0x1000000000000000),
([c6,d1,b0,w5,a0,c5],0x1004e004e01f002806800000006e),
([c6,d1,b0,H1,a0,c5],0x1000000000000000),
([c6,l9,X4,c0,a0,c5],0x100001bb000000000050),
([f5,l9,b0,c0,a0,c5],0x100001f00000000000),
([f5,A0,b0,c0,a0,c5],0x10000002f000001e00500),
([f5,d1,b0,i8,a0,c5],0x1001cd001cd01f002803a00000003af),
([c6,b0,c0,j9,j1,c5],0x101e00000000000000),
([c6,b0,d5,w5,a0,c5],0x104e04e002800000068000020),
([c6,b0,c0,I2,a0,c5],0x1000004e000004e000500),
([c6,b0,t8,e3,a0,c5],0x102e000000001bb000000),
([c6,d1,g4,a0,j1,c5],0x101e0001e00003fd00000002),
([c6,p7,d8,a0,h9,c5],0x100000489000001f00000),
([f5,b0,d5,i8,a0,c5],0x10000280000003a000020),
([f5,b0,c0,m0,a0,c5],0x100000000001cd0001f800),
([f5,b0,c0,a0,A1,c5],0x10000400000003b03b0050),
([s6,b0,c0,a0,s4,c5],0x103b00000001e0000000),
([X6,b0,c0,e3,a0,c5],0x102e00000000000000),
([b0,j4,e3,d0,a0,c5],0x100000190000000000),
([b0,v6,d8,d0,a0,c5],0x1000000000000000),
([b0,j4,d0,a0,g7,c5],0x10503002c00000000000),
([d3,c7,c6,d9,c0,a0,p4],0x100000000030000000002e000),
([d3,f3,c6,c0,a0,p4,c5],0x1000000000030000000002e00),
([c8,c7,c6,b0,d5,m0,c9],0x10000000000000002cd000000),
([c8,c7,d6,b0,e4,i5,c9],0x1000000000000000000000),
([c8,c7,d6,g9,c0,a0,X9],0x100000000001800000000000),
([d3,f3,d1,d0,a0,i3,c5],0x100000000000079000000000),
([d3,c7,r0,c0,d4,a0,c5],0x102cc000000000019e000004d0019000),
([c8,c7,d1,j5,d4,c9,a0],0x100001800000000000000000),
([c8,c7,d1,j5,o9,a0,c5],0x1000000000001cc00000300000),
([c8,c7,d1,j5,e7,a0,c5],0x10300000000000000000000),
([c8,c7,d1,g9,i5,a0,c5],0x1000000004040000007000000),
([c8,d2,b0,c0,e7,d4,c9],0x10000000000000300000000),
([c8,c7,b0,c0,i5,d4,c9],0x1000000000000000000000),
([c8,d2,e5,c0,d4,c9,a0],0x10000000018c0000001ca0000000),
([c8,c7,d1,d0,a0,p8,c5],0x100006c01e0005f0000000000000),
([c8,c7,d1,d4,a0,j1,c5],0x106c00001e0000000000000000),
([c8,c7,b0,I5,d4,a0,c5],0x1000000000001cc00000300000),
([c8,d2,f7,d0,c9,a0,c5],0x10000000005f000000000000),
([c8,c7,f7,d0,c9,a0,c5],0x10000000005f000000000000),
([c8,d2,b0,I4,c9,a0,c5],0x103ae000000001e000000000000),
([d3,c6,b0,c0,m0,c9,a0],0x1000000000000000000000),
([d3,c6,b0,d5,i8,c9,c5],0x1000028000001ef000000000000),
([d3,c6,b0,d5,m0,a0,c5],0x1000000000000000000000),
([d3,c6,d1,c0,a0,p8,c5],0x100007900005f000000000001e00),
([d3,c6,l9,c0,c9,a0,c5],0x1000001ef0000000000000000),
([f4,c6,f7,c0,c9,a0,c5],0x10000000005f000000000000),
([d3,c6,f7,c0,c9,a0,c5],0x10000000005f000000000000),
([f4,H6,b0,c0,c9,a0,c5],0x103b9000000001e000000000000),
([c8,c6,f7,w8,c0,a0,c5],0x1000000005f0000000000000),
([c8,c6,b0,c0,k0,e3,c9],0x1000000000000000000000),
([c8,c6,f7,c0,k0,c9,c5],0x1000000005f0000002fa0000000),
([c8,c6,e5,c0,e3,c9,a0],0x10000600000000000000000),
([l4,d6,b0,c0,e3,c9,a0],0x1003a0000000000000000000),
([d7,c6,t9,c0,e3,a0,c5],0x101be00000000007a0000000000),
([c8,c6,b0,c0,v7,B1,c5],0x1000000000007a0000000000),
([d7,c6,b0,c0,e3,B1,c5],0x1000000000007a0000000000),
([n7,c6,f7,c0,c9,a0,c5],0x10000000005f000000000000),
([c7,c6,d1,d9,j9,a0,c5],0x1000000000000000000000),
([d2,c6,d1,b0,m5,a0,c5],0x1000000000000018c00000000),
([c7,c6,d1,b0,m5,a0,c5],0x1000000000000000000000),
([c7,c6,d1,d9,q4,a0,c5],0x100000002800000000000000),
([d3,b0,c0,d0,a0,p8,c5],0x100006c01e0000000000000000),
([d3,b0,c0,d4,a0,j1,c5],0x106c00001e0000000000000000),
([d3,b0,c0,d4,a0,H8,c5],0x105030005a000000000000001900),
([f4,b0,e8,d0,c9,a0,c5],0x1000000000000000000000),
([d3,b0,e8,d0,c9,a0,c5],0x1000000000000000000000),
([f2,f5,d1,b0,d5,a0,c5],0x1000000000000000000000),
([f2,f5,d1,d9,c0,a0,c5],0x1000000028000000000001cd000),
([Y0,d6,b0,c0,c9,a0,c5],0x10280000000028a000000000000),
([H0,d6,b0,c0,c9,a0,c5],0x100000000028a000000000000),
([I0,d6,b0,c0,c9,a0,c5],0x1000000000000000000000),
([l8,d6,b0,c0,c9,a0,c5],0x1000000000000000000000),
([c7,l7,d1,b0,d5,a0,c5],0x1000000000000000000000),
([c7,l7,d1,d9,c0,a0,c5],0x100000002800000000000000),
([f3,c6,d1,g4,a0,i3,c5],0x1000000000000000001e0000),
([d2,c6,b0,e4,j4,c9,a0],0x10000000000000000070000),
([d2,c6,b0,c0,m5,c9,c5],0x1000000000000000000000),
([c7,c6,b0,c0,m5,c9,c5],0x1000000000000000000000),
([d2,c6,b0,e4,m5,a0,c5],0x1000000000000000000000),
([c7,c6,b0,m5,t8,c9,c5],0x100002800000000000000000),
([c7,d6,b0,t8,c9,a0,c5],0x1028000000000000000005000),
([c8,d1,e5,n0,e7,a0,c5],0x1000000000000000006e0000),
([c8,d1,e5,d8,e7,a0,c5],0x1000000000000000000000),
([c8,f7,b0,k0,d0,a0,c5],0x10000000000005f000000000),
([c8,g9,b0,d8,i5,a0,c5],0x1000000000000000000000),
([c8,b0,w8,i9,d0,a0,c5],0x1000000000000000000000),
([f2,f5,b0,d5,c0,c9,c5],0x100002800000000000000000),
([f2,s6,b0,c0,c9,a0,c5],0x1028000000000000000005000),
([c8,b0,c0,d8,e7,d4,c9],0x1000000000000000000000),
([c8,e5,c0,e3,d0,c9,a0],0x10019b040000600000000000000),
([c8,e5,c0,e3,e7,a0,c5],0x1019b040000000000000000000),
([l4,b0,c0,e3,d0,c9,a0],0x1000000000000000000000),
([c8,b0,e3,e8,d0,c9,a0],0x100000002c00000002ab0000000),
([c8,b0,k0,e8,d0,c9,c5],0x1000000000000002fa0000000),
([c8,b0,k0,e3,d0,a0,c5],0x1000000000000000000000),
([c8,e5,c0,e7,B4,a0,c5],0x10000000000000000050048b00),
([c8,b0,d8,d4,e6,c9,a0],0x10000180000000001ca00000000),
([c8,b0,e8,d4,d0,c9,a0],0x1000018000000001fa01ca00000000),
([c8,b0,d8,i5,e6,c9,c5],0x1000000000000019b00000000),
([c8,b0,e8,e7,d0,c9,c5],0x1000000000000019b00000000),
([c8,b0,d8,i5,d4,a0,c5],0x1000000019e00000000000000),
([c8,b0,e8,e7,d4,a0,c5],0x1000000000000000000000),
([c8,b0,e3,i5,e6,a0,c5],0x10019e0040000002a900000000000),
([c8,f7,e8,d0,c9,a0,c5],0x100000002ab02fa01d00005f00000000),
([c8,g9,d8,e6,c9,a0,c5],0x1060001ca019b0400000001800000000),
([c8,e5,e8,d0,c9,a0,c5],0x1060001ca019b0400000001fa00000000),
([n7,b0,e8,d0,c9,a0,c5],0x1000000000000000000000),
([c7,G7,b0,d5,c0,c9,c5],0x100002800000000000000000),
([c7,l7,b0,d5,c0,c9,c5],0x100002800000000000000000),
([c7,G5,b0,c0,c9,a0,c5],0x1028000000000000000005000),
([c7,b0,c0,g4,d4,c9,a0],0x100003030000000000000000),
([c7,b0,c0,j9,d4,a0,c5],0x10300030019000000000000000),
([c7,b0,c0,j9,X3,a0,c5],0x1000019000000000000000500),
([c7,b0,c0,d4,X5,a0,c5],0x1001b0000000000000019e0004b00),
([c7,b0,c0,d4,X8,c9,a0],0x10000000000000000006c000),
([f5,e0,b0,c0,i8,a0,c5],0x1000000000000003a0000000),
([f5,d9,b0,c0,i8,a0,c5],0x100000000001cd00000000000),
([c6,b0,c0,j4,e3,c9,a0],0x1000000000000000000000),
([c6,b0,c0,m5,e3,a0,c5],0x10000000000000000000500),
([c6,b0,c0,Y1,c9,a0,c5],0x1000000004e000001f00000000),
([c6,b0,c0,w5,c9,a0,c5],0x1000000004e000001f00000000),
([f5,b0,c0,i8,c9,a0,c5],0x100000000000001f00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D5 : List StD := ([
([d3,d1,w6,a0,c5],0x1001e000039800001e),
([d3,B6,d4,a0,c5],0x106c00406c002f0001d03b),
([c8,e5,i9,d4,a0],0x1000000002cb002cb),
([c8,g9,e3,d4,a0],0x104000060002b002b),
([d2,b0,w4,d4,a0],0x1000001d003000),
([c6,d1,j9,j1,c5],0x101e0000000002),
([c6,p7,B2,a0,c5],0x10000001f0000),
([f5,l9,d5,a0,c5],0x101ef0000000020),
([b0,j4,e3,d4,a0],0x1000019e000000),
([b0,B5,t7,a0,c5],0x1000400000001e),
([c8,c7,j5,I5,a0,c5],0x100000001cc000030000),
([d3,c6,b0,d5,m0,c9],0x1000000000000000),
([d3,d1,d0,a0,p8,c5],0x100006c01e0005f0000000),
([d3,d1,d4,a0,j1,c5],0x106c00001e0000000000),
([f4,f7,d0,c9,a0,c5],0x10000000005f000000),
([d3,f7,d0,c9,a0,c5],0x10000000005f000000),
([f4,b0,I4,c9,a0,c5],0x103ae000000001e000000),
([d2,c6,b0,e4,m5,c9],0x1000000000000000),
([c8,f7,w8,d0,a0,c5],0x1000000005f0000000),
([c8,b0,k0,e3,d0,c9],0x1000000000000000),
([c8,b0,d8,i5,d4,c9],0x1000000000000000),
([c8,b0,e8,e7,d4,c9],0x1000000000000000),
([c8,b0,e3,i5,e6,c9],0x10000002a90019b0000000),
([c8,g9,e3,e6,c9,a0],0x10019b0400000180000000),
([c8,g9,e3,i5,a0,c5],0x1019b040000000000000),
([l4,b0,e3,e6,c9,a0],0x100003a00000000000),
([n7,f7,d0,c9,a0,c5],0x10000000005f000000),
([c6,b0,c0,m5,e3,c9],0x1000000000000000),
([c6,b0,c0,I2,c9,a0],0x100004e00000000000),
([d6,b0,Y2,c9,a0,c5],0x10280000000028a000000),
([f5,b0,c0,m0,c9,a0],0x1000000000000000),
([f5,b0,d5,i8,c9,c5],0x1000028000001ef000000),
([f5,b0,d5,m0,a0,c5],0x1000000000000000),
([f5,l9,c0,c9,a0,c5],0x1000001ef0000000000),
([b0,j4,e3,d0,c9,a0],0x1000000000000000),
([b0,m5,e3,d0,a0,c5],0x10019e0000000000000),
([b0,c0,d4,I3,a0,g7],0x1001f80301f800000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D4 : List StD := ([
([B6,t7,a0,c5],0x100040003fc),
([f5,b0,d5,m0,c9],0x10000000000),
([b0,m5,e3,d0,c9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN false b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv false b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN false b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_C5x0:lv false b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
theorem b13_C5x1:lv false b13_T b13_t 4 b13_D4 b13_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN false b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  · exact b13_C5x1
  ))
theorem b13_C6x0:lv false b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
theorem b13_C6x1:lv false b13_T b13_t 5 b13_D5 b13_D6 1:=lF (by decide +kernel)
theorem b13_C6x2:lv false b13_T b13_t 5 b13_D5 b13_D6 2:=lF (by decide +kernel)
theorem b13_C6x3:lv false b13_T b13_t 5 b13_D5 b13_D6 3:=lF (by decide +kernel)
theorem b13_C6x4:lv false b13_T b13_t 5 b13_D5 b13_D6 4:=lF (by decide +kernel)
theorem b13_C6x5:lv false b13_T b13_t 5 b13_D5 b13_D6 5:=lF (by decide +kernel)
theorem b13_C6x6:lv false b13_T b13_t 5 b13_D5 b13_D6 6:=lF (by decide +kernel)
theorem b13_C6x7:lv false b13_T b13_t 5 b13_D5 b13_D6 7:=lF (by decide +kernel)
theorem b13_C6x8:lv false b13_T b13_t 5 b13_D5 b13_D6 8:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN false b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 9 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  · exact b13_C6x1
  · exact b13_C6x2
  · exact b13_C6x3
  · exact b13_C6x4
  · exact b13_C6x5
  · exact b13_C6x6
  · exact b13_C6x7
  · exact b13_C6x8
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
theorem b13_C7x13:lv false b13_T b13_t 6 b13_D6 b13_D7 13:=lF (by decide +kernel)
theorem b13_C7x14:lv false b13_T b13_t 6 b13_D6 b13_D7 14:=lF (by decide +kernel)
theorem b13_C7x15:lv false b13_T b13_t 6 b13_D6 b13_D7 15:=lF (by decide +kernel)
theorem b13_C7x16:lv false b13_T b13_t 6 b13_D6 b13_D7 16:=lF (by decide +kernel)
theorem b13_C7x17:lv false b13_T b13_t 6 b13_D6 b13_D7 17:=lF (by decide +kernel)
theorem b13_C7x18:lv false b13_T b13_t 6 b13_D6 b13_D7 18:=lF (by decide +kernel)
theorem b13_C7x19:lv false b13_T b13_t 6 b13_D6 b13_D7 19:=lF (by decide +kernel)
theorem b13_C7x20:lv false b13_T b13_t 6 b13_D6 b13_D7 20:=lF (by decide +kernel)
theorem b13_C7x21:lv false b13_T b13_t 6 b13_D6 b13_D7 21:=lF (by decide +kernel)
theorem b13_C7x22:lv false b13_T b13_t 6 b13_D6 b13_D7 22:=lF (by decide +kernel)
theorem b13_C7x23:lv false b13_T b13_t 6 b13_D6 b13_D7 23:=lF (by decide +kernel)
theorem b13_C7x24:lv false b13_T b13_t 6 b13_D6 b13_D7 24:=lF (by decide +kernel)
theorem b13_C7x25:lv false b13_T b13_t 6 b13_D6 b13_D7 25:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN false b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 26 (by omega) (by decide +kernel) (by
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
  · exact b13_C7x13
  · exact b13_C7x14
  · exact b13_C7x15
  · exact b13_C7x16
  · exact b13_C7x17
  · exact b13_C7x18
  · exact b13_C7x19
  · exact b13_C7x20
  · exact b13_C7x21
  · exact b13_C7x22
  · exact b13_C7x23
  · exact b13_C7x24
  · exact b13_C7x25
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
theorem b13_C8x31:lv false b13_T b13_t 7 b13_D7 b13_D8 31:=lF (by decide +kernel)
theorem b13_C8x32:lv false b13_T b13_t 7 b13_D7 b13_D8 32:=lF (by decide +kernel)
theorem b13_C8x33:lv false b13_T b13_t 7 b13_D7 b13_D8 33:=lF (by decide +kernel)
theorem b13_C8x34:lv false b13_T b13_t 7 b13_D7 b13_D8 34:=lF (by decide +kernel)
theorem b13_C8x35:lv false b13_T b13_t 7 b13_D7 b13_D8 35:=lF (by decide +kernel)
theorem b13_C8x36:lv false b13_T b13_t 7 b13_D7 b13_D8 36:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I8 : LevelN false b13_T 8 b13_D8 := levelStep b13_B b13_W b13_I7 (chunks 24 b13_D8 37 (by omega) (by decide +kernel) (by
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
  · exact b13_C8x31
  · exact b13_C8x32
  · exact b13_C8x33
  · exact b13_C8x34
  · exact b13_C8x35
  · exact b13_C8x36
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
theorem b13_C10x1:lv false b13_T b13_t 9 b13_D9 b13_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I10 : LevelN false b13_T 10 b13_D10 := levelStep b13_B b13_W b13_I9 (chunks 24 b13_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C10x0
  · exact b13_C10x1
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
def ffun (x : Fin 7 → Bool) : Bool := (340282224389165522004749329029029429248 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.and, [17, 15]⟩]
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
  exact excludes b13_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b6_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_104825__k12

theorem PEqualNP.Outside.V_meta_104825__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224389165522004749329029029429248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224389165522004749329029029429248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_104825__k12.wg, 18⟩, PEqualNP.Outside.V_meta_104825__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_104825__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_104825__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
