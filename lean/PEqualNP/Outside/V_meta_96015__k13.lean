import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96015__k13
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
def cvr (u : Bool) (s v : Nat) : Nat :=
  bif u then Nat.xor v (Nat.shiftLeft v s) else Nat.xor v (Nat.land v (Nat.shiftLeft v s))
def covr (u : Bool) (s : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (cvr u s v) (covr u s l)
def autoKill (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  !(Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2)
def autoOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.beq (Nat.land q.2 (Nat.xor T (Nat.land T (Nat.shiftLeft T q.1)))) q.2 && Nat.beq (Nat.mod q.2 (2^q.1)) 0
theorem cvr_bit (u : Bool) (s v x : Nat) (h : s ≤ x) : (cvr u s v).testBit x = !(same u (x,x-s) v) := by
  have e : (Nat.shiftLeft v s).testBit x = v.testBit (x-s) := by
    change (v <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [h]
  cases u
  · change (Nat.xor v (Nat.land v (Nat.shiftLeft v s))).testBit x = _
    rw [tb_xor,tb_land,e]
    simp only [same,cond_false]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
  · change (Nat.xor v (Nat.shiftLeft v s)).testBit x = _
    rw [tb_xor,e]
    simp only [same,cond_true]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
theorem covr_bit (u : Bool) (s x : Nat) (h : s ≤ x) (l : List Nat) (hc : (covr u s l).testBit x = false) :
    l.all (same u (x,x-s)) = true := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Nat.lor (cvr u s v) (covr u s l)).testBit x = false at hc
    rw [tb_lor,Bool.or_eq_false_iff,cvr_bit u s v x h] at hc
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨by simpa using hc.1,ih hc.2⟩
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def fR (u : Bool) (rest : List Nat) : List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | [],c => c []
  | q::l,c => frc (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) fun m =>
      bif Nat.beq m 0 then fR u rest l c else fR u rest l fun L => c ((q.1,m)::L)
def RP (u : Bool) (T : Nat) (rest : List Nat) (q : Nat × Nat) : Prop :=
  ∀ x, q.2.testBit x = true → q.1 ≤ x ∧ T.testBit x = true ∧ T.testBit (x-q.1) = false ∧ rest.all (same u (x,x-q.1)) = true
theorem auto_bits {T s m : Nat} (hT : autoOK T (s,m) = true) (x : Nat) (hx : m.testBit x = true) :
    s ≤ x ∧ T.testBit x = true ∧ T.testBit (x-s) = false := by
  simp only [autoOK,Bool.and_eq_true] at hT
  have hm := Nat.eq_of_beq_eq_true hT.1
  have hz := Nat.eq_of_beq_eq_true hT.2
  have sx : s ≤ x := by
    by_contra! hlt
    have e : (m % 2^s).testBit x = true := by
      rw [Nat.testBit_mod_two_pow]
      simp [hlt,hx]
    have hz' : m % 2^s = 0 := hz
    rw [hz',Nat.zero_testBit] at e
    exact Bool.noConfusion e
  have hb : (Nat.land m (Nat.xor T (Nat.land T (Nat.shiftLeft T s)))).testBit x = true := by rw [hm]; exact hx
  rw [tb_land,tb_xor,tb_land,hx] at hb
  have es : (Nat.shiftLeft T s).testBit x = T.testBit (x-s) := by
    change (T <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [sx]
  rw [es] at hb
  have t1 : T.testBit x = true := by
    cases h1 : T.testBit x
    · rw [h1] at hb; simp at hb
    · rfl
  refine ⟨sx,t1,?_⟩
  cases h2 : T.testBit (x-s)
  · rfl
  · rw [t1,h2] at hb; simp at hb
theorem fR_ok {u : Bool} {T : Nat} {rest : List Nat} {l : List (Nat × Nat)} {c : List (Nat × Nat) → Bool}
    (hl : ∀ q ∈ l, autoOK T q = true) (h : fR u rest l c = true) : ∃ A, c A = true ∧ ∀ q ∈ A, RP u T rest q := by
  induction l generalizing c with
  | nil => exact ⟨[],h,by simp⟩
  | cons q l ih =>
    simp only [fR,frc_eq] at h
    have hl' : ∀ q ∈ l, autoOK T q = true := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    cases hb : Nat.beq (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) 0
    · rw [hb,cond_false] at h
      obtain ⟨A,h1,h2⟩ := ih hl' h
      refine ⟨_,h1,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro x hx
        change (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))).testBit x = true at hx
        rw [tb_xor,tb_land] at hx
        have m1 : q.2.testBit x = true := by
          cases h1 : q.2.testBit x
          · rw [h1] at hx; simp at hx
          · rfl
        have m2 : (covr u q.1 rest).testBit x = false := by
          cases h2 : (covr u q.1 rest).testBit x
          · rfl
          · rw [m1,h2] at hx; simp at hx
        obtain ⟨a1,a2,a3⟩ := auto_bits (s:=q.1) (m:=q.2) (hl q (by simp)) x m1
        exact ⟨a1,a2,a3,covr_bit u q.1 x a1 rest m2⟩
      · exact h2 r hr
    · rw [hb,cond_true] at h
      exact ih hl' h
theorem auto_sound {u T k rest a b o ka kb q} (lt : T < 2^128) (hT : RP u T rest q)
    (h : autoKill u a b (nb o a b) ka kb q = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨s,m⟩ := q
  simp only [autoKill,Bool.not_eq_true'] at h
  have ex : ∃ x, m.testBit x = true ∧ (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))).testBit x = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land m (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))) = m := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : m.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨x,hx,hc⟩ := ex
  obtain ⟨sx,t1,t2,r⟩ := hT x hx
  have x1 : x < 128 := by
    by_contra! hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at t1
    exact Bool.noConfusion t1
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound (p:=(x,x-s))
  · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
    exact ⟨⟨⟨x1,by omega⟩,t1⟩,t2⟩
  · rw [cvr_bit u s _ x sx] at c2
    simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨by simpa using c2,?_⟩,?_⟩,r⟩
    · cases ka
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c3
        exact Or.inr (by simpa using c3)
    · cases kb
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c4
        exact Or.inr (by simpa using c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (Nat × Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (Nat × Nat) := t.2.2.2
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 160 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 183 then (match t.seps[i-160]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 208 then (match t.kws[i-183]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else next.any (beqL (kidN rest a b z ka kb))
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
  | i::l,c => bif Nat.blt i 160 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 183 then (match t.seps[i-160]? with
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
    cases h1 : Nat.blt i 160
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 183
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-160]? with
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
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  A.any (autoKill u a b z kk.1 kk.2) || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => fR u rest t.perms fun A => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest A x y h a b z)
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
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (autoOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (autoOK T) = true := h.2.2.2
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
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨A,hA,hAP⟩ := fR_ok (T:=T) (fun q hq => List.all_eq_true.mp ht.p q hq) hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hA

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
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      exact auto_sound b.lt (hAP q hq) ha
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
      cases h1 : Nat.blt i 160
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 183
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 208
          · rw [h3,cond_false] at hi
            obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
            rw [←kid_fin,beqL_ok e]
            exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-183]? with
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
          cases hg : t.seps[i-160]? with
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
def cvrF (u : Bool) (s v : Nat) : Nat := bi u (Nat.xor v (Nat.shiftLeft v s)) (Nat.xor v (Nat.land v (Nat.shiftLeft v s)))
theorem cvrF_eq : cvrF = cvr := by
  funext u s v
  simp only [cvrF,cvr,bi_eq]
def covrF (u : Bool) (s : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (cvrF u s v) ih) l
theorem covrF_eq : covrF = covr := by
  funext u s l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (cvrF u s v) (covrF u s l) = Nat.lor (cvr u s v) (covr u s l)
    rw [ih,cvrF_eq]
def autoKillF (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land q.2 (Nat.lor (cvrF u q.1 z)
    (Nat.lor (bi ka (cvrF u q.1 a) 0) (bi kb (cvrF u q.1 b) 0)))) q.2)
theorem autoKillF_eq : autoKillF = autoKill := by
  funext u a b z ka kb q
  simp only [autoKillF,autoKill,bi_eq,cvrF_eq]
  cases Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2 <;> rfl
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
def fRF (u : Bool) (rest : List Nat) (l : List (Nat × Nat)) : (List (Nat × Nat) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun q _ ih c => frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) fun m =>
      bi (Nat.beq m 0) (ih c) (ih fun L => c ((q.1,m)::L))) l
theorem fRF_eq : fRF = fR := by
  funext u rest l c
  induction l generalizing c with
  | nil => rfl
  | cons q l ih =>
    change frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) (fun m =>
      bi (Nat.beq m 0) (fRF u rest l c) (fRF u rest l fun L => c ((q.1,m)::L))) = _
    simp only [fR,frc_eq,bi_eq,covrF_eq,ih]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 160)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 183)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 160))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 160)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 183)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 160))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 160 = i - 160 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-160]? <;> rfl
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
def hintF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 208) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) nk)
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
theorem hintF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (next.map withKey) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 208
  · have g : ¬ i < 208 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 160 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 183 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,anyF_eq,bn_eq,key_any]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (rl : Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (anyF (autoKillF u a b z kk.1 kk.2) A) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl => fRF u rest t.perms fun A => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (allF (kidF u k nk t rest rl A x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (next.map withKey) t rest rest.length A x y hints a b z = kidOK u k next t rest A x y hints a b z := by
  funext kk
  have e : hintF u k (next.map withKey) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,autoKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (next.map withKey) t s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fRF_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN ls fun r => k ((q,l)::r)
theorem fN_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN,fL_eq,frc_eq,ih,List.map_cons,withKey]
def stF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (nk : List (Nat × List Nat)) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => allF (stF u T (c,t.2) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (next.map withKey) t s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t k (next.map withKey) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,allF_eq] at h
  change D.all (stF u T t k (next.map withKey)) = true at h
  rw [e2] at h
  exact h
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


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0x88888888888888888888888888888888
def w6 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7 : Nat := 0x22222222222222222222222222222222
def w8 : Nat := 0x44444444444444444444444444444444
def w9 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def wa : Nat := 0xfafafafafafafafafafafafafafafafa
def wb : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def wc : Nat := 0x50505050505050505050505050505050
def wd : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def we : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def wf : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def wg0 : Nat := 0x55005500550055005500550055005500
def wh : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def wi : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def wj : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def wk : Nat := 0x55550000555500005555000055550000
def wl : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def wm : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def wn : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def wo : Nat := 0x30303030303030303030303030303030
def wp : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def wq : Nat := 0xffccffccffccffccffccffccffccffcc
def wr : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def ws : Nat := 0x33003300330033003300330033003300
def wt : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def wu : Nat := 0xffffccccffffccccffffccccffffcccc
def wv : Nat := 0xcccc0000cccc0000cccc0000cccc
def ww : Nat := 0x33330000333300003333000033330000
def wx : Nat := 0xf000f000f000f000f000f000f000f000
def wy : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def wz : Nat := 0xf000f000f000f000f000f000f000f0
def wA : Nat := 0xf000f000f000f000f000f000f000f00
def wB : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def wC : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def wD : Nat := 0xf0f00000f0f00000f0f00000f0f0
def wE : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def wF : Nat := 0xff000000ff000000ff000000ff000000
def wG : Nat := 0xffffff00ffffff00ffffff00ffffff00
def wH : Nat := 0xff000000ff000000ff000000ff00
def wI : Nat := 0xff000000ff000000ff000000ff0000
def wJ : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def wK : Nat := 0x70707070707070707070707070707070
def wL : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def wM : Nat := 0xeeee0000eeee0000eeee0000eeee
def wN : Nat := 0xecececececececececececececececec
def wO : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def wP : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def wQ : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def wR : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def wS : Nat := 0x55ff000055ff000055ff000055ff0000
def wT : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def wU : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def wV : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def wW : Nat := 0x5500ff005500ff005500ff005500ff00
def wX : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def wY : Nat := 0x33332222333322223333222233332222
def wZ : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w10 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w11 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w12 : Nat := 0x54545454545454545454545454545454
def w13 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w14 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w15 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w16 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w17 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w18 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w19 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w1a : Nat := 0xf030f030f030f030f030f030f030f030
def w1b : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w1c : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w1d : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w1e : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w1f : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w1g : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w1h : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w1i : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w1j : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w1k : Nat := 0x3300ff003300ff003300ff003300ff00
def w1l : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w1m : Nat := 0x55554444555544445555444455554444
def w1n : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w1o : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w1p : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w1q : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w1r : Nat := 0xfffff000fffff000fffff000fffff000
def w1s : Nat := 0xfff00000fff00000fff00000fff0000
def w1t : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w1u : Nat := 0x55505550555055505550555055505550
def w1v : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w1w : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w1x : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w1y : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w1z : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w1A : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w1B : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w1C : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w1D : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w1E : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w1F : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w1G : Nat := 0x55555500555555005555550055555500
def w1H : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w1I : Nat := 0x33333300333333003333330033333300
def w1J : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w1K : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w1L : Nat := 0x66666666666666666666666666666666
def w1M : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w1N : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w1O : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w1P : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w1Q : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w1R : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w1S : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w1T : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w1U : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w1V : Nat := 0xcececececececececececececececece
def w1W : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w1X : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w1Y : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w1Z : Nat := 0xeecceecceecceecceecceecceecceecc
def w20 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w21 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w22 : Nat := 0x50f050f050f050f050f050f050f050f0
def w23 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w24 : Nat := 0x33223322332233223322332233223322
def w25 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w26 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w27 : Nat := 0xbabababababababababababababababa
def w28 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w29 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w2a : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w2b : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w2c : Nat := 0x30f030f030f030f030f030f030f030f0
def w2d : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w2e : Nat := 0x55445544554455445544554455445544
def w2f : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w2g : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w2h : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w2i : Nat := 0x33303330333033303330333033303330
def w2j : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w2k : Nat := 0xffffffff00000000ffffffff00000000
def w2l : Nat := 0xffffffffffffffff0000000000000000
def w2m : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w2n : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w2o : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w2p : Nat := 0xcccccccccccccccc0000000000000000
def w2q : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w2r : Nat := 0xff00ff0000000000ff00ff00000000
def w2s : Nat := 0xff00ff00ff00ff0000000000000000
def w2t : Nat := 0xffff0000ffff00000000000000000000
def w2u : Nat := 0x88880000888800008888000088880000
def w2v : Nat := 0x77770000777700007777000077770000
def w2w : Nat := 0x88888888888888880000000000000000
def w2x : Nat := 0x77777777777777770000000000000000
def w2y : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def w2z : Nat := 0xf5f50000f5f50000f5f50000f5f50000
def w2A : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def w2B : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w2C : Nat := 0xaaaa0000aaaa00000000000000000000
def w2D : Nat := 0x5555ffff5555ffff0000000000000000
def w2E : Nat := 0x4444444444444444cccccccccccccccc
def w2F : Nat := 0x5555000055550000ffff0000ffff0000
def w2G : Nat := 0xcc000000cc000000cc000000cc0000
def w2H : Nat := 0xff330000ff330000ff330000ff330000
def w2I : Nat := 0xcc00cc00cc00cc0000000000000000
def w2J : Nat := 0xff33ff33ff33ff330000000000000000
def w2K : Nat := 0xcccc0000cccc00000000000000000000
def w2L : Nat := 0x3333ffff3333ffff0000000000000000
def w2M : Nat := 0x2222222222222222aaaaaaaaaaaaaaaa
def w2N : Nat := 0xffccffccffccffccff00ff00ff00ff00
def w2O : Nat := 0x3333000033330000ffff0000ffff0000
def w2P : Nat := 0xfff00000fff00000fff00000fff00000
def w2Q : Nat := 0xf0000000f0000000f0000000f0000
def w2R : Nat := 0xcc00cccccc00cccccc00cccccc00cccc
def w2S : Nat := 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w2T : Nat := 0xff000000ff00000000000000000000
def w2U : Nat := 0xff00ffffff00ffff0000000000000000
def w2V : Nat := 0xcc00cc00cc00cc00cccccccccccccccc
def w2W : Nat := 0xff000000ff000000ffff0000ffff0000
def w2X : Nat := 0xaaaa0000aaaaaaaaaaaaaaaaaaaa
def w2Y : Nat := 0xcccc0000cccccccccccccccccccc
def w2Z : Nat := 0xffffff00ffffff00ff00ff00ff00ff00
def w30 : Nat := 0x7777ffff7777ffff0000000000000000
def w31 : Nat := 0x7777000077770000ffff0000ffff0000
def w32 : Nat := 0xffff8888ffff8888ffff0000ffff0000
def w33 : Nat := 0xffff8888ffff88888888888888888888
def w34 : Nat := 0x8888000088888888888888888888
def w35 : Nat := 0xc4c4ccccc4c4ccccc4c4ccccc4c4cccc
def w36 : Nat := 0xf5f5fffff5f5ffff0000000000000000
def w37 : Nat := 0x4444cccc4444cccc0000000000000000
def w38 : Nat := 0xbbbb3333bbbb33330000000000000000
def w39 : Nat := 0x4444cccc4444cccccccccccccccccccc
def w3a : Nat := 0x8888cccc8888cccc0000cccc0000cccc
def w3b : Nat := 0xff33ffffff33ffff0000000000000000
def w3c : Nat := 0xff330000ff330000ffff0000ffff0000
def w3d : Nat := 0xffff00ccffff00ccffff0000ffff0000
def w3e : Nat := 0xffff00ccffff00cc00cc00cc00cc00cc
def w3f : Nat := 0xcc000000cc00cc00cc00cc00cc
def w3g : Nat := 0xdddd5555dddd55550000000000000000
def w3h : Nat := 0xffccff00ffccff000000000000000000
def w3i : Nat := 0x2222aaaa2222aaaaaaaaaaaaaaaaaaaa
def w3j : Nat := 0xffccff00ffccff00ff00ff00ff00ff00
def w3k : Nat := 0x8888aaaa8888aaaa0000aaaa0000aaaa
def w3l : Nat := 0xff33ff00ff33ff00ffffff00ffffff00
def w3m : Nat := 0xccc0ccccccc0ccccccc0ccccccc0cccc
def w3n : Nat := 0xfff0fffffff0ffff0000000000000000
def w3o : Nat := 0x33ff333333ff33330000000000000000
def w3p : Nat := 0xcc00cccccc00cccccccccccccccccccc
def w3q : Nat := 0xcccccc00cccccc0000cccc0000cccc
def w3r : Nat := 0xcccc4444cccc44444444444444444444
def w3s : Nat := 0xaaaa2222aaaa22222222222222222222
def w3t : Nat := 0xff00ffccff00ffccffccffccffccffcc
def w3u : Nat := 0xcccccc00cccccc00cc00cc00cc00cc00
def w3v : Nat := 0xcccccccc00000000cccccccc00000000
def w3w : Nat := 0xffffffffccccccccffffffffcccccccc
def w3x : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w3y : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w3z : Nat := 0xffff000000000000ffff000000000000
def w3A : Nat := 0xffffffffffff0000ffffffffffff0000
def w3B : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w3C : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w3D : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w3E : Nat := 0xffffccccffff0000ffffccccffff0000
def w3F : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w3G : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w3H : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w3I : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w3J : Nat := 0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w3K : Nat := 0xffffccccccccccccffffcccccccccccc
def w3L : Nat := 0xcccccccccccc0000cccccccccccc0000
def w3M : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w3N : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w3O : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w3P : Nat := 0xff00ff0000000000ff00ff0000000000
def w3Q : Nat := 0xff00ff00ff00ff000000000000000000
def w3R : Nat := 0xffffffff000000000000000000000000
def w3S : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w3T : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w3U : Nat := 0x88888888000000008888888800000000
def w3V : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w3W : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w3X : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w3Y : Nat := 0xeeeeeeeeeeeeeeee0000000000000000
def w3Z : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w40 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w41 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w42 : Nat := 0xfafafafa00000000fafafafa00000000
def w43 : Nat := 0xfafafafafafafafa0000000000000000
def w44 : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w45 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w46 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w47 : Nat := 0xffaaffaaffaaffaa0000000000000000
def w48 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w49 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w4a : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w4b : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w4c : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w4d : Nat := 0xffffaaaaffffaaaa0000000000000000
def w4e : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w4f : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w4g : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w4h : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w4i : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w4j : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w4k : Nat := 0xffaaffaaffaaffaaff00ff00ff00ff00
def w4l : Nat := 0xffffaaaaffffaaaaffff0000ffff0000
def w4m : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w4n : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w4o : Nat := 0xfcfcfcfcfcfcfcfc0000000000000000
def w4p : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def w4q : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w4r : Nat := 0xffccffccffccffcc0000000000000000
def w4s : Nat := 0xcc000000cc000000cc000000cc000000
def w4t : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w4u : Nat := 0xffffcccc00000000ffffcccc00000000
def w4v : Nat := 0xffffccccffffcccc0000000000000000
def w4w : Nat := 0xaaaaaaaa88888888aaaaaaaa88888888
def w4x : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w4y : Nat := 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
def w4z : Nat := 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
def w4A : Nat := 0xcc00cc00cc00cc000000000000000000
def w4B : Nat := 0xffffccccffffccccffff0000ffff0000
def w4C : Nat := 0xfffffffff000f000fffffffff000f000
def w4D : Nat := 0xfffffff0fffffff0fffffff0fffffff0
def w4E : Nat := 0xfff0fff000000000fff0fff000000000
def w4F : Nat := 0xfff0fff0fff0fff00000000000000000
def w4G : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w4H : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w4I : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w4J : Nat := 0xfffff0f0fffff0f00000000000000000
def w4K : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w4L : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w4M : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00
def w4N : Nat := 0xfffffffff0f0f0f0ffffffff00000000
def w4O : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w4P : Nat := 0xffffffffff000000ffffffffff000000
def w4Q : Nat := 0xffffff00ffffff000000000000000000
def w4R : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w4S : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w4T : Nat := 0xffff0000ff000000ffff0000ff000000
def w4U : Nat := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w4V : Nat := 0xffffffffff00ff00ffffffff00000000
def w4W : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w4X : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w4Y : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w4Z : Nat := 0xffffffffffff00000000000000000000
def w50 : Nat := 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w51 : Nat := 0xffffccccffffcccccccccccccccccccc
def w52 : Nat := 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
def w53 : Nat := 0xff000000ff0000000000000000000000
def w54 : Nat := 0xfff8fff8fff8fff8fff8fff8fff8fff8
def w55 : Nat := 0xf8f80000f8f80000f8f80000f8f80000
def w56 : Nat := 0xf8f8f8f8f8f8f8f80000000000000000
def w57 : Nat := 0xff880000ff880000ff880000ff880000
def w58 : Nat := 0xff88ff88ff88ff880000000000000000
def w59 : Nat := 0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w5a : Nat := 0xff88ff00ff88ff00ff88ff00ff88ff00
def w5b : Nat := 0x88880000888800000000000000000000
def w5c : Nat := 0xffffffffffffffff8888000088880000
def w5d : Nat := 0xffff888800000000ffff888800000000
def w5e : Nat := 0xffff8888ffff88880000000000000000
def w5f : Nat := 0xf8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0
def w5g : Nat := 0xff88ff88ff88ff88ff00ff00ff00ff00
def w5h : Nat := 0x88808880888088808880888088808880
def w5i : Nat := 0x88888080888880808888808088888080
def w5j : Nat := 0x88888800888888008888880088888800
def w5k : Nat := 0xffff888888888888ffff888888888888
def w5l : Nat := 0xeeee0000eeee00000000000000000000
def w5m : Nat := 0xffffeeeeffffeeeeffff0000ffff0000
def w5n : Nat := 0xffa00000ffa00000ffa00000ffa00000
def w5o : Nat := 0xc8c80000c8c80000c8c80000c8c80000
def w5p : Nat := 0xc8c8c8c8c8c8c8c80000000000000000
def w5q : Nat := 0xfafa0000fafa00000000000000000000
def w5r : Nat := 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0
def w5s : Nat := 0xfaf00000faf00000faf00000faf00000
def w5t : Nat := 0xfaf0faf0faf0faf00000000000000000
def w5u : Nat := 0xfefcfefcfefcfefcfefcfefcfefcfefc
def w5v : Nat := 0xfffffaf0fffffaf0fffffaf0fffffaf0
def w5w : Nat := 0xfaf0faf000000000faf0faf000000000
def w5x : Nat := 0xfffffffffaf0faf0fffffffffaf0faf0
def w5y : Nat := 0xeac0eac0eac0eac0eac0eac0eac0eac0
def w5z : Nat := 0xeeccaa00eeccaa00eeccaa00eeccaa00
def w5A : Nat := 0xeecceecceecceeccaa00aa00aa00aa00
def w5B : Nat := 0xfaf0aa00faf0aa00faf0aa00faf0aa00
def w5C : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def w5D : Nat := 0xfaf0faf0faf0faf0aa00aa00aa00aa00
def w5E : Nat := 0xffffaa00aa00aa00ffffaa00aa00aa00
def w5F : Nat := 0xffffaa00ffffaa00aa00aa00aa00aa00
def w5G : Nat := 0xfca8fca8fca8fca8fca8fca8fca8fca8
def w5H : Nat := 0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w5I : Nat := 0xcc880000cc880000cc880000cc880000
def w5J : Nat := 0xcc88cc88cc88cc880000000000000000
def w5K : Nat := 0xffaacc88ffaacc88ffaacc88ffaacc88
def w5L : Nat := 0xffaaffaacc88cc88ffaaffaacc88cc88
def w5M : Nat := 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def w5N : Nat := 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
def w5O : Nat := 0xfffaf0f0fffaf0f0fffaf0f0fffaf0f0
def w5P : Nat := 0xffaa0000ffaa00000000000000000000
def w5Q : Nat := 0xffeeccccffeeccccffeeccccffeecccc
def w5R : Nat := 0xf0a00000f0a00000f0a00000f0a00000
def w5S : Nat := 0xffaa000000000000ffaa000000000000
def w5T : Nat := 0xffffffffffaa0000ffffffffffaa0000
def w5U : Nat := 0xfffafffafffafffaf0f0f0f0f0f0f0f0
def w5V : Nat := 0xffeeffeeffeeffeecccccccccccccccc
def w5W : Nat := 0xf0a0f0a0f0a0f0a00000000000000000
def w5X : Nat := 0xffffffaaffffffaaffff0000ffff0000
def w5Y : Nat := 0xffaaffaa000000000000000000000000
def w5Z : Nat := 0xffffffffffaaffaaffffffff00000000
def w60 : Nat := 0xffaaffaaffaa0000ffaaffaaffaa0000
def w61 : Nat := 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w62 : Nat := 0xeeeecccceeeecccc0000000000000000
def w63 : Nat := 0xc8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
def w64 : Nat := 0xfffafff0fffafff0fffafff0fffafff0
def w65 : Nat := 0xfafaf0f0fafaf0f00000000000000000
def w66 : Nat := 0xcc88cc00cc88cc00cc88cc00cc88cc00
def w67 : Nat := 0xffaaff00ffaaff000000000000000000
def w68 : Nat := 0xeeeecccceeeecccccccccccccccccccc
def w69 : Nat := 0xfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0
def w6a : Nat := 0xffaaff00ffaaff00ff00ff00ff00ff00
def w6b : Nat := 0xeaeac0c0eaeac0c0eaeac0c0eaeac0c0
def w6c : Nat := 0xa8a80000a8a80000a8a80000a8a80000
def w6d : Nat := 0xaa880000aa880000aa880000aa880000
def w6e : Nat := 0xaaaa000088880000aaaa000088880000
def w6f : Nat := 0xeeeecccceeeeccccaaaa0000aaaa0000
def w6g : Nat := 0xaaa00000aaa00000aaa00000aaa00000
def w6h : Nat := 0xaaaa0000a0a00000aaaa0000a0a00000
def w6i : Nat := 0xfafaf0f0fafaf0f0aaaa0000aaaa0000
def w6j : Nat := 0xaaaa0000aa000000aaaa0000aa000000
def w6k : Nat := 0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w6l : Nat := 0xfcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8
def w6m : Nat := 0xcccc8888cccc88880000000000000000
def w6n : Nat := 0xfffffafafffffafaf0f0f0f0f0f0f0f0
def w6o : Nat := 0xffffeeeeffffeeeecccccccccccccccc
def w6p : Nat := 0xf0f0a0a0f0f0a0a00000000000000000
def w6q : Nat := 0xc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0
def w6r : Nat := 0xfffafffafff0fff0fffafffafff0fff0
def w6s : Nat := 0xcc88cc88cc00cc00cc88cc88cc00cc00
def w6t : Nat := 0xffeeffeeffccffccffeeffeeffccffcc
def w6u : Nat := 0xf0a0f0a0f000f000f0a0f0a0f000f000
def w6v : Nat := 0xffaa0000ff000000ffaa0000ff000000
def w6w : Nat := 0xffaaffaaff00ff000000000000000000
def w6x : Nat := 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
def w6y : Nat := 0xfafafafaf0f0f0f0aaaaaaaa00000000
def w6z : Nat := 0xc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0
def w6A : Nat := 0xfffafffafffafffafff0fff0fff0fff0
def w6B : Nat := 0xfafa0000fafa0000f0f00000f0f00000
def w6C : Nat := 0xcc88cc88cc88cc88cc00cc00cc00cc00
def w6D : Nat := 0xffaa0000ffaa0000ff000000ff000000
def w6E : Nat := 0xa8a8a8a8a8a8a8a80000000000000000
def w6F : Nat := 0xaa88aa88aa88aa880000000000000000
def w6G : Nat := 0xeeeeaaaaeeeeaaaacccc0000cccc0000
def w6H : Nat := 0xaaaa8888aaaa88880000000000000000
def w6I : Nat := 0xaaa0aaa0aaa0aaa00000000000000000
def w6J : Nat := 0xaaaaa0a0aaaaa0a00000000000000000
def w6K : Nat := 0xaaaaaa00aaaaaa000000000000000000
def w6L : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa80
def w6M : Nat := 0xffc00000ffc00000ffc00000ffc00000
def w6N : Nat := 0xffeaffeaffeaffeaffeaffeaffeaffea
def w6O : Nat := 0xffffffc0ffffffc0ffffffc0ffffffc0
def w6P : Nat := 0xaaaaaaaa80808080aaaaaaaa80808080
def w6Q : Nat := 0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w6R : Nat := 0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w6S : Nat := 0xfffcff00fffcff00fffcff00fffcff00
def w6T : Nat := 0xfcfc0000fcfc00000000000000000000
def w6U : Nat := 0xfffcfffcfffcfffcff00ff00ff00ff00
def w6V : Nat := 0xfefefefefefefefeaaaaaaaaaaaaaaaa
def w6W : Nat := 0xfc00fc00fc00fc000000000000000000
def w6X : Nat := 0xfffffcfcfffffcfcffff0000ffff0000
def w6Y : Nat := 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w6Z : Nat := 0xfcf00000fcf00000fcf00000fcf00000
def w70 : Nat := 0xfcf0fcf0fcf0fcf00000000000000000
def w71 : Nat := 0xffffcc00cc00cc00ffffcc00cc00cc00
def w72 : Nat := 0xffffcc00ffffcc00cc00cc00cc00cc00
def w73 : Nat := 0xffcc0000ffcc00000000000000000000
def w74 : Nat := 0xee00aa00ee00aa00ee00aa00ee00aa00
def w75 : Nat := 0xeeeeaaaaeeeeaaaa0000000000000000
def w76 : Nat := 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0
def w77 : Nat := 0xfffcfff0fffcfff0fffcfff0fffcfff0
def w78 : Nat := 0xfcfcf0f0fcfcf0f00000000000000000
def w79 : Nat := 0xaa88aa00aa88aa00aa88aa00aa88aa00
def w7a : Nat := 0xfcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0
def w7b : Nat := 0xccc00000ccc00000ccc00000ccc00000
def w7c : Nat := 0xffccff00ffccff00cccc0000cccc0000
def w7d : Nat := 0xffaaff88ffaaff88ffaaff88ffaaff88
def w7e : Nat := 0xffffffccffffffccff00ff00ff00ff00
def w7f : Nat := 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaa
def w7g : Nat := 0xff00cc00ff00cc000000000000000000
def w7h : Nat := 0xffaaffaaff88ff88ffaaffaaff88ff88
def w7i : Nat := 0xffffff00ffccff00ffffff00ffccff00
def w7j : Nat := 0xee00ee00ee00ee00aa00aa00aa00aa00
def w7k : Nat := 0xeeee0000eeee0000aaaa0000aaaa0000
def w7l : Nat := 0xa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0
def w7m : Nat := 0xfffcfffcfffcfffcfff0fff0fff0fff0
def w7n : Nat := 0xfcfc0000fcfc0000f0f00000f0f00000
def w7o : Nat := 0xaa88aa88aa88aa88aa00aa00aa00aa00
def w7p : Nat := 0xffcc0000ffcc0000ff000000ff000000
def w7q : Nat := 0xaaaa8888aaaa8888aaaa0000aaaa0000
def w7r : Nat := 0xccc0ccc0ccc0ccc00000000000000000
def w7s : Nat := 0xccccc0c0ccccc0c00000000000000000
def w7t : Nat := 0xffccccccffccccccff000000ff000000
def w7u : Nat := 0xcccccc00cccccc000000000000000000
def w7v : Nat := 0xffffffffccc0ccc0ffffffffccc0ccc0
def w7w : Nat := 0xfff00000fff000000000000000000000
def w7x : Nat := 0xfffffffffff0fff0ffffffff00000000
def w7y : Nat := 0xfffffff0fff0fff0fffffff0fff0fff0
def w7z : Nat := 0xfffffff0fffffff0fff0fff0fff0fff0
def w7A : Nat := 0xaaa0aa00aaa0aa00aaa0aa00aaa0aa00
def w7B : Nat := 0xffaaffa0ffaaffa0ffaaffa0ffaaffa0
def w7C : Nat := 0xffccffc0ffccffc0ffccffc0ffccffc0
def w7D : Nat := 0xfffffff0fffffff0ff00ff00ff00ff00
def w7E : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00
def w7F : Nat := 0xffaaffaaffa0ffa0ffaaffaaffa0ffa0
def w7G : Nat := 0xffffff00fff0ff00ffffff00fff0ff00
def w7H : Nat := 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00
def w7I : Nat := 0xfff00000fff00000ff000000ff000000
def w7J : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaa00000000
def w7K : Nat := 0xfff0f0f0fff0f0f0ff000000ff000000
def w7L : Nat := 0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0
def w7M : Nat := 0xfff0f0f0fff0f0f00000000000000000
def w7N : Nat := 0xfafafaf0fafafaf0fafafaf0fafafaf0
def w7O : Nat := 0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w7P : Nat := 0xfffffff0fffffff0f0f0f0f0f0f0f0f0
def w7Q : Nat := 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0
def w7R : Nat := 0x88888888880088008888888888008800
def w7S : Nat := 0xfafafafafaf0faf0fafafafafaf0faf0
def w7T : Nat := 0xffffaaaaffffaa00ffffaaaaffffaa00
def w7U : Nat := 0xaaaaaaaaaa00aa000000000000000000
def w7V : Nat := 0xccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0
def w7W : Nat := 0xfff00000fff00000f0f00000f0f00000
def w7X : Nat := 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
def w7Y : Nat := 0xccccc0c0c0c0c0c0ccccc0c0c0c0c0c0
def w7Z : Nat := 0xaaaaaa00aa00aa00aaaaaa00aa00aa00
def w80 : Nat := 0xcccccc00cc00cc00cccccc00cc00cc00
def w81 : Nat := 0xffaaffaaffaaff00ffaaffaaffaaff00
def w82 : Nat := 0xff00aa00ff00aa00aa00aa00aa00aa00
def w83 : Nat := 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0
def w84 : Nat := 0xccccc0c0ccccc0c0c0c0c0c0c0c0c0c0
def w85 : Nat := 0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0
def w86 : Nat := 0xaaaaaa00aaaaaa00aa00aa00aa00aa00
def w87 : Nat := 0xfff8fff8fff8fff80000000000000000
def w88 : Nat := 0xffffeeee00000000ffff000000000000
def w89 : Nat := 0xffffc8c0ffffc8c0ffffc8c0ffffc8c0
def w8a : Nat := 0xffffffffc8c0c8c0ffffffffc8c0c8c0
def w8b : Nat := 0xfefcfefcfefcfefc0000000000000000
def w8c : Nat := 0xfaf0c8c0faf0c8c0faf0c8c0faf0c8c0
def w8d : Nat := 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
def w8e : Nat := 0xfffffffffaf0faf0ffffffff00000000
def w8f : Nat := 0xfefcfefcfefcfefcaa00aa00aa00aa00
def w8g : Nat := 0xfaf0eac0faf0eac0faf0eac0faf0eac0
def w8h : Nat := 0xffffeeccffffeeccaa00aa00aa00aa00
def w8i : Nat := 0xffaac080ffaac080ffaac080ffaac080
def w8j : Nat := 0xffaaffaac080c080ffaaffaac080c080
def w8k : Nat := 0xffeac0c0ffeac0c0ffeac0c0ffeac0c0
def w8l : Nat := 0xffeaffeac0c0c0c0ffeaffeac0c0c0c0
def w8m : Nat := 0xffeaffeaffeaffeac0c0c0c0c0c0c0c0
def w8n : Nat := 0xfca8fca8fca8fca80000000000000000
def w8o : Nat := 0xfcf8fcf8fcf8fcf80000000000000000
def w8p : Nat := 0xffaacc88ffaacc880000000000000000
def w8q : Nat := 0xfffafffaffaaffaaf0f0f0f000000000
def w8r : Nat := 0xffaaffaaf0a0f0a0ffaaffaa00000000
def w8s : Nat := 0xf0e0c0c0f0e0c0c0f0e0c0c0f0e0c0c0
def w8t : Nat := 0xffeecccc00000000ffeecccc00000000
def w8u : Nat := 0xffeeccccffeecccc0000000000000000
def w8v : Nat := 0xffaaff00ff00ff00ffaaff00ff00ff00
def w8w : Nat := 0xffffffffffaa00000000000000000000
def w8x : Nat := 0xccc8ccc8ccc8ccc8c0c0c0c0c0c0c0c0
def w8y : Nat := 0xf0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c0
def w8z : Nat := 0xfffffffff0a0f0a0ffffffff00000000
def w8A : Nat := 0xffffffaa00000000ffff000000000000
def w8B : Nat := 0xffff0000ffaa0000ffff000000000000
def w8C : Nat := 0xffaaffaaffaa00000000000000000000
def w8D : Nat := 0xfafaf0f0faf0f0f0fafaf0f0faf0f0f0
def w8E : Nat := 0xffc0aa80ffc0aa80ffc0aa80ffc0aa80
def w8F : Nat := 0xffffaaaac0c08080ffffaaaac0c08080
def w8G : Nat := 0xffc0eac0ffc0eac0ffc0eac0ffc0eac0
def w8H : Nat := 0xffffeaeac0c0c0c0ffffeaeac0c0c0c0
def w8I : Nat := 0xffffeaeaffffeaeac0c0c0c0c0c0c0c0
def w8J : Nat := 0xfcfca8a8fcfca8a80000000000000000
def w8K : Nat := 0xfcfcf8f8fcfcf8f80000000000000000
def w8L : Nat := 0xffffaaaaf0f0a0a0ffffaaaa00000000
def w8M : Nat := 0xccccc8c8ccccc8c8c0c0c0c0c0c0c0c0
def w8N : Nat := 0xf0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c0
def w8O : Nat := 0xfffffffff0f0a0a0ffffffff00000000
def w8P : Nat := 0xccc8ccc8ccc0ccc0ccc8ccc8ccc0ccc0
def w8Q : Nat := 0xfffa0000fff00000fffa0000fff00000
def w8R : Nat := 0xfffafffafff0fff00000000000000000
def w8S : Nat := 0xffeaffeaffc0ffc0ffeaffeaffc0ffc0
def w8T : Nat := 0xfffafffafff0fff0ffaaffaaff00ff00
def w8U : Nat := 0xeeeaeeeaccc0ccc0eeeaeeeaccc0ccc0
def w8V : Nat := 0xfffafffafff0fff0aaaaaaaa00000000
def w8W : Nat := 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0
def w8X : Nat := 0xffffaa80ffffaa80ffffaa80ffffaa80
def w8Y : Nat := 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
def w8Z : Nat := 0xffea0000ffea0000ffea0000ffea0000
def w90 : Nat := 0xffeaffea00000000ffeaffea00000000
def w91 : Nat := 0xffeaffeaffeaffea0000000000000000
def w92 : Nat := 0xffaaffaaff80ff80ffaaffaaff80ff80
def w93 : Nat := 0xffa8ffa8ffa8ffa80000000000000000
def w94 : Nat := 0xfe00fe00fe00fe00aa00aa00aa00aa00
def w95 : Nat := 0xfefe0000fefe0000aaaa0000aaaa0000
def w96 : Nat := 0xfefefefe00000000aaaaaaaa00000000
def w97 : Nat := 0xfffffcfc00000000ffff000000000000
def w98 : Nat := 0xffaaff88ffaaff880000000000000000
def w99 : Nat := 0xff00ee00ff00ee00aa00aa00aa00aa00
def w9a : Nat := 0xffaa0000ffa00000ffaa0000ffa00000
def w9b : Nat := 0xffaaffaaffa0ffa00000000000000000
def w9c : Nat := 0xffaaffaaffa0ffa0ffaaffaaff00ff00
def w9d : Nat := 0xffffaaaaffffaa000000000000000000
def w9e : Nat := 0xfafafafafaf0faf0f0f0f0f0f0f0f0f0
def w9f : Nat := 0xfafafaf0faf0faf0fafafaf0faf0faf0
def w9g : Nat := 0xffaaffaaffaaff000000000000000000
def b0_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(12,10),(11,25),(11,7),(12,20)],[],[(1,0x200800002008000020080000200800),(2,0xc4c08000c4c08000c4c08000c4c0800),(4,0x30207000302070003020700030207000),(8,0x1000f8001000f8001000f8001000f800),(16,0x4ec000004ec000004ec000004ec0000)])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [160,161,162,163,208]
def b0_P : List Nat := []
noncomputable def b0_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D5 : List StD := ([
([w5,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w6,w2,w3,w4],0x1000000000000000),
([w7,w0,w1,w2,w3,w4],0x1000000000000000),
([w8,w0,w1,w2,w3,w4],0x1000000000000000),
([w9,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wa,w3,w4],0x1000000000000000),
([wb,w0,w1,w2,w3,w4],0x1000000000000000),
([wc,w0,w1,w2,w3,w4],0x1000000000000000),
([wd,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,we,w4],0x1000000000000000),
([wf,w0,w1,w2,w3,w4],0x1000000000000000),
([wg0,w0,w1,w2,w3,w4],0x1000000000000000),
([wh,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wi],0x1000000000000000),
([wj,w0,w1,w2,w3,w4],0x1000000000000000),
([wk,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wl,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wm,w3,w4],0x1000000000000000),
([wn,w0,w1,w2,w3,w4],0x1000000000000000),
([wo,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wp,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wq,w4],0x1000000000000000),
([wr,w0,w1,w2,w3,w4],0x1000000000000000),
([ws,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,wt,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wu],0x1000000000000000),
([wv,w0,w1,w2,w3,w4],0x1000000000000000),
([ww,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wx,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,wy,w4],0x1000000000000000),
([wz,w0,w1,w2,w3,w4],0x1000000000000000),
([wA,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,wB,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wC],0x1000000000000000),
([wD,w0,w1,w2,w3,w4],0x1000000000000000),
([wE,w0,w1,w2,w3,w4],0x1000000000000000),
([w0,w1,w2,wF,w3,w4],0x1000000000000000),
([w0,w1,w2,w3,w4,wG],0x1000000000000000),
([wH,w0,w1,w2,w3,w4],0x1000000000000000),
([wI,w0,w1,w2,w3,w4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([w0,w1,wJ,w3,w4],0x10000000000),
([wK,w0,w1,w3,w4],0x10000000000),
([w5,w6,w2,w3,w4],0x10000000000),
([w0,w1,wL,w2,w3],0x10000000000),
([wM,w0,w1,w2,w3],0x10000000000),
([w7,w8,w2,w3,w4],0x10000000000),
([w0,wN,w2,w3,w4],0x10000000000),
([wO,w0,w2,w3,w4],0x10000000000),
([w9,w1,wa,w3,w4],0x10000000000),
([w0,w1,w2,wP,w4],0x10000000000),
([wQ,w0,w1,w2,w4],0x10000000000),
([wb,wc,w1,w3,w4],0x10000000000),
([w0,w1,w2,w3,wR],0x10000000000),
([wS,w0,w1,w2,w3],0x10000000000),
([wd,w1,w2,we,w4],0x10000000000),
([w0,w1,wT,w3,w4],0x10000000000),
([wU,w0,w1,w3,w4],0x10000000000),
([wf,wg0,w1,w2,w4],0x10000000000),
([w0,w1,w2,wV,w4],0x10000000000),
([wW,w0,w1,w2,w4],0x10000000000),
([wh,w1,w2,w3,wi],0x10000000000),
([w0,wX,w2,w3,w4],0x10000000000),
([wY,w0,w2,w3,w4],0x10000000000),
([wj,wk,w1,w2,w3],0x10000000000),
([w1,wZ,w2,w3,w4],0x10000000000),
([w10,w1,w2,w3,w4],0x10000000000),
([w11,w1,w2,w3,w4],0x10000000000),
([w12,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w13,w4],0x10000000000),
([w14,w0,w1,w2,w4],0x10000000000),
([w0,w1,w2,w15,w3],0x10000000000),
([w16,w0,w1,w2,w3],0x10000000000),
([wn,wo,w0,w3,w4],0x10000000000),
([w0,wp,w2,wq,w4],0x10000000000),
([w17,w1,w2,w3,w4],0x10000000000),
([w18,w1,w2,w3,w4],0x10000000000),
([w0,w1,w19,w3,w4],0x10000000000),
([w0,w1,w1a,w3,w4],0x10000000000),
([wr,ws,w0,w2,w4],0x10000000000),
([w1b,w1,w2,w3,w4],0x10000000000),
([w1c,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w1d],0x10000000000),
([w0,w1,w1e,w2,w3],0x10000000000),
([w1,w1f,w2,w3,w4],0x10000000000),
([w1g,w1,w2,w3,w4],0x10000000000),
([w0,w1,w1h,w3,w4],0x10000000000),
([w1i,w0,w1,w3,w4],0x10000000000),
([w0,w1,w2,w1j,w4],0x10000000000),
([w1k,w0,w1,w2,w4],0x10000000000),
([w1l,w1,w2,w3,w4],0x10000000000),
([w1m,w1,w2,w3,w4],0x10000000000),
([wv,ww,w0,w2,w3],0x10000000000),
([w1,w2,w1n,w3,w4],0x10000000000),
([w1o,w1,w2,w3,w4],0x10000000000),
([w0,w2,w1p,w3,w4],0x10000000000),
([w1q,w0,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w1r],0x10000000000),
([w1s,w0,w1,w2,w3],0x10000000000),
([w1t,w1,w2,w3,w4],0x10000000000),
([w1u,w1,w2,w3,w4],0x10000000000),
([wz,wA,w0,w1,w4],0x10000000000),
([w0,w1,wB,w3,wC],0x10000000000),
([w1v,w1,w2,w3,w4],0x10000000000),
([w1w,w1,w2,w3,w4],0x10000000000),
([w0,w1x,w2,w3,w4],0x10000000000),
([w0,w1y,w2,w3,w4],0x10000000000),
([wD,wE,w0,w1,w3],0x10000000000),
([w1z,w1,w2,w3,w4],0x10000000000),
([w1A,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w1B,w4],0x10000000000),
([w0,w1,w1C,w2,w4],0x10000000000),
([w1,w2,w3,w1D,w4],0x10000000000),
([w1E,w1,w2,w3,w4],0x10000000000),
([w1F,w1,w2,w3,w4],0x10000000000),
([w1G,w1,w2,w3,w4],0x10000000000),
([w0,w1H,w2,w3,w4],0x10000000000),
([w1I,w0,w2,w3,w4],0x10000000000),
([w0,w1,w1J,w3,w4],0x10000000000),
([w1K,w0,w1,w3,w4],0x10000000000),
([wH,wI,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([w6,wJ,w3,w4],0x1000000),
([w1L,w2,w3,w4],0x1000000),
([w5,wL,w2,w3],0x1000000),
([wN,wa,w3,w4],0x1000000),
([w1M,w1,w3,w4],0x1000000),
([w9,w1,wP,w4],0x1000000),
([w1,w2,we,wR],0x1000000),
([w1N,w1,w2,w4],0x1000000),
([wd,w1,wT,w4],0x1000000),
([w1,w2,wV,wi],0x1000000),
([w1O,w1,w2,w3],0x1000000),
([wh,wX,w2,w3],0x1000000),
([w1P,w0,w2,w4],0x1000000),
([w1Q,w0,w1,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([wL,wJ,w3],0x1000),
([wN,wP,w4],0x1000),
([w1,wT,wR],0x1000),
([wX,w2,wV],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b0_C2x0 : levelOK true b0_T b0_t 1 (b0_D1.map Prod.fst) ((b0_D2.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 16 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
set_option maxRecDepth 100000 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b0_C4x0 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x1 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x2 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x3 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C4x4 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  · exact b0_C4x2
  · exact b0_C4x3
  · exact b0_C4x4
  ))
set_option maxRecDepth 100000 in
theorem b0_C5x0 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C5x1 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_C5x2 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 16 b0_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  · exact b0_C5x1
  · exact b0_C5x2
  ))
set_option maxRecDepth 100000 in
theorem b0_C6x0 : levelOK true b0_T b0_t 5 (b0_D5.map Prod.fst) ((b0_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I6 : LevelN true b0_T 6 b0_D6 := levelStep b0_B b0_W b0_I5 (chunks 16 b0_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C6x0
  ))
theorem b0_L : LowN true b0_R b0_T 7 := lowSearch b0_B b0_I6 (by decide +kernel)
def b1_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(10,3),(9,3),(9,5)],[],[(1,0x2800280028002800280028002800280),(2,0x4800480048004800480048004800480),(4,0x10801080108010801080108010801080),(8,0x7e007e007e007e007e007e007e007e00)])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [160,161,162,208]
def b1_P : List Nat := []
noncomputable def b1_D5 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([w5,w0,w1,w2,w3],0x10000000000),
([w0,w1,w6,w2,w3],0x10000000000),
([w7,w0,w1,w2,w3],0x10000000000),
([w8,w0,w1,w2,w3],0x10000000000),
([w9,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,wa,w3],0x10000000000),
([wb,w0,w1,w2,w3],0x10000000000),
([wc,w0,w1,w2,w3],0x10000000000),
([wd,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w3,we],0x10000000000),
([wf,w0,w1,w2,w3],0x10000000000),
([wg0,w0,w1,w2,w3],0x10000000000),
([w0,wl,w1,w2,w3],0x10000000000),
([w0,w1,w2,wm,w3],0x10000000000),
([wn,w0,w1,w2,w3],0x10000000000),
([wo,w0,w1,w2,w3],0x10000000000),
([w0,wp,w1,w2,w3],0x10000000000),
([w0,w1,w2,w3,wq],0x10000000000),
([wr,w0,w1,w2,w3],0x10000000000),
([ws,w0,w1,w2,w3],0x10000000000),
([w0,w1,wx,w2,w3],0x10000000000),
([w0,w1,w2,w3,wy],0x10000000000),
([wz,w0,w1,w2,w3],0x10000000000),
([wA,w0,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([w5,w6,w2,w3],0x1000000),
([w0,w1,w1R,w3],0x1000000),
([w0,w1,w1S,w3],0x1000000),
([w7,w8,w2,w3],0x1000000),
([w0,w1,w1T,w3],0x1000000),
([w0,w1U,w1,w3],0x1000000),
([w9,w1,wa,w3],0x1000000),
([w0,w1V,w2,w3],0x1000000),
([w0,w1W,w2,w3],0x1000000),
([wb,wc,w1,w3],0x1000000),
([w0,w1X,w2,w3],0x1000000),
([w1Y,w0,w2,w3],0x1000000),
([w0,w1Z,w2,w3],0x1000000),
([w20,w0,w2,w3],0x1000000),
([w0,w1,w21,w3],0x1000000),
([w22,w0,w1,w3],0x1000000),
([w0,w23,w2,w3],0x1000000),
([w24,w0,w2,w3],0x1000000),
([w0,w1,wT,w3],0x1000000),
([wU,w0,w1,w3],0x1000000),
([wf,wg0,w1,w2],0x1000000),
([w0,wl,wm,w3],0x1000000),
([w25,w1,w2,w3],0x1000000),
([w26,w1,w2,w3],0x1000000),
([wn,wo,w0,w3],0x1000000),
([w27,w1,w2,w3],0x1000000),
([w28,w1,w2,w3],0x1000000),
([w1,w29,w2,w3],0x1000000),
([w2a,w1,w2,w3],0x1000000),
([w0,w1,w2b,w3],0x1000000),
([w2c,w0,w1,w3],0x1000000),
([w2d,w1,w2,w3],0x1000000),
([w2e,w1,w2,w3],0x1000000),
([w0,w1,w2f,w3],0x1000000),
([w2g,w0,w1,w3],0x1000000),
([wr,ws,w0,w2],0x1000000),
([w1,w2,w1n,w3],0x1000000),
([w1o,w1,w2,w3],0x1000000),
([w0,w2,w1p,w3],0x1000000),
([w1q,w0,w2,w3],0x1000000),
([w1t,w1,w2,w3],0x1000000),
([w1u,w1,w2,w3],0x1000000),
([w0,w2h,w2,w3],0x1000000),
([w2i,w0,w2,w3],0x1000000),
([wz,wA,w0,w1],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D2 : List StD := ([
([w1L,w2,w3],0x1000),
([w1M,w1,w3],0x1000),
([w2j,w0,w3],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D1 : List StD := []
theorem b1_I1 : LevelN true b1_T 1 b1_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b1_C2x0 : levelOK true b1_T b1_t 1 (b1_D1.map Prod.fst) ((b1_D2.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := levelStep b1_B b1_W b1_I1 (chunks 16 b1_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C2x0
  ))
set_option maxRecDepth 100000 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_C3x1 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_C3x2 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  · exact b1_C3x1
  · exact b1_C3x2
  ))
set_option maxRecDepth 100000 in
theorem b1_C4x0 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_C4x1 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 16 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b1_C5x0 : levelOK true b1_T b1_t 4 (b1_D4.map Prod.fst) ((b1_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 16 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_L : LowN true b1_R b1_T 6 := lowSearch b1_B b1_I5 (by decide +kernel)
def b2_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[(1,0xa8000000a8000000a8000000a80000),(2,0x8c0000008c0000008c0000008c000),(4,0x20c0000020c0000020c0000020c000),(8,0x5700c0005700c0005700c0005700c000),(16,0x3fa800003fa800003fa800003fa80000)])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D5 : List StD := []
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b2_C6x0 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 16 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[(1,0xa0000000a0000000a0000000a00),(2,0xc0000000c0000000c0000000c0),(4,0x50c0000050c0000050c0000050c0),(8,0x3a0000003a0000003a0000003a00),(16,0x53f0000053f0000053f0000053f0000)])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := []
noncomputable def b3_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b3_C4x0 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 16 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],[(1,0x280000002800000028000000280),(2,0x480000004800000048000000480),(4,0x1080000010800000108000001080),(8,0x7e0000007e0000007e0000007e00),(16,0x17f0000017f0000017f0000017f0000)])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D5 : List StD := []
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b4_C6x0 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 16 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfff88000fff88000fff88000fff88000
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],[(1,0x88000000880000008800000088000),(2,0x88000000880000008800000088000),(4,0x708000007080000070800000708000),(8,0x7008000070080000700800007008000),(16,0x7ff800007ff800007ff800007ff80000)])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D5 : List StD := []
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b5_C6x0 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 16 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[(1,0x2000000020000000200000002000000),(2,0x4cc000004cc000004cc000004cc0000),(4,0x1000f0001000f0001000f0001000f000),(8,0x3200f0003200f0003200f0003200f000),(16,0xecc00000ecc00000ecc00000ecc0000)])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xeeeaeac8eee0eac0eaeaeac0eac0eac0
def b7_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaa00aa00aa00aa00aa00aa00aa00aa,7,[6, 1, 4, 5, 2]) := mkSlice (w:=1) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[5, 4, 6, 3, 0]) := mkSlice (w:=2) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0xcccc0000cccc0000cccc0000cccc0000,5,[5, 6, 3, 0, 2]) := mkSlice (w:=18) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S3 : SliceN true b7_R b7_T (0xcccccccc00000000cccccccc00000000,7,[3, 4, 6, 0, 2]) := mkSlice (w:=34) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S4 : SliceN true b7_R b7_T (0xcccccccccccccccc0000000000000000,5,[4, 5, 0, 3, 2]) := mkSlice (w:=66) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S5 : SliceN true b7_R b7_T (0xf0f0f0f000000000f0f0f0f00000000,7,[1, 6, 3, 4, 0]) := mkSlice (w:=32) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S6 : SliceN true b7_R b7_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[5, 1, 4, 3, 0]) := mkSlice (w:=64) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S7 : SliceN true b7_R b7_T (0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 0, 2]) := mkSlice (w:=16) b7_B b6_B b6_L (by decide +kernel)
theorem b7_S8 : SliceN true b7_R b7_T (0xffff000000000000ffff00000000,5,[6, 2, 3, 0, 1]) := mkSlice (w:=32) b7_B b6_B b6_L (by decide +kernel)
theorem b7_S9 : SliceN true b7_R b7_T (0xffff000000000000ffff0000,7,[6, 0, 1, 2, 3]) := mkSlice (w:=16) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S10 : SliceN true b7_R b7_T (0xffff0000ffff0000000000000000,5,[5, 2, 3, 0, 1]) := mkSlice (w:=64) b7_B b6_B b6_L (by decide +kernel)
theorem b7_S11 : SliceN true b7_R b7_T (0xffffffff0000000000000000,7,[4, 0, 1, 2, 3]) := mkSlice (w:=64) b7_B b0_B b0_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaa00aa00aa00aa00aa00aa00aa00aa,7,[6, 1, 4, 5, 2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[5, 4, 6, 3, 0]),(0xcccc0000cccc0000cccc0000cccc0000,5,[5, 6, 3, 0, 2]),(0xcccccccc00000000cccccccc00000000,7,[3, 4, 6, 0, 2]),(0xcccccccccccccccc0000000000000000,5,[4, 5, 0, 3, 2]),(0xf0f0f0f000000000f0f0f0f00000000,7,[1, 6, 3, 4, 0]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[5, 1, 4, 3, 0]),(0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 0, 2]),(0xffff000000000000ffff00000000,5,[6, 2, 3, 0, 1]),(0xffff000000000000ffff0000,7,[6, 0, 1, 2, 3]),(0xffff0000ffff0000000000000000,5,[5, 2, 3, 0, 1]),(0xffffffff0000000000000000,7,[4, 0, 1, 2, 3])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,b7_S3,b7_S4,b7_S5,b7_S6,b7_S7,b7_S8,b7_S9,b7_S10,b7_S11,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(8,[]),(1,[]),(9,[]),(2,[]),(6,[]),(0,[(0,0,2)]),(4,[]),(3,[]),(10,[]),(0,[(0,0,1)]),(0,[(0,1,2)]),(9,[(0,1,2)]),(6,[(0,1,4)]),(9,[(2,1,3)]),(5,[]),(1,[(0,1,4)]),(6,[(0,2,4)]),(1,[(0,0,4)]),(11,[]),(1,[(0,2,4)]),(9,[(0,0,1)]),(9,[(2,2,4)]),(6,[(2,1,3)]),(9,[(0,0,2)]),(9,[(1,3,4)]),(0,[(2,2,4)]),(7,[]),(1,[(2,1,3)]),(6,[(2,2,3)]),(1,[(2,0,3)]),(1,[(2,2,3)]),(9,[(2,0,4)]),(1,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,1,4)]),(0,[(2,0,1)]),(1,[(2,2,4)]),(9,[(0,1,2),(2,0,5)]),(0,[(0,2,4)]),(0,[(2,1,2)]),(0,[(1,2,4)]),(0,[(2,0,2)]),(1,[(0,1,4),(2,2,5)]),(3,[(0,1,2)]),(5,[(0,1,3)]),(0,[(3,0,1)]),(9,[(0,0,1),(2,2,5)]),(6,[(2,1,4)]),(6,[(2,2,4)]),(0,[(3,0,2)]),(1,[(0,1,3)]),(1,[(0,2,3)]),(9,[(2,2,4),(2,0,5)]),(1,[(3,1,4)]),(1,[(1,1,3)]),(3,[(3,1,2)]),(9,[(2,0,2)]),(0,[(0,1,2),(2,0,5)]),(1,[(3,1,2)]),(1,[(3,2,4)]),(1,[(1,2,3)]),(1,[(2,1,2)]),(6,[(3,2,4)]),(6,[(1,2,3)]),(1,[(2,1,3),(2,2,5)]),(6,[(0,1,3)]),(6,[(0,2,3)]),(6,[(2,1,2)]),(0,[(0,0,2),(2,1,5)]),(9,[(3,0,2)]),(0,[(0,0,1),(2,2,5)]),(6,[(0,1,4),(1,2,5)]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(2,0,5)]),(6,[(2,1,3),(1,2,5)]),(9,[(0,0,2),(2,1,5)])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[(99,114)],[],[(1,0x222a2a0822202a002a2a2a002a002a00),(2,0x444040c8444040c0404040c040c040c0),(4,0x40404000e040c0404040c040c040c0),(8,0x40022000e002a0000002a002a002a00),(16,0x422000004200000002a000000000000),(32,0xa000800000000002a000000000000),(64,0x4000008042000000000000000000000)])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,208]
def b7_P : List Nat := [26,16,24,28,34,20,36,15,46,19,13,42,50,31,39,40,23,58,41,44,21,33,32,27,71,35,17,29,73,74,22,64,12,14,51,54,55,63,43,69,45,70,38,53,65,52,25,68,37,160,48,49,56,57,60,61,62,67,72,75,76,47,59,66,18,30]
noncomputable def b7_D10 : List StD := ([
([w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D9 : List StD := ([
([w5,w0,w1,w2,w3,w4,w2k,w2l],0x1001b49000000000000000000001b00490000),
([wb,w0,w1,w2,w3,w4,w2k,w2l],0x100018000000000000000000001804a0000),
([wh,w0,w1,w2,w3,w4,w2k,w2l],0x1000000023b0000200002000000000002020),
([w2m,w0,w1,w2,w3,w4,w2l],0x100001a0001a0001818900000000000),
([w2n,w0,w1,w2,w3,w4,w2l],0x101a000180180000000000000000),
([w2o,w0,w1,w2,w3,w4,w2k,w2l],0x10002d0000000001a062d00000000001a02d00060),
([wr,w0,w1,w2,w3,w4,w2k,w2l],0x100293f0000000000000000000029003f0000),
([w0,wt,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1000001a030000000000003000001a030000),
([w0,w1,w2,w3,wy,w4,w2k,w2l],0x100018001805f0000000000000000000000),
([wE,w0,w1,w2,w3,w4,w2k,w2l],0x100000180000000000001800100000010001),
([wI,w0,w1,w2,w3,w4,w2k,w2l],0x1000000043c000040000400000000000380380),
([w0,w1,w2,w3,w4,w2q,w2l],0x1001a00000180018000000000000),
([w2r,w0,w1,w2,w3,w4,w2l],0x100001a0001a0001818a00000000000),
([w2s,w0,w1,w2,w3,w4,w2k,w2l],0x10002f0000000001a01e2f00000000001a02f0001e0),
([w0,w1,w2,w3,w2t,w4,w2k,w2l],0x100000000000000000002e02e000000002e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D8 : List StD := ([
([w2u,w5,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000000049000001b0000000),
([w2u,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000002020),
([w2v,w5,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000500049000000000000),
([w2v,w0,w1,w2,w3,w4,w2k,w2l],0x1000005050003a00003a00005050000000503a00),
([w2w,w5,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000001b0000000004900000),
([w2w,w0,w1,w2,w3,w4,w2k,w2l],0x1001b000000000000000000001b00006060),
([w2x,w5,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000701b00000000000000),
([w2x,w0,w1,w2,w3,w4,w2k,w2l],0x105b01b5b00707006900001b690000070700000000701b00),
([w5,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x1001b0000000000000000000000000000000000),
([w2y,wb,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000100004a000000000000),
([w2y,w0,w1,w2,w3,w4,w2k,w2l],0x100000100000000002001000000001020201),
([wb,w0,w1,w2,w2z,w3,w4,w2k,w2l],0x10000000000000000000000000003a00004a00000),
([w0,w1,w2,w2z,w3,w4,w2k,w2l],0x1000001f01f00001f0003a00000003a03a004a04a0000),
([w2A,wh,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000006a000000000000000000),
([w2A,w0,w1,w2,w3,w4,w2k,w2l],0x10000028000000000280200280000280000280200),
([wh,w0,w1,w2,w2B,w3,w4,w2k,w2l],0x10000000000000000000000006a000000000000),
([w0,w1,w2,w2B,w3,w4,w2k,w2l],0x1000002b003b0002b00002b00000020002b000020),
([w2C,w0,w1,w2,w3,w4,w2k,w2l],0x100000003b00000000000000000003b00),
([w2D,w0,w1,w2,w3,w4,w2k,w2l],0x100001c01c004f00004f000001c01c000000001c03b00),
([wh,w0,wt,w1,w2,w3,w2k,w2l],0x100000000000000200000000000000),
([wh,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([wE,wh,w0,w1,w2,w3,w2k,w2l],0x10000000000200000000100000000200),
([wh,w0,w1,w2,w3,w2t,w2k,w2l],0x100000003b003b0000000000000000000),
([w2n,w0,w1,w2,w3,w2t,w4,w2l],0x1000000059001859002c002c000000000000000),
([w2w,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000000600002d00000),
([w2E,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000019000000000006000000000),
([w2E,w0,w1,w2,w3,w4,w2k,w2l],0x1006b0001900000066b0067e019000190000190000190600),
([w2C,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000002d0000000000600),
([w2F,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000002d000000000000),
([w2F,w0,w1,w2,w3,w4,w2k,w2l],0x1000001d01d06c0000002d00001d01d00000001d06c00),
([w2o,w0,wt,w1,w2,w3,w4,w2k,w2l],0x10000000000000600000000000000000000000),
([w2o,w0,w2p,w1,w2,w3,w4,w2k],0x100000000000000000000000000600),
([w2o,w0,w1,w2,w3,w2t,w4,w2k],0x102d00000000000000000000002d00000),
([w2G,wr,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000003f0000029000003800),
([w2G,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000004040),
([wr,w0,w1,w2,w3,w2H,w4,w2k,w2l],0x1000000000000000000005000000000003f00000),
([w0,w1,w2,w3,w2H,w4,w2k,w2l],0x10000000050500004b04b00003f00000505050500),
([w2I,wr,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000290000000003f00000),
([w2I,w0,w1,w2,w3,w4,w2k,w2l],0x10029000000000000000000002900001e01e0),
([wr,w0,w1,w2,w3,w2J,w4,w2k,w2l],0x1000000000000000000007000000000290000000),
([w0,w1,w2,w3,w2J,w4,w2k,w2l],0x105c0295c000007070005e0005e00295e0000007070070700),
([wr,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x100290000000000000000000000000000000000),
([w1g,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000004c0000004c00),
([w0,w1,w2,w3,w1j,w4,w2k,w2l],0x1000000000000004d04d0000000000000),
([w0,w2K,w1,w2,w3,w4,w2k,w2l],0x100000303000000000000002e02e003030000),
([w2L,w0,w1,w2,w3,w4,w2k,w2l],0x100002a06d6e007f0000000002a06d6e00000000000),
([wI,w0,wt,w1,w2,w3,w2k,w2l],0x100000000000000400000000000000),
([w2s,w0,wt,w1,w2,w3,w4,w2k,w2l],0x100000000000001e00000000000000000000000),
([w2w,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x100000000000600000000000000000000300000),
([w2M,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000006f0000006f00),
([w0,w1,w2,w3,w2N,w4,w2k,w2l],0x100000000000000780780000000000000),
([w2I,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1000000000001e00000000000000000000300000),
([w0,w2K,w2p,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w2O,w0,w1,w2,w3,w4,w2k,w2l],0x1000003030007900000000303000000007900),
([wI,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000000000000000000380),
([w2s,w0,w2p,w1,w2,w3,w4,w2k],0x1000000000000000000000000001e00),
([w0,w2p,w1,w2,w3,w2t,w4,w2k],0x102c0002c303000000002e0000000002c30300000),
([w0,w1,w2,w3,w2P,wy,w4,w2k,w2l],0x10000005f0000000000000001f000000000000000),
([w0,w1,w2,w3,w2P,w4,w2k,w2l],0x1000000001f01f00004b0000004b004b001f01f01f01f00),
([w2Q,w0,w1,w2,w3,wy,w4,w2k,w2l],0x10000005f000000000100000000000000000003800),
([w2Q,w0,w1,w2,w3,w4,w2k,w2l],0x1000001000000000040010010000001040401),
([wE,w1A,w0,w1,w2,w3,w4,w2k,w2l],0x10000000004c000000000000000000000000000),
([w1A,w0,w1,w2,w3,w4,w2k,w2l],0x100000100000000004c0010001004e0001004c0),
([wE,w0,w1,w2,w3,w1B,w4,w2k,w2l],0x100000000000004d00000000000000000000000),
([w0,w1,w2,w3,w1B,w4,w2k,w2l],0x1000048000010000000100004d004d001001000),
([wI,wE,w0,w1,w2,w3,w2k,w2l],0x100000000004000100000004000000010),
([w0,w2R,w1,w2,w3,w4,w2k,w2l],0x1000002800000000028040380000400028002800028),
([w0,w1,w2,w2S,w3,w4,w2k,w2l],0x1000002b003c00000002b00000040002b002b02b00),
([w2T,w0,w1,w2,w3,w4,w2k,w2l],0x100000003c00000000000000000003c00),
([w0,w1,w2,w3,w2U,w4,w2k,w2l],0x100000001c01c0005d0003c005d000380001c01c001c01c00),
([wI,w0,w1,w2,w3,w2t,w2k,w2l],0x100000003c003c0000000000000000000),
([w0,w1,w2,w3,w2t,w4,w2q,w2l],0x1000000000005900059002c0002c000000000),
([w2I,w2s,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000001e00002f00000),
([w2s,w0,w2V,w1,w2,w3,w4,w2k,w2l],0x10000190000000000000000000000000000001e00),
([w0,w2V,w1,w2,w3,w4,w2k,w2l],0x100188000190000001e000190000001e00019001900019),
([w2T,w2s,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000002f00000380000000),
([w2s,w0,w1,w2,w2W,w3,w4,w2k,w2l],0x100000000000000000000000000000002f00000),
([w0,w1,w2,w2W,w3,w4,w2k,w2l],0x1000001d01d000007a00007a0002f000001d01d01d01d00),
([w2s,w0,w1,w2,w3,w2t,w4,w2k],0x102f00000000000000000000002f00000),
([w2X,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x1004e0000000000000000000000000000000000),
([w2X,w0,w1,w2,w3,w4,w2k,w2l],0x100000004e00004e0000000000000004e00),
([w2Y,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x100680000000000000000000000000000000000),
([w2Y,w0,w1,w2,w3,w4,w2k,w2l],0x100006802c5a05a000002e000006802c5a05a0002e58000002e00),
([w0,w1,w2,w3,w2t,w4,w2Z,w2k,w2l],0x100004800000000000000000000000000000000),
([w0,w1,w2,w3,w4,w2Z,w2k,w2l],0x1000000000004800480048048000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D7 : List StD := ([
([w2A,w5,w0,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w30,w5,w0,w1,w2,w3,w4,w2k],0x10000000000000002a0000000000000),
([w30,w0,w1,w2,w3,w4,w2k],0x1002a0000000002a0000000000),
([w2E,w5,w0,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w31,w5,w0,w1,w2,w3,w2k,w2l],0x1000000000000000390000000000000),
([w2x,w2w,w0,w1,w2,w3,w4,w2k],0x1000000000000000005b00000000000),
([w2E,w2w,w0,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2w,w0,w1,w2,w3,w32,w2k,w2l],0x10000000000000000000000000000),
([w31,w2w,w0,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w31,w0,w1,w2,w3,w2k,w2l],0x10003900000000039000000000),
([w2w,w0,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w33,w2k,w2l],0x100007b000000000000000000000000),
([w34,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wb,w1A,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wb,w0,w35,w2,w3,w4,w2k,w2l],0x100000000000000000000200000000),
([wb,w0,w1,w2B,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wb,w0,w1,w2,w36,w3,w4,w2k],0x1000000000000000000004f00000000),
([w0,w35,w2,w3,w4,w2k,w2l],0x1000003d0000000000003d0000),
([w0,w1,w2,w36,w3,w4,w2k],0x1003e00000000000004f03e00000),
([w37,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w38,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w39,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w39,w0,w2,w3,w4,w2k,w2l],0x10000058000000058000000000),
([w2C,w0,w2p,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([wh,w0,w2p,w1,w2,w3,w2t,w2k],0x10000000000000000000000000000),
([w2Y,wh,w0,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w31,w2o,w0,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w2x,w2o,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2E,w2o,w0,w2p,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2E,w0,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w2X,w2o,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w39,w2o,w0,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2D,w2o,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2F,w2o,w0,w1,w2,w3,w2t,w2k],0x10000000000000000000000000000),
([w3a,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2F,w0,w2p,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2o,w0,w2K,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2O,w2o,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2X,w2o,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w2Y,w2o,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([wr,w0,w1,w2,w3,w3b,w4,w2k],0x1000000000000002a00000000000000),
([w0,w1,w2,w3,w3b,w4,w2k],0x100002a0000000000002a0002a00),
([wr,w0,w2V,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wr,w0,w1,w2,w3,w3c,w2k,w2l],0x1000000000000003900000000000000),
([w2I,w0,w1,w2,w3,w2J,w4,w2k],0x1000000000000000000000005c00000),
([w2I,w0,w2V,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2I,w0,w1,w2,w3,w3d,w2k,w2l],0x10000000000000000000000000000),
([w2I,w0,w1,w2,w3,w3c,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3c,w2k,w2l],0x1000003900000000000039003900),
([w2I,w0,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w3e,w2k,w2l],0x100007c000000000000000000000000),
([w3f,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w3g,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3h,w4,w2k,w2l],0x10000000000000000000000000000),
([w3i,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000007d00000000000),
([w0,w1,w2,w3,w3j,w4,w2k,w2l],0x10000000000000000000000000000),
([w2s,w0,w2K,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2E,w0,w2p,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w31,w0,w2p,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w2x,w0,w2p,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2M,w0,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w1,w2,w3,w2N,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w2V,w2p,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w3c,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w2J,w4,w2k],0x10000000000000000000000000000),
([w2Y,w0,w2p,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w3k,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3l,w4,w2k,w2l],0x10000000000000000000000000000),
([w2s,w2O,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2T,w0,w2p,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([wI,w0,w2p,w1,w2,w3,w2t,w2k],0x10000000000000000000000000000),
([w2s,w0,w2V,w2p,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w2W,w3,w4,w2k],0x10000000000000000000000000000),
([w2X,w0,w2p,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2Y,w0,w2p,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w4,w2Z,w2k],0x10000000000000000000000000000),
([w0,w3m,w2,w3,wy,w4,w2k,w2l],0x10000000000000003d0000000000000),
([w0,w1,w2,w1B,wy,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,wy,w3n,w4,w2k],0x10000000000000003e0000000000000),
([w0,w3m,w2,w3,w4,w2k,w2l],0x1000003d0000000000003d003d00),
([w0,w1,w2,w3,w3n,w4,w2k],0x100003e000000000005d03e0003e00),
([w3o,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w3p,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2Y,wI,w0,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w2s,w0,w1,w2,w3,w3c,w2k,w2l],0x10000000000000000000000000000),
([w2s,w0,w1,w2,w3,w2J,w4,w2k],0x10000000000000000000000000000),
([w0,w2V,w1,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w2s,w0,w1,w2,w4,w2Z,w2k,w2l],0x10000000000000000000000000000),
([w2s,w0,w1,w2,w2W,w3,w2t,w2k],0x10000000000000000000000000000),
([w3q,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2Y,w2s,w0,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w2s,w0,w1,w2,w2t,w4,w2Z,w2k],0x10000000000000000000000000000),
([w0,w3r,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w3s,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000580000000),
([w0,w1,w2,w3,w3t,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w3u,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([w2E,w2x,w0,w2,w3,w4,w2k],0x1000000000000000000000),
([w2E,w0,w2,w3,w32,w2k,w2l],0x1000000000000000000000),
([w2x,w0,w1,w2,w3,w32,w2k],0x1000000000000000000000),
([w0,w2V,w2,w3,w2J,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w2J,w3d,w2k],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D5 : List StD := []
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b7_C6x0 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 16 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b7_C7x0 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x1 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x2 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x3 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x4 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x5 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 16 b7_D7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  · exact b7_C7x1
  · exact b7_C7x2
  · exact b7_C7x3
  · exact b7_C7x4
  · exact b7_C7x5
  ))
set_option maxRecDepth 100000 in
theorem b7_C8x0 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C8x1 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C8x2 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C8x3 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C8x4 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C8x5 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I8 : LevelN true b7_T 8 b7_D8 := levelStep b7_B b7_W b7_I7 (chunks 16 b7_D8 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C8x0
  · exact b7_C8x1
  · exact b7_C8x2
  · exact b7_C8x3
  · exact b7_C8x4
  · exact b7_C8x5
  ))
set_option maxRecDepth 100000 in
theorem b7_C9x0 : levelOK true b7_T b7_t 8 (b7_D8.map Prod.fst) ((b7_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I9 : LevelN true b7_T 9 b7_D9 := levelStep b7_B b7_W b7_I8 (chunks 16 b7_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C9x0
  ))
set_option maxRecDepth 100000 in
theorem b7_C10x0 : levelOK true b7_T b7_t 9 (b7_D9.map Prod.fst) ((b7_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I10 : LevelN true b7_T 10 b7_D10 := levelStep b7_B b7_W b7_I9 (chunks 16 b7_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C10x0
  ))
theorem b7_L : LowN true b7_R b7_T 11 := lowSearch b7_B b7_I10 (by decide +kernel)
def b8_T : Nat := 0xfffafcf8ffc00000fffafcf8ffc00000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,34,35),(1,20,22),(2,18,22),(3,16,24),(4,6,22),(5,3,35)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN false b8_R b8_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b8_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b8_S1 : SliceN false b8_R b8_T (0x3333333333333333,5,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b8_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b8_S2 : SliceN false b8_R b8_T (0xffff0000ffff0000,5,[0, 1, 2, 5, 3]) := mkSlice (w:=16) b8_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b8_S3 : SliceN false b8_R b8_T (0xaa00aa00aa00aa,6,[1, 2, 4, 5]) := mkSlice (w:=1) b8_B b1_B (lower_down b1_L) (by decide +kernel)
def b8_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0x3333333333333333,5,[0, 2, 3, 4, 5]),(0xffff0000ffff0000,5,[0, 1, 2, 5, 3]),(0xaa00aa00aa00aa,6,[1, 2, 4, 5])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN false b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(3,[(0,1,3)]),(3,[(1,0,1)]),(3,[(0,0,1)]),(3,[(1,1,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(0,[(0,0,3)]),(3,[(1,0,2)]),(0,[(1,0,3)]),(3,[(0,0,3)]),(3,[(0,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(0,1,4)]),(3,[(1,1,3)]),(3,[(1,2,3)]),(0,[(1,3,4)]),(0,[(0,0,1),(1,2,5)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,3),(1,4,5)]),(3,[(0,0,3),(1,2,4)]),(3,[(0,1,3),(1,0,4)]),(0,[(0,1,4),(1,0,5)]),(3,[(0,1,3),(1,2,4)]),(0,[(0,1,4),(1,3,5)]),(3,[(1,1,3),(0,0,4)]),(3,[(1,2,3),(0,0,4)]),(0,[(1,3,4),(0,0,5)]),(3,[(1,2,3),(0,1,4)]),(0,[(1,3,4),(0,1,5)])]
def b8_t : Tabs := (b8_C.map (mkCut false b8_Z),[(36,50),(24,15),(36,15),(22,50),(35,15),(24,41)],[(42,19,50,24,15,35),(22,41,50,36,15,24),(42,19,50,24,15,49),(22,41,21,35,50,36)],[(1,0xa000800000000000a000800000000),(2,0xc0800c0000000000c0800c00000),(4,0x50307000c000000050307000c00000),(8,0x50004003f000000050004003f000000),(16,0x3020000ffc0000003020000ffc00000),(32,0x3afcf800000000003afcf800000000)])
theorem b8_W : TabsP false b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [183,0,1,2,3,184,4,160,5,6,161,7,208]
def b8_P : List Nat := [163,20,26,28,31,162,15,164,165,22,23,24,25,27,29,30,32,33,34,8,9,10,11,12,13,14,185,16,186,17,18,19,21]
noncomputable def b8_D8 : List StD := ([
([w0,w1,w2,w3,w4,w2k],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D7 : List StD := ([
([w0,wl,w1,w2,w3,w4,w2k],0x100000000000000002c00000),
([w0,w1,w2,wm,w3,w4,w2k],0x100000000000000002d00000),
([w0,wt,w1,w2,w3,w4,w2k],0x100000000000000002f002e000),
([w0,w1,w2,w3,w4,wu,w2k],0x10000000000000000390003800),
([w0,w3v,w1,w2,w3,w4,w2k],0x10000000600000003b000003a00),
([w0,w1,w2,w3,w4,w2k,w3w],0x10000000000006000000000),
([w0,w1,wB,w2,w3,w4,w2k],0x100000003d00700000003c007000),
([w0,w1,w2,w3,w4,wC,w2k],0x100000000000000003e00000),
([w0,w1,w3x,w2,w3,w4,w2k],0x100001180000000000003f00000),
([w0,w1,w2,w3,w4,w2k,w3y],0x100000000118000000000000480),
([w0,w1,w2,w3,w3z,w4,w2k],0x101900000000000000000000),
([w0,w1,w2,w3,w4,w2k,w3A],0x10001900200000000000049002020)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D6 : List StD := ([
([w0,w1,w2,w3B,w4,w2k],0x1000000000001a0000),
([w0,w1,w2,w3C,w3,w4,w2k],0x100000000000000001b00000),
([w0,w1,w2,w3,w4,w2k,w3D],0x1000000000000000001c0000),
([w0,w1,w2,w3,w3E,w2k],0x1000000000000001d0),
([w0,w1,w3F,w3,w4,w2k],0x1000000000000000),
([w0,w2,w3G,w3,w4,w2k],0x10000000003001e00300),
([w0,w1,w2,w3H,w4,w2k],0x1000000000000000),
([w0,w1,w2,w3,w3I,w2k],0x10000004000001f00400),
([w0,w3J,w2,w3,w4,w2k],0x1000010000000000280),
([w0,w2,w3,w4,w3K,w2k],0x1000000000000000),
([w0,w3L,w2,w3,w4,w2k],0x10000000000029005050),
([w0,w1,w3M,w3,w4,w2k],0x1000000000002b002a00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D5 : List StD := []
theorem b8_I5 : LevelN false b8_T 5 b8_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b8_C6x0 : levelOK false b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN false b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 16 b8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b8_C7x0 : levelOK false b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN false b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 16 b8_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  ))
set_option maxRecDepth 100000 in
theorem b8_C8x0 : levelOK false b8_T b8_t 7 (b8_D7.map Prod.fst) ((b8_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN false b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 16 b8_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  ))
theorem b8_L : LowN false b8_R b8_T 9 := lowSearch b8_B b8_I8 (by decide +kernel)
def b9_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b9_B b1_B b1_L (by decide +kernel)
def b9_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[(1,0x220800002208000022080000220800),(2,0x440800004408000044080000440800),(4,0x7000000070000000700000007000),(8,0x1100f8001100f8001100f8001100f800),(16,0x7ee000007ee000007ee000007ee0000)])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D5 : List StD := []
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b9_C6x0 : levelOK true b9_T b9_t 5 (b9_D5.map Prod.fst) ((b9_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 16 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xeeeaeac8eee0eac0eaeaeac0eac0eac0
def b10_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN false b10_R b10_T (0xffffffffffffffff0000000000000000,9,[5, 4, 3, 2, 1, 0]) := mkSlice (w:=64) b10_B b8_B b8_L (by decide +kernel)
theorem b10_S1 : SliceN false b10_R b10_T (0xaa00aa00aa00aa00aa00aa00aa00aa,7,[6, 1, 4, 5, 2]) := mkSlice (w:=1) b10_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b10_S2 : SliceN false b10_R b10_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[5, 4, 6, 3, 0]) := mkSlice (w:=2) b10_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b10_S3 : SliceN false b10_R b10_T (0xcccc0000cccc0000cccc0000cccc0000,5,[5, 6, 3, 0, 2]) := mkSlice (w:=18) b10_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b10_S4 : SliceN false b10_R b10_T (0xcccccccc00000000cccccccc00000000,7,[3, 4, 6, 0, 2]) := mkSlice (w:=34) b10_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b10_S5 : SliceN false b10_R b10_T (0xcccccccccccccccc0000000000000000,5,[4, 5, 0, 3, 2]) := mkSlice (w:=66) b10_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b10_S6 : SliceN false b10_R b10_T (0xf0f0f0f000000000f0f0f0f00000000,7,[1, 6, 3, 4, 0]) := mkSlice (w:=32) b10_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b10_S7 : SliceN false b10_R b10_T (0xf0f0f0f0f0f0f0f0000000000000000,7,[5, 1, 4, 3, 0]) := mkSlice (w:=64) b10_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b10_S8 : SliceN false b10_R b10_T (0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 0, 2]) := mkSlice (w:=16) b10_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b10_S9 : SliceN false b10_R b10_T (0xff00ff0000000000ff00ff00000000,5,[6, 2, 4, 0, 1]) := mkSlice (w:=32) b10_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b10_S10 : SliceN false b10_R b10_T (0xffff000000000000ffff00000000,5,[6, 2, 3, 0, 1]) := mkSlice (w:=32) b10_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b10_S11 : SliceN false b10_R b10_T (0xffff000000000000ffff0000,7,[6, 0, 1, 2, 3]) := mkSlice (w:=16) b10_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b10_S12 : SliceN false b10_R b10_T (0xffff0000ffff0000000000000000,5,[5, 2, 3, 0, 1]) := mkSlice (w:=64) b10_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b10_S13 : SliceN false b10_R b10_T (0xffffffff0000000000000000,7,[4, 0, 1, 2, 3]) := mkSlice (w:=64) b10_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b10_S14 : SliceN false b10_R b10_T (0xffffffff000000000000000000000000,7,[3, 4, 2, 1, 0]) := mkSlice (w:=96) b10_B b9_B (lower_down b9_L) (by decide +kernel)
def b10_Z : List SliceD := [(0xffffffffffffffff0000000000000000,9,[5, 4, 3, 2, 1, 0]),(0xaa00aa00aa00aa00aa00aa00aa00aa,7,[6, 1, 4, 5, 2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[5, 4, 6, 3, 0]),(0xcccc0000cccc0000cccc0000cccc0000,5,[5, 6, 3, 0, 2]),(0xcccccccc00000000cccccccc00000000,7,[3, 4, 6, 0, 2]),(0xcccccccccccccccc0000000000000000,5,[4, 5, 0, 3, 2]),(0xf0f0f0f000000000f0f0f0f00000000,7,[1, 6, 3, 4, 0]),(0xf0f0f0f0f0f0f0f0000000000000000,7,[5, 1, 4, 3, 0]),(0xff000000ff000000ff000000ff0000,5,[6, 1, 5, 0, 2]),(0xff00ff0000000000ff00ff00000000,5,[6, 2, 4, 0, 1]),(0xffff000000000000ffff00000000,5,[6, 2, 3, 0, 1]),(0xffff000000000000ffff0000,7,[6, 0, 1, 2, 3]),(0xffff0000ffff0000000000000000,5,[5, 2, 3, 0, 1]),(0xffffffff0000000000000000,7,[4, 0, 1, 2, 3]),(0xffffffff000000000000000000000000,7,[3, 4, 2, 1, 0])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN false b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,b10_S7,b10_S8,b10_S9,b10_S10,b10_S11,b10_S12,b10_S13,b10_S14,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(11,[]),(4,[]),(10,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(0,0,1)]),(6,[]),(0,[]),(0,[(0,4,5)]),(0,[(1,4,5)]),(7,[]),(0,[(0,2,5)]),(0,[(1,2,5)]),(0,[(0,1,5)]),(0,[(1,1,5)]),(13,[]),(14,[]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(11,[(0,1,2)]),(13,[(0,1,2)]),(2,[(0,0,4)]),(0,[(1,4,5),(0,2,6)]),(0,[(1,4,5),(0,1,6)]),(2,[(0,1,4)]),(6,[(0,3,4)]),(7,[(0,2,4)]),(11,[(0,1,3)]),(7,[(0,0,4)]),(1,[(0,1,3)]),(11,[(1,1,3)]),(1,[(0,2,3)]),(13,[(1,1,3)]),(1,[(0,0,3)]),(14,[(1,2,4)]),(0,[(0,2,5),(1,4,6)]),(2,[(0,3,4)]),(6,[(0,2,4)]),(0,[(0,2,5),(1,3,6)]),(0,[(0,2,5),(1,1,6)]),(7,[(0,3,4)]),(4,[(0,0,3)]),(11,[(0,1,4)]),(9,[]),(1,[(1,1,3)]),(14,[(0,0,4)]),(1,[(1,3,4)]),(1,[(0,0,4)]),(13,[(0,1,4)]),(2,[(0,1,2)]),(11,[(1,1,4)]),(12,[]),(0,[(1,2,5),(0,1,6)]),(13,[(1,1,4)]),(4,[(0,1,3)]),(0,[(0,1,5),(1,2,6)]),(14,[(0,1,4)]),(11,[(0,0,1)]),(13,[(0,0,1)]),(11,[(1,3,4)]),(0,[(1,1,5),(0,2,6)]),(13,[(1,3,4)]),(11,[(0,2,3)]),(11,[(1,2,3)]),(11,[(1,2,4)]),(13,[(1,2,4)]),(13,[(0,0,2)]),(11,[(0,0,2)]),(11,[(0,0,3)]),(1,[(1,0,4)]),(1,[(1,0,2)]),(7,[(0,2,3)]),(4,[(0,0,1)]),(5,[]),(4,[(0,1,2)]),(8,[]),(11,[(0,2,4)]),(13,[(0,2,4)]),(4,[(1,1,4)]),(7,[(0,1,2)]),(0,[(0,1,4),(1,1,2)]),(14,[(0,1,3)]),(2,[(1,0,3)]),(0,[(1,1,4),(0,5,6)]),(4,[(1,0,4)]),(2,[(0,1,3)]),(14,[(0,0,1)]),(3,[]),(13,[(1,1,2)]),(7,[(1,1,4)]),(2,[(1,2,4)]),(13,[(1,2,3)]),(6,[(0,0,1)]),(7,[(1,2,3)]),(7,[(1,0,3)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(0,[(0,1,2),(1,3,6)]),(0,[(1,1,2),(0,5,6)]),(4,[(1,0,1)]),(14,[(1,0,1)]),(7,[(1,2,4)]),(14,[(1,1,4)]),(13,[(1,0,1)]),(11,[(1,0,1)]),(11,[(1,0,3)]),(6,[(0,1,3)]),(13,[(1,0,4)]),(11,[(1,0,4)]),(0,[(0,4,5),(1,1,6)]),(4,[(0,0,3),(1,4,5)]),(11,[(0,1,4),(1,3,5)]),(14,[(0,0,4),(1,2,5)]),(13,[(0,1,4),(1,3,5)]),(1,[(0,0,4),(1,3,5)]),(13,[(0,1,4),(1,0,5)]),(11,[(0,1,4),(1,0,5)]),(11,[(1,1,4),(0,0,5)]),(14,[(1,0,4),(0,1,5)]),(1,[(1,0,1)]),(1,[(1,0,3)]),(14,[(0,1,4),(1,0,5)]),(4,[(0,1,3),(1,0,5)]),(6,[(0,3,4),(1,2,5)]),(0,[(0,1,5),(1,4,6)]),(1,[(0,0,2),(1,1,5)]),(1,[(0,0,1),(1,2,5)]),(11,[(1,3,4),(0,1,5)]),(13,[(0,2,3)]),(1,[(1,3,4),(0,1,5)]),(11,[(0,0,4)]),(11,[(0,2,3),(1,4,5)]),(2,[(0,0,4),(0,3,4)]),(7,[(0,0,4),(0,3,4)]),(11,[(1,3,4),(0,2,5)]),(11,[(0,0,3),(1,4,5)]),(11,[(1,3,4),(0,0,5)]),(11,[(1,2,3),(0,0,5)]),(4,[(1,1,2)]),(7,[(0,1,3)]),(4,[(1,3,4)]),(7,[(1,2,4),(0,3,5)]),(13,[(1,0,1),(0,4,5)]),(11,[(1,0,1),(0,4,5)]),(11,[(1,0,4),(0,1,5)]),(1,[(1,0,2),(0,3,5)]),(6,[(0,2,4),(1,3,5)]),(1,[(1,0,4),(0,1,5)]),(1,[(1,0,1),(0,4,5)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,3,4),(0,0,5)]),(7,[(0,0,4),(1,3,5)]),(13,[(1,0,4),(0,1,5)]),(6,[(0,2,3),(1,2,3)])]
def b10_t : Tabs := (b10_C.map (mkCut false b10_Z),[(6,21),(6,35),(49,58),(9,58),(85,83),(6,124),(6,58),(9,21),(9,35),(85,101),(49,35),(6,101),(6,83),(9,124),(90,83),(99,83),(49,101),(9,106),(9,83),(49,83),(85,124),(49,124),(90,124)],[(49,106,58,9,35,90),(99,21,83,49,35,85),(9,114,58,49,21,90),(85,106,124,9,101,90),(85,58,124,9,83,6),(90,21,124,6,83,9),(9,114,124,49,21,90),(99,124,106,49,101,6),(85,58,124,49,83,6),(49,106,58,99,35,90),(9,114,58,99,21,90),(99,124,106,9,101,6),(85,35,101,49,83,6),(9,114,58,99,35,90),(9,114,58,99,83,90),(99,21,83,49,101,6),(9,114,58,49,35,90),(9,114,106,49,21,90),(90,101,124,6,106,49),(90,101,124,6,83,9),(90,101,124,6,114,9),(99,124,106,85,101,6),(90,35,58,99,83,9),(85,106,83,6,21,90),(90,101,124,6,106,85)],[(1,0x222a2a0822202a002a2a2a002a002a00),(2,0x444040c8444040c0404040c040c040c0),(4,0x40404000e040c0404040c040c040c0),(8,0x40022000e002a0000002a002a002a00),(16,0x422000004200000002a000000000000),(32,0xa000800000000002a000000000000),(64,0x4000008042000000000000000000000)])
theorem b10_W : TabsP false b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,1,2,183,184,3,4,5,185,6,7,8,208]
def b10_P : List Nat := [187,188,186,12,17,37,53,18,9,190,164,34,52,162,27,171,65,174,120,42,172,176,56,195,160,198,35,178,167,163,50,15,161,36,43,166,39,30,48,193,32,180,202,73,44,175,47,191,75,24,116,31,91,46,123,77,13,169,25,14,63,80,165,60,194,173,105,102,79,196,21,62,54,100,189,58,153,67,192,70,201,23,206,142,168,117,114,103,20,55,59,82,177,10,57,204,71,140,133,49,22,16,156,26,11,81,197,118,179,135,76,33,68,101,51,127,40,45,125,130,205,64,66,69,97,104,85,106,19,154,138,61,132,83,74,38,98,112,151,129,141,139,157,115,41,72,199,78,87,88,94,137,150,143,119,131,181,134,111,113,84,207,170,29,90,92,200,152,155,158,159,121,122,124,126,128,136,182,144,145,146,147,148,149,28,86,89,93,95,96,99,203,107,108,109,110]
noncomputable def b10_D11 : List StD := ([
([w0,w1,w2,w3,w4,w2k,w2l],0x1019019001900019000019000001900000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D10 : List StD := ([
([w5,w0,w1,w2,w3,w4,w2k,w2l],0x1001be001be0001be00000000000000390191be000000),
([w0,w1,w6,w2,w3,w4,w2k,w2l],0x1001d90000000000000000000000000039),
([w9,w0,w1,w2,w3,w4,w2k,w2l],0x100400400000000000040000490019000000),
([w0,w1,w2,wa,w3,w4,w2k,w2l],0x100400000000040000000000000000490),
([wd,w0,w1,w2,w3,w4,w2k,w2l],0x10790790000079000079000000001e00019000000),
([w0,w1,w2,w3,we,w4,w2k,w2l],0x107c07c0000000007c000007c00000000001e00),
([wh,w0,w1,w2,w3,w4,w2k,w2l],0x1048000480004800004800000003e00001948000000),
([w0,w1,w2,w3,w4,wi,w2k,w2l],0x1000000000001ce000001ce0000000003e000),
([w2m,w0,w1,w2,w3,w4,w2k,w2l],0x105000500050000500000503e0000019000000),
([w2m,w0,w1,w2,w3,w4,w2l],0x10050050005000000000500000),
([w0,w1,w2,w3,w4,w2k,w3N,w2l],0x101800018000000000000000000003e0000),
([w2o,w0,w1,w2,w3,w4,w2k,w2l],0x101901905180190180019041804001905180004019050004000518000400),
([w0,wl,w1,w2,w3,w4,w2k,w2l],0x10040040000000400001b0190000004000000),
([w0,w1,w2,wm,w3,w4,w2k,w2l],0x1004004000000000000000001b04000000),
([w0,wp,w1,w2,w3,w4,w2k,w2l],0x1002890000028900000007f0019000000000000),
([w0,w1,w2,w3,wq,w4,w2k,w2l],0x1001b9000001b900000000000007f00000000),
([w0,wt,w1,w2,w3,w4,w2k,w2l],0x1000018f00018f0000003900018f00000018f000000),
([w0,w1,w2,w3,w4,wu,w2k,w2l],0x100000001cd000000000000390001cd000000),
([w0,w3v,w1,w2,w3,w4,w2k,w2l],0x1000050005000007f00000000005000000),
([w0,w1,w2,w3,w4,w2k,w3w,w2l],0x10180001800018000000000007f000018000000),
([w0,w2p,w1,w2,w3,w4,w2k,w2l],0x10190190501905001900007f0000400500000190500000),
([w0,w1,wx,w2,w3,w4,w2k,w2l],0x1004000000004c01900000000000000000),
([w0,w1,w2,w3,wy,w4,w2k,w2l],0x100400400040000400004c0000000000000),
([w0,w1,wB,w2,w3,w4,w2k,w2l],0x1004004000004c0019000000000004000000),
([w0,w1,w2,w3,w4,wC,w2k,w2l],0x100000004000040004c000000004000000),
([w0,w1,w3x,w2,w3,w4,w2k,w2l],0x10000400004900019000000000004000000),
([w0,w1,w2,w3,w4,w2k,w3y,w2l],0x101800018000180000004900000000018000000),
([w0,w1,w3O,w2,w3,w4,w2k,w2l],0x1001900190001900000000000000019000000),
([w0,w1,w2,wF,w3,w4,w2k,w2l],0x101aa000003d01900001aa000001aa000000000000),
([w0,w1,w2,w3,w4,wG,w2k,w2l],0x100000006a0003d06a000006a000000000000),
([w0,w1,w2,w3P,w3,w4,w2k,w2l],0x1000001ad001900005000005000000000000),
([w0,w1,w2,w3,w4,w2k,w2q,w2l],0x101801800180005001ad000000000000018000000),
([w0,w1,w2,w3,w4,w2q,w2l],0x101801800180001800000000000000),
([w0,w1,w2,w3Q,w3,w4,w2k,w2l],0x10190190518019000000019041804000190518000040000000),
([w0,w1,w2,w3,w3z,w4,w2k,w2l],0x100507a0190005000050000050000005000000),
([w0,w1,w2,w3,w4,w2k,w3A,w2l],0x1018000007a01800000000000000018000000),
([w0,w1,w2,w3,w2t,w4,w2k,w2l],0x101901905001800190180001901804040401901800004019018000040),
([w0,w1,w2,w3,w4,w3R,w2k,w2l],0x101900000019018018001900180001900000019000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D9 : List StD := ([
([w5,w0,w1,w2,wJ,w3,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w1,w2,wJ,w3,w4,w2k,w2l],0x10000000190000000000000000300000),
([w5,w0,w1,w2,w3,w3S,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w1,w2,w3,w3S,w4,w2k,w2l],0x100103019000000000000000000000000),
([w2u,w5,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000390002cb000001be0000000),
([w2u,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000007b0000019000000),
([w5,w0,w1,w2,w3,w4,w3T,w2k,w2l],0x100000000000000000000000000003900002cb0000),
([w3U,w5,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000007b0000000000000000000),
([w2w,w5,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000300003901be00000000000000),
([w2w,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000001d8020000000000),
([w5,wh,w0,w1,w2,w3,w4,w2k,w2l],0x10020000000000000000000007b00000020000000),
([w5,w2m,w0,w1,w2,w3,w4,w2k,w2l],0x107b007b0000000000000000000007b0030001d807b07b003000),
([w5,w2m,w0,w1,w2,w3,w4,w2l],0x1010001d81f00030000000001d807b00307b28001d830000003),
([w5,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000000001900000001be),
([w5,w0,wt,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w5,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000003000000190000001be0),
([w5,w0,w1,w2,w3,wy,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w5,w0,w1,w2,w3,w4,wC,w2k,w2l],0x1000000000000000000000000000000000000),
([w5,w0,w1,w2,w3,w4,wG,w2k,w2l],0x1000000000000000000000000000000000000),
([w5,w0,w1,w2,w3,w4,w2q,w2l],0x1001000000000000000000005000000),
([w5,w0,w1,w2,w3,w3z,w4,w2k,w2l],0x10000000000300000000000007b007b000000003000),
([w5,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x1001be000001be01000000000000000102000039000001000),
([w5,w0,w1,w2,w3,w4,w3R,w2k,w2l],0x1000000000000000000000007b00000019001800000),
([w0,w1,w3V,w3,w4,w2k,w2l],0x10040000000000000000000),
([w0,w1,w3W,w2,w4,w2k,w2l],0x1002f90000000000000000000),
([w0,w1,wL,w2,w3,w4,w2k,w2l],0x1002cc0000000001900000000000000000),
([w0,w1,wL,w2,w3,w2k,w2l],0x100000002cc00000000000000),
([w0,w1,w3X,w2,w3,w4,w2l],0x1000000000000000000000),
([w0,w1,w3Y,w2,w3,w4,w2k,w2l],0x1001d900000000000000000000000000),
([w0,w1,w3Y,w2,w3,w4,w2k],0x1000000000000000000000),
([w0,w1,w6,w2,w3,w2t,w4,w2k,w2l],0x1001d90000000000000000000400000000000000039),
([w0,w1,w2,w3,w3Z,w4,w2k,w2l],0x1004004000000000000000000000000),
([w9,wh,w0,w1,w2,w3,w4,w2k,w2l],0x100590000000000000000000006c0002d000484e0000000),
([w9,w2m,w0,w1,w2,w3,w4,w2l],0x101c0000001f0000000001e81c01e8004901f005000000),
([w9,w0,w1,w2,w3,w4,wG,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w40,w1,w2,w3,w4,w2k,w2l],0x1000000000000000019000000000000),
([w0,wt,w1,w2,wa,w3,w4,w2k,w2l],0x10000000000000000000000400000000000000),
([w0,w3v,w1,w2,wa,w3,w4,w2k,w2l],0x10004a00003b03b04a03b00003b0000000044a0003b03b00003b0000003b),
([w0,w2p,w1,w2,wa,w3,w4,w2k,w2l],0x1040000000501000000000000004a04a000000000000),
([w0,w1,w2,wa,w3,w4,wC,w2k,w2l],0x10040000000000000000000000000000018a00000),
([w0,w1,w2,w41,w3,w4,w2k,w2l],0x104a059000005900005900000104a00000000000),
([w0,w1,w2,w42,w3,w4,w2l],0x100000001c0000500001f000000),
([w0,w1,w2,w43,w3,w4,w2k,w2l],0x1000000000004000040000000000000),
([w0,w1,w2,wa,w3,w3z,w4,w2k,w2l],0x104a0298004000000606060060600004a060004a00000004a004a0000),
([w0,w1,w2,wa,w3,w2t,w4,w2k,w2l],0x104a040298000000000000040000000000000000000490),
([w0,w1,w2,wa,w3,w4,w3R,w2k,w2l],0x100004a04a04a0004d001904d04d04a04d0004a1ed004d00004a0000004a04a00000),
([w0,w1Z,w2,w3,w4,w2k,w2l],0x1002a90000000000000000000),
([w0,w1,w2,w21,w3,w4,w2k,w2l],0x102020200005d204b0002c5d04b00002c19b022c00000000000),
([w0,w1,w21,w3,w4,w2k,w2l],0x105d05d000005d00005d0000000000),
([w0,w1,w2,w3,wR,w2k,w2l],0x100000001ee00001ee0000000000),
([w0,w1,w2,w3,w4,w44,w2l],0x100180000000000000000000),
([wd,w0,wl,w1,w2,w3,w4,w2k,w2l],0x100000002c04b0006e00001b07904b000000001e000040000000),
([wd,w0,w1,w2,wm,w3,w4,w2k,w2l],0x100000001a05f00000000000001b00001e000040000000),
([wd,w0,wt,w1,w2,w3,w4,w2k,w2l],0x10000000000000390007905f000000001e000018f0000000),
([wd,w0,w1,w2,w3,w4,wu,w2k,w2l],0x1006805f00000000000000003900000001e0001cd0000000),
([wd,w0,w3v,w1,w2,w3,w4,w2k,w2l],0x10004f03b03b03b000019f00282c003b00794f0003b05f0003b001e3b0003b03b503b03b003b203b03b0),
([wd,w0,w1,w2,w3,w4,w2k,w3w,w2l],0x10791eb00001a003f03f03f03f0002c002c000282c003f0003f03f001e2a0001cc502c05f01cc002c1cc02c0),
([wd,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1079068000002c00019f07900006e005f4f04f001a000001e000019000019b000),
([wd,w0,w1,w2,wy,w4,w2k,w2l],0x101a01a01a01a04b006e04b00019f019f0000000000000000),
([wd,w0,w1,wB,w2,w3,w4,w2k,w2l],0x10000000004c006e05f00000000000001e000040000000),
([wd,w0,w1,w2,w3,w4,wC,w2k,w2l],0x1001a04f000000000004c0000000000001e00040000000),
([wd,w0,w1,w3x,w2,w3,w4,w2k,w2l],0x1000000004900079000000000000001e000040000000),
([wd,w0,w1,w2,w3,w4,w2k,w3y,w2l],0x101eb05f00001a01d01d01d01d00049004b005f02c001d05f001d5f01d001e2a0001eb05f05f01cc004b1cc05f0),
([wd,w0,w1,w3O,w2,w3,w4,w2k,w2l],0x100007907070790002c004b02c072c002c000702c02c007001e2a007007907070072c02c702c0),
([wd,w0,w1,w2,w3,w3z,w4,w2k,w2l],0x104f019907a4f0790006060606001a0001a004f002c06000600601e2a000560606064f0062060),
([wd,w0,w1,w2,w3,w4,w2k,w3A,w2l],0x101eb000007a4f000000000000000000001e00050000000),
([wd,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x104f0790199005f000000790002c01a0680002c00000001e00019018001a00201ba0),
([wd,w0,w1,w2,w3,w4,w3R,w2k,w2l],0x10790004f04f04f07904d04d04d0001eb001a0004f004d0004d04d001e2a0007904d01eb04d004d204d0),
([w0,wl,w1,w2,w3,we,w4,w2k,w2l],0x10000000000000000000001b07c000000000001e000),
([w0,w1,w2,wm,w3,we,w4,w2k,w2l],0x100000000000000000000000000001b000001e000),
([w0,w23,w1,w2,w3,w4,w2k,w2l],0x100103000000000000019000000000000),
([w0,wt,w1,w2,w3,we,w4,w2k,w2l],0x10000100000000000000390000000000000001e000),
([w0,w1,w2,w3,we,w4,wu,w2k,w2l],0x10000000000000000000000000390000000001e00),
([w0,w3v,w1,w2,w3,we,w4,w2k,w2l],0x10002f0002f000000000002800000000000003b0001e2a000),
([w0,w1,w2,w3,we,w4,w2k,w3w,w2l],0x10000010000000000000000000280000003f03f0001e2a00),
([w0,w2p,w1,w2,w3,we,w4,w2k,w2l],0x1001000501000000000028000000002f0000000001e000),
([w0,w1,wB,w2,w3,we,w4,w2k,w2l],0x100000000000004c000000000000000000001e000),
([w0,w1,w2,w3,we,w4,wC,w2k,w2l],0x100102f000010000000000004c0000000000000001e00),
([w0,w1,w3x,w2,w3,we,w4,w2k,w2l],0x10000000000004900007c000000000000000001e000),
([w0,w1,w2,w3,we,w4,w2k,w3y,w2l],0x10000003000000000000490000000000001d01d0001e2a00),
([w0,w1,w3O,w2,w3,we,w4,w2k,w2l],0x100000502000002d000000000000000000070001e2a000),
([w0,w1,w2,w3,w45,w4,w2k,w2l],0x102f02f19c00191bf0000000200000102f00000000000),
([w0,w1,w2,w3,w45,w2k,w2l],0x1019c019c0000019c000019c0000000000),
([w0,w1,w2,w3,w46,w4,w2l],0x100000005000050000000000),
([w0,w1,w2,w3,w47,w4,w2k,w2l],0x107c07c01bb0001000007c0010007c0010000000000),
([w0,w1,w2,w3,w47,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,we,w3z,w4,w2k,w2l],0x102f01bb05e07c00061bb0606060060062f000300060002f000300006006001e2a00),
([w0,w1,w2,w3,we,w4,w2k,w3A,w2l],0x10000005e00000000000000000000000000001e00),
([w0,w1,w2,w3,we,w2t,w4,w2k,w2l],0x102f07c01bb00007c0000000007c000000100001000000001e00),
([w0,w1,w2,w3,we,w4,w3R,w2k,w2l],0x107c0002f02f02f00002f000000000000000000004d00001e2a00),
([w2u,wh,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000003e0000000003900480000000),
([wh,w0,w1,w48,w2,w3,w4,w2k,w2l],0x1005800000000058000004e00390000003e00000018800000390),
([w49,wh,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000003e000000002d000480000000),
([wh,w0,w1,w2,w2B,w3,w4,w2k,w2l],0x1002000002000000000000000003e00000204a00002d00),
([w0,w1,w2,w2B,w3,w4,w2k,w2l],0x106c4a0204a05906c0059304a0005906c02d000304e4a00000204a00002d0),
([wh,w0,w1,w2,w3,wV,w4,w2k,w2l],0x10020020000000000000000000000000202f000000),
([w0,w1,w2,w3,wV,w4,w2k,w2l],0x102f28c0102f011902f000000202000010100000000000),
([wh,w0,w1,w2,w3,w4,w2k,w4a,w2l],0x1019800000000000000000000000000000000000),
([w2C,wh,w0,w1,w2,w3,w4,w2k,w2l],0x10000000480020058000000203e000048000202000000189004e00),
([w2C,w0,w1,w2,w3,w4,w2k,w2l],0x100000004800000000007d00000000000),
([wh,w2m,w0,w1,w2,w3,w4,w2l],0x1000020001fa00000000000000021c000000),
([wh,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1002000004800200003800000000000200204e2004807d000200048),
([wh,w0,wl,w1,w2,w3,w4,w2k,w2l],0x10059000004e01880005900001b048000000003e0000006c000000),
([wh,w0,w1,w2,wm,w3,w4,w2k,w2l],0x1002000002000000000000001b0003e000000188000000),
([wh,w0,w1,w2,w3,wq,w4,w2k,w2l],0x10018e0048200000000000000000000000001b90188000000),
([wh,w0,wt,w1,w2,w3,w4,w2k,w2l],0x100000000000000004800000000000000000000),
([wh,w0,wt,w1,w2,w3,w2k,w2l],0x1001bf004e1bf0005800001bf0000038000003e01bf00003900),
([wh,w0,w1,w2,w3,w4,w2k,w3w,w2l],0x10198000000000000000000000020000000000104e00),
([wh,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x10480580048018e004e00580048005800590005801db0200003e00002058050010300580),
([wh,w0,w1,w2,w3,wy,w4,w2k,w2l],0x1001890018900000000000000000000000004029000000),
([wh,w0,w1,wB,w2,w3,w4,w2k,w2l],0x1000000000004800000000000000000000002d000),
([wh,w0,w1,w2,w3,wC,w2k,w2l],0x1000059000590000580000020000002000000),
([wh,w0,w1,w2,w3,w4,w2k,w3y,w2l],0x10198000000000000000018800001880020000000000206c00),
([wh,w0,w1,w3O,w2,w3,w4,w2k,w2l],0x100480006c07048004e0004e04e0189004e004e004e04e00203e70004e004806c00204e04e00),
([wh,w0,w1,w2,w3,w4,w2k,w2q,w2l],0x1019800000000000000001880000000000005000006c00),
([wh,w0,w1,w2,w3,w4,w2q,w2l],0x101980000006c198000018e01880000000000198000000),
([wh,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x100000004800018904800000580004e000200000001900048010200),
([wh,w0,w1,w2,w3,w2t,w2k,w2l],0x10000480018904800201890480058018e05920480018a005902048001902020580),
([w0,wl,w1,w2,w3,w4,wi,w2k,w2l],0x10000000000000000000001b01ce00000000003e0000),
([w0,w1,w2,wm,w3,w4,wi,w2k,w2l],0x100000000000000000000000000001b00003e0000),
([w0,wX,w1,w2,w3,w4,w2k,w2l],0x1000000000000000019000000000000),
([w0,w2p,w1,w2,w3,w4,wi,w2k,w2l],0x1000500000000000002800000000000000003e0000),
([w0,w1,w3O,w2,w3,w4,wi,w2k,w2l],0x1000500000707002d000000000700000000007003e70000),
([w0,w1,w2,w4b,w4,w2k,w2l],0x100000001fb00001fb0000000000),
([w0,w1,w2,w3,w4,w4c,w2l],0x100000005000050000000000),
([w0,w1,w2,w3,w4,w4d,w2k,w2l],0x1000000000001ce000001ce000000000000),
([w0,w1,w2,w3,w4,w4d,w2k],0x1000000000000000000000),
([w0,w1,w2,w4e,w3,w4,w2k,w2l],0x10000500050003050000050001d1f030050001d0001d3),
([w0,w1,w2,w3,w4f,w4,w2k,w2l],0x1050005000000000000000000000000),
([w2m,w0,w1,w2,w3,w4,w3w,w2l],0x105000500000000000050003f000000000),
([w2m,w0,w1,w2,w3,wy,w4,w2k,w2l],0x1029002901c19e0029000000000002900301f000003000040029029002900),
([w2m,w0,w1,w2,w3,w4,w3y,w2l],0x105000500000000000050001d0004000000),
([w2m,w0,w1,w2,w3,w4,w2q,w2l],0x1050000000000000000000005000000),
([w2m,w0,w1,w4g,w2,w3,w4,w2l],0x1005001f001f050000000005003f01f002800001f000),
([w2m,w0,w1,w2,w4e,w3,w4,w2l],0x100500500305003005001d1f0301f05001d020491d01d301c000001f0),
([w2m,w0,w1,w2,w3,w4f,w4,w2l],0x100500000500300500300300000005000000),
([w0,w1,w2,w3,w4f,w4,w2l],0x1005000005000050000000000),
([w2m,w2o,w0,w1,w2,w3,w4,w2l],0x105000501c7d00507d38001c20000000200203800507d00505005),
([w2m,w0,wl,w1,w2,w3,w4,w2l],0x101c01c000001c0001b05000001c0000001c01e903001f00),
([w2m,w0,w1,w2,wm,w3,w4,w2l],0x10101c000001f000000001b020000001c1fc01fc03001f00),
([w2m,w0,w1,w2,w3,wq,w4,w2l],0x1010000001f0001f0000000000001a81c901a80001f00),
([w2m,w0,wt,w1,w2,w3,w4,w2l],0x1002aa001f2aa000100001c2aa0000038000000000000),
([w2m,w0,w2p,w1,w2,w3,w4,w2l],0x1050505c01f1c01f5c0302801001c00103030050001f03030505050505050),
([w2m,w0,w1,w2,w3,wy,w4,w2l],0x101c3a01c3000001c000030001f0000000019e0290300301f290),
([w2m,w0,w1,wB,w2,w3,w4,w2l],0x1001c000001c00001f000001c000000000000),
([w2m,w0,w1,w3O,w2,w3,w4,w2l],0x101c01c0728f02d00000001f01f01f0001c02070001f01c050500501f0),
([w2m,w0,w1,w2,w3,w2t,w4,w2l],0x1000050010500203a050010101c105002001c010000000),
([w0,w1,w2,w3,w4h,w4,w2k,w2l],0x100180018000000000000000000000000),
([w2w,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000018a02000000000028000000000),
([w2o,w0,w1,w4i,w2,w3,w4,w2k,w2l],0x100000000000000040280000001d9038000000000000280),
([w2o,w0,w1,w2,w4j,w3,w4,w2k,w2l],0x1000000019000000000000000402000000000002d00),
([w0,w1,w2,w4j,w3,w4,w2k,w2l],0x100000069000002d01ed00000000006902980206904040),
([w2o,w0,w1,w2,w3,w4k,w4,w2k,w2l],0x1003a000020000000000000000000000000100000),
([w0,w1,w2,w3,w4k,w4,w2k,w2l],0x1007c01bb0001000007c0010000010000000000),
([w2C,w2o,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000018a0200000002e000000000000),
([w2o,w0,w1,w2,w3,w4,w4l,w2k,w2l],0x1000502e0001df03a000000000000001ce07d0190200000002e01000),
([w2o,w0,w1,w2,wm,w3,w4,w2k,w2l],0x10000000000000000000001b018a020000000000000),
([w2o,w0,w1,w2,w3,wq,w4,w2k,w2l],0x1002ab000000000000000000000000000001a800000),
([w2o,w0,wt,w1,w2,w3,w4,w2k,w2l],0x10000038000000003900000000018a0380380000000010000),
([w2o,w0,w1,w2,w3,w4,wu,w2k,w2l],0x10005000000000040000003900018a07d02000000000000),
([w2o,w0,w2p,w1,w2,w3,w4,w2k],0x1000000000040000005000001bd000002800),
([w2o,w0,w1,w2,w3,wy,w4,w2k,w2l],0x1003a00003a00000000000000000000000002900000),
([w2o,w0,w1,w2,w3,w4,wC,w2k,w2l],0x1000000003a0000004c000000001bd07d0202000000001000),
([w2o,w0,w1,w2,w3,w4,wG,w2k,w2l],0x1000000000000000000000000000000000000),
([w2o,w0,w1,w2,w3,w4,w2q,w2l],0x1018018018000018003a0000380000180000001803a0000),
([w2o,w0,w1,w2,w3,w2t,w4,w2k],0x10500018003a00003a00002ab007d02018a000002e003a000),
([w1,wZ,w2,w3,w4,w2k,w2l],0x10040000000000000000000),
([w0,w1,w2,w3,w3B,w4,w2k,w2l],0x10040040004000000000000000000000),
([w0,w1,w2,w3B,w4,w2k,w2l],0x1004004000000000000400000),
([w0,w1,w2,w3,w4m,w2k,w2l],0x100004000000000000400000),
([w0,w1,w2,w3,w4,w4n,w2l],0x1004004000000000000400000),
([w0,wl,w1,w3,wy,w4,w2k,w2l],0x10040040000000400000000000000000),
([w0,wl,w1,w2,wF,w3,w4,w2k,w2l],0x10000003d000007802ac000078000001b01aa00000000000000),
([w0,wl,w1,w2,w3,w4,wG,w2k,w2l],0x100000000003d000000000001b06a00000000000000),
([w11,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w0,w1,w2,w15,w3,w4,w2k,w2l],0x100001bf00019000000000000000000000),
([w0,w1,w2,w4o,w3,w4,w2k,w2l],0x10040040010000000000000001b0400201a018d00),
([w0,w1,w2,w4o,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,wm,wF,w3,w4,w2k,w2l],0x10000003d000001000000000000000001b00000000),
([w0,w1,w2,wm,w3,w4,wG,w2k,w2l],0x100000000003d0000000000000000001b00000000),
([w0,w1,w2,wm,w3Q,w3,w4,w2k,w2l],0x1000040000000000000000000000001b00000000),
([w0,w1,w2,wm,w3,w2t,w4,w2k,w2l],0x1002e00000407e000000000000000000001b0010200000),
([w0,w1,w2,w2b,w3,w4,w2k,w2l],0x1001a03000019000000000000000000000),
([w0,w1,w2,w3,w4,w4p,w2l],0x100180000000000000000000),
([w0,wp,wt,w1,w2,w3,w4,w2k,w2l],0x100000000000000000003c00000000000000000),
([w0,wp,w2p,w1,w2,w3,w4,w2k,w2l],0x100100000000000000001da03c000190000001900000000),
([w0,wp,w1,w2,w3,w4,wC,w2k,w2l],0x100101bc000000000000000000000000000000000),
([w0,wp,w1,w2,w3,w3z,w4,w2k,w2l],0x101bc028e0028900000061bc000000000000600060030006006060006),
([w0,wp,w1,w2,w3,w2t,w4,w2k,w2l],0x101bc0289028e0000000028900000100001ad001901800001a000000000),
([w0,wp,w1,w2,w3,w4,w3R,w2k,w2l],0x100001bc01bc01da0000000000000000001804d000004d0004d000),
([w2d,w0,w1,w2,w3,w4,w2k,w2l],0x10068000000000000000000006819000000),
([w0,w1,w2,w3,wq,w4,wG,w2k,w2l],0x1001b901a8010006a01a800000000000000007f000000000000),
([w0,w1,w2,w3,w4q,w4,w2k,w2l],0x10000190001bf000000000000000000000),
([w0,w1,w2,w3,w4r,w4,w2k,w2l],0x100000001b90001b90000000000000020000),
([w0,w1,w2,w3,wq,w2t,w4,w2k,w2l],0x107e01b907e00001ba0001ba01b907e010001b9000001ba01ba000001ad002ab01018e0068000),
([w2u,w0,wt,w1,w2,w3,w4,w2k,w2l],0x10000000000000390000000000000003e018f0000000),
([w0,wt,w1,w1f,w2,w3,w4,w2k,w2l],0x10000000000000000003900000000000003e000003e),
([w0,wt,w1,w2,w1h,w3,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w1,w2,w1h,w3,w4,w2k,w2l],0x100001ff02c9001900000000000000001fc00000),
([w0,w4s,wt,w1,w2,w3,w4,w2k,w2l],0x10000000000000390001bf0003c00000000000000000),
([w0,wt,w1,w2,w3,w1j,w4,w2k,w2l],0x1000018f0000000000000039000000003c0000000000),
([w0,w1,w2,w3,w1j,w4,w2k,w2l],0x100101a8019000003c000000000003c0001a800000),
([w0,w2K,wt,w1,w2,w3,w4,w2k,w2l],0x100000000000003900018f00000000000000000000),
([w0,w2K,w1,w2,w3,w4,w2k,w2l],0x1000018f00000000000000000005c00000),
([w0,wt,w2p,w1,w2,w3,w4,w2k,w2l],0x1000018f00000000000000010001900000018f00105800000),
([w0,wt,w1,w2,w3,wy,w4,w2k,w2l],0x100001a00000000000000000000000000000000),
([w0,wt,w1,w2,wF,w3,w4,w2k,w2l],0x100000000000000000000001aa0003c00000000000),
([w0,wt,w1,w2,w3,wG,w2k,w2l],0x100002fa000000000000000000000000),
([w0,wt,w1,w2,w3,w4,w2q,w2l],0x100002ad0002ad2ae00000000052ad00000038000000),
([w0,wt,w1,w2,w3Q,w3,w4,w2k,w2l],0x100003c000000000000003900001900000000000000),
([w0,wt,w1,w2,w3,w2t,w4,w2k,w2l],0x1000000018f00010000000000001900018f010000000000),
([w1l,w0,w1,w2,w3,w4,w2k,w2l],0x100002fb0000000000002000000192000000),
([w0,w1,w4t,w3,w4,w2k,w2l],0x100004000000000000400000),
([w0,w1,w2,w3Q,w3,w4,wu,w2k,w2l],0x1000500003c00000000000400000003900000000000),
([w0,w1,w2,w3,w4,w4u,w2l],0x100005000000000000500000),
([w0,w1,w2,w3,w4,w4v,w2k,w2l],0x100000001cd0000000000000001cd0018d006800),
([w0,w1,w2,w3,w4,w4v,w2k],0x1000000000000000000000),
([w0,w3v,w1,w2,w3,wy,w4,w2k,w2l],0x10002900029000000000000000000002cd000029002019f03b00),
([w4w,w0,w1,w2,w3,w4,w2k,w2l],0x100180018003f7b00000000001800203f00018007b303000),
([w0,w1,w2,wF,w3,w4,w2k,w3w,w2l],0x102ce000000000000000000006d0000000003f0003f03f00),
([w0,w1,w2,w3,w4x,w4,w2k,w2l],0x100180018000180002fc0000000000001bf00001a00),
([w2w,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x100000000000280000000000003000001bd00000000),
([w0,w2p,w1,w4y,w2,w3,w4,w2k,w2l],0x101d902cf000002fe00000500001d900002fd00018d2af018d0018d0001bd00000001bd),
([w0,w2p,w1,w2,w4z,w3,w4,w2k,w2l],0x1000000000000000000001901b000000000300000018d),
([w0,w1,w2,w4z,w3,w4,w2k,w2l],0x1040004001a00000000000000401b018d01fd0201a018d00),
([w0,w4A,w2p,w1,w2,w3,w4,w2k,w2l],0x10010000000002800000001da03c00000000000000000),
([w0,w2p,w1,w2,w3,w2N,w4,w2k,w2l],0x1001001900000000000028000000001003c0000300680000),
([w0,w1,w2,w3,w2N,w4,w2k,w2l],0x1001b901c9000103c0010000100000101903c0001c901db068000),
([w0,w2K,w2p,w1,w2,w3,w4,w2k,w2l],0x1000018f010000002800000000100000000000105800000),
([w0,w2p,w1,w2,w3,w4,w4B,w2k,w2l],0x1000500001cd0100100000028000000000018d1da00005c00000018d),
([w0,w2p,w1,w2,w3,wy,w4,w2k,w2l],0x100000000000000000000040002900000030019f019f000),
([w0,w2p,w1,w2,w3,w4,wC,w2k,w2l],0x10000000401000000000000000000100005c0580580000),
([w0,w2p,w1,w2,wF,w3,w4,w2k,w2l],0x101aa0100003d01900006d000001aa000007800010001a000000000),
([w0,w2p,w1,w2,w3,w4,wG,w2k,w2l],0x100000006a01003d000000280000000000100005c000000),
([w0,w2p,w1,w2,w3,w4,w2q,w2l],0x10018001800102ae001000000299000100000018e0000),
([w0,w2p,w1,w2,w3,w2t,w4,w2k],0x1050007e010100000007f0104000010005c058019b0680002cf),
([w0,w1,w2,w3,w1r,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w4C,w2l],0x10040000000000000000000),
([w1t,w0,w1,w2,w3,wy,w4,w2k,w2l],0x100001a04b00000000000000000030000000000000),
([w1t,w0,w1,w2,w3,w4,w2k,w2l],0x102020200006e04b00019f02c200000000006e204b00000),
([w0,w2h,w1,w2,w3,wy,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w2h,w1,w2,w3,w4,w2k,w2l],0x1001030000000000000190000000300000),
([w0,w1,w2,w3,wy,w4,wC,w2k,w2l],0x10040000040002e000000400000000000000000000),
([w0,w1,w2,w3,wy,w4,wG,w2k,w2l],0x100402901a0001a00002ff029000000000000000000000000),
([w0,w1,w2,w3,wy,w4,w2q,w2l],0x1001a00500000000000000002ae00000000),
([w0,w1,w2,w3,w2P,wy,w4,w2k,w2l],0x1000301a002e01a000000000000004c000000000000000),
([w0,w1,w2,w3,w2P,w4,w2k,w2l],0x1029078007800078000078002e0006d029000003a02900000),
([w0,w1,w2,w3,wy,w4,w4D,w2k,w2l],0x1004029000030002e000000000004c000000000000000),
([w0,w1,w2,w3,w4E,wy,w4,w2k,w2l],0x1000000000000000000000000000000000000),
([w0,w1,w2,w3,w4F,wy,w4,w2k,w2l],0x1004004001a0001a0000000000004c0000000003001a001a070),
([w0,w1,w2,w3,w4F,w4,w2k,w2l],0x1004019e0001a04001a004004000001a000407019e071890707070),
([w0,w1,w2,w3,wy,w3z,w4,w2k,w2l],0x1029019e00400019e00300000300000000029000302cd0002900290201a060),
([w0,w1,w2,w3,wy,w2t,w4,w2k,w2l],0x102904019e000040001a0401a01a01a0040001a003d00000101ba0403a03a018900201a00),
([w0,w1,w2,w3,wy,w4,w3R,w2k,w2l],0x1000029029029000180290000000000000000000029000201a04d0),
([w0,w1,w2,w3,w4G,w4,w2k,w2l],0x10040040004003d0000000000000000000),
([w0,w1,wB,w2,wF,w3,w4,w2k,w2l],0x10000000000000004c01aa0003d00000000000000000),
([w4H,w0,w1,w2,w3,w4,w2k,w2l],0x100005900059000058000002000018a00592000000),
([w0,w4I,w1,w2,w3,w4,w2k,w2l],0x100001ff00000000000019000000000000),
([w0,w1,w2,w3,w4,wC,w2q,w2l],0x1000000019a00000000010000003a000000),
([w0,w1,w2,w3Q,w3,w4,wC,w2k,w2l],0x10040500003c0000000000004c00000000000000000),
([w0,w1,w2,w3,w4,w4J,w2k,w2l],0x100000004001004004004000001004002001a040),
([w0,w1,w2,w3,w3H,w4,w2k,w2l],0x100004000000000000000000000000),
([w4K,w0,w1,w2,w3,w4,w2k,w2l],0x100180018001d1e800000000001800201d0001800201d1a9000),
([w0,w1,w2,wF,w3,w4,w2k,w3y,w2l],0x102ce000000000000000000001ea002ac000002ac001d0001d01d00),
([w0,w1,w2,w3,w3z,w4,w3y,w2l],0x105050040005000000000000000500001a00),
([w0,w1,w2,w3,w4L,w4,w2k,w2l],0x1001800180001bf000000000000000000000),
([w0,w1,w2,w3,w4M,w4,w2k,w2l],0x1004004001a04001a0000000000000700718901a0700),
([w0,w1,w2,w3,w4,w4N,w2l],0x1004004000000000000400000),
([w0,w1,w3O,w2,wF,w3,w4,w2k,w2l],0x100000703d701aa070001aa00006d006d007076d006d0000706d06d0070707070070),
([w0,w1,w3O,w2,w3,w4,wG,w2k,w2l],0x10000000018c003d702d0000000001a000000000028f0200000),
([w0,w1,w2,w3,w4O,w4,w2k,w2l],0x101b82901a02901b81a01ea000000781b801ea04c0006d06d2900000000000),
([w0,w1,w2,w3,w4,w4P,w2l],0x100180000000000000000000),
([w0,w1,w2,wF,w3,w2t,w4,w2k,w2l],0x100000000003c0190180019001aa000001a010006d00000000000),
([w1F,w0,w1,w2,w3,w4,w2k,w2l],0x10000000200001fe00000000000219000000),
([w0,w1H,w1,w2,w3,w4,w2k,w2l],0x1000000000000007f0019000000000000),
([w0,w1,w2,w3,w4,wG,w2q,w2l],0x10288000000000018c288018b00001018c18b00000000000),
([w0,w1,w2,w3,w2t,wG,w2k,w2l],0x100000006a0006a06a00001a00000100000000),
([w0,w1,w2,w3,w4,w4Q,w2k,w2l],0x100000006a006a006a00000000000000000),
([w0,w1,w2,w3,w4R,w4,w2k,w2l],0x100005000000000000000000000000),
([w4S,w0,w1,w2,w3,w4,w2k,w2l],0x1018018000000000000001800000018004f5b0000),
([w0,w1,w2,w3,w3z,w4,w2q,w2l],0x105050019a000500000000000000050000600),
([w0,w1,w2,w3,w4T,w4,w2k,w2l],0x1001800180001800000000000000060000600),
([w4S,w0,w1,w2,w3,w4,w2q,w2l],0x101801800000000000000180000001800383880000),
([w4S,w0,w1,w2,w3,w4,w2l],0x1018000180000000000001800000),
([w0,w1,w2,w3,w4T,w4,w2q,w2l],0x101801800180001800010000000000001800060600),
([w0,w1,w2,w3,w2t,w4,w2q,w2l],0x101802e018001800180001018019a001a01a01807e007e07e07e19a018018000019a01),
([w0,w1,w2,w3,w4U,w4,w2k,w2l],0x1004019e0400000004000000000040000000),
([w0,w1,w2,w3,w4,w4V,w2l],0x100180000000000000000000),
([w0,w1,w2,w3,w4,w4W,w2k,w2l],0x1005000005000000000000000000000),
([w0,w1,w2,w3,w4,w4X,w2k,w2l],0x10050050005000050030030500300618b018b18c050061c80060618c063),
([w4Y,w0,w1,w2,w3,w4,w2k,w2l],0x100001fa0000000000001800000018000000),
([w0,w1,w2,w3,w4,w2k,w4Z],0x10007a0180000000000001800000),
([w2C,w0,w1,w2,w3,w2t,w4,w2k,w2l],0x1002e0000048000000000000000020018a000000001000),
([w0,w1,w2,w3,w2t,w4,w50,w2k,w2l],0x1038c0001ce038b0190038a000000001ce00003890019b000019b00018a00018a018a000),
([w0,w2K,w1,w2,w3,w2t,w4,w2k,w2l],0x1002e0000018f00010000000007f0000000100001000000),
([w0,w1,w2,w3,w2t,w4,w51,w2k,w2l],0x100002e00000001cd07e01ba001000400007f00007f000010058019b000),
([w0,w1,w2,w3,w2t,w4,w52,w2k,w2l],0x10019002e0000000401a0001a000002d01a00000000020020000),
([w0,w1,w2,w3,w4,w52,w2k,w2l],0x10000001904029a0002d0002d0000000002bf00000),
([w0,w1,w2,w53,w3,w2t,w4,w2k,w2l],0x1002e000000003c001800001aa000001a01000100000000000),
([w0,w1,w2,w3,w2t,w4,w2Z,w2k,w2l],0x101af06a006a02c806a000006a01006a03c06a00001a01a01001ba0010003a0101a01890000),
([w0,w1,w2,w3,w4,w2Z,w2k,w2l],0x100006a01af06a03c0003c6a06a0001af00000100001af01a0189000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D8 : List StD := ([
([w2m,w0,w1,w2,wJ,w3,w4,w2l],0x100003000000000000000000000000),
([w0,w1,wJ,w3,wy,w4,w2k,w2l],0x100000000000000000001b000000000),
([w0,w1,w2,w3,w54,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w55,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w56,w3,w4,w2k,w2l],0x100000000000000000000000300000),
([w0,w1,w2,wJ,w3,w4,w2q,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3S,wy,w4,w2k,w2l],0x100000000000000000001ad000000000),
([w0,w1,w2,w3,w57,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w58,w4,w2k,w2l],0x100100000000000000000000000000),
([w0,w1,w2,w59,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w5a,w4,w2k,w2l],0x10000000000000000000000000000),
([w5b,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2u,w0,w1,w2,w3,w4,w2k,w5c],0x10000000000000000000000000000),
([w2u,w2m,w0,w1,w2,w3,w4,w2l],0x100000000000000000000001c000000),
([w2u,w0,w1,w2,w3,w4,w2q,w2l],0x1000000000000000000000019a000000),
([w5,w0,w1,w2,w3,w4,w5d,w2l],0x1000000000000000000000390000000),
([w5,w0,w1,w2,w3,w4,w5e,w2k],0x1000000000000000000000390000000),
([w5,w0,w1,w2,w3,w32,w2k,w2l],0x1000000000000000007b00003902a8000000),
([w0,w1,w2,w5f,w3,w4,w2k,w2l],0x100000000000000000000000300000),
([w0,w1,w2,w3,w5g,w4,w2k,w2l],0x100100000000000000000000000000),
([w2w,w0,w1,w2,w3,w32,w2k,w2l],0x100000000000000000300000000000),
([w2w,w2m,w0,w1,w2,w3,w4,w2l],0x1010000000000000001d800000003003000),
([w2w,w0,w1,w2,w3,w4,w2q,w2l],0x100100000000000000000000000000),
([w2w,w0,w1,w2,w3,w2t,w4,w2k],0x100001000000000000102000000001000),
([w2u,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w2m,w4w,w0,w1,w2,w3,w4,w2l],0x100000000000000001d807b03f0000003f0000),
([w5h,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w5,w0,w2h,w2,w3,w4,w2k,w2l],0x100000000000000000000000001ad01b00),
([w5i,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w5,w0,w4I,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w5j,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w5,w1F,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w5k,w2k,w2l],0x1000000000000000000000007b00000),
([w0,w1,w2,w3,w4,w33,w2k,w2l],0x100002e0002a8010000000000000001002000),
([w0,w1,w3W,w2,w2t,w4,w2k,w2l],0x1002e00000000000000000000000000),
([w0,w1,w5l,w2,w3,w4,w2k,w2l],0x1002e00000000000000000000000000),
([w0,w1,wL,w2,w3,w2t,w2k,w2l],0x1000000000002e00000000000000000),
([w0,w1,w5l,wL,w2,w3,w2k,w2l],0x100000002e000000000000000000000),
([w0,w1,w3Y,w2,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w1,w5l,w3Y,w2,w3,w4,w2k],0x1000000002e00000000000000000000),
([w0,w1,w3Y,w2,w3,w4,w5m,w2k],0x100001df0000000002e0000000001df01d900000),
([w0,w1,w2,w3,w5n,w4,w2k,w2l],0x10000000000000000000000000000),
([w2m,w4K,w0,w1,w2,w3,w4,w2l],0x100000000000001d0001c001d00001c01e801d0000),
([w0,w5o,w1,w2,w3,w4,w2k,w2l],0x1000000000000000019000000000000),
([w0,w5p,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w40,wt,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w40,w2p,w2,w3,w4,w2k,w2l],0x1000000000000000028000000000000),
([w0,wt,w1,w2,w41,w3,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w43,w3,w4,w2k],0x10000000000000000000000000000),
([w0,w2p,w1,w2,wa,w3,w2t,w4,w2k],0x100000005c010000000000000004a0000000000000),
([w0,w1,w2,w41,w3,wC,w2k,w2l],0x1005900000000000000000000000000),
([w0,w1,w2,w2B,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w5q,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w41,w3,w2t,w2k,w2l],0x100000002e000059000001000000000000),
([w0,w1,w2,w43,w3,w2t,w4,w2k],0x10000000000000000000000000000),
([w0,w1,wa,w3,w4,w4W,w2k,w2l],0x1000000000000000000000000490000),
([w0,w1Z,w2,w3,w2t,w4,w2k,w2l],0x107e02a907e000000002a900001ba01ba000000000000),
([w0,wl,w1,w21,w3,w4,w2k,w2l],0x1000000000006e000005d04b00000000000),
([w0,w1,w21,wm,w3,w4,w2k,w2l],0x10000000206b00000000000001b0000000),
([w0,w5r,w1,w2,w3,w4,w2k,w2l],0x10000000000000001b019000000000000),
([w0,w1,wB,w21,w3,w4,w2k,w2l],0x1000000000006e06b0000000000000000),
([w0,w1,w21,w3,w4,wC,w2k,w2l],0x100201ae000000000004c00000000000000),
([w0,w1,w3x,w21,w3,w4,w2k,w2l],0x1000000000005d00000000000000000),
([w0,w1,w21,w3,w4,w2k,w3y,w2l],0x101dc06b00002001d01d0001d000006b02c0000018a1d01d0000),
([w0,w1,w3O,w21,w3,w4,w2k,w2l],0x1000007005d000004b02c07002c000002c007000070),
([w0,w1,w2,w5s,w3,w4,w2k,w2l],0x100000000000004c000000000000000),
([w0,w1,w2,w5t,w3,w4,w2k,w2l],0x1000000000002d000000000000700000),
([w0,w5r,w1,w21,w3,w4,w2k,w2l],0x10000000000019b00001b05d06b00000000000),
([w0,w1,w21,w5u,w3,w4,w2k,w2l],0x10000000206b00000000000001b0000000),
([w0,wt,w1,w21,w3,w4,w2k,w2l],0x10000000000000390005d06b00000000000),
([w0,w1,w21,w3,w4,wu,w2k,w2l],0x100206b000000000000000039000000000),
([w0,w3v,w1,w21,w3,w4,w2k,w2l],0x10001ae003b0000000282c00005d1ae0003b06b0003b000003b),
([w0,w1,w21,w3,w4,w2k,w3w,w2l],0x101dc000020003f03f00006b00000282c000003f03f0000),
([w0,w2p,w1,w21,w3,w4,w2k,w2l],0x105d019b0000019b00005d000019b006b1ae01da00200000000),
([w0,w1,w5s,w21,w3,w4,w2k,w2l],0x10000000004c00206b0000000000000000),
([w0,w1,w21,w3,w4,w5v,w2k,w2l],0x100201ae000000000004c00000000000000),
([w0,w1,w5w,w21,w3,w4,w2k,w2l],0x100000000490005d00000000000000000),
([w0,w1,w21,w3,w4,w2k,w5x,w2l],0x101dc06b00002001d01d00004900006b06b000001d6b01d0000),
([w0,w1,w5t,w21,w3,w4,w2k,w2l],0x1000007005d00000202070019b000002c007000070),
([w0,w1,w21,w3,w3z,w4,w2k,w2l],0x101ae02bb07a5e05d00006006002000001ae002c00006006000),
([w0,w1,w21,w3,w4,w2k,w3A,w2l],0x101dc000007a5e0000000000000000000000),
([w0,w1,w21,w3,w2t,w4,w2k,w2l],0x101ae05d02bb006b0000005d00020019b0002c000000000),
([w0,w1,w21,w3,w4,w3R,w2k,w2l],0x105d0001ae01ae01da004d04d00001dc000001ae000004d04d0000),
([w0,wl,w1,w2,w3,wR,w2k,w2l],0x10000000000000001b01ee000000000000),
([w0,w1,w2,wm,w3,wR,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w2p,w1,w2,w3,wR,w2k,w2l],0x1000000000002800000000000000000),
([w0,w1,w3O,w2,w3,wR,w2k,w2l],0x1000007002d00000007000000000700000),
([w0,w1,w5y,w2,w3,w4,w2k,w2l],0x100000002c06b00019000006e00001b000001e000),
([wd,w0,w1,w2,w3B,w4,w2k,w2l],0x100000000000000000000004000000),
([wd,w0,w1,w2,w3,w4m,w2k,w2l],0x100000000000000000001e0004000000),
([wd,w0,w1,w2,w3,w4,w4n,w2l],0x100000000000000000001e0004000000),
([wd,w0,wl,w1,wy,w4,w2k,w2l],0x100006e0006e000000000000000000000),
([wd,w0,w1,w2,w4o,w3,w4,w2k],0x10000000000000001b0001e0000000000),
([w0,w1,w5z,w2,w3,w4,w2k,w2l],0x1000000000000000000390000000000),
([wd,w1l,w1,w2,w3,w4,w2k,w2l],0x100000000000000000001e000000000),
([wd,w0,w1,w4t,w3,w4,w2k,w2l],0x100000000000000000001e0004000000),
([wd,w0,w1,w2,w3,w4,w4u,w2l],0x100000000000000000001e0005000000),
([wd,w0,w1,w2,w3,w4,w4v,w2k],0x100000000000000000001e000000000),
([w0,w1,w5A,w2,w3,w4,w2k,w2l],0x100680000000000000028000000000000),
([wd,w0,w2h,w1,w2,w4,w2k,w2l],0x100000006806800000000000000000000),
([wd,w0,w1,w2,w2P,w4,w2k,w2l],0x10001a01a000000000000000000000000),
([wd,w0,w1,w2,w4F,w4,w2k,w2l],0x101a06e0001a01a06e000019f00006e070700000707070707070),
([w0,w1,w2,w5B,w3,w4,w2k,w2l],0x100000000000004c000000000000000),
([wd,w0,w1,w2,w4G,w4,w2k,w2l],0x100006e0000000000000000004000000),
([w0,w1,w2,w5C,w3,w4,w2k,w2l],0x100000001900000490000000000000000),
([wd,w0,w1,w2,w3H,w4,w2k,w2l],0x10000000000000000000000000000),
([wd,w4K,w1,w2,w3,w4,w2k,w2l],0x105f001a01d01d01d00004b005f001d05f001d001e1a0001d01d01d0018a1d01d01d),
([w0,w1,w2,w5D,w3,w4,w2k,w2l],0x100005d07005d04b0005d00005d02c000002c007000700),
([wd,w0,w1,w2,w4M,w4,w2k,w2l],0x10000704b01a02c00002c00002c0070000070707007070),
([wd,w0,w1,w2,w3,w4,w4N,w2l],0x100002b02b02b02c0002c02c0002b02c005f2b001e2a0006e05f01cc002c1cc02c0),
([w0,w1,w2,w3,w4,w5E,w2k,w2l],0x104f01906019907a5e060606006001a0001a004f0006000606002a00),
([wd,w4Y,w1,w2,w3,w4,w2k,w2l],0x10005e00000000000000001e000000000),
([wd,w0,w1,w2,w3,w4,w2k,w4Z],0x10007a5e00000000000000001e00018000000),
([w0,w1,w2,w3,w4,w5F,w2k,w2l],0x102dd0001ee02dc0000001ee00001a068000000000000),
([w0,w1,w2,we,w3B,w4,w2k,w2l],0x1000000000000000000007f000001e000),
([w0,w1,w2,w3,we,w4m,w2k,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w3,we,w4,w4n,w2l],0x1000000000000000000000000001e00),
([w0,wl,w23,w2,w3,w4,w2k,w2l],0x10000000000000001b00007f000000000),
([w0,wl,w1,w2,w3,w45,w2k,w2l],0x10000000000000001b019c000000000000),
([w0,wl,w1,w2,w3,w46,w4,w2l],0x10000000000000001b05000000000000),
([w0,wl,w1,w2,w3,w47,w4,w2k],0x10000000000000001b0000000000000),
([w0,w1,w2,w5G,w3,w4,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,w4o,w3,we,w4,w2k],0x10000000000000000000001b00001e000),
([w0,w1,w2,wm,w3,w45,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,wm,w3,w46,w4,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,wm,w3,w47,w4,w2k],0x10000000000000000000001b0000000),
([w0,w1,w2,w5H,w3,w4,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w5I,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w5J,w1,w2,w3,w4,w2k,w2l],0x100100000000000000000000000000),
([w0,wt,w1,w2,w3,w45,w2k,w2l],0x10000000000000000000000000000),
([w0,wt,w1,w2,w3,w47,w4,w2k],0x1000000000000390000000000000000),
([w0,w1,w4t,w3,we,w4,w2k,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w3,w45,wu,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w5K,w4,w2k,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w3,w47,w4,wu,w2k],0x1000000000000000000390000000000),
([w0,w1,w2,w3,we,w4,w4u,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w3,we,w4,w4v,w2k],0x1000000000000000000000000001e00),
([w0,w3v,w1,w2,w3,w45,w2k,w2l],0x10002f00000000028000000000003b002a000),
([w0,w3v,w1,w2,w3,w47,w4,w2k],0x101bb000000000028000000000003b0002a000),
([w0,w1,w2,w3,w45,w2k,w3w,w2l],0x100000000000000000028000003f03f002a00),
([w0,w1,w2,w3,w5L,w4,w2k,w2l],0x1000000000000000000000003f0002a00),
([w0,w1,w2,w3,w47,w4,w2k,w3w],0x100100000000000000028000003f03f0002a00),
([w0,w2p,w1,w2,w3,w45,w2k,w2l],0x100100000000028000000010000000000),
([w0,w2p,w1,w2,w3,w47,w4,w2k],0x10001000000000000006f00000000000),
([w0,w1,wB,w2,w3,w45,w2k,w2l],0x10000000004c0000000000000000000),
([w0,w1,wB,w2,w3,w47,w4,w2k],0x1000000004c00000000000000000000),
([w0,w1,w2,w3,w45,wC,w2k,w2l],0x100102f0000000000000000000000000),
([w0,w1,w2,w3,w5M,w4,w2k,w2l],0x100001000000000000000000000000),
([w0,w1,w2,w3,w47,w4,wC,w2k],0x106f00001000000004c000000000000000),
([w0,w1,w3x,w2,w3,w45,w2k,w2l],0x1000000004900019c00000000000000000),
([w0,w1,w3x,w2,w3,w47,w4,w2k],0x1000000049000000000000000000000),
([w0,w1,w2,w3,w45,w2k,w3y,w2l],0x100000000000004900000000001d01d002a00),
([w0,w1,w2,w3,w5N,w4,w2k,w2l],0x10003000000000000000000001d0001e00),
([w0,w1,w2,w3,w47,w4,w2k,w3y],0x100030000000004900000000001d01d0002a00),
([w0,w1,w2,w3,we,w4,w4N,w2l],0x1000000000000000000000002b0001e2a00),
([w0,w1,w3O,w2,w3,w45,w2k,w2l],0x100000002d00000000000000007002a000),
([w0,w1,w3O,w2,w3,w47,w4,w2k],0x10000000002d000000000000070002a000),
([w0,w1,w2,w3,w5O,w4,w2k,w2l],0x1000010000000004c000000000000000),
([w0,w1,w2,w3,w5P,w4,w2k,w2l],0x1002e00000000019c000001000000000000),
([w0,w1,w2,w3,w45,w3z,w2k,w2l],0x102f019c00000006000000002f00000060002a00),
([w0,w1,w2,w3,w45,w2k,w3A,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w45,w2t,w2k,w2l],0x100002e000000019c000001000000000000),
([w0,w5I,w1,w2,w3,w45,w2k,w2l],0x1000000000000039000000000000000),
([w0,w1,w2,w3,w45,w5Q,w2k,w2l],0x1000000000000000000039000000000),
([w0,w1,w5R,w2,w3,w45,w2k,w2l],0x10000000004c0000000000000000000),
([w0,w1,w2,w3,w45,w5O,w2k,w2l],0x100102f000000000004c00000000000000),
([w0,w1,w2,w3,w5S,w45,w2k,w2l],0x102f007a019c000000600000002f00000060002a00),
([w0,w1,w2,w3,w45,w2k,w5T,w2l],0x10000007a0000000000000000000000),
([w0,w1,w2,w3,w5P,w45,w2k,w2l],0x1002e00000000019c000001000000000000),
([w0,w1,w2,w3,w45,w3R,w2k,w2l],0x1019c00002f02de000000000000000004d0002a00),
([w0,w1,w2,w3,w5U,w4,w2k,w2l],0x10020000000002d000000000000690002a00),
([w0,w1,w2,w3,w47,w2t,w4,w2k],0x101bb00002e0000000002000001000000000),
([w0,w1,w2,w3,w47,w4,w3R,w2k],0x1006f06f00000000000000000004d00002a00),
([w0,w5J,w1,w2,w3,w47,w4,w2k],0x1000100000000002800006f00000000000),
([w0,w1,w2,w3,w47,w5V,w4,w2k],0x100010000000000000000280001ef00002a00),
([w0,w1,w5W,w2,w3,w47,w4,w2k],0x10000000002d000000000000070002a000),
([w0,w1,w2,w3,w47,w5U,w4,w2k],0x10006f0020000000002d000000006900002a00),
([w0,w1,w2,w3,w5P,w47,w4,w2k],0x10306f02e6f000000000020000010000000000),
([w0,w1,w2,w3,w47,w4,w5X,w2k],0x106f000002e6f01df01df00006f00000000001df07c0002a00),
([w0,w1,w2,w3,w5Y,w47,w4,w2k],0x106f01dd06f006f000000000000000004d00002a00),
([w0,w1,w2,w3,w47,w4,w2k,w5Z],0x10010001dd000000000000000007c02df0002a00),
([w0,w1,w2,w3,w47,w3z,w4,w2k],0x105e0006f0303060066f003000006f0000006006002a00),
([w0,w1,w2,w3,w47,w4,w2k,w3A],0x10005e0000000000000000000000000),
([w0,w1,w2,we,w4,w4X,w2k,w2l],0x102f00601bb05e0061bb0606060030006002f0003000602a5a0000),
([w0,w1,w2,w3,w60,w4,w2k,w2l],0x10005e000000000000000000000001e00),
([w0,w1,w2,w3,we,w4,w2k,w4Z],0x10005e000000000000000000000001e00),
([wh,w0,w1,w61,w3,w4,w2k,w2l],0x1005900000000000000003e0000018800000),
([wh,w0,w1,w62,w2,w3,w4,w2k],0x1000000005800000004e003e00000188000000),
([w2m,w0,w1,w2,w2B,w3,w4,w2l],0x10000300000000000000000000004a00),
([w0,w63,w1,w2,w3,w4,w2k,w2l],0x1000000000000000019000000000000),
([w0,w1,w2B,w3,wy,w4,w2k,w2l],0x10000002d0000000000000000000000),
([w0,w1,w2B,w3,w4,w2k,w3y,w2l],0x100000000000004a00000000002d04a0000),
([w0,w1,w2,w3,w64,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w65,w3,w4,w2k,w2l],0x100000000000000000000000300000),
([w0,w1,w2,w2B,w3,w4,w2q,w2l],0x1000000019a06c00000000000000000000),
([wh,w0,w1,w2,wV,w4,w2q,w2l],0x1000000000000000002a000001ec000000),
([w0,w66,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,wt,w1,w2,w3,wV,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,wV,wC,w2k,w2l],0x10010000002f00000000000000000000),
([w0,w1,w2,wV,w4,w2k,w2q,w2l],0x1002f0003d0002f02f000002f00002f000005a00000),
([w0,w1,w2,wV,w4,w2q,w2l],0x101ec02f00101001ec29c0000102e8000005a0000),
([w0,w1,w2,w3,w67,w4,w2k,w2l],0x10028c00000000000000000000000000),
([w0,w1,w2,w3,wV,w2t,w2k,w2l],0x102f00028c000000028c000001000000000000),
([wh,w0,w68,w2,w3,w4,w2k,w2l],0x100000001f8004e004e00004e00203e2bc00001f8000204e00),
([w2C,w0,w68,w2,w3,w4,w2k,w2l],0x100000000000000000200000000000),
([w0,w1,w2,w69,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w6a,w4,w2k,w2l],0x10000000000000000000000000000),
([w2C,w2m,w0,w1,w2,w3,w4,w2l],0x100001fa0001f90000000000000000000200),
([w2C,w0,w2p,w1,w2,w3,w4,w2k],0x100000000000000001f9000000000000),
([w2C,w0,w1,w2,w3,w4,w2q,w2l],0x10000000000000000000000000000),
([wh,w2m,w0,wt,w1,w2,w3,w2l],0x10000000000000000000000000000),
([wh,w2m,w0,w2p,w1,w2,w3,w4,w2l],0x101ab0000002800000000000000000000001f90000000),
([wh,w2m,w0,w1,w2,w3,w2t,w2l],0x100001fa0001ab0000000000000001fa000000),
([wh,w2o,w0,w2p,w1,w2,w3,w4,w2k],0x100000000000000000000000000280000000000),
([wh,w2o,w0,w1,w2,w3,w2t,w2k],0x10000000000000000000202007d0000002e),
([w0,w1,w6b,w2,w3,w4,w2k,w2l],0x100590000006c00000000000000003e0000),
([wh,w0,w1,w2,w3B,w4,w2k,w2l],0x1005900000000000000003e000006c00000),
([wh,w0,w1,w2,w3,w4,w4n,w2l],0x10000000000000000003e0000000000),
([w6c,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wh,w0,w1,w2,w15,w3,w2k,w2l],0x10000000000000000000000000000),
([wh,w0,w1,w2,w4o,w3,w4,w2k],0x100000200000000001b003e00000188000000),
([w6d,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w2d,wh,w1,w2,w3,w4,w2k,w2l],0x1006800000000000000000000000000),
([wh,w0,w1,w2,w3,w4q,w2k,w2l],0x10000000000000000000000000000),
([wh,w0,w1,w2,w1h,w3,w2k,w2l],0x100002000000000000000000000000),
([wh,w0,w2K,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([wh,w0,wt,w1,w2,w3,w2q,w2l],0x10000000000000000000000000000),
([w6e,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000001dd000007b00000190003000),
([wh,w0,w1,w2,w3,w4x,w2k,w2l],0x100000000000000000000000001000),
([w0,w1,w6f,w2,w3,w4,w2k,w2l],0x100001f8018e028d000000000028000000000000),
([wh,w0,w2p,w1,w2,w3,w2t,w2k],0x10018e0000007f00590001db02001ab018a0000205c001000580),
([w6g,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([wh,w0,w1,w2,w3,w2P,w2k,w2l],0x1000000000000000000000000002d00),
([wh,w0,w4I,w1,w2,w3,w2k,w2l],0x1000000058000000000000000000000),
([wh,w0,w1,w2,w3,wC,w2q,w2l],0x10018906c000000000000006c00000000000),
([wh,w0,w1,w2,w3,w4J,w2k,w2l],0x100005901890059000058000002000000590001000),
([w6h,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w6i,w3,w4,w2k,w2l],0x1002e00000000000000000000000000),
([wh,w0,w1,w2,w3,w4,w4N,w2l],0x100000004e004e004e00004e00203e2b00004000204e00),
([w6j,w0,w1,w2,w3,w4,w2k,w2l],0x104f000000000001880000060000019000000),
([wh,w4S,w1,w2,w3,w4,w2k,w2l],0x104f000000006c0001880000004f00000005a000),
([wh,w0,w1,w2,w3,w4T,w2k,w2l],0x100000000000000000000000003d6000),
([w6j,w0,w1,w2,w3,w4,w2q,w2l],0x10198000000000001880000060000019a000000),
([wh,w4S,w1,w2,w3,w4,w2q,w2l],0x10198000000006c0001880000003800000005a000),
([wh,w4S,w1,w2,w3,w4,w2l],0x104f0006c19800018e00005b0005b01885b0198002a000),
([wh,w0,w1,w2,w3,w4T,w2q,w2l],0x1019800000000000188000006000000006000),
([wh,w0,w1,w2,w3,w2t,w2q,w2l],0x10000000198000018e000000000002e000000),
([wh,w0,w1,w2,w3,w52,w2k,w2l],0x100000002d000000000000000000000),
([w0,w1,w2,w3B,w4,wi,w2k,w2l],0x100000000000000000000000003e000),
([w0,w1,w2,w3,w4,wi,w4n,w2l],0x100000000000000000000000003e000),
([w0,wl,wX,w2,w3,w4,w2k,w2l],0x10000000000000001b0000000000000),
([w0,wl,w1,w2,w4b,w4,w2k,w2l],0x10000000000000001b01fb000000000000),
([w0,wl,w1,w2,w3,w4,w4c,w2l],0x10000000000000001b05000000000000),
([w0,wl,w1,w2,w3,w4,w4d,w2k],0x10000000000000001b0000000000000),
([w0,w1,w2,w6k,w3,w4,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,w4o,w3,w4,wi,w2k],0x10000000000000000000001b0003e0000),
([w0,w1,w2,wm,w4b,w4,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,wm,w3,w4,w4c,w2l],0x10000000000000000000001b0000000),
([w0,w1,w2,wm,w3,w4,w4d,w2k],0x10000000000000000000001b0000000),
([w0,w1,w2,w6l,w3,w4,w2k,w2l],0x10000000000000000000001b0000000),
([w0,w6m,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w4b,w4,w2k,w2l],0x1000000000002800000000000000000),
([w0,w2p,w1,w2,w3,w4,w4d,w2k],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,wi,w4N,w2l],0x1000000002b02b000000000000002b003e2b000),
([w0,w1,w3O,w2,w4b,w4,w2k,w2l],0x1000007002d000000070000000007070000),
([w0,w1,w3O,w2,w3,w4,w4d,w2k],0x10000700002d00000070000000070070000),
([w0,w1,w2,w3,w4,w6n,w2k,w2l],0x10000000690690002d00006900000000690069000),
([w0,w6m,w1,w2,w3,w4,w4d,w2k],0x1000000000000280000000000000000),
([w0,w1,w2,w3,w4,w4d,w6o,w2k],0x100000001ef01ef00000000002800001ef0001ef000),
([w0,w1,w6p,w2,w3,w4,w4d,w2k],0x10000700002d00000070000000070070000),
([w0,w1,w2,w3,w4,w4d,w6n,w2k],0x1000000069006900002d006900000006900069000),
([w0,w6q,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000001f00000),
([w0,w1,w4e,w3,wy,w4,w2k,w2l],0x10002901c000000001d0003d0000301f0001d00492bd01d00),
([w0,w1,w2,w3,w6r,w4,w2k,w2l],0x100029000000000000000000001d0001d00),
([w0,w6s,w1,w2,w3,w4,w2k,w2l],0x10001bc000000000000000000003b003b000),
([w0,w1,w2,w3,w4f,w4,w3w,w2l],0x1000000000000000000000003f0003f00),
([w0,w1,w2,w3,w4f,w4,w3y,w2l],0x1000000000000000000000001d0001d00),
([w1t,w2m,w1,w2,w3,w4,w2k,w2l],0x104b1cb001cb000004b00004b1cb0004b00000492bd0004b000004b),
([w0,w1,w4g,w2,w3,w4f,w4,w2l],0x10000000000000000002800000003f003f0),
([w0,w1,w2,w4e,w3,w4f,w4,w2l],0x1001c000000001ad05004901d00001f000300001d01d0490),
([w2m,w0,wl,w1,w4e,w3,w4,w2l],0x100001c00301c000050030000000001c01e903001f00),
([w2m,w0,w6q,w1,w2,w3,w4,w2l],0x1000000302be01e901de01f01c2be0030000004901f01f001e90001f01f0),
([w2m,w0,w1,w4e,w3,wy,w4,w2l],0x1001c000000003d000301f0300049301d0001c029001d001f0),
([w2m,w0,w1,w2,w3,w6r,w4,w2l],0x10030300000000003003000301d00019e02900000),
([w2m,w0,w6s,w1,w2,w3,w4,w2l],0x10000000007f03028e000300003b000001bc0002800),
([w0,wl,w1,w2,w3,w4f,w4,w2l],0x10000000000000001b05000000000000),
([w0,w1,w2,wm,w3,w4f,w4,w2l],0x10000000000000000000001b0000000),
([w0,w6s,w1,w2,w3,w4f,w4,w2l],0x10001001bc0000000028000000000003b03b000),
([w0,w1,w2,w3,w4f,w6t,w4,w2l],0x10001000001a80000000000028000003f003f00),
([w0,wt,w1,w2,w3,w4f,w4,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w4f,w4,w2l],0x10100005c0000002800000000000000000),
([w0,w1,w6u,w2,w3,w4f,w4,w2l],0x10000000004900500000000000000000),
([w0,w1,w2,w3,w4f,w6r,w4,w2l],0x1000001a000290000004900000000001d01d01d00),
([w0,w1,wB,w2,w3,w4f,w4,w2l],0x10000000000000000000000000000),
([w0,w1,w3O,w2,w3,w4f,w4,w2l],0x10000028f002d0000000000000000007000),
([w0,w1,w2,w3,w6v,w4f,w4,w2l],0x101010050000000001a00000100000606060600),
([w0,w1,w2,w3,w6w,w4f,w4,w2l],0x10101dd01000002e900000000000000004d004d00),
([w0,w1,w2,w3,w4f,w2t,w4,w2l],0x1000010100001005000001000000000000),
([w2m,w0,w1,w2,w4j,w3,w4,w2l],0x102000006902d0069000003000006902d001c000029800),
([w2m,w2o,w0,w2p,w1,w2,w3,w4],0x10000001c000200000001f9001f0280000000500),
([w2m,w2o,w0,w1,w2,w3,w2t,w4],0x100000000000000002e000201007d07d00000),
([w2m,w0,w1,w6x,w2,w3,w4,w2l],0x1000000301c01e9030000001f00000001c01e9030001f0),
([w0,w1,w6x,w2,w3,w4,w2l],0x101c01c000001c0303001f00001f01c00000),
([w2m,w0,w1,w2,w3,w3B,w4,w2l],0x1001c001c000000000000000000003030300),
([w2m,w0,w1,w2,w3B,w4,w2l],0x101c01c000001f00001c000001c02b803001f0),
([w2m,w0,wl,w1,w3,wy,w4,w2l],0x1001c000001c00000000000000000300030),
([w11,w2m,w0,w1,w2,w3,w4,w2l],0x100000000000000000000002000000),
([w2m,w0,w1,w2,w15,w3,w4,w2l],0x10000100000000000000000001fc00000),
([w2m,w0,w1,w2,w4o,w3,w4,w2l],0x10101c00010301f0001f000001c0200020001fd0001fd000),
([w2m,w0,w1,w2,w4o,w3,w4],0x1001030001f00002ea00020001fd030301f00),
([w2m,w0,w1,w2,w3,w4q,w4,w2l],0x1001c00000000000000000000001a80000),
([w2m,w0,w1,w2,w3,w4r,w4,w2l],0x1010000001f001f00000000000001c9001c90000),
([w2m,w0,w1,w2,w1h,w3,w4,w2l],0x10000100000000000000000000001fc00),
([w2m,w0,w1,w2,w3,w1j,w4,w2l],0x1001c00000000000000000000001a801a8000),
([w2m,w0,w2K,w1,w2,w3,w4,w2l],0x10000000000000000000000000005c0),
([w2m,w0,w1,w2,w4z,w3,w4,w2l],0x10201c001f00301f00001f0001c01c0200020001c00001fd00),
([w2m,w0,w1,w2,w3,w2N,w4,w2l],0x101000000003030000000000001c9001c901c9000),
([w2m,w0,w2p,w1,w2,w3,w2t,w4],0x1005c01001f0007f001c05c00102001ab01f90000105c05c010000),
([w1t,w2m,w1,w2,w3,wy,w4,w2l],0x10030000000000000000300300000000),
([w1t,w2m,w1,w2,w3,w4,w2l],0x10200029e000300001cb29e01cb0049301cb28b02000002),
([w2m,w0,w2h,w1,w2,w3,w4,w2l],0x100000003001ad001c00000000000000301ca030),
([w2m,w0,w1,w2,w3,w2P,w4,w2l],0x1003a000000000000000000000290290000),
([w2m,w0,w1,w2,w3,w4F,w4,w2l],0x101c003a070001c0000300001c070070700019e0030000),
([w2m,w0,w1,w2,w3,w4G,w4,w2l],0x1001c001c0000000000000000000029029000),
([w0,w1,w2,w6y,w3,w4,w2l],0x101c01c02b28f01c020302d00001f01f01f01f001c0202b0001f),
([w2m,w0,w1,w2,w3,w4M,w4,w2l],0x100703a07029d0000001f0001f000073070000019e0000),
([w2m,w0,w1,w2,w3,w4,w52,w2l],0x100000002d00000000000000000002bf00),
([w2m,w0,w1,w2,w3,w4,w2Z,w2l],0x100000002c80003a0100000010000001af001af000),
([w2o,w0,w1,w2,w3,w32,w2k,w2l],0x100000000000000002a807d0000000000280),
([w0,w6z,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000000300000),
([w0,w1,w4j,w3,wy,w4,w2k,w2l],0x1003a002d000000000000000000069002d06900),
([w0,w1,w2,w3,w6A,w4,w2k,w2l],0x100100000000000000000000069001902a00),
([w0,w1,w2,w6B,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w4j,w3,w4,w2q,w2l],0x1003a0000000000000000000006900000),
([w0,w1,w2,w4j,w3,w2t,w4,w2k],0x100003a000000100003a0000000020200000),
([w0,w6C,w1,w2,w3,w4,w2k,w2l],0x100100000000000000000000000000),
([w0,w2p,w1,w2,w3,w4k,w4,w2k],0x100010000000000000000000000000),
([w0,w1,w2,w3,w6D,w4,w2k,w2l],0x1002e00000000019c000001000000000000),
([w0,w1,w2,w3,w4k,w2t,w4,w2k],0x101bb00002e0000000001000001000000000),
([w2o,w0,w68,w2,w3,w4,w2k,w2l],0x100000000000000001f80200000002e0000),
([w6E,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000200000000000),
([w2o,w0,w1,w2,w4o,w3,w4,w2k],0x10000000000000001b02000000000000),
([w6F,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w2o,w0,w1,w2,w3,w4r,w4,w2k],0x10000000000000000000000000000),
([w0,w1,w6G,w2,w3,w4,w2k,w2l],0x1000003800000000000003900000380580000),
([w2o,w0,w2K,w1,w2,w3,w4,w2k],0x10000000000000000000000000000),
([w6H,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000007d00000000000),
([w2o,w0,w1,w2,w3,w4,w4v,w2k],0x100000000000000007d000000000000),
([w2o,w0,w1,w2,w4z,w3,w4,w2k],0x1000000000000001901b02000000000000),
([w2o,w0,w2p,w1,w2,w3,w4,w2q],0x10000000000000000000000000000),
([w6I,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000700000000000),
([w2o,w0,w1,w2,w3,w4F,w4,w2k],0x10003a00000000000007000700001ac0002d00),
([w6J,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000007d00000000000),
([w2o,w0,w1,w2,w3,w4,w4J,w2k],0x10000380000000000007d00200000001000),
([w6K,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w1F,w2o,w1,w2,w3,w4,w2k,w2l],0x100000000000000000000001fe000000),
([w2o,w0,w1,w2,w3,w2t,wG,w2k],0x10000000000000000000000000000),
([w2o,w0,w1,w2,w3,w4,w4Q,w2k],0x10000000000000000000000000000),
([w4S,w2o,w1,w2,w3,w4,w2l],0x10180001803a0003800003a00001805b001a90018),
([w2o,w0,w1,w2,w3,w2t,w4,w2q],0x1018000000000000000180000001802e0003a010),
([w2o,w0,w1,w2,w3,w4,w52,w2k],0x10000000000000000000000000000),
([w6L,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000001e00019000000),
([w0,w1,w2,wF,w3B,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3B,w4,wG,w2k,w2l],0x100000000003d000000000000000000),
([w0,w1,w2,w3,w6M,w4,w2k,w2l],0x10000000003d0000000000000000000),
([w6L,w0,w1,w2,w3B,w4,w2k,w2l],0x100000000000000000001e0004000000),
([w0,w1,w2,w3B,w6N,w4,w2k,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w6M,w3B,w4,w2k,w2l],0x10000003d0000000000000000000000),
([w0,w1,w2,w3B,w4,w6O,w2k,w2l],0x100000000003d000000000000000000),
([w6P,w0,w1,w2,w3,w4,w2l],0x101c01c0000000001c000001c0303000),
([w0,w1,w2,wF,w3,w4,w4n,w2l],0x10000003d0000000000000000000000),
([w0,w1,w2,w3,w4,wG,w4n,w2l],0x100000000003d000000000000000000),
([w1t,w0,wl,w1,w3,w4,w2k,w2l],0x100000006e00000000004b00000000000),
([w0,wl,w1,w3,w2P,w4,w2k,w2l],0x10001ea07800000007800000000000000000),
([w0,w1,w2,w3,w6Q,w4,w2k,w2l],0x10000000003d0000000000000000000),
([w0,wl,w1,w3,w4O,w4,w2k,w2l],0x1000078000000078000001b8000000000000),
([w0,w1,w2,w3,w6R,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w6S,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w6T,w3,w4,w2k,w2l],0x100001ff0000000000000000000100000),
([w0,w1,w2,w15,w3,wG,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w6U,w4,w2k,w2l],0x1001000003c000000000000000030038000),
([w0,w1,w2,w4o,w3Q,w3,w4,w2k],0x10000000003c0000000000001b0000000),
([w0,w1,w2,w4o,w3,w2t,w4,w2k],0x100007e0000001000000000001b010200000),
([w6E,w0,w1,w2,w4o,w3,w4,w2k],0x10000000000000001b020001bd000000000),
([w0,w1,w2,w4o,w6V,w3,w4,w2k],0x10000000000000000000001b000001bd00),
([w0,w1,w2,w6W,w4o,w3,w4,w2k],0x10000003c0000000000000001b0000000),
([w0,w1,w2,w4o,w3,w6U,w4,w2k],0x1000000001003c000000000001b0300380000),
([w0,w1,w2,w6T,w4o,w3,w4,w2k],0x1007e0002e010000000000000001b010200000),
([w0,w1,w2,w4o,w3,w4,w6X,w2k],0x100002eb000002e0000000000001b02ba0200000),
([w0,w1,w2,w4o,wF,w3,w4,w2k],0x10003d0000000000000000001b0000000),
([w0,w1,w2,w4o,w3,w4,wG,w2k],0x10000003d0000000000000001b0000000),
([w0,w1,w2,w6Y,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w6Z,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w70,w3,w4,w2k,w2l],0x1002ec0000000000000000000007007000),
([w0,w1,w2,w3,w4,w71,w2k,w2l],0x10000000060000000000000006060000),
([w0,wp,w1,w2,w4,w4X,w2k,w2l],0x101bc006028e05e00018b000018b0000606000300060600006),
([w0,w1,w2,w3,w4,w72,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4q,wG,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w1j,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w73,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4r,w2t,w4,w2k],0x100000007e0001b900000000000010200000),
([w0,wt,w1,w74,w2,w4,w2k,w2l],0x1000000000000039000000000000000),
([w0,wt,w1,w75,w2,w3,w4,w2k],0x1000000000000390000000000000000),
([w76,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w77,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w78,w3,w4,w2k,w2l],0x100001ff010000000000000000001020000),
([w0,w1,w2,w1h,w3,wG,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w1h,w3,w4,w2q,w2l],0x100000001000000000000000000000),
([w79,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w0,w1,w2,w1j,wy,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w1j,w4,w2q,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3h,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w7a,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w3j,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2K,w1,w2,w3,wG,w2k,w2l],0x10000000000000000000000000000),
([w0,w2K,w1,w2,w3,w4,w2q,w2l],0x10000000000000000000000000000),
([w0,w7b,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w1F,w0,wt,w1,w2,w3,w2k,w2l],0x10000000000000000000000000000),
([w0,wt,w1,w2,w3,wG,w2q,w2l],0x10000000000000000000000000000),
([w4S,w0,wt,w1,w2,w3,w4,w2l],0x100000000000199000003800000000000380),
([w0,w1,w2,w3,w7c,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w7d,w4,w2k,w2l],0x1000000000000000000000000001e00),
([w0,w1,w2,w3Q,w3,w4,w4v,w2k],0x1000003c00000000000000000000000),
([w0,w1,w2,w3,w4,w7e,w2k,w2l],0x100001af0003c00000000000000001af01a90000),
([w6H,w0,w1,w2,w3,w4,w4v,w2k],0x100000000000000007d01bd00000000000),
([w0,w1,w2,w3,w4,w4v,w7f,w2k],0x1000001cd00000000000000000001bd0000),
([w0,w1,w2,w7g,w3,w4,w4v,w2k],0x1000003c00000000000000000000000),
([w0,w1,w2,w3,w4,w4v,w7e,w2k],0x10000001af0003c00000000000001af01a900000),
([w0,w2h,w3v,w2,w3,w4,w2k,w2l],0x10001ca000000000001ad0000000001ca0068000),
([w0,w1,w2,w3,w7h,w4,w2k,w2l],0x1000000000000000000000003f0002a00),
([w0,w1,w2,w3,w4,w7i,w2k,w2l],0x1001900288000018b000018b00018c001dd0003c0001a801c80000),
([w0,w2p,w1,w2,w3,w32,w2k,w2l],0x100000000000280000000000005c0000028d),
([w0,w2p,w1,w7j,w2,w4,w2k,w2l],0x1006800000000028000000018d0000000000),
([w0,w2p,w1,w7k,w2,w3,w2k,w2l],0x1000000000002800000000000000000),
([w7l,w0,w1,w2,w3,w4,w2k,w2l],0x100000000000000000200000000000),
([w0,w1,w2,w3,w7m,w4,w2k,w2l],0x100000000000000000001900003002000),
([w0,w1,w2,w7n,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w4z,w3,w4,w2q,w2l],0x1001a0000000002d00000000029901b003a00000),
([w0,w1,w2,w4z,w3,w2t,w4,w2k],0x100001a00000000000000001901b020200000),
([w7o,w0,w1,w2,w3,w4,w2k,w2l],0x10068000000001a900000000680000006800200),
([w0,w1,w2,w2N,wy,w4,w2k,w2l],0x1001db003c0000000000000003c000030001a900),
([w0,w1,w2,w3,w2N,w4,w2q,w2l],0x100100000000000000000000000000),
([w0,w1,w2,w3,w7p,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w2N,w2t,w4,w2k],0x101c9000018d01010100000001db000003c00101db0068000),
([w0,w2K,w1,w2,w3,w4B,w2k,w2l],0x1000018d01000000280000000028d00005c038000028d),
([w7q,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1001ab000000000280000000380000003e00001bd005c000000),
([w0,w2p,w1,w2,w3,w2t,w4B,w2k],0x105000100000000000000018d1da0005c01ab0000018d),
([w0,w7r,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2h,w2p,w2,w3,w4,w2k,w2l],0x1001000000000001ca03c002800000190030068000),
([w0,w2p,w1,w2,w3,w2P,w4,w2k,w2l],0x1000000000000000028000007800029000000000000),
([w0,w2p,w1,w2,w3,w4F,w4,w2k],0x10000000000000004001ac003c000300019f000),
([w0,w2p,w1,w2,w3,wy,w2t,w4,w2k],0x10000000000000004c0000100400290001db0000000000),
([w0,w7s,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w4I,w2p,w2,w3,w4,w2k,w2l],0x100001ff010000000001002800000005c0580000),
([w0,w2p,w1,w2,w3,w4,w4J,w2k],0x10000100000000000000010005c00580000),
([w0,w1,w2,w3,w7t,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w4O,w4,w2k,w2l],0x100000000000000002800010078000290001a000000000),
([w1F,w0,w2p,w1,w2,w3,w4,w2k,w2l],0x1001ab000000000280000000000005c00000000000018d0),
([w0,w7u,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w2p,w1,w2,w3,w2t,wG,w2k],0x10000100000000000000010005c01ab00000),
([w0,w2p,w1,w2,w3,w4,w4Q,w2k],0x100000000000000000000005c000000),
([w4S,w0,w2p,w1,w2,w3,w4,w2l],0x10000299000000299004f003a00018e000001800000380),
([w0,w2p,w1,w2,w3,w2t,w4,w2q],0x107e00001000000007f0019a07e0100101a00018e000001),
([w0,w2p,w1,w2,w3,w4,w2Z,w2k],0x10000003c00000000000000001019f00000),
([w0,w2h,w1,w2,w3,w4,w7v,w2l],0x1000000000000001ad00000000000000),
([w0,w2h,w1,w2,w3,w4,w2q,w2l],0x1000000000000001ad00000000000000),
([w0,w1,w2,wy,w4,wG,w2q,w2l],0x100018c01a018c001a000000000000000000000),
([w0,w1,w2,w3,w2P,wG,w2k,w2l],0x10002901a0003c000000000000000000000),
([w0,w1,w2,w3,w2P,w4,w2q,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4F,w4,w2q,w2l],0x10019a00000001a000000000000007000700),
([w0,w1,w2,w3,w7w,w4,w2k,w2l],0x1000000078001a007800000000007803a03a0001a00),
([w0,w1,w2,w3,w2P,w3z,w2k,w2l],0x1029000000003000000002900001ea00290001a00),
([w0,w1,w2,w3,w4F,w4,w7x,w2l],0x10019a0000000000000000000003a002b01a00),
([w0,w1,w2,w3,w4F,w4,w3R,w2k],0x1001ac01ac00000000000000000001ac00001a00),
([w0,w1,w2,wy,w4,w4X,w2k,w2l],0x10290018c019e05e0019e018c0030018c04c0000290003018c002901c8006060),
([w0,w1,w2,w3,w4,w7y,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w3,wy,w4,w52,w2k,w2l],0x100000002d000000000000000000000),
([w0,w1,w2,wy,w4,w2Z,w2k,w2l],0x1000000000000000000000003a01a0000),
([w0,w1,w2,w3,w4,w7z,w2k,w2l],0x10000000000000000000000000000),
([w7A,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000004b00000000000),
([w0,w1,w2,w3,w2P,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w7B,w4,w2k,w2l],0x10000000000000000000000000000),
([w4H,w0,w1,w2,w3,w4,w2q,w2l],0x1000000000000000006c0000019a06c00000),
([w0,w1,w2,w3,w7C,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w4I,w1,w2,w3,w4,w2q,w2l],0x100000000000102c90000000000000000),
([w4S,w0,w1,w2,w3,w4,wC,w2l],0x104f380000000000000003a00000001a90005b00),
([w0,w1,w2,w3,w4,w4J,w2q,w2l],0x1029a00000019a000029a0000010000003803800189000),
([w0,w1,w3,w4U,w4,wC,w2k,w2l],0x1004000000004c000000000000000000),
([w0,w1,w2,w3,w4,w7D,w2k,w2l],0x1000000000000000000000001af01a0000),
([w7E,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000000019000000),
([w0,w1,w2,w3,w7F,w4,w2k,w2l],0x10003000000000000000000001d0001e1d00),
([w4K,w0,w1,w2,w3,w3z,w4,w2l],0x101801c00002ca0000000000001e801a000001e803000),
([w0,w1,w2,wF,w3,w4L,w2k,w2l],0x10000003d0000000000000000000000),
([w0,w1,w2,w3,w4,w4X,w3y,w2l],0x10504018b050005018b000000018c0018b00018b018b002ca01c800300),
([w0,w1,w2,w3,w4,w7G,w2k,w2l],0x100000000003d000000000000000000),
([w7H,w0,w1,w2,w3,w4,w2k,w2l],0x10000707002c00002c00002c0074b001e000704b000700),
([w0,w1,w2,w4M,w4,wG,w2k,w2l],0x10000000018c003d1a000000000000029d020000),
([w0,w1,w2,w3,w7I,w4,w2k,w2l],0x10000000003d1a006d000006d000006d003a0001a00),
([w7J,w0,w1,w2,w3,w4,w2l],0x101c01c02b2000000001c0202b0001c0201a9000),
([w0,w1,w2,wF,w3,w4,w4N,w2l],0x10000003d2b000006d00006d06d000006d002b002b02b00),
([w0,w1,w2,w3,w4,wG,w4N,w2l],0x10000000018b003d2b00000000000002020000),
([w0,w1,w2,w3,w7K,w4,w2k,w2l],0x100001b801ea000703d7001b8000006d000006d0070700700),
([w0,w7L,w1,w2,w3,w4,w2k,w2l],0x100000000000101ca0000000000000000),
([w0,w1,w2,w3,w7M,w4,w2k,w2l],0x101ac01b80001a001b80707001b80001b800000007807070700700),
([w0,w1,w2,w7N,w3,w4,w2k,w2l],0x1000000019000004a0000000000000000),
([w1F,w0,w1,w2,w3,w2t,w2k,w2l],0x100000001fe00001ab000000000001fe000000),
([w0,w1,w2,w7O,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1H,w1,w2,w3,w4,w2q,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4T,wG,w2q,w2l],0x1000000060000000018c00000600060600600),
([w0,w1,w2,w3,w2t,wG,w2q,w2l],0x102880050000000028800001a01000000000000),
([w0,w1,w2,w3,w4,w4X,w2q,w2l],0x105019a00500060000018b00018c0018b000600060600600),
([w0,w1,w2,w3,w4,w4Q,w2q,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w52,wG,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w7P,w2k,w2l],0x10000000000000000000000000000),
([w0,w7Q,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w4S,w0,w1,w2,w3,w3z,w4,w2l],0x10199019900006000000000019900605a00007a060000),
([w4S,w0,w1,w2,w3,w4T,w4,w2l],0x10180199000606000000000018060605a00007a060000),
([w7R,w4S,w0,w1,w2,w3,w4,w2l],0x10000000000005b0000030000038003b01a9000),
([w4S,w0,w1,w2,w7S,w3,w4,w2l],0x100001a9001d01ed05b01d0000038001a905b05a0001d01ed0201d0002ed0),
([w6j,w4S,w0,w1,w2,w3,w4,w2l],0x105b00000000005b005a06c060307a5e06020300185b0065b05b05b00),
([w4S,w0,w1,w2,w3,w4,w7T,w2l],0x103800000000000000038000000007a5e0000),
([w7U,w4S,w0,w1,w2,w3,w4,w2l],0x105b000000000005b000018030000004f04d01a903800),
([w4S,w0,w1,w2,w3,w2t,w4,w2l],0x10180000001800000000018000029a005b05b0380000),
([w0,w1,w2,w3,w4,w52,w2q,w2l],0x1000000000002d00000000000000000),
([w0,w1,w2,w3,w4,w2Z,w2q,w2l],0x10000000000000000000000000000),
([w0,w7V,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w7W,w4,w2k,w2l],0x100000000000004c000000000000000),
([w7X,w0,w1,w2,w3,w4,w2k,w2l],0x1000000000000000000004900000000),
([w0,w7Y,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w7Z,w0,w1,w2,w3,w4,w2k,w2l],0x104f019905e060606001c8001c8004f0060019906005a2a000199060604f01c801c80),
([w0,w80,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w2,w3,w81,w4,w2k,w2l],0x10005e000000000000000000000001e00),
([w0,w68,w2,w3,w2t,w4,w2k,w2l],0x1002e000001f800000000000000002002bc000),
([w0,w1,w2,w82,w2t,w4,w2k,w2l],0x102f801fb02ef001cc0000001fb0002ee0019b00019b000000000),
([w83,w0,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w84,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000),
([w0,w1,w3,w85,w2t,w4,w2k,w2l],0x1002e000001b800000003c0010001000000000),
([w86,w0,w1,w2,w3,w4,w2k,w2l],0x100000001fe0001a019f0000002b900000000001a0),
([w0,w3u,w1,w2,w3,w4,w2k,w2l],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D7 : List StD := ([
([w0,w1,w2,w3,w87,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w5a,w4,w2q,w2l],0x1000000000000000000000),
([w0,w1,w2,w5g,w4,w2q,w2l],0x10010000000000000000000),
([w0,w1,w3Y,w2,w3,w4,w88],0x10029b0000002e000000002af00000),
([w0,w1,w21,w3B,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w21,w3,w4m,w2k,w2l],0x1000000000000000000000),
([w0,w1,w21,w3,w4,w4n,w2l],0x1000000000000000000000),
([w0,w1,w21,w4o,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w21,w3,w4,w4N,w2l],0x1000002b006e00002c0000002b0000),
([w0,w1,w21,w3,w89,w2k,w2l],0x1000000000000000000000),
([w0,w1,w21,w3,w4,w8a,w2l],0x1000000000000000000000),
([w0,w1,w21,w8b,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w8c,w3,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w21,w3,w4,w4u,w2l],0x1000000000000000000000),
([w0,w1,w21,w3,w4,w4v,w2k],0x1000000000000000000000),
([w8d,w1,w21,w3,w4,w2k,w2l],0x106b002001d00000006b000001d0000),
([w0,w1,w21,w3,w4,w8e,w2l],0x1000002b001dc00006b0000002b0000),
([w0,w1,w21,w3,w4,w2k,w4Z],0x10007a5e000000000000000000),
([w0,w1,w2,w3B,wR,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,wR,w4n,w2l],0x1000000000000000000000),
([w0,w1,w2,w4o,w3,wR,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4M,wR,w2k,w2l],0x1000002d800000000000070000),
([w0,w1,w2,w3,wR,w4N,w2l],0x1000002b0000000000002b0000),
([w0,w1,w5y,wy,w4,w2k,w2l],0x100006e00000006e0000000000),
([w0,w1,w2,w8f,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w8g,w3,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w8h,w2k],0x1000000000000000000000),
([wd,w7J,w1,w2,w3,w4,w2l],0x1002b02b04b004b05f002b05f0001e1a0002b02b002b02b02b),
([w0,w1,w2,w45,w3B,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w46,w3B,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w47,w3B,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w8i,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w47,w4m,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w4n,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8j,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w47,w4,w4n],0x1000000000000000000000),
([w0,w1,w2,w3,w8k,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8l,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8m,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w8n,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w3,w45,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w3,w46,w4],0x10000000000000001b000000),
([w0,w1,w2,w8o,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w4t,w3,w45,w2k,w2l],0x1000000000000000000000),
([w0,w1,w4t,w3,w47,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w4u,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w4v,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w8p,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w47,w4,w4u],0x1000000000000000000000),
([w0,w1,w2,w3,w8q,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w4N,w2l],0x1000000000000000002b002a00),
([w0,w1,w2,w3,w8r,w4,w2l],0x100000000000000000001e00),
([w0,w1,w2,w3,w47,w4,w4N],0x100000000000000002b0002a00),
([w0,w1,w2,w45,w4X,w2k,w2l],0x102f000000000002f00000602a000),
([w0,w1,w2,w3,w45,w2k,w4Z],0x1000000000000000000000),
([w0,w1,w8s,w3,w45,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w8t,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w45,w8u,w2k],0x1000000000000000000000),
([w0,w1,w2,w45,w8v,w2k,w2l],0x102f000000000002f00000602a000),
([w0,w1,w2,w3,w45,w2k,w8w],0x10007a000000000000000000),
([w0,w8x,w2,w3,w4,w2k,w2l],0x1002000002d000000000019d002a00),
([w0,w1,w8y,w3,w47,w4,w2k],0x100000000000002800028a0002a00),
([w0,w1,w2,w3,w47,w4,w8z],0x100000000000000002b0002a00),
([w0,w8x,w2,w3,w47,w4,w2k],0x100020000002d000000019d0002a00),
([w0,w1,w2,w3,w47,w4,w8A],0x10002e6f029b00000000000029b0002a00),
([w0,w1,w2,w3,w47,w8B,w2k],0x1001dd000000000000002d90002a00),
([w0,w1,w2,w47,w4,w4X,w2k],0x10605e006f0030300006f00000605a2a0000),
([w0,w1,w2,w3,w8C,w4,w2k],0x105e00000000000000000000),
([w0,wt,w1,w2,wV,w2q,w2l],0x1000000000000000005a0000),
([w0,w1,w2,wV,wC,w2q,w2l],0x1001029c000000000000005a0000),
([w0,w1,w2,wV,w4T,w2q,w2l],0x103d000000000003d000005a60000),
([w0,w1,w2,wV,w2t,w2q,w2l],0x100001ec0001ec000010000005a0000),
([w0,w1,w2,w6a,w4,w2q,w2l],0x1000000000000000005a0000),
([w2C,w4S,w1,w2,w3,w4,w2l],0x10000000000000000005a000),
([w2m,w0,w1,w6f,w2,w3,w4,w2l],0x101ab0000000000280000003e00000000000),
([wh,w4S,wt,w1,w2,w3,w2l],0x100000000000000038005a0000),
([w0,w1,w6f,w2,w3,w2t,w2k],0x10018e000000000000001ab00000),
([wh,w4S,w1,w2,w3,wC,w2l],0x1018900000000000005b00005a000),
([w0,w1,w8D,w3,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w8D,w3,w4,w2q,w2l],0x1000000000000000000000),
([wh,w4S,w1,w2,w3,w4T,w2l],0x10000000000000000005a000),
([wh,w4S,w1,w2,w3,w7T,w2l],0x1038000000000000000005a000),
([wh,w4S,w1,w2,w3,w2t,w2l],0x1000019800018e00005b0380000005a000),
([w0,w1,w2,w8E,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3B,w4,w4c,w2l],0x1000000000000000000000),
([w0,w1,w2,w3B,w4,w4d,w2k],0x1000000000000000000000),
([w0,w1,w2,w4b,w4,w4n,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w8F,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w4d,w4n],0x1000000000000000000000),
([w0,w1,w2,w8G,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w8H,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w8I,w2k],0x1000000000000000000000),
([w0,w1,w2,w8J,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w4b,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w3,w4,w4c],0x10000000000000001b000000),
([w0,w1,w2,w8K,w3,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4b,w4,w4N,w2l],0x1000002b0000000000002b02b000),
([w0,w1,w2,w3,w4,w8L,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w4d,w4N],0x100002b0000000000002b002b000),
([w0,w8M,w2,w3,w4,w2k,w2l],0x1000019d019d002d00019d000000019d019d000),
([w0,w1,w8N,w3,w4,w4d,w2k],0x1000028a0000000028000028a0028a000),
([w0,w1,w2,w3,w4,w4d,w8O],0x100002b0000000000002b002b000),
([w0,w8M,w2,w3,w4,w4d,w2k],0x1000019d019d0002d0019d00000019d0019d000),
([w0,w8P,w2,w3,w4,w2k,w2l],0x10001ca000000000000001de001de00),
([w0,w1,w2,w3,w8Q,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8R,w4,w2k],0x101ac0000000000000001cf0001cf00),
([w2m,w0,w1,w4e,w3B,w4,w2l],0x100000000000000001c02b803001f0),
([w2m,w0,w8P,w2,w3,w4,w2l],0x100000000000001de00001ca0000),
([w2m,w0,w1,w2,w3,w8Q,w2l],0x1000000000000000000000),
([w2m,w0,w1,w2,w3,w8R,w4],0x1000000000030001cf0001ac030000),
([w0,w1,w2,w4f,w3B,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8S,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w4o,w3,w4f,w4],0x10000000000000001b000000),
([w0,w1,w2,w4f,w1j,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w4f,w2N,w4,w2l],0x10100000000000000000000),
([w8d,w1,w2,w3,w4f,w4,w2l],0x1000001cb000000000000001d00),
([w0,w8P,w2,w3,w4f,w4,w2l],0x10001001ca00000000000001de01de00),
([w0,w1,w2,w3,w4f,w8Q,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w4f,w8R,w4],0x1001a001ac000000000000001cf01cf00),
([w0,w1,w2,w4f,w4G,w4,w2l],0x10000000000000000001e000),
([w0,w1,w2,w3,w8T,w4,w2l],0x10000029d000000000000002b00),
([w0,w1,w2,w4f,w4,w2Z,w2l],0x1000000000000000001e0000),
([w0,w1,w6x,w3,wy,w4,w2l],0x100000000000000000049000),
([w0,w1,w2,w3B,w8S,w4,w2l],0x1000000000000000000000),
([w1t,w2m,wl,w1,w3,w4,w2l],0x1000029e0000000000049000000),
([w0,w1,w8U,w2,w3,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w8V,w4,w2l],0x1029f030302b00029f00003000029f02b0002b00),
([w7A,w2m,w1,w2,w3,w4,w2l],0x100000000000001e1cb00000000),
([w7H,w2m,w1,w2,w3,w4,w2l],0x10070028b00028b00028b0001e00070007004b),
([w86,w2m,w1,w2,w3,w4,w2l],0x100002da001a010000001e2b900000001a0),
([w0,w8W,w2,w3,w4,w2k,w2l],0x100100000000000000019d002a00),
([w4S,w2o,w2p,w1,w2,w3,w4],0x100000000000000000000380),
([w1F,w2o,w1,w2,w3,w2t,w2k],0x1000000000000000000000),
([w4S,w2o,w1,w2,w3,w2t,w4],0x1000000000002e000005b0380000),
([w0,w1,w2,w3B,w8X,w2k,w2l],0x1000000000000000000000),
([w0,w8Y,w2,w3B,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3B,w8Z,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3B,w90,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3B,w91,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w3,w92,w4,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w93,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w4o,w94,w4,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w95,w3,w2k],0x10000000000000001b000000),
([w0,w1,w2,w4o,w96,w3,w4],0x10000000000000001b000000),
([w0,w1,w2,w4o,w3,w4,w97],0x10030002e00000000001b02ba00000),
([w0,w1,w2,w3,w98,w4,w2k],0x1000000000000000000000),
([w0,w1,w2,w99,w4,w4v,w2k],0x1000000000000000000000),
([w0,w2p,w1,w2,w3,w7w,w4,w2k],0x100000000000000078001ac00000000000),
([w0,w2p,w1,w2,w3,w7M,w4,w2k],0x100000000000000078001ac0002d00000000),
([w4S,w0,w2p,w1,w2,w3,w2t,w4],0x1000000000004f0000018e000000000000),
([w0,w1,w2,w2P,wG,w2q,w2l],0x1000000000000000000000),
([w0,w1,w2,w2P,w4X,w2k,w2l],0x102900000000000290002db002901c8000),
([w4H,w4S,w1,w2,w3,w4,w2l],0x100000000000000490000000),
([w0,w1,w2,w3,w9a,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w9b,w4,w2k],0x1030000000000000001cf0001cf00),
([w0,w1,w2,w3,w9c,w4,w2l],0x1000002000000000000001e2b00),
([w4S,w0,w1,w8D,w3,w4,w2l],0x1000000000003a0000000000),
([w4S,w0,w1,w2,w8v,w4,w2l],0x101990000000000199005a029c06019907a002030),
([w4S,w0,w1,w2,w3,w4,w9d],0x100000000000380000007a5e0000),
([w4S,w0,w1,w9e,w3,w4,w2l],0x105b000000000005b00001ed030000),
([w0,w1,w9f,w3,w4,w2k,w2l],0x1000000000000000000000),
([w0,w1,w2,w3,w9g,w4,w2k],0x105e00000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([wh,w4S,w1,w2,w3,w9d],0x10000000000005a000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D5 : List StD := []
theorem b10_I5 : LevelN false b10_T 5 b10_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b10_C6x0 : levelOK false b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN false b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b10_C7x0 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x1 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x2 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x3 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x4 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x5 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x6 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x7 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x8 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x9 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C7x10 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN false b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 16 b10_D7 11 (by omega) (by decide +kernel) (by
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
  ))
set_option maxRecDepth 100000 in
theorem b10_C8x0 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x1 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x2 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x3 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x4 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x5 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x6 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x7 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x8 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x9 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x10 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x11 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x12 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x13 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x14 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x15 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x16 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x17 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x18 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x19 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (19*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x20 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (20*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x21 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (21*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x22 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (22*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x23 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (23*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x24 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (24*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x25 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (25*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x26 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (26*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x27 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (27*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x28 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (28*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x29 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (29*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x30 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (30*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x31 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (31*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x32 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (32*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C8x33 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (33*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN false b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 16 b10_D8 34 (by omega) (by decide +kernel) (by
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
  · exact b10_C8x13
  · exact b10_C8x14
  · exact b10_C8x15
  · exact b10_C8x16
  · exact b10_C8x17
  · exact b10_C8x18
  · exact b10_C8x19
  · exact b10_C8x20
  · exact b10_C8x21
  · exact b10_C8x22
  · exact b10_C8x23
  · exact b10_C8x24
  · exact b10_C8x25
  · exact b10_C8x26
  · exact b10_C8x27
  · exact b10_C8x28
  · exact b10_C8x29
  · exact b10_C8x30
  · exact b10_C8x31
  · exact b10_C8x32
  · exact b10_C8x33
  ))
set_option maxRecDepth 100000 in
theorem b10_C9x0 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x1 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x2 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x3 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x4 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x5 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x6 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x7 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x8 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x9 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x10 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x11 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x12 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x13 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x14 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x15 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x16 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x17 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C9x18 : levelOK false b10_T b10_t 8 (b10_D8.map Prod.fst) ((b10_D9.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I9 : LevelN false b10_T 9 b10_D9 := levelStep b10_B b10_W b10_I8 (chunks 16 b10_D9 19 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C9x0
  · exact b10_C9x1
  · exact b10_C9x2
  · exact b10_C9x3
  · exact b10_C9x4
  · exact b10_C9x5
  · exact b10_C9x6
  · exact b10_C9x7
  · exact b10_C9x8
  · exact b10_C9x9
  · exact b10_C9x10
  · exact b10_C9x11
  · exact b10_C9x12
  · exact b10_C9x13
  · exact b10_C9x14
  · exact b10_C9x15
  · exact b10_C9x16
  · exact b10_C9x17
  · exact b10_C9x18
  ))
set_option maxRecDepth 100000 in
theorem b10_C10x0 : levelOK false b10_T b10_t 9 (b10_D9.map Prod.fst) ((b10_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C10x1 : levelOK false b10_T b10_t 9 (b10_D9.map Prod.fst) ((b10_D10.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_C10x2 : levelOK false b10_T b10_t 9 (b10_D9.map Prod.fst) ((b10_D10.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I10 : LevelN false b10_T 10 b10_D10 := levelStep b10_B b10_W b10_I9 (chunks 16 b10_D10 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C10x0
  · exact b10_C10x1
  · exact b10_C10x2
  ))
set_option maxRecDepth 100000 in
theorem b10_C11x0 : levelOK false b10_T b10_t 10 (b10_D10.map Prod.fst) ((b10_D11.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I11 : LevelN false b10_T 11 b10_D11 := levelStep b10_B b10_W b10_I10 (chunks 16 b10_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C11x0
  ))
theorem b10_L : LowN false b10_R b10_T 12 := lowSearch b10_B b10_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b10_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b10_T
theorem graph_proper : proper graph := (baseOK_ok b10_B).prop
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
  have b := baseOK_ok b10_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b10_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b10_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (22706344455822238389912411373853152575 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b10_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b7_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96015__k13

theorem PEqualNP.Outside.V_meta_96015__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96015__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96015__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96015__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96015__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
