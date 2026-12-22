module
public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.TwoPosition
noncomputable section

structure Tables (I R C U : Type u) [LinearOrder I] where
  entry : R → I
  choice : R → C
  first : R → U
  second : R → U
  degree : R → Cardinal.{u}
  left : I → SimpleGraph U
  right : I → SimpleGraph U
  labLeft : I → U → Cardinal.{u}
  labRight : I → U → Cardinal.{u}
  new : I → Set U
  oldProbe : I → Set U
  bound : I → Cardinal.{u}
  readOld : I → C → R → Option U
  address_inj : Function.Injective (fun x => (entry x,choice x,first x,second x))
  first_new : ∀ x, first x ∈ new (entry x)
  left_label : ∀ x, labLeft (entry x) (first x) = degree x
  right_label : ∀ x, labRight (entry x) (second x) = degree x
  left_degree : ∀ i x, valency (left i) x ≤ labLeft i x
  right_degree : ∀ i x, valency (right i) x ≤ labRight i x
  old_not_new : ∀ {i h x p}, entry x < i → readOld i h x = some p → p ∉ new i
  old_label : ∀ {i h x p}, entry x < i → readOld i h x = some p → labLeft i p = degree x
  old_unique : ∀ {i h x y p}, entry x < i → entry y < i →
    readOld i h x = some p → readOld i h y = some p → x = y
  leftSlot : I → U → U → ℕ
  rightSlot : I → U → U → ℕ
  rightSlot_unique : ∀ {i x y z}, labRight i x < ℵ₀ → (right i).Adj x y → (right i).Adj x z →
    rightSlot i x y = rightSlot i x z → y = z

variable {I R C U : Type u} [LinearOrder I] (T : Tables I R C U)

def same (x y : R) : Prop :=
  T.entry x = T.entry y ∧ T.choice x = T.choice y ∧
    (T.left (T.entry x)).Adj (T.first x) (T.first y) ∧
    (T.right (T.entry x)).Adj (T.second x) (T.second y) ∧
    (T.degree x < ℵ₀ → T.leftSlot (T.entry x) (T.first x) (T.first y) =
      T.rightSlot (T.entry x) (T.second x) (T.second y)) ∧
    (T.degree y < ℵ₀ → T.leftSlot (T.entry x) (T.first y) (T.first x) =
      T.rightSlot (T.entry x) (T.second y) (T.second x))

def later (x y : R) : Prop :=
  T.entry x < T.entry y ∧ T.bound (T.entry y) < T.degree x ∧
    (∃ pos, T.readOld (T.entry y) (T.choice y) x = some pos ∧
      (T.left (T.entry y)).Adj pos (T.first y)) ∧
    ∃ z ∈ T.oldProbe (T.entry y), T.labRight (T.entry y) z = T.degree x ∧
      (T.right (T.entry y)).Adj z (T.second y)

theorem same_symm {x y : R} (h : same T x y) : same T y x := by
  obtain ⟨he,hh,hL,hR,hsl,hsr⟩ := h
  exact ⟨he.symm,hh.symm,he ▸ hL.symm,he ▸ hR.symm,he ▸ hsr,he ▸ hsl⟩

def host : SimpleGraph R where
  Adj x y := same T x y ∨ later T x y ∨ later T y x
  symm.symm := by
    intro x y h
    rcases h with h|h|h
    · exact Or.inl (same_symm T h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless.irrefl := by
    intro x h
    rcases h with h|h|h
    · exact h.2.2.1.ne rfl
    · exact (lt_irrefl _ h.1)
    · exact (lt_irrefl _ h.1)

abbrev Incoming (x : R) := {y : (host T).neighborSet x // T.entry y.val ≤ T.entry x}
abbrev Outgoing (x : R) := {y : (host T).neighborSet x // T.entry x < T.entry y.val}
abbrev SameAt (x : R) := {y : R // same T x y}
abbrev EarlierAt (x : R) := {y : R // later T y x}
abbrev LeftStar (x : R) := (T.left (T.entry x)).neighborSet (T.first x)
abbrev RightStar (x : R) := (T.right (T.entry x)).neighborSet (T.second x)

def earlierPos (x : R) (y : EarlierAt T x) : U := y.property.2.2.1.choose

theorem earlierPos_req (x : R) (y : EarlierAt T x) :
    T.readOld (T.entry x) (T.choice x) y.val = some (earlierPos T x y) ∧
      (T.left (T.entry x)).Adj (earlierPos T x y) (T.first x) :=
  y.property.2.2.1.choose_spec

def earlierLeft (x : R) : EarlierAt T x ↪ LeftStar T x where
  toFun y := ⟨earlierPos T x y,(earlierPos_req T x y).2.symm⟩
  inj' := by
    intro y z he
    have hr : earlierPos T x y = earlierPos T x z := congrArg Subtype.val he
    exact Subtype.ext (T.old_unique y.property.1 z.property.1 (earlierPos_req T x y).1
      ((earlierPos_req T x z).1.trans (congrArg some hr.symm)))

def samePair (x : R) : SameAt T x ↪ (LeftStar T x × RightStar T x) where
  toFun y := (⟨T.first y.val,y.property.2.2.1⟩,⟨T.second y.val,y.property.2.2.2.1⟩)
  inj' := by
    intro y z he
    apply Subtype.ext
    apply T.address_inj
    exact Prod.ext (y.property.1.symm.trans z.property.1)
      (Prod.ext (y.property.2.1.symm.trans z.property.2.1)
        (Prod.ext (congrArg (fun p : LeftStar T x × RightStar T x => p.1.val) he)
          (congrArg (fun p : LeftStar T x × RightStar T x => p.2.val) he)))

def classifyIncoming (x : R) (y : Incoming T x) : Sum (SameAt T x) (EarlierAt T x) := by
  classical
  exact if h : same T x y.val.val then .inl ⟨y.val.val,h⟩ else .inr ⟨y.val.val,by
    rcases y.val.property with hs|hl|he
    · exact (h hs).elim
    · exact (hl.1.not_ge y.property).elim
    · exact he⟩

theorem classifyIncoming_val (x : R) (y : Incoming T x) :
    (classifyIncoming T x y).elim Subtype.val Subtype.val = y.val.val := by
  classical
  unfold classifyIncoming
  split <;> rfl

theorem classifyIncoming_inj (x : R) : Function.Injective (classifyIncoming T x) := by
  intro y z h
  apply Subtype.ext
  apply Subtype.ext
  exact (classifyIncoming_val T x y).symm.trans
    ((congrArg (Sum.elim Subtype.val Subtype.val) h).trans (classifyIncoming_val T x z))

theorem incoming_infinite (x : R) (hx : ℵ₀ ≤ T.degree x) :
    Cardinal.mk (Incoming T x) ≤ T.degree x := by
  have hL : Cardinal.mk (LeftStar T x) ≤ T.degree x := (T.left_degree _ _).trans_eq (T.left_label x)
  have hR : Cardinal.mk (RightStar T x) ≤ T.degree x := (T.right_degree _ _).trans_eq (T.right_label x)
  have hs : Cardinal.mk (SameAt T x) ≤ T.degree x := calc
    _ ≤ Cardinal.mk (LeftStar T x × RightStar T x) := Cardinal.mk_le_of_injective (samePair T x).injective
    _ = Cardinal.mk (LeftStar T x) * Cardinal.mk (RightStar T x) := by simp only [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ T.degree x * T.degree x := mul_le_mul' hL hR
    _ = T.degree x := Cardinal.mul_eq_self hx
  have he : Cardinal.mk (EarlierAt T x) ≤ T.degree x :=
    (Cardinal.mk_le_of_injective (earlierLeft T x).injective).trans hL
  calc
    _ ≤ Cardinal.mk (SameAt T x ⊕ EarlierAt T x) := Cardinal.mk_le_of_injective (classifyIncoming_inj T x)
    _ = Cardinal.mk (SameAt T x) + Cardinal.mk (EarlierAt T x) := by simp only [Cardinal.mk_sum,Cardinal.lift_id]
    _ ≤ T.degree x + T.degree x := add_le_add hs he
    _ = T.degree x := Cardinal.add_eq_self hx

def readFirstIncoming (x : R) : SameAt T x ⊕ EarlierAt T x → LeftStar T x :=
  Sum.elim (fun y => ⟨T.first y.val,y.property.2.2.1⟩) (earlierLeft T x)

theorem sameEarlierDisjoint (x : R) (y : SameAt T x) (z : EarlierAt T x) :
    (readFirstIncoming T x (.inl y)).val ≠ (readFirstIncoming T x (.inr z)).val := by
  intro h
  have hy : T.first y.val ∈ T.new (T.entry x) := y.property.1 ▸ T.first_new y.val
  change T.first y.val = earlierPos T x z at h
  exact (T.old_not_new z.property.1 (earlierPos_req T x z).1) (h ▸ hy)

theorem firstIncoming_inj_finite (x : R) (h : T.degree x < ℵ₀) :
    Function.Injective (readFirstIncoming T x) := by
  rintro (y|y) (z|z) hEq
  · have hL : T.first y.val = T.first z.val := congrArg Subtype.val hEq
    have hS : T.leftSlot (T.entry x) (T.first x) (T.first y.val) =
        T.leftSlot (T.entry x) (T.first x) (T.first z.val) := congrArg _ hL
    have hR : T.second y.val = T.second z.val :=
      T.rightSlot_unique ((T.right_label x).trans_lt h)
        y.property.2.2.2.1 z.property.2.2.2.1
        ((y.property.2.2.2.2.1 h).symm.trans (hS.trans (z.property.2.2.2.2.1 h)))
    exact congrArg Sum.inl ((samePair T x).injective (Prod.ext (Subtype.ext hL) (Subtype.ext hR)))
  · exact (sameEarlierDisjoint T x y z (congrArg Subtype.val hEq)).elim
  · exact (sameEarlierDisjoint T x z y (congrArg Subtype.val hEq).symm).elim
  · exact congrArg Sum.inr ((earlierLeft T x).injective hEq)

theorem incoming_le_label (x : R) : Cardinal.mk (Incoming T x) ≤ T.degree x := by
  by_cases h : T.degree x < ℵ₀
  · have hi := (firstIncoming_inj_finite T x h).comp (classifyIncoming_inj T x)
    exact (Cardinal.mk_le_of_injective hi).trans
      ((T.left_degree _ _).trans_eq (T.left_label x))
  · exact incoming_infinite T x (le_of_not_gt h)

#print axioms firstIncoming_inj_finite
#print axioms incoming_le_label

/-- The successor/limit choice ceilings are separated from the degree gate.
A limit is allowed to spend σ_i^+, since every contributing label is
strictly greater than σ_i. No regularity or SCH is used in this count. -/
structure ScheduleCaps : Prop where
  stageCount : ∀ i, (∃ j, j < i) → Cardinal.mk I ≤ T.bound i
  infinite : ∀ i, (∃ j, j < i) → ℵ₀ ≤ T.bound i
  choices : ∀ i, Cardinal.mk (T.choice '' {x | T.entry x = i}) ≤ Order.succ (T.bound i)
  past : ∀ i, Cardinal.mk (T.oldProbe i) ≤ T.bound i

abbrev ChoicesAt (i : I) := T.choice '' {x | T.entry x = i}
abbrev Gate (x : R) := {i : I // T.entry x < i ∧ T.bound i < T.degree x}
abbrev RightSources (i : I) (r : Cardinal.{u}) :=
  {z : T.oldProbe i // T.labRight i z.val = r}
abbrev ForwardFiber (x : R) (i : I) (c : C) :=
  {y : R // later T x y ∧ T.entry y = i ∧ T.choice y = c}

theorem at_forward (x : R) (y : Outgoing T x) : later T x y.val.val := by
  rcases y.val.property with hs|hf|hb
  · exact (y.property.ne hs.1).elim
  · exact hf
  · exact (hb.1.not_ge y.property.le).elim

theorem forwardFiber_le (caps : ScheduleCaps T) (x : R) (i : Gate T x) (c : C) :
    Cardinal.mk (ForwardFiber T x i.val c) ≤ T.degree x := by
  classical
  let r := T.degree x
  have hr : ℵ₀ ≤ r := (caps.infinite i.val ⟨T.entry x,i.property.1⟩).trans i.property.2.le
  cases he : T.readOld i.val c x with
  | none =>
    let : IsEmpty (ForwardFiber T x i.val c) := ⟨fun y => by
      obtain ⟨p,hp,_⟩ := y.property.1.2.2.1
      rw [y.property.2.1,y.property.2.2,he] at hp
      exact Option.some_ne_none _ hp.symm⟩
    exact (Cardinal.mk_eq_zero _).trans_le zero_le
  | some p =>
    have hl : T.labLeft i.val p = r := T.old_label i.property.1 he
    let B := Σ z : RightSources T i.val r, (T.right i.val).neighborSet z.val.val
    have hB : Cardinal.mk B ≤ r := by
      have hP : Cardinal.mk (RightSources T i.val r) ≤ r :=
        (Cardinal.mk_subtype_le _).trans ((caps.past i.val).trans i.property.2.le)
      rw [Cardinal.mk_sigma]
      exact (Cardinal.sum_le_sum _ _ (fun z : RightSources T i.val r =>
        (T.right_degree i.val z.val.val).trans_eq z.property)).trans
        (by rw [Cardinal.sum_const']; exact (mul_le_mul' hP le_rfl).trans_eq (Cardinal.mul_eq_self hr))
    have hData (y : ForwardFiber T x i.val c) :
        (T.left i.val).Adj p (T.first y.val) ∧
          ∃ z : RightSources T i.val r, (T.right i.val).Adj z.val.val (T.second y.val) := by
      obtain ⟨q,hq,hLeft⟩ := y.property.1.2.2.1
      obtain ⟨z,hz,hLab,hRight⟩ := y.property.1.2.2.2
      rw [y.property.2.1,y.property.2.2,he] at hq
      rw [y.property.2.1] at hLeft hz hLab hRight
      exact ⟨(Option.some.inj hq).symm ▸ hLeft,⟨⟨⟨z,hz⟩,hLab⟩,hRight⟩⟩
    let e (y : ForwardFiber T x i.val c) : (T.left i.val).neighborSet p × B :=
      (⟨T.first y.val,(hData y).1⟩,
        ⟨(hData y).2.choose,⟨T.second y.val,(hData y).2.choose_spec⟩⟩)
    have heInj : Function.Injective e := by
      intro y z h
      apply Subtype.ext
      apply T.address_inj
      refine Prod.ext (y.property.2.1.trans z.property.2.1.symm) ?_
      refine Prod.ext (y.property.2.2.trans z.property.2.2.symm) ?_
      exact Prod.ext (congrArg (fun z : (T.left i.val).neighborSet p × B => z.1.val) h)
        (congrArg (fun z : (T.left i.val).neighborSet p × B => z.2.2.val) h)
    apply (Cardinal.mk_le_of_injective heInj).trans
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' ((T.left_degree i.val p).trans_eq hl) hB).trans_eq (Cardinal.mul_eq_self hr)

theorem outgoing_le_label_infinite (caps : ScheduleCaps T) (x : R) (hr : ℵ₀ ≤ T.degree x) :
    Cardinal.mk (Outgoing T x) ≤ T.degree x := by
  let r := T.degree x
  have hG : Cardinal.mk (Gate T x) ≤ r := by
    by_cases h : Nonempty (Gate T x)
    · let i := Classical.choice h
      exact (Cardinal.mk_subtype_le _).trans
        ((caps.stageCount i.val ⟨T.entry x,i.property.1⟩).trans i.property.2.le)
    · let : IsEmpty (Gate T x) := not_nonempty_iff.mp h
      exact (Cardinal.mk_eq_zero _).trans_le zero_le
  let F (i : Gate T x) := Σ c : ChoicesAt T i.val, ForwardFiber T x i.val c.val
  have hF (i : Gate T x) : Cardinal.mk (F i) ≤ r := by
    have hC := (caps.choices i.val).trans (Order.succ_le_iff.mpr i.property.2)
    change Cardinal.mk (Σ c : ChoicesAt T i.val, ForwardFiber T x i.val c.val) ≤ r
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ _ (fun c : ChoicesAt T i.val => forwardFiber_le T caps x i c.val)).trans
      (by rw [Cardinal.sum_const']; exact (mul_le_mul' hC le_rfl).trans_eq (Cardinal.mul_eq_self hr))
  let e (y : Outgoing T x) : Σ i : Gate T x, F i :=
    ⟨⟨T.entry y.val.val,y.property,(at_forward T x y).2.1⟩,
      ⟨⟨T.choice y.val.val,y.val.val,rfl,rfl⟩,⟨y.val.val,at_forward T x y,rfl,rfl⟩⟩⟩
  have he : Function.Injective e := by
    intro y z h
    exact Subtype.ext (Subtype.ext (congrArg (fun p : Σ i : Gate T x,F i => p.2.2.val) h))
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ hF).trans
    (by rw [Cardinal.sum_const']; exact (mul_le_mul' hG le_rfl).trans_eq (Cardinal.mul_eq_self hr))

theorem finite_no_outgoing (caps : ScheduleCaps T) (x : R) (hx : T.degree x < ℵ₀) :
    IsEmpty (Outgoing T x) :=
  ⟨fun y => hx.not_ge ((caps.infinite _ ⟨_,y.property⟩).trans (at_forward T x y).2.1.le)⟩

def partition_neighbors (x : R) : (host T).neighborSet x → Incoming T x ⊕ Outgoing T x :=
  fun y => if h : T.entry y.val ≤ T.entry x then .inl ⟨y,h⟩ else .inr ⟨y,lt_of_not_ge h⟩

theorem partition_neighbors_injective (x : R) : Function.Injective (partition_neighbors T x) := by
  have h (y : (host T).neighborSet x) :
      (partition_neighbors T x y).elim Subtype.val Subtype.val = y := by
    unfold partition_neighbors
    split <;> rfl
  intro y z he
  exact (h y).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) he).trans (h z))

/-- The degree bound is for the actual assembled host, not for a stored
label or a formal slot count. In the finite case the later star is empty. -/
theorem host_valency_le (caps : ScheduleCaps T) (x : R) :
    valency (host T) x ≤ T.degree x := by
  have hs := Cardinal.mk_le_of_injective (partition_neighbors_injective T x)
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id] at hs
  apply hs.trans
  by_cases h : T.degree x < ℵ₀
  · let := finite_no_outgoing T caps x h
    rw [Cardinal.mk_eq_zero (Outgoing T x),add_zero]
    exact incoming_le_label T x
  · have h' := le_of_not_gt h
    exact (add_le_add (incoming_le_label T x) (outgoing_le_label_infinite T caps x h')).trans_eq
      (Cardinal.add_eq_self h')

theorem capped_host {κ : Cardinal.{u}} (caps : ScheduleCaps T)
    (hd : ∀ x, T.degree x < κ) : ∀ x, valency (host T) x < κ :=
  fun x => (host_valency_le T caps x).trans_lt (hd x)

/-- Once the adaptive guest placement is induced and its stored labels
are the original actual degrees, this bound upgrades it to exact
degree preservation, including at finite vertices. -/
theorem exact_after_placement {V : Type u} {G : SimpleGraph V} (caps : ScheduleCaps T)
    (f : G ↪g host T) (hf : ∀ x, valency G x = T.degree (f x)) :
    PreservesValency G (host T) f := fun x =>
  (Cardinal.mk_le_of_injective (f.mapNeighborSet x).injective).antisymm
    ((host_valency_le T caps (f x)).trans_eq (hf x).symm)

#print axioms forwardFiber_le
#print axioms host_valency_le
#print axioms exact_after_placement

/-- What the stagewise embeddings must provide. No global graph map
or degree assertion is assumed: first adjacency reflects nonedges,
whereas the second table and incidence slots are only needed on edges. -/
structure Placement {V : Type u} (G : SimpleGraph V) (f : V ↪ R) : Prop where
  degree_eq : ∀ x, valency G x = T.degree (f x)
  same_choice : ∀ {x y}, T.entry (f x) = T.entry (f y) → T.choice (f x) = T.choice (f y)
  same_first : ∀ {x y}, T.entry (f x) = T.entry (f y) →
    ((T.left (T.entry (f x))).Adj (T.first (f x)) (T.first (f y)) ↔ G.Adj x y)
  same_second : ∀ {x y}, T.entry (f x) = T.entry (f y) → G.Adj x y →
    (T.right (T.entry (f x))).Adj (T.second (f x)) (T.second (f y))
  same_incidence : ∀ {x y}, T.entry (f x) = T.entry (f y) → G.Adj x y →
    T.degree (f x) < ℵ₀ →
    T.leftSlot (T.entry (f x)) (T.first (f x)) (T.first (f y)) =
      T.rightSlot (T.entry (f x)) (T.second (f x)) (T.second (f y))
  later_first_sound : ∀ {x y p}, T.entry (f x) < T.entry (f y) →
    T.readOld (T.entry (f y)) (T.choice (f y)) (f x) = some p →
    (T.left (T.entry (f y))).Adj p (T.first (f y)) → G.Adj x y
  later_first_complete : ∀ {x y}, T.entry (f x) < T.entry (f y) → G.Adj x y →
    ∃ p, T.readOld (T.entry (f y)) (T.choice (f y)) (f x) = some p ∧
      (T.left (T.entry (f y))).Adj p (T.first (f y))
  later_active : ∀ {x y}, T.entry (f x) < T.entry (f y) → G.Adj x y →
    T.bound (T.entry (f y)) < T.degree (f x)
  later_second : ∀ {x y}, T.entry (f x) < T.entry (f y) → G.Adj x y →
    ∃ z ∈ T.oldProbe (T.entry (f y)), T.labRight (T.entry (f y)) z = T.degree (f x) ∧
      (T.right (T.entry (f y))).Adj z (T.second (f y))

theorem Placement.later_iff {V : Type u} {G : SimpleGraph V} {f : V ↪ R}
    (p : Placement T G f) {x y : V} (h : T.entry (f x) < T.entry (f y)) :
    later T (f x) (f y) ↔ G.Adj x y := by
  constructor
  · intro hh
    obtain ⟨_,hz,hzAdj⟩ := hh.2.2.1
    exact p.later_first_sound h hz hzAdj
  · intro hh
    exact ⟨h,p.later_active h hh,p.later_first_complete h hh,p.later_second h hh⟩

def Placement.embedding {V : Type u} {G : SimpleGraph V} {f : V ↪ R}
    (p : Placement T G f) : G ↪g host T where
  toEmbedding := f
  map_rel_iff' := by
    intro x y
    constructor
    · rintro (h|h|h)
      · exact (p.same_first h.1).mp h.2.2.1
      · exact (p.later_iff T h.1).mp h
      · exact ((p.later_iff T h.1).mp h).symm
    · intro h
      rcases lt_trichotomy (T.entry (f x)) (T.entry (f y)) with hx|he|hy
      · exact Or.inr (Or.inl ((p.later_iff T hx).mpr h))
      · exact Or.inl ⟨he,p.same_choice he,(p.same_first he).mpr h,p.same_second he h,
          p.same_incidence he h,he.symm ▸ p.same_incidence he.symm h.symm⟩
      · exact Or.inr (Or.inr ((p.later_iff T hy).mpr h.symm))

abbrev RecordsAt (i : I) := {x : R // T.entry x = i}

structure SizeCaps (κ : Cardinal.{u}) where
  scale : I → Cardinal.{u}
  index_le : Cardinal.mk I ≤ κ
  scale_inf : ∀ i, ℵ₀ ≤ scale i
  scale_le : ∀ i, scale i ≤ κ
  choices_le : ∀ i, Cardinal.mk (ChoicesAt T i) ≤ scale i
  first_le : ∀ i, Cardinal.mk (T.first '' {x | T.entry x = i}) ≤ scale i
  second_le : ∀ i, Cardinal.mk (T.second '' {x | T.entry x = i}) ≤ scale i

theorem recordsAt_le {κ : Cardinal.{u}} (S : SizeCaps T κ) (i : I) :
    Cardinal.mk (RecordsAt T i) ≤ S.scale i := by
  let F := T.first '' {x | T.entry x = i}
  let P := T.second '' {x | T.entry x = i}
  let e (x : RecordsAt T i) : ChoicesAt T i × (F × P) :=
    (⟨T.choice x.val,x.val,x.property,rfl⟩,
      ⟨⟨T.first x.val,x.val,x.property,rfl⟩,⟨T.second x.val,x.val,x.property,rfl⟩⟩)
  have hE : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply T.address_inj
    refine Prod.ext (x.property.trans y.property.symm) ?_
    refine Prod.ext (congrArg (fun a : ChoicesAt T i × (F × P) => a.1.val) h) ?_
    exact Prod.ext (congrArg (fun a : ChoicesAt T i × (F × P) => a.2.1.val) h)
      (congrArg (fun a : ChoicesAt T i × (F × P) => a.2.2.val) h)
  apply (Cardinal.mk_le_of_injective hE).trans
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' (S.choices_le i) (mul_le_mul' (S.first_le i) (S.second_le i))).trans_eq
    (by rw [Cardinal.mul_eq_self (S.scale_inf i),Cardinal.mul_eq_self (S.scale_inf i)])

theorem record_size_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (S : SizeCaps T κ) :
    Cardinal.mk R ≤ κ := by
  let f (x : R) : Σ i,RecordsAt T i := ⟨T.entry x,⟨x,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    congrArg (fun a : Σ i,RecordsAt T i => a.2.val) h
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ (fun i => (recordsAt_le T S i).trans (S.scale_le i))).trans
    (by rw [Cardinal.sum_const']; exact (mul_le_mul' S.index_le le_rfl).trans_eq (Cardinal.mul_eq_self hκ))

/-- The actual central two-position reconstruction: one fixed table
system satisfying the displayed capacity and placement interfaces gives
a single strict-capped induced exact-valency universal host. -/
theorem normalized_universal_of_placements {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (caps : ScheduleCaps T) (size : SizeCaps T κ) (hLabel : ∀ x, T.degree x < κ)
    (hP : ∀ G : CappedGraph κ, ∃ f : G.val.verts ↪ R, Placement T G.val.graph f) :
    ∃ H : CappedGraph κ, ∀ G : CappedGraph κ, UnrootedValMode false G.val H.val := by
  let H := GraphCode.ofGraph (host T) (record_size_le T hκ size)
  let iso := GraphCode.normalIso (host T) (record_size_le T hκ size)
  refine ⟨⟨H,fun x => (valency_iso iso.symm x).trans_lt (capped_host T caps hLabel (iso.symm x))⟩,
    fun G => ?_⟩
  obtain ⟨f,p⟩ := hP G
  let e := p.embedding T
  exact ⟨iso.toEmbedding.comp e,fun x =>
    (exact_after_placement T caps e p.degree_eq x).trans (valency_iso iso (e x)),
    fun ho => Bool.noConfusion ho⟩

#print axioms Placement.embedding
#print axioms record_size_le
#print axioms normalized_universal_of_placements

end
end IU.Root.TwoPosition
