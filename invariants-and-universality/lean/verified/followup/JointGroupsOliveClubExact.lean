module
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal Classical
open Cardinal Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev IntervalOrdinal (c : Cardinal.{u}) := c.ord.ToType

theorem cardinalOrder_regular {c : Cardinal.{u}} (hc : c.IsRegular) :
    IsRegularCardinalOrder (IntervalOrdinal c) := by
  constructor
  rw [Ordinal.type_toType,Ordinal.cof_toType,hc.cof_ord]

theorem cardinalOrder_bounded_image {c : Cardinal.{u}} (hc : c.IsRegular)
    {I : Type u} (hI : Cardinal.mk I < c) (f : I → IntervalOrdinal c) :
    BddAbove (Set.range f) := by
  apply BddAbove.of_not_isCofinal
  intro hC
  have hh := (Order.cof_le hC).trans Cardinal.mk_range_le
  rw [Ordinal.cof_toType,hc.cof_ord] at hh
  exact hI.not_ge hh

theorem cardinalOrder_Iio_lt {c : Cardinal.{u}} (x : IntervalOrdinal c) :
    Cardinal.mk (Set.Iio x) < c := by
  have h : (Cardinal.mk (IntervalOrdinal c)).ord = typeLT (IntervalOrdinal c) := by
    rw [Cardinal.mk_ord_toType,Ordinal.type_toType]
  exact (Cardinal.mk_Iio_lt x h).trans_eq (Cardinal.mk_ord_toType c)

def intervalDistinctTags {c d : Cardinal.{u}} (hc : c.IsRegular) (hd : d < c)
    (L : IntervalOrdinal c → IntervalOrdinal d → IntervalOrdinal c) :
    IntervalOrdinal c → IntervalOrdinal c :=
  letI := Cardinal.noMaxOrder hc.1
  wellFounded_lt.fix (fun i g =>
    let b := (cardinalOrder_bounded_image hc ((Cardinal.mk_ord_toType d).trans_lt hd) (L i)).choose
    let b' := (cardinalOrder_bounded_image hc (cardinalOrder_Iio_lt i) (fun j : Set.Iio i => g j.val j.property)).choose
    (exists_gt (max b b')).choose)

theorem intervalDistinctTags_above {c d : Cardinal.{u}} (hc : c.IsRegular) (hd : d < c)
    (L : IntervalOrdinal c → IntervalOrdinal d → IntervalOrdinal c) (i : IntervalOrdinal c)
    (x : IntervalOrdinal d) : L i x < intervalDistinctTags hc hd L i := by
  let := Cardinal.noMaxOrder hc.1
  unfold intervalDistinctTags
  rw [WellFounded.fix_eq]
  exact ((cardinalOrder_bounded_image hc ((Cardinal.mk_ord_toType d).trans_lt hd)
    (L i)).choose_spec ⟨x,rfl⟩).trans_lt ((le_max_left _ _).trans_lt (exists_gt _).choose_spec)

theorem intervalDistinctTags_strictMono {c d : Cardinal.{u}} (hc : c.IsRegular) (hd : d < c)
    (L : IntervalOrdinal c → IntervalOrdinal d → IntervalOrdinal c) :
    StrictMono (intervalDistinctTags hc hd L) := by
  let := Cardinal.noMaxOrder hc.1
  intro i j hij
  conv_rhs => unfold intervalDistinctTags; rw [WellFounded.fix_eq]
  exact ((cardinalOrder_bounded_image hc (cardinalOrder_Iio_lt j)
    (fun k : Set.Iio j => intervalDistinctTags hc hd L k.val)).choose_spec ⟨⟨i,hij⟩,rfl⟩).trans_lt
       ((le_max_right _ _).trans_lt (exists_gt _).choose_spec)

theorem intervalStrictTail_isClub {X : Type u} [LinearOrder X] [NoMaxOrder X] (a : X) :
    IsClub (Set.Ioi a) := by
  constructor
  · intro s hS hs _ b hb
    obtain ⟨x,hx⟩ := hs
    exact (hS hx).trans_le (hb.1 hx)
  · intro x
    obtain ⟨y,hy⟩ := exists_gt (max a x)
    exact ⟨y,(le_max_left _ _).trans_lt hy,((le_max_right _ _).trans_lt hy).le⟩

theorem intervalTwoVariableClosure_isClub {c : Cardinal.{u}} (hc : c.IsRegular) (hn : ℵ₀ < c)
    (f : IntervalOrdinal c → IntervalOrdinal c → IntervalOrdinal c) :
    IsClub {x | ∀ y < x, ∀ a < x, f y a < x} := by
  let := Cardinal.noMaxOrder hc.1
  let := cardinalOrder_regular hc
  have hω : Order.cof (IntervalOrdinal c) ≠ ℵ₀ := by
    rw [Ordinal.cof_toType,hc.cof_ord]
    exact hn.ne'
  exact IsClub.diag hω (fun y => IsClub.diag hω (fun a => intervalStrictTail_isClub (f y a)))

theorem interval_between_limit {c : Cardinal.{u}} {a b : IntervalOrdinal c} (hab : a < b)
    (hb : IsSuccLimit (b : Ordinal.{u})) : ∃ i : IntervalOrdinal c, a < i ∧ i < b := by
  have h : Order.succ (a : Ordinal.{u}) < (b : Ordinal.{u}) :=
    hb.succ_lt (Ordinal.ToType.mk.symm.strictMono hab)
  have h' : Order.succ (a : Ordinal.{u}) < c.ord := h.trans b.toOrd.property
  let i := Ordinal.ToType.mk (⟨_,h'⟩ : Set.Iio c.ord)
  refine ⟨i,?_ ,?_⟩
  · apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (a : Ordinal.{u}) < ((Ordinal.ToType.mk.symm i).val)
    rw [OrderIso.symm_apply_apply]
    exact Order.lt_succ _
  · apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (Ordinal.ToType.mk.symm i).val < (b : Ordinal.{u})
    rw [OrderIso.symm_apply_apply]
    exact h

#print axioms intervalDistinctTags_strictMono
#print axioms intervalTwoVariableClosure_isClub
end
end IU.Root.Ch17.JointGroups
