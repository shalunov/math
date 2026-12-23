module
public import UnequalAxesTuplesExact
public import Mathlib.Data.Finset.Max

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

theorem unary_dominates_row_function {k : Cardinal.{u}} (hk : k.IsSingular)
    {I : Type u} [Finite I] [Nonempty I] {X : I → Type u} (hX : ∀ i, #(X i) ≤ k.ord.cof)
    (f : Tuple X → Rank k) :
    ∃ h : (i : I) → X i → Rank k, ∀ x, ∃ i, f x ≤ h i (x i) := by
  classical
  let _ := Fintype.ofFinite I
  let e (i : I) := ((Cardinal.le_def (X i) (Rank k)).mp ((hX i).trans (rank_card k).symm.le)).some
  let U (j : Rank k) := (i : I) → {x : X i // e i x ≤ j}
  have hu (j : Rank k) : #(U j) < k.ord.cof := by
    let p (x : U j) : I → Iic j := fun i => ⟨e i (x i).val, (x i).property⟩
    have hp : Function.Injective p := fun x y h =>
      funext (fun i => Subtype.ext ((e i).injective (congrArg Subtype.val (congrFun h i))))
    exact (Cardinal.mk_le_of_injective hp).trans_lt
      (small_base_finite_arrows_lt (cof_infinite hk) (mk_Iic_label_lt (cof_infinite hk) j))
  have Bound (j : Rank k) : ∃ cap : Rank k, ∀ x : U j, f (fun i => (x i).val) ≤ cap :=
    small_family_bounded_in_ordinal (by rw [Ordinal.cof_ord_cof]; exact hu j) _
  let h (i : I) (v : X i) : Rank k := (Bound (e i v)).choose
  refine ⟨h, fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => e i (x i)) Finset.univ_nonempty
  exact ⟨i, (Bound (e i (x i))).choose_spec
    (fun j => ⟨x j, hi j (Finset.mem_univ j)⟩)⟩

theorem middle_axes_all_projection_bounded {k : Cardinal.{u}} (hk : k.IsSingular)
    {I : Type u} [Finite I] {X : I → Type u} (last : I) [Nonempty (Other last)]
    (hr : #(RowTuple X last) = k.ord.cof) (hX : ∀ i : Other last, #(X i.val) ≤ k.ord.cof)
    (hl : #(X last) < boundingNumber k.ord.cof) (w : Tuple X → Rank k) :
    ProjectionBounded (projections X) w := by
  classical
  let e : RowTuple X last ≃ Rank k := (Cardinal.eq.mp (hr.trans (rank_card k).symm)).some
  let col (y : X last) (r : Rank k) := w (joinTuple last (e.symm r) y)
  obtain ⟨g, hg⟩ := eventually_dominate_small_family col hl
  let b (y : X last) : Rank k := (hg y).choose
  have hSmall (y : X last) : #(Iio (b y)) < k.ord.cof := by
    have h := Cardinal.mk_Iio_lt (b y) (by rw [rank_card]; exact (Ordinal.type_toType _).symm)
    exact h.trans_le (rank_card k).le
  have hEarly (y : X last) : ∃ a : Rank k, ∀ r : Iio (b y), col y r.val ≤ a :=
    small_family_bounded_in_ordinal (by rw [Ordinal.cof_ord_cof]; exact hSmall y) _
  obtain ⟨unary, hu⟩ := unary_dominates_row_function hk hX (fun r : RowTuple X last => g (e r))
  let h (i : I) (x : X i) : Rank k :=
    if hi : i = last then (hEarly (hi ▸ x)).choose else unary ⟨i, hi⟩ x
  refine ⟨h, fun x => ?_⟩
  let r := e (rowPart last x)
  have hx : col (x last) r = w x := by
    simp [col, r]
  by_cases hb : b (x last) ≤ r
  · obtain ⟨i, hi⟩ := hu (rowPart last x)
    refine ⟨i.val, ?_⟩
    rw [← hx]
    have hbound := (hg (x last)).choose_spec r hb
    exact hbound.trans (by simpa only [h, dite_eq_right i.property, rowPart, projections] using hi)
  · refine ⟨last, ?_⟩
    rw [← hx]
    have hbound := (hEarly (x last)).choose_spec ⟨r, lt_of_not_ge hb⟩
    simpa [h, projections] using hbound

end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.middle_axes_all_projection_bounded
