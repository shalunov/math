import IUForestClass463
import IUForestScalar463

/-! The rule test, the permitted prefix families and their sharp bounds.
These are the two directions of the printed proof of Corollary 4.6.3. -/

universe u v w z s
namespace InvariantsUniversality.Chapter4.Interval.ForestBounds
open Set MeasureTheory
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
set_option linter.unusedSectionVars false

variable {M : Type v} {N : Type w} {R : Type z} {Y : R → Type s}
  [∀ r, MeasurableSpace (Y r)] {a : M → Ordinal.{u}}
  (P : ∀ m, InstantiatedPrintedIntervalTheorem (a m)) (L : LadderSystem.{u})
  (F : N → Finset M) (S T : R → Set N) (H : ∀ r, Chapter1.Relation (Y r))

/-- The support implication uses the full comparisons on the named factors.
Rule (1.1) has a separate reduction on every conditioning class. -/
def Permitted (K : N → Chapter1.Relation (RawSpace P)) : Prop :=
  Chapter1.AnalyticCoarsenings (vectorPrefix P a) K ∧
  (∀ i x y, (∀ m ∈ F i, ActualPrefix (P m) (a m) (x m) (y m)) → K i x y) ∧
  Chapter1.satisfiesKernelRules S T H K

def BorelFamily (K : N → Chapter1.Relation (RawSpace P)) : Prop :=
  ∀ i, MeasurableSet {p : RawSpace P × RawSpace P | K i p.1 p.2}

variable [Countable M] [Nonempty M]

/-- Intersection after pulling back to the common copy. -/
theorem pullback_intersection {j : M → N → Ordinal.{u}} (hj : ∀ m i, j m i ≤ a m)
    {K : N → Chapter1.Relation (RawSpace P)} {g : RawSpace P → RawSpace P}
    (hK : ∀ i x y, K i (g x) (g y) ↔ prefixFamily P j i x y)
    (U : Set N) (x y : RawSpace P) :
    vectorPrefix P (cuts j U) x y ↔ Chapter1.joint K U (g x) (g y) := by
  rw [← prefix_intersection P hj U]
  exact ⟨fun h i hi => (hK i x y).mpr (h i hi), fun h i hi => (hK i x y).mp (h i hi)⟩

/-- Pull back the rule along the same Borel map on the maximizing class. -/
theorem rules_on_copy (hc : ∀ m, Countable (Iio (a m)))
    {K : N → Chapter1.Relation (RawSpace P)}
    (hr : Chapter1.satisfiesKernelRules S T H K)
    {j : M → N → Ordinal.{u}} (hj : ∀ m i, j m i ≤ a m)
    (hz : ∀ m i, m ∉ F i → j m i = 0)
    {g : RawSpace P → RawSpace P} (mg : Measurable g)
    (hK : ∀ i x y, K i (g x) (g y) ↔ prefixFamily P j i x y) :
    forestAdmissible a L F S T H j := by
  refine ⟨hj, hz, fun r => ?_⟩
  have ht : cuts j (T r) ≤ a := fun m => Chapter1.cut_le_height (hj m) _
  obtain ⟨p, hp⟩ := (class_maximum P L hc (cuts j (S r)) (cuts j (T r)) ht).attained
  have pull := BankSharpness.pullbackRestriction g mg
    (pullback_intersection P hj hK (S r)) (pullback_intersection P hj hK (T r)) p
  exact hp.trans (pull.trans (hr r (g p)))

/-- Compose the product of interval reductions with the common map.
The one chosen class works for every coordinate. -/
theorem copy_on_common_map (hc : ∀ m, Countable (Iio (a m)))
    {K : N → Chapter1.Relation (RawSpace P)}
    {j : M → N → Ordinal.{u}} (hj : forestAdmissible a L F S T H j)
    {g : RawSpace P → RawSpace P} (mg : Measurable g)
    (hK : ∀ i x y, K i (g x) (g y) ↔ prefixFamily P j i x y)
    (he : ∀ x y m, ActualPrefix (P m) (a m) (g x m) (g y m) ↔
      ActualPrefix (P m) (a m) (x m) (y m))
    (U : Set N) (b : M → Ordinal.{u}) (hb : ∀ m, b m ≤ forestBound a L F S T H m U) :
    CopyInClass P L (Chapter1.joint K U) a b := by
  have hd : b ≤ lengths (cuts j U) a := by
    intro m
    refine (hb m).trans ?_
    unfold forestBound
    exact Chapter1.minResidual_le (j := j m) ⟨j, hj, rfl⟩ _ _
  obtain ⟨p, r, mr, hr, hre⟩ := product_copy P L hc (cuts j U) a b le_rfl hd
  exact ⟨g p, g ∘ r, mg.comp mr, fun x =>
    (pullback_intersection P hj.1 hK U p (r x)).mp (hr x),
    fun x y m => (hre x y m).trans (he (r x) (r y) m).symm⟩

theorem prefix_permitted (hc : ∀ m, Countable (Iio (a m)))
    {j : M → N → Ordinal.{u}} (hj : forestAdmissible a L F S T H j) :
    Permitted P F S T H (prefixFamily P j) ∧ BorelFamily P (prefixFamily P j) := by
  let _ := space_borel P hc
  let _ := space_polish P hc
  have hm : BorelFamily P (prefixFamily P j) := fun i => prefix_measurable P hc (fun m => j m i)
  refine ⟨⟨⟨fun i => (hm i).analyticSet, fun i => prefix_equiv P hc (fun m => j m i), ?_⟩,
    ?_, ?_⟩, hm⟩
  · exact fun i _ _ h m => (actualPrefixChain (P m)).decreasing (hj.1 m i) le_rfl (h m)
  · intro i x y h m
    by_cases hi : m ∈ F i
    · exact (actualPrefixChain (P m)).decreasing (hj.1 m i) le_rfl (h m hi)
    · change ActualPrefix (P m) (j m i) (x m) (y m)
      rw [hj.2.1 m i hi]
      exact (actualPrefixChain (P m)).zero _ _
  · intro r p
    rw [prefix_intersection P hj.1, prefix_intersection P hj.1]
    have ht : cuts j (T r) ≤ a := fun m => Chapter1.cut_le_height (hj.1 m) _
    exact ((class_maximum P L hc _ _ ht).everyClass p).trans (hj.2.2 r)

variable [∀ r, Nonempty (Y r)]

/-- The zero array witnesses nonemptiness for the minima, including for
infinitely many coordinates and arbitrary rule sets. -/
theorem zero_array (a : M → Ordinal.{u}) (hH : ∀ r y, H r y y) :
    forestAdmissible a L F S T H (fun _ _ => 0) := by
  refine ⟨fun _ _ => zero_le, fun _ _ _ => rfl, fun r => ?_⟩
  have hz (U : Set N) : Chapter1.cut (fun _ : N => (0 : Ordinal.{u})) U = 0 :=
    Chapter1.cut_zero U
  change Chapter1.Reduces (IntervalCode L (⨆ _m : M,
    Chapter1.cut (fun _ : N => (0 : Ordinal.{u})) (T r) -
    Chapter1.cut (fun _ : N => (0 : Ordinal.{u})) (S r))).rel (H r)
  rw [hz, hz, Ordinal.sub_self, ciSup_const]
  exact trivialInterval_reduces L H hH r

theorem bound_attained (a : M → Ordinal.{u}) (hH : ∀ r y, H r y y) (m : M) (U : Set N) :
    ∃ j, forestAdmissible a L F S T H j ∧
      lengths (cuts j U) a m = forestBound a L F S T H m U := by
  have hn : ∃ v, ∃ j, forestAdmissible a L F S T H j ∧ j m = v :=
    ⟨_, _, zero_array L F S T H a hH, rfl⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, hd⟩ := Chapter1.minResidual_attained hn (a m) U
  exact ⟨j, hj, hd⟩

/-- Choose an array minimizing in just the coordinate being tested. -/
theorem forced_le_bound (hc : ∀ m, Countable (Iio (a m))) (hH : ∀ r y, H r y y)
    (U : Set N) (b : M → Ordinal.{u}) (hb : b ≤ a)
    (forced : ∀ K, Permitted P F S T H K → CopyInClass P L (Chapter1.joint K U) a b) :
    ∀ m, b m ≤ forestBound a L F S T H m U := by
  intro m
  obtain ⟨j, hj, hd⟩ := bound_attained L F S T H a hH m U
  have h := forced _ (prefix_permitted P L F S T H hc hj).1
  rw [prefix_intersection P hj.1] at h
  have hu := prefix_coordinate_upper P L hc (cuts j U) a le_rfl
  exact (copy_le_upper P L hc hb (fun _ => Ordinal.sub_le_self _ _) h hu m).trans_eq hd

/-- One Borel family for all observation sets. For each U the bounds hold
on every class and a single class admits a coordinatewise copy at the bounds. -/
theorem simultaneous_borel [Finite M] (hc : ∀ m, Countable (Iio (a m)))
    (hH : ∀ r y, H r y y)
    (hcount : ∀ m, (Chapter1.noMaxTargets T (BankSharpness.allowedLengths L (a m) H)).Countable) :
    ∃ K, Permitted P F S T H K ∧ BorelFamily P K ∧ ∀ U,
      CoordinateUpper P L (Chapter1.joint K U) a (fun m => forestBound a L F S T H m U) ∧
      CopyInClass P L (Chapter1.joint K U) a (fun m => forestBound a L F S T H m U) := by
  obtain ⟨j, hj, hd⟩ := forest_simultaneous_attainment a L F S T H hc hH hcount
  obtain ⟨hk, hm⟩ := prefix_permitted P L F S T H hc hj
  refine ⟨_, hk, hm, fun U => ?_⟩
  have e : lengths (cuts j U) a = fun m => forestBound a L F S T H m U :=
    funext (fun m => hd m U)
  rw [prefix_intersection P hj.1, ← e]
  exact ⟨prefix_coordinate_upper P L hc _ _ le_rfl, product_copy P L hc _ _ _ le_rfl le_rfl⟩

end
end InvariantsUniversality.Chapter4.Interval.ForestBounds
