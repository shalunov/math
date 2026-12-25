module

public import IU1183Zero

@[expose] public section

open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
open InvariantsAndUniversality.MeasureExtensions

set_option maxHeartbeats 900000
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section Reindex
variable {I J : Type*} {A : I → Set X} {B : J → Set X}
  (D : RectangularMarkedMatrix μ A B)

/-- In type zero each coordinate is already a measure on the base. -/
private def flatPush (v : I → Measure X) (j : J) :=
  Measure.sum fun i => (v i).restrict (D.cell i j)

private theorem flatRow (mA : ∀ i, MeasurableSet (A i)) (i : I)
    {α : Measure X} (ha : α ≪ μ.restrict (A i)) :
    Measure.sum (fun j => α.restrict (D.cell i j)) = α := by
  apply sum_restrictions_of_countable_used α (D.cell i) (D.cell_measurable i)
    (D.row_disjoint i) (D.row_countable i)
  apply ha
  rw [Measure.restrict_apply' (mA i), inter_comm]
  exact D.row_full i

private theorem flatRecover (mA : ∀ i, MeasurableSet (A i)) (v : I → Measure X)
    (hv : ∀ i, v i ≪ μ.restrict (A i)) : flatPush D.rev (flatPush D v) = v := by
  funext i
  change Measure.sum (fun j => (flatPush D v j).restrict (D.cell i j)) = v i
  have h (j : J) : (flatPush D v j).restrict (D.cell i j) = (v i).restrict (D.cell i j) :=
    restr_sum_inter_unique (fun k => D.cell k j) (fun k => D.cell_measurable k j)
      (D.col_disjoint j) v i
  simp only [h]
  exact flatRow D mA i (hv i)

private theorem flatMark (mA : ∀ i, MeasurableSet (A i)) (v : I → Measure X)
    (hv : ∀ i, v i ≪ μ.restrict (A i)) : Measure.sum (flatPush D v) = Measure.sum v := by
  unfold flatPush
  rw [Measure.sum_comm]
  exact congrArg Measure.sum (funext fun i => flatRow D mA i (hv i))

private def flatMap (mA : ∀ i, MeasurableSet (A i))
    (v : CoordinatePositiveL1 (fun i => μ.restrict (A i))) :
    CoordinatePositiveL1 (fun j => μ.restrict (B j)) := by
  refine ⟨flatPush D v.1, ?_, ?_⟩
  · intro j
    apply Measure.absolutelyContinuous_sum_left
    intro i
    have hv : v.1 i ≪ μ := (v.2.1 i).trans Measure.absolutelyContinuous_restrict
    exact (hv.restrict (D.cell i j)).trans
      (Measure.restrict_mono_set μ ((D.cell_subset i j).trans inter_subset_right)).absolutelyContinuous
  · rw [← Measure.sum_apply _ MeasurableSet.univ, flatMark D mA v.1 v.2.1,
      Measure.sum_apply _ MeasurableSet.univ]
    exact v.2.2

private theorem flatSingular (v w : I → Measure X)
    (hv : ∀ i, (v i).MutuallySingular (w i)) (j : J) :
    (flatPush D v j).MutuallySingular (flatPush D w j) :=
  sum_restricted_pairs_singular (fun i => D.cell i j) (fun i => D.cell_measurable i j)
    (D.col_disjoint j) (D.col_countable j) v w hv

private def flatReindex (mA : ∀ i, MeasurableSet (A i)) (mB : ∀ j, MeasurableSet (B j)) :
    MarkedCoordinateReindex (fun i => μ.restrict (A i)) (fun j => μ.restrict (B j))
      (fun _ => id) (fun _ => id) := by
  let e : CoordinatePositiveL1 (fun i => μ.restrict (A i)) ≃
      CoordinatePositiveL1 (fun j => μ.restrict (B j)) :=
    ⟨flatMap D mA, flatMap D.rev mB,
      fun v => Subtype.ext (flatRecover D mA v.1 v.2.1),
      fun w => Subtype.ext (flatRecover D.rev mB w.1 w.2.1)⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro v w z hz
    change flatPush D z.1 = flatPush D v.1 + flatPush D w.1
    funext j
    simp only [hz, flatPush, Pi.add_apply, Measure.restrict_add, Measure.sum_add_sum]
  · intro c v w hw
    change flatPush D w.1 = c • flatPush D v.1
    funext j
    refine Measure.ext fun E hE => ?_
    simp only [hw, flatPush, Pi.smul_apply, Measure.restrict_smul,
      Measure.sum_apply _ hE, Measure.smul_apply]
    exact ENNReal.tsum_mul_left (a := (c : ℝ≥0∞))
      (f := fun i => ((v.1 i).restrict (D.cell i j)) E)
  · intro v
    simp only [Measure.map_id]
    exact flatMark D mA v.1 v.2.1
  · intro v w
    refine ⟨flatSingular D v.1 w.1, fun h i => ?_⟩
    have hs := flatSingular D.rev (flatPush D v.1) (flatPush D w.1) h i
    rwa [flatRecover D mA v.1 v.2.1, flatRecover D mA w.1 w.2.1] at hs
end Reindex

variable {S : Type u} {Y : Type*} [MeasurableSpace S]
  {P : Y → Measure S} {p : S → X}
  [Nonempty Y]

/-- The exact type-zero component in the printed local multiplicity theorem.
Each label is a single copy of its stratum on the original base, with identity mark. -/
theorem typeZero_chart [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure μ]
    (hp : Measurable p) (hP : ∀ i, (P i).map p = μ) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      Nonempty (MarkedPositiveCoordinates (typeZeroRows P p)
        (fun j : CanonicalCardinalSlot.{u} => μ.restrict {x | b x = j.1}) p (fun _ => id)) := by
  classical
  obtain ⟨G,hG⟩ := actual_original_fibre_bank p hp μ P hP
  obtain ⟨D⟩ := original_bank_has_fibre_deck G
  let J := {j : G.slots // G.type j = 0}
  let A (j : J) := G.domain j.1
  have mA (j : J) : MeasurableSet (A j) := G.measurable_domain j.1
  obtain ⟨F,mF,_,dj,co,st⟩ := stable_count_partition μ A univ MeasurableSet.univ
  have full : μ (⋃ n, F n)ᶜ = 0 := by simpa only [compl_eq_univ_sdiff] using co
  let b := slotField μ A F
  have cert := original_intrinsic_field_of_partition P G D hG (fun a => a = 0) F mF dj full st
  have hb : PrintedLocalCardinalField p μ (typeZeroRows P p) b :=
    mkPrintedLocalCardinalField _ _ cert.1 cert.2.1 cert.2.2.1 cert.2.2.2.1
  refine ⟨b, hb, ?_⟩
  let B (k : CanonicalCardinalSlot.{u}) := {x | b x = k.1}
  have mB (k : CanonicalCardinalSlot.{u}) : MeasurableSet (B k) :=
    hb.measurable (t := {k.1}) trivial
  obtain ⟨M⟩ := canonical_full_rectangular_matrix μ A mA F mF dj full st
  let r (j : J) := G.row j.1
  let ν (j : J) := μ.restrict (A j)
  let : ∀ j, IsFiniteMeasure (r j) := fun j => G.finite j.1
  have ht (j : J) : EventTrace p (r j) := by
    have h := G.homogeneous j.1
    rw [j.2] at h
    exact (typeZero_iff_trace.mp h).2
  let C : ActualPrincipalChartBank r ν p (fun _ => id) :=
    ⟨fun _ _ h => G.disjoint (fun e => h (Subtype.ext e)), fun _ => p, fun _ => hp, ht,
      fun j => G.marked j.1, hp, fun _ => measurable_id, fun _ => rfl⟩
  obtain ⟨L,_⟩ := actual_principal_marked_coordinates r ν p (fun _ => id) C
  have tail (w : Measure S) (_ : IsFiniteMeasure w) :
      CountablyGeneratedAC (typeZeroRows P p) w ↔ CountablyGeneratedAC r w :=
    (intrinsicTypeBand_eq_selected_original_bank P G hG (fun a => a = 0) w).symm
  let L' := MarkedPositiveCoordinates_change_source (typeZeroRows P p) r tail ν (fun _ => id) L
  exact ⟨(flatReindex M.rev mA mB).after L' (fun _ => measurable_id)⟩

#print axioms typeZero_chart
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
