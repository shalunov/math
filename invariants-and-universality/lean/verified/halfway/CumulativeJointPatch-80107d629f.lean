module
public import CumulativePhysicalAllocation
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {Y : Type*} [MeasurableSpace Y] {I J : Type u}

abbrev tailField (μ : Measure Y) (A : J→Set Y) (τ : J→Cardinal.{u})
    (F : ℕ→Set Y) (κ : Cardinal.{u}) (x : Y) : Cardinal.{u} :=
  slotField μ (fun j : CumulativeSlot τ κ=>A j.1) F x

theorem cumulative_stable_joint_patch_inequality (μ : Measure Y) (D : I→Set Y)
    (σ : I→Cardinal.{u}) (A : J→Set Y) (τ : J→Cardinal.{u}) (F G : ℕ→Set Y)
    (dF : Pairwise (Disjoint on F)) (dG : Pairwise (Disjoint on G))
    (stF : ∀ n,StableAllTailCounts μ D σ (F n)) (stG : ∀ n,StableAllTailCounts μ A τ (G n))
    (h : ∀ κ,∀ᵐ x∂μ,tailField μ D σ F κ x≤tailField μ A τ G κ x)
    {n m : ℕ} {E : Set Y} (hE : E⊆F n∩G m) (mE : MeasurableSet E) (pE : μ E≠0) :
    ∀ κ,cumulativeCount μ D σ E κ≤cumulativeCount μ A τ E κ := by
  intro κ
  rw [show cumulativeCount μ D σ E κ=cumulativeCount μ D σ (F n) κ from
        stF n κ E (hE.trans inter_subset_left) mE pE,
    show cumulativeCount μ A τ E κ=cumulativeCount μ A τ (G m) κ from
        stG m κ E (hE.trans inter_subset_right) mE pE]
  by_contra hn
  apply pE
  apply measure_mono_null (t := {x | ¬tailField μ D σ F κ x≤tailField μ A τ G κ x}) _ (ae_iff.1 (h κ))
  intro x hx
  have hfx := slotField_eq_of_mem μ (fun j : CumulativeSlot σ κ=>D j.1) F dF (hE hx).1
  have hgx := slotField_eq_of_mem μ (fun j : CumulativeSlot τ κ=>A j.1) G dG (hE hx).2
  intro hh
  change slotField μ (fun j : CumulativeSlot σ κ=>D j.1) F x≤
    slotField μ (fun j : CumulativeSlot τ κ=>A j.1) G x at hh
  rw [hfx,hgx] at hh
  exact hn hh

theorem activeCumulativeSlots_eq (μ : Measure Y) (D : I→Set Y) (σ : I→Cardinal.{u})
    (E : Set Y) (κ : Cardinal.{u}) :
    #(CumulativeSlot (fun i : positiveSlots μ D E=>σ i.1) κ)=cumulativeCount μ D σ E κ := by
  unfold cumulativeCount patchCount
  let e : CumulativeSlot (fun i : positiveSlots μ D E=>σ i.1) κ ≃
      positiveSlots μ (fun i : CumulativeSlot σ κ=>D i.1) E :=
    ⟨fun i=>⟨⟨i.1.1,i.2⟩,i.1.2⟩,fun i=>⟨⟨i.1.1,i.2⟩,i.1.2⟩,fun _=>rfl,fun _=>rfl⟩
  exact Cardinal.mk_congr e

/-- The original a.e. hypothesis is separate for each cardinal threshold.
On any nonnull common patch it suffices, without uncountable conull intersections,
to assign every positive source row to real disjoint eligible target cuts. -/
theorem cumulative_comparison_places_on_common_patch (μ : Measure Y) [IsFiniteMeasure μ]
    (D : I→Set Y) (mD : ∀ i,MeasurableSet (D i)) (σ : I→Cardinal.{u})
    (A : J→Set Y) (mA : ∀ j,MeasurableSet (A j)) (τ : J→Cardinal.{u})
    (F G : ℕ→Set Y) (dF : Pairwise (Disjoint on F)) (dG : Pairwise (Disjoint on G))
    (stF : ∀ n,StableAllTailCounts μ D σ (F n)) (stG : ∀ n,StableAllTailCounts μ A τ (G n))
    (h : ∀ κ,∀ᵐ x∂μ,tailField μ D σ F κ x≤tailField μ A τ G κ x)
    {n m : ℕ} {E : Set Y} (hE : E⊆F n∩G m) (mE : MeasurableSet E) (pE : μ E≠0) :
    ∃ r : ∀ i : positiveSlots μ D E,SlotRow μ A (E∩D i.1),
      (∀ i j,((r i).cell j).Nonempty→σ i.1≤τ j) ∧
      Pairwise (fun i j=>∀ t,Disjoint ((r i).cell t) ((r j).cell t)) := by
  have hcounts := cumulative_stable_joint_patch_inequality μ D σ A τ F G dF dG stF stG h hE mE pE
  apply allocate_all_eligible_slots μ A mA τ (fun i : positiveSlots μ D E=>E∩D i.1)
    (fun i=>mE.inter (mD i.1)) (fun i=>σ i.1) E (fun _=>inter_subset_left)
    ((stG m).restrict (hE.trans inter_subset_right) mE)
  intro κ
  exact (activeCumulativeSlots_eq μ D σ E κ).le.trans (hcounts κ)

#print axioms cumulative_stable_joint_patch_inequality
#print axioms cumulative_comparison_places_on_common_patch
end
end InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
