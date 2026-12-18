module

public import PhysicalAlloc
public import PhysicalRelabel
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}

abbrev OpenSlots (k : Profile n) := Σ i : Fin n, Fin (k i)

theorem allocation_feasible {q k : Profile n} (a : Allocations q k) (i : Fin n) :
    k i ≤ 2*q i := by
  rw [← pattern_count_of_allocation a i]
  simpa [usesLeft] using card_filter_le (univ : Finset (Fin (2*q i))) (fun j => asPattern a ⟨i,j⟩ = true)

def pointSplit {m k : ℕ} (s : Finset (Fin m)) (h : s.card = k) :
    Fin k ⊕ Fin (m-k) ≃ Fin m := by
  classical
  have hs : (univ \ s).card = m-k := by
    rw [Finset.card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,h]
  let r : (univ \ s : Finset (Fin m)) ≃ {i : Fin m // i ∉ s} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  exact (Equiv.sumCongr (s.equivFinOfCardEq h).symm (((univ \ s : Finset (Fin m)).equivFinOfCardEq hs).symm.trans r)).trans
    (Equiv.sumCompl fun i : Fin m => i ∈ s)

theorem pointSplit_inl {m k : ℕ} (s : Finset (Fin m)) (h : s.card = k) (j : Fin k) :
    pointSplit s h (Sum.inl j) ∈ s :=
  ((s.equivFinOfCardEq h).symm j).property

theorem pointSplit_inr {m k : ℕ} (s : Finset (Fin m)) (h : s.card = k) (j : Fin (m-k)) :
    pointSplit s h (Sum.inr j) ∉ s := by
  classical
  have hh : (univ \ s).card = m-k := by
    rw [Finset.card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,h]
  exact ((mem_sdiff.mp (((univ \ s : Finset (Fin m)).equivFinOfCardEq hh).symm j).property).2)

def siteSplit {q k : Profile n} (a : Allocations q k) (i : Fin n) :
    Fin (k i) ⊕ Fin (2*q i-k i) ≃ Fin (2*q i) :=
  pointSplit (a i).val (mem_powersetCard.mp (a i).property).2

def slotSplit {q k : Profile n} (a : Allocations q k) :
    OpenSlots k ⊕ OpenSlots (fun i => 2*q i-k i) ≃ Slots q :=
  (Equiv.sigmaSumDistrib (fun i => Fin (k i)) (fun i => Fin (2*q i-k i))).symm.trans
    (Equiv.sigmaCongrRight (siteSplit a))

theorem slotSplit_labels {q k : Profile n} (a : Allocations q k) :
    (fun j : Slots q => j.1) ∘ slotSplit a =
      Sum.elim (fun j : OpenSlots k => j.1) (fun j : OpenSlots (fun i => 2*q i-k i) => j.1) := by
  funext j
  cases j <;> rfl

theorem slotSplit_left {q k : Profile n} (a : Allocations q k) (j : OpenSlots k) :
    asPattern a (slotSplit a (Sum.inl j)) = true := by
  change decide (siteSplit a j.1 (Sum.inl j.2) ∈ (a j.1).val) = true
  apply decide_eq_true
  exact pointSplit_inl (a j.1).val (mem_powersetCard.mp (a j.1).property).2 j.2

theorem slotSplit_right {q k : Profile n} (a : Allocations q k)
    (j : OpenSlots (fun i => 2*q i-k i)) :
    asPattern a (slotSplit a (Sum.inr j)) = false := by
  change decide (siteSplit a j.1 (Sum.inr j.2) ∈ (a j.1).val) = false
  apply decide_eq_false
  exact pointSplit_inr (a j.1).val (mem_powersetCard.mp (a j.1).property).2 j.2

/-- The original count-profile closed clock cell is exactly the image of the canonical
    open-clock product under its site-preserving relabelling. -/
theorem siteSplit_measure {q k : Profile n} (a : Allocations q k) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Slots q => ℝ) (slotSplit a))
      (cutRect (ι:=OpenSlots k) (κ:=OpenSlots (fun i => 2*q i-k i)) L R)
      ((Latest.rect (Slots q) (L+R)).restrict (closedPatternBox L R (asPattern a))) := by
  let μ (j : Slots q) : Measure ℝ := volume.restrict (closedWindow L R (asPattern a j))
  haveI (j : Slots q) : IsFiniteMeasure (μ j) := by
    dsimp only [μ,closedWindow]
    split <;> infer_instance
  have h₁ : cutRect (ι:=OpenSlots k) (κ:=OpenSlots (fun i => 2*q i-k i)) L R =
      Measure.pi (fun j => μ (slotSplit a j)) := by
    unfold cutRect
    congr 1
    funext j
    cases j with
    | inl j => simp [μ,closedWindow,cutIntervals,slotSplit_left]
    | inr j => simp [μ,closedWindow,cutIntervals,slotSplit_right]
  have h₂ : (Latest.rect (Slots q) (L+R)).restrict (closedPatternBox L R (asPattern a)) = Measure.pi μ := by
    unfold Latest.rect Latest.timeLaw closedPatternBox
    rw [Measure.restrict_pi_pi]
    have hu (j : Slots q) : closedWindow L R (asPattern a j) ⊆ Set.Icc 0 (L+R) := by
      unfold closedWindow
      split <;> intro t ht
      · exact ⟨ht.1,by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1],ht.2⟩
    congr 1
    funext j
    rw [Measure.restrict_restrict (by unfold closedWindow; split <;> exact measurableSet_Icc),
      Set.inter_eq_left.mpr (hu j)]
  rw [h₁,h₂]
  exact rectangular_relabel (slotSplit a) μ

#print axioms slotSplit_labels
#print axioms slotSplit_left
#print axioms slotSplit_right
#print axioms siteSplit_measure
end Paper3.PhysicalGlue

