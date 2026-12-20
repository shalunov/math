module
public import SKColdCurrentPartition
public import SKColdCurrentGKS
public import Mathlib.Data.ENNReal.BigOperators

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

def capBox (E : Type) [Fintype E] (M : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun _ => Finset.range M

theorem mem_capBox {m : E → ℕ} {M : ℕ} : m∈capBox E M ↔ ∀ e, m e<M := by
  simp [capBox]

def capBoxEquiv (E : Type) [Fintype E] (M : ℕ) : (E → Fin M) ≃ capBox E M :=
  { toFun := fun f => ⟨fun e => (f e).val, mem_capBox.mpr (fun e => (f e).isLt)⟩
    invFun := fun f e => ⟨f.val e, mem_capBox.mp f.property e⟩
    left_inv := fun _ => funext fun _ => Fin.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

theorem capBox_cofinal (E : Type) [Fintype E] :
    Tendsto (capBox E) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  apply (s.eventually_all).mpr
  intro f hf
  exact (Filter.eventually_all.mpr (fun e : E => eventually_gt_atTop (f e))).mono
    fun _ h => mem_capBox.mpr h

def singleWeightR (src dst : E → V) (J : E → ℝ) (A : V → Parity) (m : E → ℕ) : ℝ :=
  if parity src dst (fun e => (m e : Parity))=A then currentW J m else 0

theorem singleWeight_nonneg (src dst : E → V) {J : E → ℝ} (hJ : ∀ e, 0≤J e)
    (A : V → Parity) (m : E → ℕ) :
    0≤singleWeightR src dst J A m := by
  unfold singleWeightR
  split
  · unfold currentW
    exact Finset.prod_nonneg fun e _ => div_nonneg (pow_nonneg (hJ e) _) (by positivity)
  · exact le_rfl

theorem currentCapSum_box (src dst : E → V) (J : E → ℝ) (A : V → Parity) (M : ℕ) :
    currentCapSum src dst J A M = ∑ m∈capBox E M, singleWeightR src dst J A m := by
  rw [←Finset.sum_finset_coe]
  exact Fintype.sum_equiv (capBoxEquiv E M) _ _ (fun _ => rfl)

def singleSectorWeight (src dst : E → V) (J : E → ℝ) (A : V → Parity) : ℝ≥0∞ :=
  ∑' m : E → ℕ, ENNReal.ofReal (singleWeightR src dst J A m)

/-- Exact identification of the normalized genuine original spin partition
with the unrestricted nonnegative sum over all single-current multiplicities. -/
theorem singleSector_eq_spinPartition (src dst : E → V) {J : E → ℝ} (hJ : ∀ e, 0≤J e)
    (A : V → Parity) :
    singleSectorWeight src dst J A =
      ENNReal.ofReal (spinPartition (bondAction src dst J) A / Fintype.card (V → Parity)) := by
  have hc : (Fintype.card (V → Parity):ℝ)≠0 := by positivity
  have hl : Tendsto (fun M => currentCapSum src dst J A M) atTop
      (𝓝 (spinPartition (bondAction src dst J) A / Fintype.card (V → Parity))) := by
    apply ((physicalCurrentCap_limit src dst J A).div_const (Fintype.card (V → Parity) : ℝ)).congr
    intro M
    exact mul_div_cancel_left₀ _ hc
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hl
  have hs : HasSum (fun m : E → ℕ => ENNReal.ofReal (singleWeightR src dst J A m))
      (singleSectorWeight src dst J A) := ENNReal.summable.hasSum
  have hb := hs.comp (capBox_cofinal E)
  apply tendsto_nhds_unique _ h1
  apply hb.congr
  intro M
  change (∑ i∈capBox E M, ENNReal.ofReal (singleWeightR src dst J A i)) =
    ENNReal.ofReal (currentCapSum src dst J A M)
  rw [currentCapSum_box,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    singleWeight_nonneg src dst hJ A i)]

end SKCold.Current
end

#print axioms SKCold.Current.singleSector_eq_spinPartition
