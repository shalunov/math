module

public import SKFockGroundExistence
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace SKFock

open Filter
open scoped Topology BigOperators

universe u
variable {I : Type u}

abbrev GroundLabels (E : I → ℝ) (i₀ : I) := {i : I // E i = E i₀}

noncomputable def groundMultiplicity (E : I → ℝ) (i₀ : I) : ℝ :=
  (Nat.card (GroundLabels E i₀) : ℝ)

noncomputable def groundFlag (E : I → ℝ) (i₀ i : I) : ℝ :=
  if E i=E i₀ then 1 else 0

noncomputable def shiftedBoltzmann (E : I → ℝ) (i₀ : I) (β : ℝ) (i : I) : ℝ :=
  Real.exp (-β*(E i-E i₀))

noncomputable def shiftedPartition (E : I → ℝ) (i₀ : I) (β : ℝ) : ℝ :=
  ∑' i, shiftedBoltzmann E i₀ β i

theorem shiftedBoltzmann_factor (E : I → ℝ) (i₀ : I) (β : ℝ) (i : I) :
    Real.exp (-β*E i) = Real.exp (-β*E i₀)*shiftedBoltzmann E i₀ β i := by
  unfold shiftedBoltzmann
  rw [← Real.exp_add]
  congr 1
  ring

theorem shiftedPartition_factor (E : I → ℝ) (i₀ : I) (β : ℝ) :
    fockPartition β E = Real.exp (-β*E i₀)*shiftedPartition E i₀ β := by
  unfold fockPartition shiftedPartition
  rw [← tsum_mul_left]
  exact tsum_congr (shiftedBoltzmann_factor E i₀ β)

theorem shiftedBoltzmann_summable (E : I → ℝ) (i₀ : I) (β : ℝ)
    (hs : Summable (fun i => Real.exp (-β*E i))) :
    Summable (shiftedBoltzmann E i₀ β) := by
  refine (hs.div_const (Real.exp (-β*E i₀))).congr fun i => ?_
  rw [shiftedBoltzmann_factor E i₀ β i]
  field_simp [Real.exp_ne_zero]

theorem groundLabels_finite (E : I → ℝ) (i₀ : I)
    (h : Summable (fun i => Real.exp (-E i))) : Finite (GroundLabels E i₀) := by
  have hs := finite_energy_sublevel_from_gibbs E h (E i₀)
  exact (hs.subset (show {i | E i=E i₀} ⊆ {i | E i≤E i₀} from fun i hi =>
    (show E i=E i₀ from hi).le)).to_subtype

theorem groundMultiplicity_pos (E : I → ℝ) (i₀ : I) [Finite (GroundLabels E i₀)] :
    0 < groundMultiplicity E i₀ := by
  let : Nonempty (GroundLabels E i₀) := ⟨⟨i₀,rfl⟩⟩
  unfold groundMultiplicity
  exact_mod_cast Nat.card_pos (α := GroundLabels E i₀)

theorem groundFlag_tsum (E : I → ℝ) (i₀ : I) [Finite (GroundLabels E i₀)] :
    (∑' i, groundFlag E i₀ i)=groundMultiplicity E i₀ := by
  classical
  let := Fintype.ofFinite (GroundLabels E i₀)
  have hr := tsum_subtype ({i | E i = E i₀} : Set I) (fun _ => (1:ℝ))
  change (∑' i : GroundLabels E i₀,(1:ℝ)) =
    ∑' i, ({i | E i=E i₀} : Set I).indicator (fun _ => (1:ℝ)) i at hr
  unfold groundMultiplicity
  rw [show groundFlag E i₀ = ({i | E i=E i₀} : Set I).indicator (fun _ => (1:ℝ)) from
    funext fun i => by simp [groundFlag,Set.indicator_apply]]
  rw [← hr,tsum_fintype,Nat.card_eq_fintype_card]
  simp

theorem shiftedBoltzmann_tendsto_groundFlag (E : I → ℝ) (i₀ i : I)
    (hmin : ∀ j, E i₀ ≤ E j) :
    Tendsto (fun β => shiftedBoltzmann E i₀ β i) atTop (𝓝 (groundFlag E i₀ i)) := by
  by_cases h : E i=E i₀
  · simp [shiftedBoltzmann,groundFlag,h]
  · have hp : 0 < E i-E i₀ := sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm h))
    have hu : Tendsto (fun β : ℝ => β*(E i-E i₀)) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hp).mpr tendsto_id
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    simpa only [Function.comp_def,shiftedBoltzmann,groundFlag,if_neg h,neg_mul] using ht

theorem shiftedBoltzmann_nonneg (E : I → ℝ) (i₀ : I) (β : ℝ) (i : I) :
    0 ≤ shiftedBoltzmann E i₀ β i := Real.exp_nonneg _

theorem shiftedBoltzmann_anti (E : I → ℝ) (i₀ i : I) (hmin : ∀ j, E i₀≤E j)
    {β β' : ℝ} (h : β≤β') :
    shiftedBoltzmann E i₀ β' i≤shiftedBoltzmann E i₀ β i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr (hmin i)))

theorem shiftedPartition_tendsto_groundMultiplicity (E : I → ℝ) (i₀ : I)
    (hmin : ∀ j, E i₀≤E j) (hGibbs : Summable (fun i => Real.exp (-E i))) :
    Tendsto (shiftedPartition E i₀) atTop (𝓝 (groundMultiplicity E i₀)) := by
  have := groundLabels_finite E i₀ hGibbs
  have hs : Summable (shiftedBoltzmann E i₀ 1) :=
    shiftedBoltzmann_summable E i₀ 1 (by simpa only [neg_one_mul] using hGibbs)
  have ht := tendsto_tsum_of_dominated_convergence hs
    (shiftedBoltzmann_tendsto_groundFlag E i₀ · hmin)
    ((eventually_ge_atTop (1:ℝ)).mono fun β hβ i => by
      rw [Real.norm_of_nonneg (shiftedBoltzmann_nonneg E i₀ β i)]
      exact shiftedBoltzmann_anti E i₀ i hmin hβ)
  change Tendsto (shiftedPartition E i₀) atTop (𝓝 (∑' i, groundFlag E i₀ i)) at ht
  rwa [groundFlag_tsum] at ht

end SKFock

#print axioms SKFock.shiftedPartition_tendsto_groundMultiplicity
