import IUHaydonTail
import IUHaydonType

/-! The actual transfinite limit and the unique probability compatible
with all of the stage laws. The arbitrary-branch statement stops at
injectivity on a conull set. Metrizability of the closed support is
proved separately when the graph has constant zero as its value. -/

open Set MeasureTheory TopologicalSpace
open scoped Cardinal
namespace Haydon
noncomputable section

variable (V : Index → Node)
local instance terminalMeas : MeasurableSpace (terminal V) := borel _
local instance terminalBorel : BorelSpace (terminal V) := ⟨rfl⟩

def Marginal (μ : Measure (terminal V)) : Prop :=
  ∀ i, μ.map (atStage V i) = (V i).out.μ

variable {c : Calendar} {b : Branch}
    (st : ∀ i, Step c b i (fun a => V a.val) (V i))
    {μ ν : Measure (terminal V)} [IsProbabilityMeasure μ] [μ.Regular]
    [IsProbabilityMeasure ν] [ν.Regular]

include st in
theorem singular_no_split (hm : Marginal V μ) (hs : ν ⟂ₘ μ) :
    ∃ j : Index, ∀ᵐ x ∂ν, ∀ k, j < k →
      (V k).forget (atStage V k x) ∉ (V k).F := by
  obtain ⟨i,E,he,hz,hv⟩ := singular_at_stage (bond id V) hs
  have he0 : (V i).out.μ E = 0 := by
    rw [← hm i, Measure.map_apply (atStage V i).continuous.measurable he]
    exact hz
  obtain ⟨j,_,hj⟩ := stops V st i E he he0
  exact ⟨j, (ae_iff.mpr hv : ∀ᵐ x ∂ν, atStage V i x ∈ E).mono hj⟩

include st in
theorem singular_injective (hm : Marginal V μ) (hs : ν ⟂ₘ μ) :
    ∃ j : Index, ∃ E : Set (terminal V), MeasurableSet E ∧ ν Eᶜ = 0 ∧
      InjOn (atStage V j) E := by
  obtain ⟨j,hj⟩ := singular_no_split V st hm hs
  obtain ⟨Z,hZ,hb,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hj)
  refine ⟨j,Zᶜ,hb.compl,by rwa [compl_compl],?_⟩
  intro x hx y _ h
  apply tail_ext V st j x y h
  exact fun k hk hf => (hx (hZ fun hx' => hx' k hk hf)).elim

theorem zero_support
    (st0 : ∀ i, Step c zeroBranch i (fun a => V a.val) (V i))
    (hm : Marginal V μ) (hs : ν ⟂ₘ μ) : MetrizableSpace ν.support := by
  obtain ⟨j,hj⟩ := singular_no_split V st0 hm hs
  apply support_metrizable ν (atStage V j) (digit V) j
  · refine hj.mono fun x hx i hi => ?_
    change (V i).bit (atStage V i x) = false
    rw [(V i).bit_off _ (hx i hi), (st0 i).branch]
    rfl
  · exact fun x y h hd => tail_ext V st0 j x y h (fun k hk _ => hd k hk)

/-- This is the common conclusion for every permitted choice of the
continuous graph. The construction has no compactum premise. -/
theorem actual_limit (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (branch : Branch) :
    ∃ (clock : Calendar) (W : Index → Node),
      (∀ i, Step clock branch i (fun a => W a.val) (W i)) ∧ Coherent id W ∧
      CompactSpace (terminal W) ∧ T2Space (terminal W) ∧
      FirstCountableTopology (terminal W) ∧
      (∃ B : Set (Set (terminal W)), IsTopologicalBasis B ∧ #B ≤ 𝔠) ∧
      (∃! ρ : Measure (terminal W), IsProbabilityMeasure ρ ∧ ρ.Regular ∧
        Marginal W ρ ∧ Cantor.Atomless ρ ∧ ℵ₀ < absoluteMeasuredType ρ ∧
        ∀ η : Measure (terminal W), IsProbabilityMeasure η → η.Regular → η ⟂ₘ ρ →
          ∃ j : Index, ∃ E : Set (terminal W), MeasurableSet E ∧ η Eᶜ = 0 ∧
            InjOn (atStage W j) E) := by
  obtain ⟨clock,W,hW,hw⟩ := tower_exists branch ch
  obtain ⟨fc,weight⟩ := terminal_basis W hw
  obtain ⟨ρ,⟨hp,hr,hm⟩,hu⟩ := hW.law
  have he : Marginal W ρ := hm
  refine ⟨clock,W,hw,hW,inferInstance,inferInstance,fc,weight,ρ,
    ⟨hp,hr,he,?_,?_,?_⟩,?_⟩
  · exact Cantor.atomless_of_map ρ ((W ⊥).out.root ∘ atStage W ⊥)
      ((W ⊥).out.root.continuous.measurable.comp (atStage W ⊥).continuous.measurable)
      (by rw [← Measure.map_map (W ⊥).out.root.continuous.measurable
        (atStage W ⊥).continuous.measurable,he,(W ⊥).out.rootLaw])
  · exact terminal_type W ρ (fun i => atStage W i)
      (fun i => (atStage W i).continuous.measurable) he (earlier W)
  · intro η _ _ hs
    exact singular_injective W hw he hs
  · exact fun η h => hu η ⟨h.1,h.2.1,h.2.2.1⟩

#print axioms singular_no_split
#print axioms singular_injective
#print axioms zero_support
#print axioms actual_limit
end
end Haydon
