module
public import SKEndpointTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {Γ β : ℝ} (x y : Cube n)

variable {S T : Finset ℝ} {F G : (ℝ → Cube n) → ℝ}
variable (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β)

theorem endpoint_constant (ν : Measure (History n)) (β : ℝ) :
    endpointMoment x y β ν 1 1 = ν.real (pinned x y β) := by
  simp [endpointMoment,pairValue]

theorem endpoint_first (ν : Measure (History n)) (β : ℝ) (F : (ℝ → Cube n) → ℝ) :
    endpointMoment x y β ν F 1 = ∫ p in pinned x y β, F (spinPath p) ∂ν := by
  simp [endpointMoment,pairValue]

include hg hb

theorem endpoint_reverse (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) (ht : ∀ t ∈ T, t ∈ Icc 0 (β/2))
    (hf : DependsAt S F) (hk : DependsAt T G) :
    endpointMoment x y β (gibbsLoops d Γ β) F G =
    endpointMoment x y β (gibbsLoops d Γ β) G F := by
  have e := congrArg (star : ℂ → ℂ) (endpoint_entry x y d hg hb hs ht hf hk)
  rw [star_div₀,star_mul,star_star,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_ofReal] at e
  exact Complex.ofReal_injective (e.trans (endpoint_entry x y d hg hb ht hs hk hf).symm)

theorem endpoint_product (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) (ht : ∀ t ∈ T, t ∈ Icc 0 (β/2))
    (hf : DependsAt S F) (hk : DependsAt T G) :
    let ν := gibbsLoops d Γ β
    (∫ p in pinned x y β, F (spinPath p)*G (fun t => spinPath p (β-t)) ∂ν) *
      ν.real (pinned x y β) =
    (∫ p in pinned x y β, F (spinPath p) ∂ν) * (∫ p in pinned x y β, G (spinPath p) ∂ν) := by
  have e : DependsAt (∅ : Finset ℝ) (1 : (ℝ → Cube n) → ℝ) := fun _ _ _ => rfl
  have a : ∀ t ∈ (∅ : Finset ℝ), t ∈ Icc 0 (β/2) := by simp
  change endpointMoment x y β (gibbsLoops d Γ β) F G * _ = _
  rw [← endpoint_constant,← endpoint_first,← endpoint_first,
    endpoint_reverse x y d hg hb ht a hk e]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,endpoint_entry x y d hg hb hs ht hf hk,
    endpoint_entry x y d hg hb a a e e,endpoint_entry x y d hg hb hs a hf e,
    endpoint_entry x y d hg hb a ht e hk]
  ring

theorem endpoint_conditional (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) (ht : ∀ t ∈ T, t ∈ Icc 0 (β/2))
    (hf : DependsAt S F) (hk : DependsAt T G)
    (hp : 0 < (gibbsLoops d Γ β).real (pinned x y β)) :
    let ν := gibbsLoops d Γ β
    let p₀ := ν.real (pinned x y β)
    (∫ p in pinned x y β, F (spinPath p)*G (fun t => spinPath p (β-t)) ∂ν) / p₀ =
    ((∫ p in pinned x y β, F (spinPath p) ∂ν) / p₀) *
      ((∫ p in pinned x y β, G (spinPath p) ∂ν) / p₀) := by
  dsimp only
  rw [div_mul_div_comm,← endpoint_product x y d hg hb hs ht hf hk]
  field_simp

theorem endpoint_square (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) (hf : DependsAt S F)
    (hp : 0 < (gibbsLoops d Γ β).real (pinned x y β)) :
    let ν := gibbsLoops d Γ β
    let p₀ := ν.real (pinned x y β)
    (∫ p in pinned x y β, F (spinPath p)*F (fun t => spinPath p (β-t)) ∂ν) / p₀ =
    ((∫ p in pinned x y β, F (spinPath p) ∂ν) / p₀)^2 := by
  dsimp only
  rw [sq]
  exact endpoint_conditional x y d hg hb hs hs hf hf hp

-- REPORTS
end SK
end
end
#check SK.endpoint_constant
#print axioms SK.endpoint_constant
#check SK.endpoint_first
#print axioms SK.endpoint_first
#check SK.endpoint_reverse
#print axioms SK.endpoint_reverse
#check SK.endpoint_product
#print axioms SK.endpoint_product
#check SK.endpoint_conditional
#print axioms SK.endpoint_conditional
#check SK.endpoint_square
#print axioms SK.endpoint_square
