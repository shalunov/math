module
public import EACTightDifferentialControl2A
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Theorem 2A. Testing a differential relation on pointwise derivations

If the tested entries are algebraic over the mixed field, every derivation
over the sampled algebraic numbers agrees on them with a finite linear
combination of pointwise derivations. We only require agreement on the
specified entries, even when the field extension has infinite rank.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ : Type} {U : Ultrafilter ι}

abbrev liftSpan (U : Ultrafilter ι) :=
  Submodule.span (Ultra U) (range (liftDeriv U))

def coordDeriv (D : sampleD U) (f : Ultra U →ₗ[ℂ] ℂ) : Derivation ℚ ℂ ℂ :=
  let g : ℂ →+ ℂ := f.toAddMonoidHom.comp
    (D.toLinearMap.toAddMonoidHom.comp (algebraMap ℂ (Ultra U)).toAddMonoidHom)
  Derivation.mk' g.toRatLinearMap fun a b => by
    change f (D (algebraMap ℂ (Ultra U) (a*b))) =
      a • f (D (algebraMap ℂ (Ultra U) b)) + b • f (D (algebraMap ℂ (Ultra U) a))
    rw [map_mul,Derivation.leibniz,map_add,← map_smul f a,← map_smul f b]
    rfl

theorem coordDeriv_apply (D : sampleD U) (f : Ultra U →ₗ[ℂ] ℂ) (c : ℂ) :
    coordDeriv D f c = f (D (algebraMap ℂ (Ultra U) c)) := rfl

theorem sum_deriv_apply {K F : Type} [Field K] [Field F] [Algebra F K]
    (s : Finset κ) (f : κ → Derivation F K K) (x : K) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, (f j) x := by
  change ((↑(∑ j ∈ s, f j) : K →ₗ[F] K) x) = _
  rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
  rfl

theorem approximate_constants (δ : sampleD U) (S : Finset ℂ) :
    ∃ D ∈ liftSpan U, ∀ c ∈ S, D (algebraMap ℂ (Ultra U) c) =
      δ (algebraMap ℂ (Ultra U) c) := by
  classical
  let b := Module.Free.chooseBasis ℂ (Ultra U)
  let y (c : ℂ) := δ (algebraMap ℂ (Ultra U) c)
  let T := S.biUnion fun c => (b.repr (y c)).support
  let d (i : Module.Free.ChooseBasisIndex ℂ (Ultra U)) :=
    liftDeriv U (coordDeriv δ (b.coord i))
  refine ⟨∑ i ∈ T, b i • d i,Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩),?_⟩
  intro c hc
  have sub : (b.repr (y c)).support ⊆ T := fun j hj =>
    Finset.mem_biUnion.mpr ⟨c,hc,hj⟩
  have he := b.linearCombination_repr (y c)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ sub _
    (fun i _ => zero_smul ℂ (b i))] at he
  rw [sum_deriv_apply]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans he
  dsimp only [d]
  rw [Derivation.smul_apply,liftDeriv_constant,coordDeriv_apply,Module.Basis.coord_apply,
    smul_eq_mul,mul_comm]
  rfl

theorem approximate_samples [Fintype κ] (δ : sampleD U) {x : κ → Ultra U}
    (hx : ∀ i, ControlsD U (x i)) :
    ∃ D ∈ liftSpan U, ∀ i, D (x i) = δ (x i) := by
  obtain ⟨S,hS⟩ := ControlsD.family hx
  obtain ⟨D,hD,he⟩ := approximate_constants δ S
  have h := hS (D-δ) fun c hc => by rw [Derivation.sub_apply,he c hc,sub_self]
  exact ⟨D,hD,fun i => sub_eq_zero.mp (h i)⟩

theorem transfer_relation [Fintype κ] {x : κ → Ultra U} (hx : ∀ i, ControlsD U (x i))
    (c : κ → Ultra U)
    (h : ∀ D : Derivation ℚ ℂ ℂ, ∑ i, c i * liftDeriv U D (x i) = 0)
    (δ : sampleD U) : ∑ i, c i * δ (x i) = 0 := by
  obtain ⟨D,hD,he⟩ := approximate_samples δ hx
  rw [← Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (he i))]
  clear he
  induction hD using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨d,rfl⟩ := hd
    exact h d
  | zero => simp
  | add d e _ _ hd he =>
    simp only [Derivation.add_apply,mul_add,Finset.sum_add_distrib,hd,he,add_zero]
  | smul a d _ hd =>
    rw [← mul_zero a,← hd,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Derivation.smul_apply,smul_eq_mul,mul_left_comm]

theorem transfer_log_relation [Fintype κ] {x : κ → Ultra U}
    (hx : ∀ i, ControlsD U (x i)) (c : κ → algSamples U)
    (h : ∀ D : Derivation ℚ ℂ ℂ, ∑ i, c i • (liftDeriv U D (x i) / x i) = 0)
    (δ : sampleD U) : ∑ i, c i • (δ (x i) / x i) = 0 := by
  have eq (d : sampleD U) :
      (∑ i, (c i : Ultra U) / x i * d (x i)) = ∑ i, c i • (d (x i) / x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c i : Ultra U) / x i * d (x i) = (c i : Ultra U) * (d (x i) / x i)
    ring
  rw [← eq]
  exact transfer_relation hx _ (fun D => (eq _).trans (h D)) δ

end EAC.Theorem2A
end
