module
public import CurveReduction
public import Mathlib.FieldTheory.Perfect
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {L X : Type} [Field L] [Algebra ℂ L] [TopologicalSpace X] {n m : ℕ}

theorem FunctionCurve.rational {x : Fin n → L} (M : FunctionCurve X L x)
    (a : X) {y : Fin m → L} {f : L} (hf : f ∈ adjoin ℂ (range y)) :
    ∃ g : Vec m → ℂ, ∀ᶠ b in 𝓝[≠] a, M.ev f b = g (fun i => M.ev (y i) b) := by
  induction hf using IntermediateField.adjoin_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    exact ⟨fun p => p i,Eventually.of_forall fun _ => rfl⟩
  | algebraMap c => exact ⟨fun _ => c,M.const a c⟩
  | add f r _ _ h k =>
    obtain ⟨g,hg⟩ := h
    obtain ⟨u,hu⟩ := k
    refine ⟨fun v => g v + u v,?_⟩
    filter_upwards [M.plus a f r,hg,hu] with b hb h1 h2
    rw [hb,h1,h2]
  | inv f _ h =>
    obtain ⟨g,hg⟩ := h
    by_cases hf : f = 0
    · subst f
      have h := M.const a 0
      rw [map_zero] at h
      rw [inv_zero]
      exact ⟨fun _ => 0,h⟩
    refine ⟨fun v => (g v)⁻¹,?_⟩
    have h := M.const a 1
    rw [map_one] at h
    have hr := M.times a f f⁻¹
    rw [mul_inv_cancel₀ hf] at hr
    filter_upwards [h,hr,hg] with b hb h1 h2
    rw [← h2]
    exact eq_inv_of_mul_eq_one_right (h1.symm.trans hb)
  | mul f r _ _ h k =>
    obtain ⟨g,hg⟩ := h
    obtain ⟨u,hu⟩ := k
    refine ⟨fun v => g v * u v,?_⟩
    filter_upwards [M.times a f r,hg,hu] with b hb h1 h2
    rw [hb,h1,h2]

theorem Realized.regenerate {x : Fin n → L} {y : Fin m → L} (h : Realized x)
    (hy : adjoin ℂ (range y) = ⊤) : Realized y := by
  obtain ⟨X,t,hc,h₁,h₂,⟨M⟩⟩ := h
  refine ⟨X,t,hc,h₁,h₂,⟨{
    toParameters := M.toParameters
    ev := M.ev
    mer := M.mer
    const := M.const
    plus := M.plus
    times := M.times
    simple := ?_ }⟩⟩
  intro a
  choose g hg using fun i => M.rational a (f := x i) (y := y) (by rw [hy]; trivial)
  have he := Filter.eventually_all.mpr hg
  rw [← M.at_zero a,eventually_map] at he
  obtain ⟨s,hs,hinj⟩ := M.simple a
  refine ⟨_,inter_mem hs he,fun z hz w hw hzw => hinj hz.1 hw.1 ?_⟩
  funext i
  exact (hz.2 i).trans ((congrArg (g i) hzw).trans (hw.2 i).symm)

/-- Exact one-variable obstacle, reduced to one finite algebraic
extension of the rational function field. -/
def PlaneModel : Prop :=
  ∀ {L : Type} [Field L] [Algebra ℂ L] (t u : L), Transcendental ℂ t →
    FiniteDimensional (adjoin ℂ {t}) L →
    adjoin (adjoin ℂ {t}) {u} = ⊤ → Realized ![t,u]

theorem uniformize_of_plane (h : PlaneModel) : Uniformize := by
  intro n L _ _ x hx hd
  obtain ⟨t,ht⟩ : ∃ t : L, Transcendental ℂ t := by
    by_contra! hn
    have ha : Algebra.IsAlgebraic ℂ L := ⟨fun y => not_not.mp (hn y)⟩
    exact one_ne_zero (hd.symm.trans (trdeg_eq_zero_iff.mpr ha))
  have hi : AlgebraicIndependent ℂ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hd])
  have ha := hb.isAlgebraic
  rw [Set.range_const] at ha
  let B := adjoin ℂ {t}
  have hinj : Function.Injective (algebraMap (Algebra.adjoin ℂ {t}) B) :=
    FaithfulSMul.algebraMap_injective _ _
  have hf : FiniteDimensional B (adjoin B (range x)) :=
    finiteDimensional_adjoin fun z _ =>
      ((ha.isAlgebraic z).extendScalars hinj).isIntegral
  have he : adjoin B (range x) = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℂ hx
  rw [he] at hf
  have hfd : FiniteDimensional B L := FiniteDimensional.of_injective
    (topEquiv (F := B) (E := L)).symm.toLinearMap topEquiv.symm.injective
  have hch : CharZero B := by
    constructor
    intro m n he
    apply Nat.cast_injective (R := ℂ)
    apply (algebraMap ℂ B).injective
    rwa [map_natCast,map_natCast]
  have hA : Algebra.IsAlgebraic B L := Algebra.IsAlgebraic.of_finite B L
  obtain ⟨u,hu⟩ := Field.exists_primitive_element B L
  exact (h t u ht hfd hu).regenerate hx
end EAC.ResultI
end
