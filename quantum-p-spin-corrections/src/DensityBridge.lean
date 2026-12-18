module

public import DeletedLoss

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenUpper

structure LoopDensity (L Γ : ℝ) where
  val : Paper3.Loop → ℝ
  meas : Measurable val
  nonneg : ∀ w, 0≤val w
  int : Integrable val (Paper3.bare L Γ)
  norm : (∫ w,val w ∂Paper3.bare L Γ)=1
  ent_int : Integrable (fun w=>val w*Real.log (val w)) (Paper3.bare L Γ)

namespace LoopDensity
variable {L Γ : ℝ}

def law (f : LoopDensity L Γ) : Measure Paper3.Loop :=
  (Paper3.bare L Γ).withDensity (fun w=>ENNReal.ofReal (f.val w))

instance (f : LoopDensity L Γ) : IsProbabilityMeasure f.law := by
  constructor
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal f.int (Eventually.of_forall f.nonneg),f.norm]
  simp

theorem expect (f : LoopDensity L Γ) (g : Paper3.Loop → ℝ) :
    (∫ w,g w ∂f.law) = ∫ w,f.val w*g w ∂Paper3.bare L Γ := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul f.meas.ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (f.nonneg _),smul_eq_mul]

def score (f : LoopDensity L Γ) (p : ℕ) :=
   -logEntropy (Paper3.bare L Γ) f.val - fullLoss L p f.law

theorem physical_nearmax_inequality (f : LoopDensity L Γ)
    (hL : 0<L) (hΓ : 0≤Γ) {p : ℕ} (hp : 0<p) {τ : ℝ} (hτ : τ<1/4)
    (hα : actProb f.law≤1/2) :
    let B := deletion L p τ f.law
    f.score p ≤ Real.log (occMoment L Γ ((p:ℝ)*(1-4*τ)) B) - rowCharge L τ*volume.real B := by
  let B := deletion L p τ f.law
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  let gamma := (p:ℝ)*(1-4*τ)
  let R : Paper3.Loop → ℝ := fun w=>gamma*(occFold C w*(ell-occFold C w))
  let μ := Paper3.bare L Γ
  have hBL : B⊆Icc 0 L := inter_subset_left
  have hCL : C⊆Icc 0 L := sdiff_subset
  have hγ : 0≤gamma := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hell : 0≤ell := measureReal_nonneg
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [Paper3.bare_mass hL.le hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hRm : Measurable R := by
    have hx : Measurable (occFold C) := (occ_meas _ _).min (occ_meas _ _)
    exact measurable_const.mul (hx.mul (measurable_const.sub hx))
  have hRb (w : Paper3.Loop) : 0≤R w ∧ R w≤gamma*ell^2 := by
    have hx := occFold_bounds hCL w
    have hh : occFold C w≤ell := by linarith [hx.2]
    have hh' : 0≤ell-occFold C w := by linarith
    have hp : occFold C w*(ell-occFold C w) ≤ ell*ell :=
      mul_le_mul hh (by linarith [hx.1]) hh' hell
    dsimp [R]
    exact ⟨mul_nonneg hγ (mul_nonneg hx.1 hh'),by nlinarith [mul_le_mul_of_nonneg_left hp hγ]⟩
  have hfr : Integrable (fun w=>f.val w*R w) μ :=
    f.int.mul_bdd hRm.aestronglyMeasurable (Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hRb w).1]; exact (hRb w).2)
  have hgr : Integrable (fun w=>Real.exp (-R w)) μ := by
    apply Integrable.of_bound (C:=1) hRm.neg.exp.aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hRb _).1
  have hEq : (∫ w,Real.exp (-R w) ∂μ)=occMoment L Γ gamma B := by
    unfold occMoment
    congr 1
    funext w
    congr 1
    dsimp [R,C,ell]
    ring
  have hgPos : 0 < ∫ w,Real.exp (-R w) ∂μ := by
    rw [hEq]
    exact occMoment_pos hL.le hΓ hγ _
  have hG := finite_gibbs (Eventually.of_forall f.nonneg) f.int f.norm f.ent_int hfr hgr hgPos
  have hR : (∫ w,f.val w*R w ∂μ) =
      gamma*(∫ w,occFold C w*(ell-occFold C w) ∂f.law) := by
    rw [← f.expect]
    exact integral_const_mul _ _
  rw [hR] at hG
  have hD := deleted_loss_bound hL hτ hp f.law hα
  change rowCharge L τ*volume.real B + gamma * (∫ w,occFold C w*(ell-occFold C w) ∂f.law) ≤
    fullLoss L p f.law at hD
  rw [hEq] at hG
  change -(logEntropy μ f.val) - fullLoss L p f.law ≤
    Real.log (occMoment L Γ gamma B) - rowCharge L τ*volume.real B
  change -(logEntropy μ f.val) - _ ≤ _ at hG
  linarith

end LoopDensity

/-- Exact entropy and density transport across whichever majority
    representative the Pro restricted-Laplace interface uses. -/
theorem shape_density_pullback {L Γ : ℝ} {shape : Paper3.Loop → Paper3.Loop}
    (hshape : Measurable shape) (g : Paper3.Loop → ℝ)
    (hg : Measurable g) (hg0 : ∀ w, 0≤g w)
    (hInt : Integrable g ((Paper3.bare L Γ).map shape))
    (hNorm : (∫ w,g w ∂(Paper3.bare L Γ).map shape)=1)
    (hEnt : Integrable (fun w=>g w*Real.log (g w)) ((Paper3.bare L Γ).map shape)) :
    ∃ f : LoopDensity L Γ, f.val=g∘shape ∧
      logEntropy (Paper3.bare L Γ) f.val =
        logEntropy ((Paper3.bare L Γ).map shape) g := by
  have hE : Measurable (fun w=>g w*Real.log (g w)) := hg.mul hg.log
  let f : LoopDensity L Γ := {
    val := g∘shape
    meas := hg.comp hshape
    nonneg := fun w=>hg0 _
    int := (integrable_map_measure hg.aestronglyMeasurable hshape.aemeasurable).mp hInt
    norm := (integral_map hshape.aemeasurable hg.aestronglyMeasurable).symm.trans hNorm
    ent_int := (integrable_map_measure hE.aestronglyMeasurable hshape.aemeasurable).mp hEnt }
  exact ⟨f,rfl,(integral_map hshape.aemeasurable hE.aestronglyMeasurable).symm⟩

end Paper3.UnfrozenUpper
