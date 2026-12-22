module
public import WeightedContractionTransport16
public import WeightedAffineJets16
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported ENNReal ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem measurable_dz16 (i:Fin n) (f:Vec n→ℂ):Measurable (dz i f):=by
  rw [dz_wop];unfold wop dir
  exact ((measurable_fderiv_apply_const ℝ f _).add (measurable_const.mul (measurable_fderiv_apply_const ℝ f _))).div_const _
theorem realContract_meas (G M:Fin n→Fin n→Vec n→ℂ) (mg:∀i j,Measurable (G i j)) (mm:∀i j,Measurable (M i j)):
    Measurable (realContract G M):=
  Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>(mg i j).mul (mm i j))

structure AffineCurrent (μ:Measure (Vec n)) (M:Fin n→Fin n→Vec n→ℂ) (U:Set (Vec n)) where
  D:Vec n ≃ₜ Vec n
  offset:Vec n
  d:Fin n→ℝ
  dpos:∀i,0<d i
  formula:∀x,D x=affineDiag offset d x
  op:IsOpen U
  maps:Set.MapsTo D U U
  full:∀ᵐ x ∂μ,x∈U
  H:ℝ
  hp:0<H
  law:∀i j,∀g:C_c(Vec n,ℝ), (∫x,(g x:ℂ)*M i j x ∂μ)=(H*d i*d j:ℂ)*∫x,(g (D x):ℂ)*M i j x ∂μ

structure AffineEigen {U:Set (Vec n)} (D:Vec n ≃ₜ Vec n) (f:Vec n→ℂ) (k:ℝ):Prop where
  smooth:∀x∈U,ContDiffAt ℝ ∞ f x
  law:∃c:ℂ,∀x∈U,f (D x)=(k:ℂ)*f x+c

def pairJet (f g:Vec n→ℂ) (i j:Fin n) (x:Vec n):ℂ:=dz i f x*conj (dz j g x)
def leviJet (f:Vec n→ℂ) (i j:Fin n) (x:Vec n):ℂ:=leviCoeff i j f x

def BothSigns (μ:Measure (Vec n)) (D:Vec n ≃ₜ Vec n) (z:Vec n→ℝ) (q:ℝ):Prop:=
  (posMeasure μ z).map D=ENNReal.ofReal q • posMeasure μ z ∧
  (posMeasure μ (-z)).map D=ENNReal.ofReal q • posMeasure μ (-z)

namespace AffineCurrent
variable {μ:Measure (Vec n)} [IsFiniteMeasure μ] {M:Fin n→Fin n→Vec n→ℂ} {U:Set (Vec n)}
    (A:AffineCurrent μ M U)
theorem cov_dz {f:Vec n→ℂ} {k:ℝ} (sf:AffineEigen (U:=U) A.D f k) {x:Vec n} (hx:x∈U) (i:Fin n):
    (A.d i:ℂ)*dz i f (A.D x)=(k:ℂ)*dz i f x:=by
  obtain ⟨c,law⟩:=sf.law
  rw [A.formula];apply dz_affine_germ A.offset A.d f f _ c
  · rw [←A.formula];exact (sf.smooth _ (A.maps hx)).differentiableAt (by simp)
  · exact (sf.smooth _ hx).differentiableAt (by simp)
  · filter_upwards [A.op.mem_nhds hx] with y hy;simpa only [Function.comp_apply,←A.formula] using law y hy

theorem cov_levi {f:Vec n→ℂ} {k:ℝ} (sf:AffineEigen (U:=U) A.D f k) {x:Vec n} (hx:x∈U) (i j:Fin n):
    (A.d i:ℂ)*(A.d j:ℂ)*leviCoeff i j f (A.D x)=(k:ℂ)*leviCoeff i j f x:=by
  obtain ⟨c,law⟩:=sf.law
  rw [A.formula];apply levi_affine_open A.offset A.d (fun i=>(A.dpos i).ne') f f _ c A.op _ sf.smooth _ hx
  · intro y hy;rw [←A.formula];exact sf.smooth _ (A.maps hy)
  · intro y hy;rw [←A.formula];exact law _ hy

theorem pair_transport (mm:∀i j,Measurable (M i j)) (li:∀i j,LocallyIntegrable (M i j) μ)
    {f g:Vec n→ℂ} {k l:ℝ} (kp:0<k) (lp:0<l) (sf:AffineEigen (U:=U) A.D f k) (sg:AffineEigen (U:=U) A.D g l):
    BothSigns μ A.D (realContract (pairJet f g) M) (A.H*k*l)⁻¹:=by
  apply contraction_transport _ _ _ _ li (realContract_meas _ _ (fun i j=>(measurable_dz16 i f).mul (Complex.continuous_conj.measurable.comp (measurable_dz16 j g))) mm) _ _ (by positivity [A.hp]) A.law
  filter_upwards [A.full] with x hx
  intro i j
  have v:=A.cov_dz sf hx i
  have w:=congrArg conj (A.cov_dz sg hx j)
  simp only [map_mul,Complex.conj_ofReal] at w
  have hH:(A.H:ℂ)≠0:=by exact_mod_cast A.hp.ne'
  have hk:(k:ℂ)≠0:=by exact_mod_cast kp.ne'
  have hl:(l:ℂ)≠0:=by exact_mod_cast lp.ne'
  simp only [Pi.mul_apply,Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_mul]
  field_simp [hH,hk,hl]
  linear_combination (norm:=ring_nf) (congrArg₂ (·*·) v w)

theorem levi_transport (mm:∀i j,Measurable (M i j)) (li:∀i j,LocallyIntegrable (M i j) μ)
    {f:Vec n→ℂ} {k:ℝ} (kp:0<k) (sf:AffineEigen (U:=U) A.D f k):
    BothSigns μ A.D (realContract (leviJet f) M) (A.H*k)⁻¹:=by
  apply contraction_transport _ _ _ _ li (realContract_meas _ _ (fun i j=>measurable_dz16 i (db j f)) mm) _ _ (by positivity [A.hp]) A.law
  filter_upwards [A.full] with x hx
  intro i j
  have hH:(A.H:ℂ)≠0:=by exact_mod_cast A.hp.ne'
  have hk:(k:ℂ)≠0:=by exact_mod_cast kp.ne'
  simp only [Complex.ofReal_inv,Complex.ofReal_mul]
  field_simp [hH,hk]
  have e:=A.cov_levi sf hx i j
  unfold leviCoeff at e;linear_combination (norm:=ring_nf) e
end AffineCurrent
end EAC.ResultI.Weighted15
end
