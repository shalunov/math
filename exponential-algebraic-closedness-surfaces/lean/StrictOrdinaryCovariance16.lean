module
public import StrictMeasurableDensity16
public import StrictTraceCovariance16
public import StrictZeroOrdinaryMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Weighted15 Density Cone
variable {d n N e:ℕ} {W:Set (Point n)} {L:Layout W d} {S:Set (Vec N)} {π:Vec N→L[ℂ]Vec e}
/-- Arbitrary integral or complex appended row on the real physical cylinder
is included by choosing the complex row frame P, and actual displacement is H. -/
def Catalogue.cylinderDensity (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec e)(ε:ℝ)(g:Vec e→Vec N)(u:Vec e):ℝ≥0∞:=
  ENNReal.ofReal (C.coefficient i Q ε (realVector (H (g u)))) * detDensity (P∘g) u^2

theorem Catalogue.cylinderDensity_local (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec e)(ε:ℝ)(u)(f g:Vec e→Vec N)(eq:f=ᶠ[𝓝 u]g):
    C.cylinderDensity i Q H P ε f u=C.cylinderDensity i Q H P ε g u:=by
  have pe:P∘f=ᶠ[𝓝 u]P∘g:=eq.fun_comp P
  simp only [cylinderDensity,detDensity,eq.self_of_nhds,pe.fderiv_eq]

theorem Catalogue.cylinderDensity_meas (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec e)(ε:ℝ)(B:TraceBank S π)(j)(k):
    AEMeasurable (C.cylinderDensity i Q H P ε (B.g j k)) (volume.restrict (B.part j)):=by
  let I:B.Index:=⟨j,k⟩
  have sh:=B.graphs.1 I
  have mg:AEMeasurable (B.g j k) (volume.restrict (B.part j)):=((sh.continuousOn.mono (B.sub _)).aemeasurable (B.measurable _))
  have rc:Continuous (realVector (n:=n)):=continuous_pi (fun l=>Complex.continuous_re.comp (continuous_apply l))
  have wt:Measurable (fun w=>ENNReal.ofReal (C.coefficient i Q ε (realVector (H w)))):=
    ENNReal.measurable_ofReal.comp ((C.coefficient_meas i Q ε).comp ((rc.comp H.continuous).measurable))
  have sm:ContDiffOn ℂ 1 (P∘B.g j k) (B.Ω j):=P.contDiff.comp_contDiffOn sh
  exact (wt.comp_aemeasurable mg).mul ((detDensity_ae (B.opn j) (B.measurable j) (B.sub j) sm).pow_const 2)

theorem Catalogue.cylinderDensity_dilate (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec e)(ε a:ℝ)(ap:0<a)(u:Vec e)(g:Vec e→Vec N)(an:AnalyticAt ℂ g u):
    C.cylinderDensity i Q H P (a*ε) (rescale (a:ℂ) g) ((a:ℂ) • u)=ENNReal.ofReal (a^2)⁻¹*C.cylinderDensity i Q H P ε g u:=by
  have az:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  have req (z:Vec n):realVector ((a:ℂ) • z)=a • realVector z:=by ext k;simp [realVector,Complex.mul_re]
  have pn:DifferentiableAt ℂ (P∘g) u:=P.differentiableAt.comp _ an.differentiableAt
  have eq:P∘rescale (a:ℂ) g=rescale (a:ℂ) (P∘g):=funext fun v=>P.map_smul _ _
  unfold cylinderDensity;rw [at_scale az,map_smul,req,C.coefficient_dilate _ _ _ _ ap,ENNReal.ofReal_mul (by positivity),mul_assoc]
  congr 2;unfold detDensity;rw [eq,rescale_deriv az pn]

theorem Catalogue.cylinder_measure_dilate (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec e)(ε a:ℝ)(ap:0<a)(B:TraceBank S π)
    (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S):
    B.graphMeasure (C.cylinderDensity i Q H P (a*ε))=
      ENNReal.ofReal (a^(2*e)/a^2) • (B.graphMeasure (C.cylinderDensity i Q H P ε)).map (fun x=>(a:ℂ) • x):=by
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity)]
  exact measure_covariance cone a ap B _ _ _ ENNReal.ofReal_ne_top
    (C.cylinderDensity_local i Q H P (a*ε)) (C.cylinderDensity_local i Q H P ε) (C.cylinderDensity_meas i Q H P (a*ε) B) (C.cylinderDensity_meas i Q H P ε B) (C.cylinderDensity_dilate i Q H P ε a ap)

end EAC.ResultI.StrictCone.Newton16
end
