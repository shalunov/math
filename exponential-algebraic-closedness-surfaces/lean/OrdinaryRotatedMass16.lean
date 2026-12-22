module
public import OrdinaryDisplacedEnergy16
public import OrdinaryRealOffWall16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14 Cone
variable {n p d e:ℕ}{W:Set (Point n)}{L:Layout W d}{C:Catalogue L}{S:Set (Vec p)}{π:Vec p→L[ℂ]Vec e}
theorem quarter_volume (e:ℕ):MeasurePreserving (quarter e):=by
  let J:ℂ ≃ₗᵢ[ℝ] ℂ:={((LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero).restrictScalars ℝ) with
    norm_map':=fun z=>by change ‖Complex.I*z‖=‖z‖;simp [norm_mul]}
  exact volume_preserving_pi (fun _:Fin e=>J.measurePreserving)
theorem phase_quarter (R:Branch p n)(x:Vec p):phase R (quarter p x)=cx R x:=by
  change (-Complex.I) • (cx R (Complex.I • x))=_
  rw [map_smul,smul_smul];simp
theorem Catalogue.quarter_mass (C:Catalogue L)(i:Occupied C.occ)(Q)(R:Branch p n)(P:Vec p→L[ℂ]Vec e)(ε:ℝ)
    (B:TraceBank S π)(cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(K:Set (Vec p))(kc:IsCompact K):
    B.graphMeasure (C.cylinderDensity i Q (phase R) P ε) (quarter p '' K)=B.graphMeasure (C.cylinderDensity i Q (cx R) P ε) K:=by
  let H:=quarter p '' K
  let F:=C.cylinderDensity i Q (phase R) P ε
  let G:=C.cylinderDensity i Q (cx R) P ε
  have hm:MeasurableSet H:=(kc.image (quarter p).continuous).measurableSet
  have loc (R':Vec p→L[ℂ]Vec n)(D:Set (Vec p))(u)(g h:Vec e→Vec p)(eq:g=ᶠ[𝓝 u]h):
      mask D (C.cylinderDensity i Q R' P ε) g u=mask D (C.cylinderDensity i Q R' P ε) h u:=by
    unfold mask;rw [eq.self_of_nhds,C.cylinderDensity_local _ _ _ _ _ _ _ _ eq]
  change B.graphMeasure F H=B.graphMeasure G K
  rw [B.graphMeasure_canonical F (C.cylinderDensity_local i Q (phase R) P ε) (C.cylinderDensity_meas i Q (phase R) P ε B) H hm,
    B.graphMeasure_canonical G (C.cylinderDensity_local i Q (cx R) P ε) (C.cylinderDensity_meas i Q (cx R) P ε B) K kc.measurableSet]
  have same(x:Vec e):frameTrace S π (mask H F) (quarter e x)=frameTrace S π (mask K G) x:=by
    rw [quarter_apply,←one_mul (frameTrace S π (mask K G) x)]
    apply trace_rescale cone _ Complex.I_ne_zero _ _ 1 (loc (phase R) H) (loc (cx R) K) _ x
    intro u g an
    have pp:P∘rescale Complex.I g=rescale Complex.I (P∘g):=funext fun y=>P.map_smul _ _
    have test:Complex.I • g u∈H ↔ g u∈K:=(quarter p).injective.mem_set_image
    simp only [one_mul,F,G,mask,at_scale Complex.I_ne_zero,test,Catalogue.cylinderDensity,←quarter_apply (g u),phase_quarter]
    unfold detDensity;rw [pp,rescale_deriv Complex.I_ne_zero (P.differentiableAt.comp _ an.differentiableAt)]
    rw [quarter_apply,test]
  have mp:MeasurePreserving (quarter e):=quarter_volume e
  rw [←mp.lintegral_comp_emb (quarter e).toHomeomorph.toMeasurableEquiv.measurableEmbedding,show (fun x=>frameTrace S π (mask H F) (quarter e x))=frameTrace S π (mask K G) from funext same]
end EAC.ResultI.StrictCone.Newton16
end
