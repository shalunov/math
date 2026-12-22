module
public import OrdinaryCoordinateGap16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Freeze15 Freeze15.Rows Phase15 FlatSlice16 EAC.Tropical
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
theorem CoordinatesAt.tangent_projector (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    ∀u,C.read (C.N u)=0:=by
  intro u
  have h: C.read (C.J (C.read u))=C.read u:=(C.derivative an).1 _
  change C.read (u-C.J (C.read u))=0
  rw [map_sub,h,sub_self]
def CoordinatesAt.normalL (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):WeightCone (n-B.h)→L[ℝ]C.read.ker:=
  (C.N.codRestrict C.read.ker (C.tangent_projector an)).toContinuousLinearMap
/-- The true residual graph, not its linear tangent, meets the shell at all
sufficiently large real scales. The ambient closed witness may be the canonical
visible subset; no selector and no fixed polyhedral face have yet been chosen. -/
theorem CoordinatesAt.true_level (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)){S:Set (WeightCone (n-B.h))}
    (cl:IsClosed S)(z:WeightCone (n-B.h))(ray:∀A:ℝ,0≤A→z+A • C.anchor∈S)
    {H:ℝ}(hp:0<H)(moves:∀x∈S,∀u:C.read.ker,∃y∈S,C.N (y-x)=u.val ∧ ‖y-x‖≤H*‖u‖):
    ∃K:ℝ,0<K ∧ ∀ᶠ R:ℝ in atTop,∃y∈Tropical.scale (Real.log R/R^L.m) S,‖y-C.anchor‖≤width L.m K R ∧ C.gap (R⁻¹,y)=0:=by
  let N:=C.normalL an
  let g:=N ∘ C.gap
  let a:=C.anchor
  have cd:ContDiffAt ℝ 1 g (0,a):=N.contDiff.contDiffAt.comp _ (C.gap_smooth an)
  have zero:g (0,a)=0:=by change N (C.gap (0,C.anchor))=0;rw [C.gap_base,map_zero]
  have dg:partial16 g (0,a)=N:=by
    have d:=N.hasFDerivAt.comp (0,a) ((C.gap_smooth an).differentiableAt one_ne_zero).hasFDerivAt
    unfold partial16;rw [d.fderiv]
    apply ContinuousLinearMap.ext;intro u;apply Subtype.ext
    change C.N ((partial16 C.gap (0,C.anchor)) u) = C.N u
    rw [C.gap_partial an]
    change C.N u-C.J (C.read (C.N u))=C.N u
    rw [C.tangent_projector an,map_zero,sub_zero]
  have mv:controlled (partial16 g (0,a)) H S:=by
    rw [dg];intro x hx u;obtain ⟨y,hy,e,dt⟩:=moves x hx u
    exact ⟨y,hy,Subtype.ext e,dt⟩
  obtain ⟨k,kp,hit⟩:=controlled_ray S g a cd zero L.m L.pos cl hp mv z ray
  obtain ⟨δ,dp,ker⟩:=Metric.mem_nhds_iff.mp C.gap_kernel
  refine ⟨k,kp,?_⟩
  filter_upwards [hit,(width_zero L.m L.pos k).eventually_lt_const dp,tendsto_inv_atTop_zero.eventually (ball_mem_nhds (0:ℝ) dp)] with R hr rs ts
  obtain ⟨y,ys,near,root⟩:=hr
  have small:((R⁻¹,y):ℝ×WeightCone (n-B.h))∈ball (0,C.anchor) δ:=max_lt ts (lt_of_le_of_lt (show dist y C.anchor≤_ by rwa [dist_eq_norm]) rs)
  have idn:C.read (C.gap (R⁻¹,y))=0:=ker small
  have root':C.N (C.gap (R⁻¹,y))=0:=congrArg Subtype.val root
  change C.gap (R⁻¹,y)-C.J (C.read (C.gap (R⁻¹,y)))=0 at root'
  rw [idn,map_zero,sub_zero] at root';exact ⟨y,ys,near,root'⟩
theorem CoordinatesAt.realize_level (C:CoordinatesAt F b):
    ∀ᶠz in 𝓝 ((0:ℝ),C.anchor),z.1≠0→C.gap z=0→∀i,
      (addMap F.S ((L.physical ∘ C.G) (plotPoint C.v z.1⁻¹ (C.read z.2))) i).re=z.1⁻¹^L.m*z.2 i:=by
  have ct:Tendsto C.rinput (𝓝 ((0:ℝ),C.anchor)) (𝓝 (center C.v)):=C.ranchor ▸ C.rinput_smooth.continuous.continuousAt.tendsto
  filter_upwards [ct.eventually C.right] with z hz;intro nz gap i
  have e:plotPoint C.v z.1⁻¹ (C.read z.2)=C.rinput z:=by
    funext j;cases j using Fin.cases with
    | zero=>change (1:ℂ)/((z.1⁻¹:ℝ):ℂ)=(z.1:ℂ);simp
    | succ j=>rfl
  have gy:=congrFun (sub_eq_zero.mp (show z.2-re₁ _ (C.numer (C.rinput z))=0 from gap)) i
  rw [e];change (addMap F.S ((C.G (C.rinput z) 0^L.m)⁻¹ • L.S (C.G (C.rinput z))) i).re=_
  rw [hz.2]
  have eq:=integralRows_apply F.S ((C.rinput z 0^L.m)⁻¹ • L.S (C.G (C.rinput z)))
  rw [←eq,map_smul];change (((z.1:ℂ)^L.m)⁻¹*(C.numer (C.rinput z) i)).re=_
  change z.2 i=(C.numer (C.rinput z) i).re at gy
  rw [←Complex.ofReal_pow,←Complex.ofReal_inv,Complex.re_ofReal_mul,inv_pow,←gy]
end EAC.ResultI.StrictCone.OrdLift16
end
