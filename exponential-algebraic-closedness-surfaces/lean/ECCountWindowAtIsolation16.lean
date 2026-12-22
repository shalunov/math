module
public import ECCountPhysicalSliceReturn16
public import ECCountWindowOfOriginalSlices16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14 Phase15
open EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.StrictCone.Freeze15.Rows
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}(T:OrdinaryPath C Γ)
variable {τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ}
set_option maxHeartbeats 650000 in
theorem window_at_isolation {rel:Point n→Prop}{f:(Coord n→ℂ)→ℂ}(prin:Principal V rel f)(cv:ClosedG V)(iv:Irred V)
    (R:ℕ→ℝ)(rt:Tendsto R atTop atTop)(θ:Tor (n-B.h))(ph:Tendsto (fun j=>angle (fun i=>(T.physicalAt (R j) i).im)) atTop (𝓝 θ))
    (an:AnalyticAt ℂ L.S (center b))(P:MvPolynomial (Fin n) ℂ)
    (nz:∀ᶠs in 𝓝 (center C.v),s 0≠0→eval (L.physical (C.G s)) P≠0)
    (guard:∀g:Vec 2→Vec n,∀v,AnalyticAt ℂ g v→Function.Injective (fderiv ℂ g v)→(∀ᶠz in 𝓝 v,g z∈addClosure V)→eval (g v) P≠0→Exhausts (addClosure V) g v)
    (slot0:∀ᶠs in 𝓝 (center C.v),s 0≠0→baseSlot _ (τ s)=Fin.append (L.physical (C.G s)) (hVal (B:=B) (L.physical (C.G s))))
    {J:Type}[Fintype J](D:Option J→LiveBank (actualBase V B.L) (n-B.h) τ (center C.v))
    (Z:Option J→Set (Vec ((n+B.h)+(n-B.h))))(main:Z none=residualTotal V B.L F.S)
    (inj:∀i,Function.Injective (D i).data.w)(valid:∀i,∀ω:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ,ω (D i).h≠0→(D i).data.valid (Z i) ω)
    (detect:∀ᶠs in 𝓝 (center C.v),s 0≠0→∀p∈V,f (coords p)=0→mixedSlot B.L p=baseSlot _ (τ s)→∃i:J,residualSlot B.L F.S p∈Z (some i))
    (z₀:Vec 2)(iso:∀ᶠz in 𝓝 (0:Vec 2),Fin.cons 1 (wave (C:=C) θ (z₀+z))∈HSupport (D none).data.w (T.freeze (D none)).s ↔z=0)
    (off:∀i:J,Fin.cons 1 (wave (C:=C) θ z₀)∉HSupport (D (some i)).data.w (T.freeze (D (some i))).s):Nonempty (Window V rel):=by
  classical
  let w:=wave (C:=C) θ
  let S (i:Option J):Set (Vec (n-B.h)):={y|Fin.cons 1 y∈HSupport (D i).data.w (T.freeze (D i)).s}
  have wc:Continuous w:=continuous_pi (fun j=>continuous_const.mul (Complex.continuous_exp.comp ((continuous_apply j).comp (fderiv ℂ C.res _).continuous)))
  have wt:Torus (w z₀):=fun j=>mul_ne_zero (circleVal_nz _) (Complex.exp_ne_zero _)
  obtain ⟨a,b₁,ap,bp,yt,dis,only,wmem⟩:=marked_box (S none) (fun j=>S (some j)) (fun j=>affine_support_closed _ _) w z₀ wt iso off
  let Q:=closedBall z₀ a;let Y:=closedBall (w z₀) b₁
  have qc:IsCompact Q:=isCompact_closedBall ..;have yc:IsCompact Y:=isCompact_closedBall ..
  have zq:z₀∈Q:=mem_closedBall_self ap.le
  let g (j:ℕ)(z:Vec 2):=T.graphValue (R j) (T.sourceX R j z)
  have gc:TendstoUniformlyOn g w atTop Q:=(T.physical_window_graph an R rt θ ph Q qc).congr (.of_forall (fun j z _=>(T.diagonal_wave _ _).symm))
  have returns (i):UniformAffineReturn (T.shiftedFiber (τ:=τ) (Z i) R) Q (S i):=T.physical_fiber_return (D i) _ (valid i) (inj i) R rt Q qc
  obtain ⟨δ,dp,gap⟩:=isolated_box_gap _ _ w g Q Y qc yc (affine_support_closed _ _) (returns none) wc gc only
  apply window_of_exact_slices F prin cv δ dp
  intro ε ep
  let e:=min (ε/3) (b₁/2)
  have el:0<e:=lt_min (by positivity) (by positivity)
  have approx:=(returns none).2 {w z₀} isCompact_singleton (singleton_subset_iff.mpr wmem) e el
  have avoid:∀ᶠj in atTop,∀i:J,∀z∈Q,Disjoint (T.shiftedFiber (τ:=τ) (Z (some i)) R j z) Y:=eventually_all.mpr (fun i=>(returns (some i)).1 Y yc (dis i))
  have transport:=uniform_pred _ _ Q (T.collapse R rt Q qc) (slot0.and detect)
  have close:=Metric.tendstoUniformlyOn_iff.mp gc e el
  obtain ⟨j,chart,ne,trans,away,bound,points,near⟩:=((T.source_chart R rt Q qc an P nz guard).and ((T.actual_scales R rt).2.2.2.and (transport.and (avoid.and (gap.and (approx.and close)))))).exists
  have slots(z)(zQ:z∈Q):baseSlot _ (τ (T.perturb R j z))=Fin.append (T.sourceX R j z) (hVal (B:=B) (T.sourceX R j z)):=(trans z zQ).1 ne.1
  refine ⟨T.diagonal (R j),T.diagonal_live _,T.compact_slice_at cv iv R j Q Y qc yc yt δ ε z₀ zq chart slots ?_ ?_ ?_⟩
  · intro p pv z zQ px h py vanish
    have id:mixedSlot B.L p=baseSlot _ (τ (T.perturb R j z)):=by rw [slots _ zQ,←px];unfold mixedSlot;rw [h]
    obtain ⟨i,bad⟩:=(trans z zQ).2 ne.1 p pv vanish id
    apply Set.disjoint_left.mp (away i z zQ) _ py
    apply (T.actual_fiber_equation _ R j z (slots _ zQ) _).mpr
    rw [←px,(point_to_param F cv _ (T.diagonal_live _) pv h).1];exact bad
  · simpa only [main] using bound
  · obtain ⟨y,yx,ye⟩:=points z₀ zq (w z₀) (mem_singleton _)
    refine ⟨y,main ▸ yx,ye.le.trans ((min_le_right ..).trans (half_lt_self bp).le),?_⟩
    have geom:=dist_triangle y (w z₀) (g j z₀)
    have r:=near z₀ zq
    have le:e≤ε/3:=min_le_left _ _
    change ‖y-g j z₀‖<ε;rw [←dist_eq_norm];linarith
end EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
end
