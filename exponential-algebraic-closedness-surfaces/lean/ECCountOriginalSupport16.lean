module
public import ECCountOriginalGraph16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
theorem collapse (R:ℕ→ℝ)(rt:Tendsto R atTop atTop)(K:Set (Vec 2))(cp:IsCompact K):
    TendstoUniformlyOn (T.perturb R) (fun _=>center C.v) atTop K:=by
  obtain ⟨ht,hb,he,_⟩:=T.actual_scales R rt
  apply uniform_on_compact_of_moving _ _ cp continuousOn_const
  intro φ pt v _ x _ vx
  have lim: Tendsto (fun i=>(T.times R (φ i),T.tails R (φ i)+T.radii R (φ i) • v i)) atTop (𝓝 ((0:ℂ),imagCenter C.v)):=by
    simpa only [zero_smul,add_zero,Function.comp_apply] using (ht.comp pt).prodMk_nhds ((hb.comp pt).add ((he.comp pt).smul vx))
  have o:packArgs 2 (0,imagCenter C.v)=center C.v:=pack_zero _
  exact o ▸ (packArgs 2).continuous.continuousAt.tendsto.comp lim

variable {a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
def shiftedFiber (Y:Set (Vec (a+(n-B.h))))(R:ℕ→ℝ)(j:ℕ)(z:Vec 2):Set (Vec (n-B.h)):=
  diagAffine (expV (T.shift (R j))) '' baseFibre Y (baseSlot base (τ (T.perturb R j z)))

/-- Uniform convergence of the ACTUAL family of fibres on every compact
complex perturbation window. In this gauge the moving diagonal is frozen at
the physical center, not a separately guessed coordinate change. -/
theorem physical_fiber_return (D:LiveBank base (n-B.h) τ (center C.v))(Y:Set (Vec (a+(n-B.h))))
    (val:∀ω:CoordRing base→ₐ[ℂ]ℂ,ω D.h≠0→D.data.valid Y ω)(inj:Function.Injective D.data.w)
    (R:ℕ→ℝ)(rt:Tendsto R atTop atTop)(K:Set (Vec 2))(cp:IsCompact K):
    UniformAffineReturn (T.shiftedFiber (τ:=τ) Y R) K {y|Fin.cons 1 y∈HSupport D.data.w (T.freeze D).s}:=by
  let H:=T.freeze D
  have tm:∀ᶠ j in atTop,T.arc (R j) 0≠0 ∧∀z∈K,T.perturb R j z 0=T.arc (R j) 0:=
    (T.actual_scales R rt).2.2.2.mono (fun _ h=>⟨h.1,fun _ _=>rfl⟩)
  let Z:Set (Vec (n-B.h+1)):={0}
  have out:=O1_uniform_support D.data inj Y D.h val τ D.O1 (T.arc∘R) (T.perturb R) K cp (T.near.comp rt) (T.collapse R rt K cp) tm
    (T.shift∘R) (fun _ _=>0) H.pivot H.live H.s (H.limit.comp rt) Z (fun _ _ _=>rfl)
    (fun i _ v hv=>by have eq:v=0:=hv;subst v;simp [weightForm])
    (fun i _=>⟨0,Eventually.of_forall (fun _ _ _=>by simp [weightForm])⟩)
  unfold shiftedFiber;simpa only [Function.comp_apply,add_zero,H] using out.2.2
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end

