module
public import ECCountFrozenLanding16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix Module
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{J:Type}[Fintype J]{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}

namespace OrdinaryPath
variable {T:OrdinaryPath C Γ}{a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}{D:Option J→LiveBank base (n-B.h) τ (center C.v)}

theorem Landing.phase_section (A:T.Landing D)
    (inj:∀i,Function.Injective (D i).data.w)(Y:Option J→Set (Vec (a+(n-B.h))))
    (val:∀i,∀ω:CoordRing base→ₐ[ℂ]ℂ,ω (D i).h≠0→(D i).data.valid (Y i) ω)
    (main:(D none).data.d≤finrank ℝ C.read.ker)(exc:∀i:J,(D (some i)).data.d<finrank ℝ C.read.ker)
    (same:Γ=valuedSupport (D none).data.w (T.freeze (D none)).residue (fun i=>((D none).order i:ℝ))):
    ∃H⊆toricSupport (D none).data.w (T.freeze (D none)).s,Model H (finrank ℝ C.read.ker) ∧
    ∀r:WeightCone (finrank ℝ C.read.ker),∃g:Vec (finrank ℝ C.read.ker)→Vec (n-B.h),AnalyticAt ℂ g 0 ∧
      T.normMap (realVector (g 0))=r ∧
      (∀ᶠu in 𝓝 (0:Vec (finrank ℝ C.read.ker)),(0,expo (g u))∈H ∧
        (∀j:J,(0,expo (g u))∉toricSupport (D (some j)).data.w (T.freeze (D (some j))).s) ∧
          extendReal T.normMap.toLinearMap (g u-g 0)=u) ∧
      ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor (n-B.h),
        Tendsto (fun m=>angle (fun i=>(T.physicalAt (R m) i).im)) atTop (𝓝 θ) ∧
        ∀i y,diagV (Fin.cons 1 (Phase15.scale (θ-angle (imagVec (g 0))))) y∈HSupport (D i).data.w (T.freeze (D i)).s ↔
          y∈HSupport (D i).data.w (T.freeze (D i)).s:=by
  obtain ⟨H,sub,model,sections⟩:=(T.freeze (D none)).retained_normal_section (inj _) (Y _) (val _) T.near T.clock main A.P
    (same ▸ A.sub) A.w A.mem A.δ (A.records none) (fun j=>T.freeze (D (some j))) (fun j=>inj _) (fun j=>Y _) (fun j=>val _) exc T.normMap A.U A.op A.ne A.patch
  refine ⟨H,sub,model,fun r=>?_⟩
  obtain ⟨g,an,level,patch⟩:=sections r
  exact ⟨g,an,level,patch,A.recurrent (angle (imagVec (g 0)))⟩
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end
