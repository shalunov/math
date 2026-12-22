module
public import StrictPhysicalScores15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Count.HP.Uniform Return14 StrictCone.Freeze15
variable {n a k d:ℕ} {B:Set (Vec k)} {J:Type}
structure LiveBank (B:Set (Vec k)) (N:ℕ) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (x:Vec (d+1)) where
  data:ChowData B N
  h:CoordRing B
  order:Fin data.m→ℤ
  unit:Fin data.m→Vec (d+1)→ℂ
  O1:CoefficientsOn τ data.A data.Q h x order unit
  nz:∃j,data.A j≠0

/-- Given frozen coefficient ORDERS (not frozen translated projective limits), the
actual limits are constructed on the selected path, including its oscillatory
complex active coordinates. One common reached phase preserves every main and
excluded support. All reported normalized limits have their pivot equal to one. -/
theorem built_banks_phase (F:ℝ→Vec n) (g:ℝ→Vec a) (hf:unaryCurve (fun t i=>(F t i).im))
    (pole:∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (F t)/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (p:ℝ→Vec (d+1)) (x:Vec (d+1)) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (data:J→LiveBank B (n+a) τ x)
    (G:ℝ→Space (n+a+1)) (cg:unaryCurve G) (agree:∀ᶠ t in atTop,G t=fun i=>(pulse (F t) (g t) i).re)
    (M:ℕ) (r:Space a) (leading:∀i,Tendsto (fun t:ℝ=>G t i/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀h:Row a,scalarPhase h r=0→h=0) (target:Tor n):
    ∃banks:J→FrozenBank B (n+a) τ x p (fun t=>pulse (F t) (g t)),
      (∀j,(banks j).data=(data j).data ∧ (banks j).s (banks j).pivot=1) ∧
      ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor n,
        Tendsto (fun j=>angle (fun i=>(F (R j) i).im)) atTop (𝓝 θ) ∧
        ∀j y,diagV (Fin.cons 1 (Fin.append (scale (θ-target)) (1:Vec a))) y∈HSupport (banks j).data.w (banks j).s ↔ y∈HSupport (banks j).data.w (banks j).s:=by
  classical
  choose j nj s sj sl using fun e=>frozen_pulse (data e).data (data e).h τ x (data e).O1 (data e).nz p lim time F g G cg agree M r leading generic
  let banks (e:J):FrozenBank B (n+a) τ x p (fun t=>pulse (F t) (g t)) :=
    ⟨(data e).data,(data e).h,(data e).order,(data e).unit,(data e).O1,j e,nj e,s e,sl e⟩
  refine ⟨banks,fun e=>⟨rfl,sj e⟩,?_⟩
  exact physical_phase_reach F (fun _:Fin 0→ℝ=>fun t i=>(F t i).im) hf 0 (fun _ _=>rfl) pole p x lim time τ g banks M r
    (fun i=>(leading i).congr' (agree.mono fun t eq=>by rw [eq])) generic target
end EAC.ResultI.Phase15
end
