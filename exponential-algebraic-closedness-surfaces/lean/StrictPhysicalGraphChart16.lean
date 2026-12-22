module
public import StrictResidualDiscMass16
public import StrictTransverseCharge16
public import WeightedSingularPitch16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Algebra Polynomial Metric Real MeromorphicOn
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth EACJensen16.Raw16 Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
variable {w:WeightedContact V}{A:Rows k n}{t:ℂ}{x:Vec 2}{j:Fin 2}{T:ℝ}{g:Vec 2→ℂ}
def toPhys (u:Vec 2):PhysPlane:=(u 0,u 1)
@[simp] theorem of_toPhys (u:Vec 2):pairVec (toPhys u)=u:=by funext i;fin_cases i <;> rfl
@[simp] theorem to_ofPhys (u:PhysPlane):toPhys (pairVec u)=u:=by cases u;rfl
theorem pairVec_analytic (y:PhysPlane):AnalyticAt ℂ pairVec y:=by
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd
def GraphDisc.plane (M:GraphDisc w A q t x j T g):ℂ→PhysPlane:=toPhys∘M.h
def GraphDisc.free (M:GraphDisc w A q t x j T g):PhysPlane→ℂ:=fun y=>pairVec y (other j)-x (other j)
theorem GraphDisc.analytic_chart (M:GraphDisc w A q t x j T g){z:ℂ}(hz:z∈ball (0:ℂ) (1/(16*T^3))):
    M.free (M.plane z)=z ∧ g (pairVec (M.plane z))=0 ∧ AnalyticAt ℂ M.free (M.plane z) ∧ AnalyticAt ℂ M.plane z ∧
       ∀ᶠh in 𝓝 (M.plane z),g (pairVec h)=0→M.plane (M.free h)=h:=by
  obtain ⟨an,near,coord,eq,ds,back,fit,hol⟩:=M.onDisc z hz
  have pv:pairVec (M.plane z)=M.h z:=of_toPhys _
  have ha:=pairVec_analytic (M.plane z)
  refine ⟨?_,pv ▸ eq,((analyticAt_pi_iff.mp ha) (other j)).sub analyticAt_const,?_,?_⟩
  · change pairVec (M.plane z) _-_=z;rw [pv,coord];ring
  · exact ((analyticAt_pi_iff.mp an) 0).prod ((analyticAt_pi_iff.mp an) 1)
  · have cont:Tendsto pairVec (𝓝 (M.plane z)) (𝓝 (M.h z)):=pv ▸ ha.continuousAt
    filter_upwards [cont.eventually back] with h hclose;intro hit
    exact (congrArg toPhys (hclose hit)).trans (to_ofPhys h)
theorem GraphDisc.physical_counted_chart {B:DifferentialLeaf (OldRing q A)}{P:LaurentRing (Clock.T B.L) b}
    (M:GraphDisc w A q t x j T g)(D:ResidualPresentation A B P)(C:Rows b n){r pitch:ℝ}
    (tn:t≠0)(geom:∀s∈closedBall (0:ℂ) r,s∈ball (0:ℂ) (1/(16*T^3)) ∧AnalyticAt ℂ w.s (t,M.h s) ∧dist (M.h s) x≤pitch)
    (gAna:∀s∈closedBall (0:ℂ) r,AnalyticAt ℂ g (M.h s)):
    let G:=fun y:PhysPlane=>D.atPoint C t (restored w t (pairVec y))
    AnalyticOnNhd ℂ (G∘M.plane) (closedBall 0 r) ∧
    ∀s∈(divisor (G∘M.plane) (closedBall 0 r)).support,let p:=M.plane s;
      M.free p=s ∧ dist x (pairVec p)≤pitch ∧ g (pairVec p)=0 ∧AnalyticAt ℂ (g∘pairVec) p ∧
      AnalyticAt ℂ M.free p ∧ AnalyticAt ℂ M.plane s ∧ ∀ᶠy in 𝓝 p,g (pairVec y)=0→M.plane (M.free y)=y:=by
  intro G
  have raw:(G∘M.plane)=(fun s=>D.atPoint C t (restored w t (M.h s))):=by funext s;change D.atPoint C t (restored w t (pairVec (toPhys (M.h s))))=_;rw [of_toPhys]
  constructor
  · rw [raw];intro s hs;obtain ⟨sm,an,dist⟩:=geom s hs;exact (D.holomorphic w C tn an).comp (M.onDisc s sm).1
  · intro s hs p
    have sc:=(divisor (G∘M.plane) _).supportWithinDomain hs
    obtain ⟨sm,an,dist⟩:=geom s sc
    have pv:pairVec p=M.h s:=of_toPhys _
    obtain ⟨back,zero,fa,ga,hit⟩:=M.analytic_chart sm
    exact ⟨back,by rw [pv,dist_comm];exact dist,zero,(gAna s sc).comp_of_eq (pairVec_analytic _) pv,fa,ga,hit⟩
end EAC.ResultI.Weighted15.Block16
end
