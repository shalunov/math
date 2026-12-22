module
public import StrictMarkedCurve16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n a e:ℕ} {J:Type} [Fintype J]
theorem phase_repr (N:Space n) (D:Space e→ₗ[ℝ]Space n) (ker:∀v:Space n,pairing N v=0→v∈D.range)
    {y:Vec n} (tor:Torus y) (level:pairing N (logvec y)=0):
    ∃v:Space e,∃θ:Space n,∀j,Complex.exp ((D v j:ℂ)+(θ j:ℂ)*Complex.I)=y j:=by
  obtain ⟨v,hv⟩:=ker _ level
  refine ⟨v,fun j=>(Complex.log (y j)).im,fun j=>?_⟩
  rw [show D v j=(Complex.log (y j)).re by rw [hv];exact (Complex.log_re _).symm,Complex.re_add_im,Complex.exp_log (tor j)]

theorem residual_phase {W:Set (Point (n+a))} (cl:ClosedG W) (fix:∀p∈W,p.1=0) (prod:BlockProduct W)
    (upper:¬AtLeast W Prod.snd (2+a))
    (E:J→Set (Point (n+a))) (ec:∀j,ClosedG (E j)) (ep:∀j,BlockProduct (E j))
    (sm:∀j,¬AtLeast (E j) Prod.snd (1+a))
    (big:Matrix (Fin (1+a)) (Fin (n+a)) ℝ) (small:Matrix (Fin 1) (Fin n) ℝ)
    (eq:∀v,leftBlock (big.mulVec v)=small.mulVec (leftBlock v))
    (U:Set (Space (1+a))) (op:IsOpen U) (ne:U.Nonempty) (patch:U⊆big.mulVec '' Trop W)
    (D:Space e→ₗ[ℝ]Space n) (ker:∀v:Space n,pairing (small 0) v=0→v∈D.range):
    ∃A⊆residualSupport W,Model A 1 ∧∃g:ℂ→Vec n,∃z:ℂ,AnalyticAt ℂ g z∧Torus (g z)∧
      normalSpeed (small 0) g z≠0 ∧(∀ᶠ y in 𝓝 z,(0,g y)∈A∧∀j,(0,g y)∉residualSupport (E j))∧
      ∃v:Space e,∃θ:Space n,∀j,Complex.exp ((D v j:ℂ)+(θ j:ℂ)*Complex.I)=g z j:=by
  obtain ⟨O,oO,nO,pO⟩:=residual_open_patch fix prod big small eq U op ne patch
  obtain ⟨A,sub,model,live,Q,good,away⟩:=marked_curve_of_patch _ (residual_closed cl) (fun _ h=>h.1) (residual_dimension prod upper)
    _ (fun j=>residual_closed (ec j)) (fun j=>residual_dimension (ep j) (sm j)) small O oO nO pO
  obtain ⟨q,qA,qn,zero,g,z,gz,an,speed,localA⟩:=curve_transverse_level model (small 0) live Q good 0
  have tor:Torus (g z):=gz ▸ model.closed.1 _ qA
  have q0:q.1=0:=(sub qA).1
  refine ⟨A,sub,model,g,z,an,tor,speed,?_,phase_repr _ D ker tor (gz ▸ zero)⟩
  filter_upwards [localA] with y hy
  simpa only [←q0] using And.intro hy.1 (away _ hy.1 hy.2)
end EAC.ResultI.Phase15
end
