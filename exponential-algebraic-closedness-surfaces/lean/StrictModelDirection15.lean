module
public import StrictLiftVolume15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MvPolynomial
namespace EAC.ResultI.StrictCone.Atlas15
variable {d n:ℕ}

/-- Compact logarithmic model of THIS W. Its torus coordinates take
actual values in W. Above a nonempty principal open it has analytic
coordinate inverses; these need be defined only along W, not its
ambient neighborhood as inverse maps. -/
structure CompactLogModel (d:ℕ) (W:Set (Point n)) where
  B : StrataData n
  main : B.S d
  noGauge : B.A main=0
  divisors : ∀{r} (s:B.S (r+1)) (a:B.X s) (j:Fin (r+1)), (fun i=>B.C s a i j)≠0→
    Nonempty (DivisorAbove B s a j)
  value : ∀a,∀ᶠ t in 𝓝 (0:Vec d),Torus t→∃w∈W,∀i,w.2 i=chartMonomial (B.C main a) (B.u main a) i t
  openTest : MvPolynomial (Signals n) ℂ
  meets : ∃w∈W,eval (signals w) openTest≠0
  inverse : ∀w∈W,eval (signals w) openTest≠0→∃a:B.X main,a∈B.R main ∧ B.C main a=0 ∧
    ∃v:Vec n→Vec d,AnalyticAt ℂ v w.2 ∧ v w.2=0 ∧
      ∀ᶠ z in 𝓝 w.2,(w.1,z)∈W→∀i,B.u main a i (v z)=z i

/-- The compact-model route to the literal GoodDirection on the original
initial component. The generic locus used for the actual immersion is
chosen AFTER the model, not assumed in advance for all W-points. -/
theorem goodDirection_of_compact_model {V W:Set (Point (d+2))} {R} {X:Set (Vec (d+2))}
    (M:CompactLogModel d W) (fib:FiberModel V R W) (hx:InitialComponent V X)
    (ft:FiberTest W X) : GoodDirection W X := by
  obtain ⟨B,t,O,s,op,hy,br,rk,sub,_,_,th⟩:=fiber_test_on_tangent hx ft
  let H:=chartTangent s (imaginaryBase t)
  obtain ⟨P,ker⟩:=quotient_volume H rk
  obtain ⟨w,hw,test,_,p,l,al,mem,inj,dis⟩:=generic_complementary_log_tangent fib H rk th
    (fun _:Unit=>M.openTest) (fun _=>M.meets)
  obtain ⟨a,reg,ac,v,av,v0,uv⟩:=M.inverse w hw (test ())
  let y:=translatedExpo w l p
  have an:AnalyticAt ℂ y p:=translatedExpo_analytic w l p al
  have yp : y p=w.2 := translatedExpo_self ..
  have ty : Tendsto y (𝓝 p) (𝓝 w.2) := yp ▸ an.continuousAt.tendsto
  have vol := transfer_at_lift P w (fib.closed.1 w hw) l p al
    (volume_on_tangent P ker _ inj dis) (M.B.u M.main a) (M.B.analytic M.main a) (M.B.unit M.main a)
    (v ∘ y) ((yp ▸ av).differentiableAt.comp p an.differentiableAt) (show v (y p)=0 by rw [yp,v0])
    (fun i=>by
      filter_upwards [ty.eventually uv,mem] with z hz mz
      exact (hz mz i).symm)
  have eq : chartMonomial (M.B.C M.main a) (M.B.u M.main a)=M.B.u M.main a := by
    rw [ac];funext i x;simp [chartMonomial,monMap,chi]
  have v' : ∀ᶠ z in 𝓝 (M.B.e M.main a a), invariantForm P (chartMonomial (M.B.C M.main a) (M.B.u M.main a)) z axis ≠0 := by
    rwa [M.B.centered,eq]
  have kill : P*castOrders (M.B.A M.main)=0 := by
    rw [M.noGauge];ext i j;simp [Matrix.mul_apply,castOrders]
  obtain ⟨b,hb⟩:=compact_strata_corner M.B M.divisors M.main P kill a a reg (M.B.src M.main a) v'
  apply good_direction_of_corner fib hx H rk sub (M.B.C M.main b) _
    (quotient_injective_of_order_det H P ker.ge _ hb)
  refine ⟨fun z i=>M.B.u M.main b i z,continuousAt_pi.mpr (fun i=>(M.B.analytic M.main b i).continuousAt),
    M.B.unit M.main b,?_⟩
  filter_upwards [M.value b] with x h tx
  obtain ⟨z,hz,e⟩:=h tx
  exact ⟨z,hz,funext e⟩

end EAC.ResultI.StrictCone.Atlas15
end
