module
public import OrdinaryCycleSlot16
public import OrdinarySmoothedCycle16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16
variable {p n d e:ℕ} {W:Set (Point n)}
def imRead (p:ℕ):Vec p→L[ℝ]WeightCone p:=ContinuousLinearMap.pi
    (fun i=>Complex.imCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℂ) i))
def column (R:Branch p n)(i:Fin p):=R (Pi.single i 1)
def readField (R:Branch p n)(f:WeightCone n→ℝ)(x:Vec p):ℂ:=f (R (imRead p x))
theorem read_smooth (R:Branch p n){f:WeightCone n→ℝ}(sf:ContDiff ℝ ∞ f):Smooth (readField R f):=
  Complex.ofRealCLM.contDiff.comp (sf.comp (R.toContinuousLinearMap.comp (imRead p)).contDiff)
theorem read_dz (R:Branch p n){f:WeightCone n→ℝ}(sf:Differentiable ℝ f)(i:Fin p)(x:Vec p):
    dz i (readField R f) x=(-Complex.I/2)*(testDeriv f (column R i) (R (imRead p x)):ℂ):=by
  let D:=R.toContinuousLinearMap.comp (imRead p)
  have hd:HasFDerivAt (readField R f) (Complex.ofRealCLM.comp ((fderiv ℝ f (D x)).comp D)) x:=
    Complex.ofRealCLM.hasFDerivAt.comp x ((sf (D x)).hasFDerivAt.comp x D.hasFDerivAt)
  have z:imRead p (StrictCone.axis i)=0:=by ext k;by_cases ki:k=i <;>simp [StrictCone.axis,imRead,Pi.single_apply,ki]
  have u:imRead p (Complex.I • StrictCone.axis i)=Pi.single i 1:=by ext k;by_cases ki:k=i <;>simp [StrictCone.axis,imRead,Pi.single_apply,ki]
  rw [dz_eq,dZ,hd.fderiv];simp only [ContinuousLinearMap.comp_apply,D,z,map_zero,u]
  change ((0:ℂ)-Complex.I*(testDeriv f (column R i) (R (imRead p x)):ℂ))/2=_;ring
theorem mollified_flip {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(κ:WeightCone n→ℝ)
    (X Y A B:WeightCone n):
    mollified D l₀ l₁ τ κ X Y B A= -mollified D l₀ l₁ τ κ X Y A B:=by
  funext x;change (∫z,hard D l₀ l₁ τ X Y B A z*κ (x-z))= -(∫z,hard D l₀ l₁ τ X Y A B z*κ (x-z))
  rw [←integral_neg];apply integral_congr_ae;apply ae_of_all;intro z
  have eq:hard D l₀ l₁ τ X Y B A z= -hard D l₀ l₁ τ X Y A B z:=by
    unfold hard transverse;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j jf
    simp only [stripBlade_eq,detPair];ring
  dsimp only;rw [eq,neg_mul]
theorem mollified_cyclic {a:ℕ}{W:Set (Point (a+1))}{L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)
    (κ:WeightCone (a+1)→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ 1 κ)(X Y A B C x:WeightCone (a+1)):
    testDeriv (mollified D l₀ l₁ τ κ X Y B C) A x+
    testDeriv (mollified D l₀ l₁ τ κ X Y C A) B x+
    testDeriv (mollified D l₀ l₁ τ κ X Y A B) C x=0:=by
  rw [mollified_flip D l₀ l₁ τ κ X Y A C];simp only [testDeriv,fderiv_neg,ContinuousLinearMap.neg_apply]
  simpa only [testDeriv,sub_eq_add_neg] using mollified_closed D m ih simple l₀ l₁ τ sf κ ks cs X Y A B C x
end EAC.ResultI.StrictCone.Newton16
end
