module
public import OrdinaryMixCurl16
public import OrdinaryAlmostEveryFace16
public import OrdinaryLayerLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {a n d e:ℕ} {W:Set (Point n)}
theorem boundary_cont (h:Cut n)(L:Layout W d)(c:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)
    (sf:Differentiable ℝ τ)(X Y A B C:WeightCone n):
    Continuous (fun x=>boundaryValue h (twoForm L c l₀ l₁ τ X Y x) A B C):=by
  simp only [boundaryValue,twoForm_val]
  exact ((continuous_const.mul (transverse_diff L c l₀ l₁ τ sf X Y B C).continuous).sub (continuous_const.mul (transverse_diff L c l₀ l₁ τ sf X Y A C).continuous)).add
     (continuous_const.mul (transverse_diff L c l₀ l₁ τ sf X Y A B).continuous)

theorem jump_tends_zero {L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)
    (j:↥D.walls)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(X Y A B C:WeightCone n)
    (ε:ℕ→ℝ)(pos:∀k,0<ε k)(sm:Tendsto ε atTop (𝓝 0))
    (z:ℕ→WeightCone n)(x:WeightCone n)(toZ:Tendsto z atTop (𝓝 x))
    (wall:realRows L.frame x∈j.val.ker)(other:∀k:↥D.walls,k≠j→k.val (realRows L.frame x)≠0):
    Tendsto (fun k=>jumpLayer D l₀ l₁ τ (ε k) X Y A B C j (z k)) atTop (𝓝 0):=by
  let P:=fun i:↥D.walls=>i.val.comp (realRows L.frame)
  let code:=label D.walls (realRows L.frame x)
  let K:=fun (s:Code D.walls)(y:WeightCone n)=>boundaryValue (P j) (twoForm L (D.mass s) l₀ l₁ τ X Y y) A B C
  have limB (b:Bool):Tendsto (fun k=>K (replace j code b) (z k)) atTop (𝓝 (K (replace j code b) x)):=
     ((boundary_cont (P j) L _ _ _ τ sf X Y A B C).continuousAt (x:=x)).tendsto.comp toZ
  have eq (b:Bool):replace j code b=switch D.walls j (realRows L.frame x) b:=by
    funext i;by_cases ji:i=j <;> simp [replace,Function.update,switch,code,label,ji]
  have z0:K (replace j code true) x-K (replace j code false) x=0:=by
    rw [eq,eq,sub_eq_zero];exact D.boundary_agrees m ih j _ wall other l₀ l₁ τ X Y x wall A B C
  rw [←z0]
  apply ((limB true).sub (limB false)).congr'
  have event:=omit_stable j (fun i=>P i x) (fun k i=>P i (z k)) ε pos sm
       (fun i=>(P i).continuous_of_finiteDimensional.continuousAt.tendsto.comp toZ) other
  filter_upwards [event] with k ex
  unfold jumpLayer;dsimp only
  calc _=∑s:Code D.walls,(if ∀i,i≠j→s i=code i then 1 else 0)*parity (s j)*K s (z k):=(sign_contraction j code (fun s=>K s (z k))).symm
       _=_:=by apply Finset.sum_congr rfl;intro s hs;exact congrArg (fun t:ℝ=>t*parity (s j)*K s (z k)) (ex s).symm
end EAC.ResultI.StrictCone.Newton16
end
