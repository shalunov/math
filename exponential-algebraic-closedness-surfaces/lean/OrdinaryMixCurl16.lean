module
public import OrdinaryWeightDerivative16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {n d:ℕ} {W:Set (Point n)}
def jumpLayer {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(ε:ℝ)(X Y A B C:WeightCone n)(j:↥D.walls)(x:WeightCone n):ℝ:=
  let P:=fun k:↥D.walls=>k.val.comp (realRows L.frame)
  ∑s:Code D.walls,partialBlend j s (fun k=>P k x/ε)*parity (s j)*boundaryValue (P j) (twoForm L (D.mass s) l₀ l₁ τ X Y x) A B C

theorem mixture_curl {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(ε:ℝ)(X Y A B C x:WeightCone n):
    let P:=fun k:↥D.walls=>k.val.comp (realRows L.frame)
    (fderiv ℝ (mixture D l₀ l₁ τ ε X Y B C) x A)-
    (fderiv ℝ (mixture D l₀ l₁ τ ε X Y A C) x B)+
    (fderiv ℝ (mixture D l₀ l₁ τ ε X Y A B) x C)=
    ∑j:↥D.walls,ε⁻¹*layerKernel (P j x/ε)*jumpLayer D l₀ l₁ τ ε X Y A B C j x:=by
  intro P
  let F:=fun s=>transverse L (D.mass s) l₀ l₁ τ X Y
  let w:=weight P ε
  let V:=fun s=>twoForm L (D.mass s) l₀ l₁ τ X Y x
  calc _=∑s:Code D.walls,(fderiv ℝ (w s) x A*F s B C x - fderiv ℝ (w s) x B*F s A C x + fderiv ℝ (w s) x C*F s A B x):=by
         simp only [mixture_deriv D l₀ l₁ τ sf,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
         apply Finset.sum_congr rfl;intro s hs
         have closed:=transverse_closed L (D.mass s) l₀ l₁ τ sf X Y A B C x
         change _=fderiv ℝ (weight P ε s) x A*F s B C x-fderiv ℝ (weight P ε s) x B*F s A C x+fderiv ℝ (weight P ε s) x C*F s A B x
         dsimp only [F]
         linear_combination weight P ε s x*closed
       _=∑s:Code D.walls,∑j:↥D.walls,(ε⁻¹*layerKernel (P j x/ε))*(partialBlend j s (fun k=>P k x/ε)*parity (s j)*boundaryValue (P j) (V s) A B C):=by
         apply Finset.sum_congr rfl;intro s hs
         simp only [w,weight_deriv,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
         apply Finset.sum_congr rfl;intro j hj;unfold boundaryValue;dsimp only [V,F]
         simp only [twoForm_val];ring
       _=_:=by rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j hj;rw [jumpLayer,Finset.mul_sum]
end EAC.ResultI.StrictCone.Newton16
end
