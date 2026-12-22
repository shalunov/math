module
public import OrdinarySoftSigns16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d n:ℕ} {W:Set (Point n)} {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem door_bound (b:Bool)(t:ℝ):0≤door b t ∧ door b t≤1:=by
  have l:=Real.smoothTransition.nonneg t;have h:=Real.smoothTransition.le_one t
  cases b <;> simp [door] <;> constructor <;> linarith
theorem blend_bound (I:Finset ι)(s:ι→Bool)(q:ι→ℝ):0≤blend I s q ∧ blend I s q≤1:=by
  exact ⟨Finset.prod_nonneg fun j _=>(door_bound _ _).1,Finset.prod_le_one₀ (fun j _=>(door_bound _ _).1) (fun j _=>(door_bound _ _).2)⟩
def weight (P:ι→Cut n)(ε:ℝ)(s:ι→Bool)(x:WeightCone n):ℝ:=blend Finset.univ s (fun j=>P j x/ε)
theorem door_linear (P:Cut n)(ε:ℝ)(b:Bool)(x:WeightCone n):
    HasFDerivAt (fun z=>door b (P z/ε)) ((ε⁻¹*parity b*layerKernel (P x/ε)) • P.toContinuousLinearMap) x:=by
  let p:=ε⁻¹ • P.toContinuousLinearMap
  have eq (z):p z=P z/ε:=by simp [p,div_eq_mul_inv,mul_comm]
  have h:HasFDerivAt (fun z=>door b (p z)) ((parity b*layerKernel (p x)) • p) x:=(door_deriv b (p x)).comp_hasFDerivAt x p.hasFDerivAt
  simp_rw [eq] at h
  convert h using 1;ext z;simp [p,smul_eq_mul];ring

theorem weight_diff (P:ι→Cut n)(ε:ℝ)(s:ι→Bool):Differentiable ℝ (weight P ε s):=by
  intro x;exact (HasFDerivAt.finsetProd (u:=Finset.univ) fun j _=>door_linear (P j) ε (s j) x).differentiableAt
theorem weight_deriv (P:ι→Cut n)(ε:ℝ)(s:ι→Bool)(x A:WeightCone n):
    fderiv ℝ (weight P ε s) x A = ∑j:ι,partialBlend j s (fun k=>P k x/ε)*
      (ε⁻¹*parity (s j)*layerKernel (P j x/ε))*(P j A):=by
  have h:=HasFDerivAt.finsetProd (u:=Finset.univ) fun j _=>door_linear (P j) ε (s j) x
  have k:=congrArg (fun F:WeightCone n→L[ℝ]ℝ=>F A) h.fderiv
  refine k.trans ?_
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl;intro j hj
  change (∏i∈Finset.univ.erase j,door (s i) (P i x/ε))*((ε⁻¹*parity (s j)*layerKernel (P j x/ε))*(P j A))=_
  unfold partialBlend blend;ring

theorem transverse_diff (L:Layout W d)(a:Branch d n→ℕ)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)
    (X Y U V:WeightCone n):Differentiable ℝ (transverse L a l₀ l₁ τ X Y U V):=by
  intro x;unfold transverse
  apply DifferentiableAt.fun_sum;intro j hj
  exact ((sf _).comp x (quotientMap L.frame j l₀ l₁).differentiableAt).const_mul _
def mixture {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(ε:ℝ)(X Y U V x:WeightCone n):ℝ:=
  ∑s:Code D.walls,weight (fun j:↥D.walls=>j.val.comp (realRows L.frame)) ε s x*transverse L (D.mass s) l₀ l₁ τ X Y U V x

theorem mixture_deriv {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(ε:ℝ)(X Y U V x T:WeightCone n):
    let P:=fun j:↥D.walls=>j.val.comp (realRows L.frame)
    (fderiv ℝ (mixture D l₀ l₁ τ ε X Y U V) x T)=
    ∑s:Code D.walls,(fderiv ℝ (weight P ε s) x T*transverse L (D.mass s) l₀ l₁ τ X Y U V x+
      weight P ε s x*fderiv ℝ (transverse L (D.mass s) l₀ l₁ τ X Y U V) x T):=by
  intro P;let K:=fun (s:Code D.walls)(y:WeightCone n)=>weight P ε s y*transverse L (D.mass s) l₀ l₁ τ X Y U V y
  change fderiv ℝ (fun y=>∑s:Code D.walls,K s y) x T=_
  rw [fderiv_fun_sum (A:=K) (u:=Finset.univ) (x:=x) (fun s _=>(weight_diff P ε s x).mul (transverse_diff L (D.mass s) l₀ l₁ τ sf X Y U V x))]
  simp only [ContinuousLinearMap.sum_apply];apply Finset.sum_congr rfl;intro s _
  change (fderiv ℝ (weight P ε s * transverse L (D.mass s) l₀ l₁ τ X Y U V) x) T=_
  rw [fderiv_mul (weight_diff P ε s x) (transverse_diff L (D.mass s) l₀ l₁ τ sf X Y U V x)]
  simp [smul_eq_mul,add_comm,mul_comm,P]
end EAC.ResultI.StrictCone.Newton16
end
