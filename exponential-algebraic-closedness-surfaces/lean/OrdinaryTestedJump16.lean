module
public import OrdinaryLayerJump16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {d a e:ℕ} {W:Set (Point (a+1))}
theorem door_cont (b:Bool):Continuous (door b):=continuous_iff_continuousAt.mpr (fun t=>(door_deriv b t).continuousAt)
theorem jump_cont {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(ε:ℝ)
    (X Y A B C:WeightCone (a+1))(i:↥D.walls):Continuous (jumpLayer D l₀ l₁ τ ε X Y A B C i):=by
  unfold jumpLayer;apply continuous_finsetSum;intro s hs
  apply Continuous.mul _ (boundary_cont _ L _ _ _ τ sf _ _ _ _ _)
  apply Continuous.mul _ continuous_const
  unfold partialBlend blend;apply continuous_finsetProd;intro j hj
  exact (door_cont (s j)).comp (((j.val.comp (realRows L.frame)).continuous_of_finiteDimensional).div_const ε)

theorem tested_jump {L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)(simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)
    (l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(X Y A B C:WeightCone (a+1))
    (Ψ:WeightCone (a+1)→ℝ)(pc:Continuous Ψ)(comp:HasCompactSupport Ψ)
    (ε:ℕ→ℝ)(pos:∀k,0<ε k)(sm:Tendsto ε atTop (𝓝 0))(i:↥D.walls):
    let f:=i.val.comp (realRows L.frame)
    Tendsto (fun k=>∫x,(ε k)⁻¹*layerKernel (f x/ε k)*(Ψ x*jumpLayer D l₀ l₁ τ (ε k) X Y A B C i x)) atTop (𝓝 0):=by
  intro f;have fn:f≠0:=by
    intro eq;apply D.reduced;convert i.2 using 1;symm;apply LinearMap.ext;intro v
    obtain ⟨z,hit⟩:=L.project_onto m v;rw [←hit];exact LinearMap.congr_fun eq z
  obtain ⟨p,tr⟩:∃p:Fin (a+1),f (axis p)≠0:=by by_contra! all;apply fn;ext k;exact all k
  let bc:=fun (s:Code D.walls)(x:WeightCone (a+1))=>boundaryValue f (twoForm L (D.mass s) l₀ l₁ τ X Y x) A B C
  let M:=fun x:WeightCone (a+1)=>‖Ψ x‖*(∑s:Code D.walls,‖bc s x‖)
  have mc:Continuous M:=pc.norm.mul (continuous_finsetSum _ (fun s _=>(boundary_cont _ L _ _ _ τ sf _ _ _ _ _).norm))
  have mk:HasCompactSupport M:=comp.norm.mul_right
  obtain ⟨B₀,bound⟩:=mk.exists_bound_of_continuousOn mc.continuousOn
  have bg (x):M x≤max B₀ 0:=by
    by_cases yes:x∈tsupport M
    · exact (le_abs_self _).trans ((bound x yes).trans (le_max_left ..))
    rw [image_eq_zero_of_notMem_tsupport yes];exact le_max_right ..
  have limKernel:Continuous layerKernel:=(Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by simp)
  obtain ⟨K,hK⟩:= (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn limKernel.continuousOn
  have kbd(s):|layerKernel s|≤max K 0:=by
    by_cases yes:|s|≤1
    · exact (hK _ (abs_le.mp yes)).trans (le_max_left ..)
    rw [kernel_off _ (lt_of_not_ge yes),abs_zero];exact le_max_right .. 
  obtain ⟨R,large⟩:=comp.isBounded.subset_closedBall (0:WeightCone (a+1))
  refine layer_vanish f p tr ε pos layerKernel limKernel (fun k x=>Ψ x*jumpLayer D l₀ l₁ τ (ε k) X Y A B C i x) (fun k=>pc.mul (jump_cont D l₀ l₁ τ sf _ X Y A B C i)) (max K 0) (max B₀ 0) R 1 kbd ?_ kernel_off ?_ ?_
  · intro k x
    rw [abs_mul];apply le_trans _ (bg x);apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans;apply Finset.sum_le_sum;intro s hs
    have r:=blend_bound (Finset.univ.erase i) s (fun j:↥D.walls=>j.val (realRows L.frame x)/ε k)
    have sg:|parity (s i)|=1:=by cases h:s i <;> simp [parity,h]
    simp only [abs_mul,sg,mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact (abs_of_nonneg r.1).le.trans r.2)
  · intro k z far;have out:z∉tsupport Ψ:=fun h=>far.not_ge (by simpa using large h)
    simp [image_eq_zero_of_notMem_tsupport out]
  filter_upwards [D.ae_one_wall m simple i p tr] with y other t
  let z:=fun k=>wallLift f p y (ε k*t)
  let x:=wallLift f p y 0
  have lim:Tendsto z atTop (𝓝 x):=by
    have h:Tendsto (fun k=>(y,ε k*t)) atTop (𝓝 (y,(0:ℝ))):=tendsto_const_nhds.prodMk_nhds (by simpa using sm.mul_const t)
    exact (wallLift_cont f p).continuousAt.tendsto.comp h
  have vanish:=jump_tends_zero D m ih i l₀ l₁ τ sf X Y A B C ε pos sm z x lim (wallLift_read f p tr y 0) other
  simpa only [mul_zero,Function.comp_apply,z] using (pc.continuousAt.tendsto.comp lim).mul vanish
end EAC.ResultI.StrictCone.Newton16
end
