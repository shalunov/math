module
public import WeightedMovingEnergy15
public import WeightedNewtonRegular15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} [Fintype I] [Nonempty I]

def rowSpeed (p:I→Fin m→ℚ) (v:Fin m→ℝ) (i:I):ℝ:=residueLinear v (p i)
theorem rowSpeed_cont (p:I→Fin m→ℚ) (i:I):Continuous fun v:Fin m→ℝ=>rowSpeed p v i:=by
  simp only [rowSpeed,residueLinear_apply];fun_prop
theorem score_row (p:I→Fin m→ℚ) (A:I→Vec n→L[ℂ]ℂ) (Y:Vec n→Fin m→ℝ)
    (eval_row:∀k x,(A k x).im=residueLinear (Y x) (p k)) (v:Fin m→ℝ) (k:I) (x:Vec n) (s:ℝ):
    score A (rowSpeed p v) k x s=residueLinear (Y x+s • v) (p k):=by
  simp only [score,rowSpeed,eval_row,residueLinear_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro j _;ring

/-- The velocity is chosen in the true displacement block. An open family
of physical velocities achieves the entire maximizing face, even if the edge
contains additional support rows. -/
theorem physical_velocities (p:I→Fin m→ℚ) (A:I→Vec n→L[ℂ]ℂ) (Y:Vec n→Fin m→ℝ)
    (eval_row:∀k x,(A k x).im=residueLinear (Y x) (p k)) (i j:I) (edge:NewtonWall p i j)
    (x₀:Vec n) (nx:((A i-A j) x₀).im≠0):
    ∃v₀:Fin m→ℝ,∀ᶠ v in 𝓝 v₀, rowSpeed p v i≠rowSpeed p v j ∧ FaceAt A (rowSpeed p v) i j x₀:=by
  obtain ⟨_,c,tie,top,line⟩:=edge
  let w:=asWeight c
  let v₀:=w-Y x₀
  let V:=rowSpeed p
  have ev (k:I):score A (V v₀) k x₀ 1=(c (p k):ℝ):=by
    rw [score_row p A Y eval_row,one_smul,show Y x₀+v₀=w by dsimp [v₀];abel];exact realizesWeight .. 
  have eq:score A (V v₀) i x₀ 1=score A (V v₀) j x₀ 1:=(ev i).trans ((congrArg Rat.cast tie.symm).trans (ev j).symm)
  have ne:V v₀ i≠V v₀ j:=by
    intro eq';apply nx;simp only [ContinuousLinearMap.sub_apply,Complex.sub_im]
    simp only [score,mul_one,eq'] at eq;linarith
  let τ:=fun v=>tieTime A (V v) i j x₀
  have vt:τ v₀=1:=by
    change -(_-_)/(_-_)=1
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr;simp only [score,mul_one] at eq;linarith
  have vc:ContinuousAt τ v₀:=continuousAt_const.div ((rowSpeed_cont p i).continuousAt.sub (rowSpeed_cont p j).continuousAt) (sub_ne_zero.mpr ne)
  have sc (k:I):ContinuousAt (fun v=>score A (V v) k x₀ (τ v)) v₀:=continuousAt_const.add ((rowSpeed_cont p k).continuousAt.mul vc)
  have keep (k:I):∀ᶠ v in 𝓝 v₀, c (p k)<c (p i)→score A (V v) k x₀ (τ v)<score A (V v) i x₀ (τ v):=by
    by_cases lt:c (p k)<c (p i)
    · apply ((sc k).eventually_lt (sc i) (show score A (V v₀) k x₀ (τ v₀)<score A (V v₀) i x₀ (τ v₀) by rw [vt,ev,ev];exact_mod_cast lt)).mono
      exact fun _ h _=>h
    · exact Eventually.of_forall fun _ z=>(lt z).elim
  refine ⟨v₀,?_⟩
  filter_upwards [eventually_all.mpr keep,((rowSpeed_cont p i).sub (rowSpeed_cont p j)).continuousAt.eventually_ne (sub_ne_zero.mpr ne)] with v keep nz
  refine ⟨sub_ne_zero.mp nz,?_⟩;intro k
  rcases (top k).eq_or_lt with e|l
  · obtain ⟨θ,he⟩:=line k e
    refine Or.inr ⟨θ,fun x s=>?_⟩
    simp only [score_row p A Y eval_row]
    let H:=residueLinear (Y x+s • v)
    have al:=congrArg H he
    simp only [map_sub,map_smul,Rat.smul_def,smul_eq_mul] at al
    change H (p k)=_;change H (p k)-H (p i)=(θ:ℝ)*(H (p j)-H (p i)) at al
    linarith
  · exact Or.inl (keep k l)

theorem velocity_avoid {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (v₀:V) {Good:V→Prop} (hg:∀ᶠ v in 𝓝 v₀,Good v) {K:Type} [Finite K] (F:K→Submodule ℝ V) (proper:∀k,F k≠⊤):
    ∃v:V,Good v ∧ ∀k,v∉F k:=by
  have den (k:K):Dense ((F k:Set V)ᶜ):=interior_eq_empty_iff_dense_compl.mp (not_nonempty_iff_eq_empty.mp (fun h=>proper k ((F k).eq_top_of_nonempty_interior' h)))
  have all:=dense_iInter_of_isOpen (fun k=>(F k).closed_of_finiteDimensional.isOpen_compl) den
  obtain ⟨v,hv,vf⟩:=mem_closure_iff_nhds.mp (all v₀) _ hg
  exact ⟨v,hv,fun k=>mem_iInter.mp vf k⟩
end EAC.ResultI.Weighted15.Fan
end
