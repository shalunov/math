module
public import WeightedActualOffWall15
public import WeightedRowGram15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def allRow (v:Vec n):Vec n→L[ℂ]ℂ:=∑i,v i • projRow i
theorem allRow_axis (v:Vec n)(i:Fin n):allRow v (StrictCone.axis i)=v i:=by
  simp [allRow,ContinuousLinearMap.sum_apply,proj_axis_eq,mul_ite]
abbrev AllIndex (n:ℕ):=TestLabel n ⊕ ((Fin n→ℚ)×(Fin n→ℚ))
def allPoly:AllIndex n→Normal14.BP n
  | .inl s=>testPoly s
  | .inr ⟨u,v⟩=>linearPoly (allRow (ratComplexRow u v))

structure PositiveRealization (T:ThreeData n I J) extends MatrixRealization T where
  md:∀i,Measurable (D i)
  mm:∀i j,Measurable (M i j)
  positive:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v)

namespace ThreeData
theorem all_form (T:ThreeData n I J)(m:ℕ)(v:Vec n)(g:C_c(Vec n,ℝ)):
    T.act m (linearPoly (allRow v)) (linearPoly (allRow v)) (realCC g)=
      rowForm (fun i j=>T.act m (X i) (X j) (realCC g)) v v:=by
  simpa only [rowForm,act,allRow_axis] using levi_tail_expand T.prime T.upper T.π (allRow v) (allRow v)
    (realCC g) (wall T.A (width m)) (wall T.B (width m)) (realCC_cont g) (realCC_compact g) (wall_smooth ..) (wall_smooth ..)

theorem all_bank (T:ThreeData n I J)(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    ∃μ:Measure (Vec n),IsFiniteMeasure μ ∧ ∃D:AllIndex n→Vec n→ℝ,
     (∀s,Measurable (D s)) ∧ (∀s x,0≤D s x) ∧ (∀s,LocallyIntegrable (D s) μ) ∧
     ∀s (g:C_c(Vec n,ℝ)),Tendsto (fun m=>(T.act m (allPoly s) (allPoly s) (realCC g)).re) U (𝓝 (∫x,D s x*g x ∂μ)):=by
  have obs(s:AllIndex n):=diagonal_measure T.prime T.upper T.π T.closed (fun _:Fin 1=>allPoly s) T.A T.B U late
  choose ν _ fin vals _ using obs
  obtain ⟨μ,uf,D,dm,dp,dl,int,_⟩:=countable_measure_densities ν fin
  refine ⟨μ,uf,D,dm,dp,dl,fun s g=>?_⟩
  rw [int];exact vals s g

theorem form_local16 (μ:Measure (Vec n)) (M:Fin n→Fin n→Vec n→ℂ)(li:∀i j,LocallyIntegrable (M i j) μ)(v:Vec n):
    LocallyIntegrable (fun x=>rowForm (fun i j=>M i j x) v v) μ:=by
  apply locallyIntegrable_iff.mpr;intro K kc
  apply integrable_finsetSum;intro i _;apply integrable_finsetSum;intro j _
  exact ((li i j).integrableOn_isCompact kc).const_mul _

theorem form_eval16 (μ:Measure (Vec n)) (M:Fin n→Fin n→Vec n→ℂ)(li:∀i j,LocallyIntegrable (M i j) μ)(v:Vec n)(f:Vec n→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    (∫x,f x*rowForm (fun i j=>M i j x) v v ∂μ)=rowForm (fun i j=>∫x,f x*M i j x ∂μ) v v:=by
  let h:=fun (i j:Fin n) x=>f x*M i j x
  have it i j:Integrable (h i j) μ:=(li i j).integrable_smul_left_of_hasCompactSupport fc fk
  have eq:(fun x=>f x*rowForm (fun i j=>M i j x) v v)=fun x=>∑i,∑j,(v i*conj (v j))*h i j x:=by
    funext x;simp only [rowForm,Finset.mul_sum,h];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [eq,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(it i j).const_mul _))]
  apply Finset.sum_congr rfl;intro i _;rw [integral_finsetSum _ (fun j _=>(it i j).const_mul _)];simp only [integral_const_mul];rfl
end ThreeData
end EAC.ResultI.Weighted15.Fan
end
