module
public import StrictFirstGenuineBank16
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows
variable {F K:Type}[Field F][Field K][Algebra F K]{ι:Type}[Countable ι]
theorem scalar_bad_countable (L:ι→IntermediateField F K)(x y:K)
    (gen:∀i,¬(IsAlgebraic (L i) x ∧ IsAlgebraic (L i) y))
    {C:Type} [Field C] [Uncountable C](j:C→+*F):
    ∃bad:Set C,bad.Countable ∧ ∀c∉bad,∀i,Transcendental (L i) (x+algebraMap F K (j c)*y):=by
  classical
  let u (c:C):=algebraMap F K (j c)
  let bad (i:ι):Set C:={c|IsAlgebraic (L i) (x+u c*y)}
  have pair (i:ι): (bad i).Subsingleton:=by
    intro c hc d hd;by_contra neq
    let A:=algebraicClosure (L i) K
    have k (c:C):u c∈A:=by
      change algebraMap F K (j c)∈A
      exact (show algebraMap (L i) K ⟨algebraMap F K (j c),(L i).algebraMap_mem _⟩∈A from A.algebraMap_mem _)
    have hsub:=A.sub_mem (mem_algebraicClosure_iff.mpr hc) (mem_algebraicClosure_iff.mpr hd)
    have une:u c-u d≠0:=sub_ne_zero.mpr (fun h=>neq (j.injective ((algebraMap F K).injective h)))
    have rep:(x+u c*y)-(x+u d*y)=(u c-u d)*y:=by ring
    rw [rep] at hsub
    have hdiv:=A.div_mem hsub (A.sub_mem (k c) (k d))
    have yy:y∈A:=by simpa [mul_div_cancel_left₀ _ une] using hdiv
    have hxm:=A.sub_mem (mem_algebraicClosure_iff.mpr hc) (A.mul_mem (k c) yy)
    exact gen i ⟨mem_algebraicClosure_iff.mp (by simpa using hxm),mem_algebraicClosure_iff.mp yy⟩
  have cnt:(⋃i,bad i).Countable:=countable_iUnion (fun i=>(pair i).countable)
  exact ⟨_,cnt,fun c nc i h=>nc (mem_iUnion.mpr ⟨i,h⟩)⟩
theorem rows_bad (x:ι→K)(free:∀i,Transcendental F (x i))(v:Fin 2→K)(ind:AlgebraicIndependent F v)
    {C:Type}[Field C][Uncountable C](j:C→+*F):∃bad:Set C,bad.Countable ∧∀c∉bad,
      let z:=v 0+algebraMap F K (j c)*v 1
      let T:=IntermediateField.adjoin F {z}
      ∀i,Transcendental (algebraicClosure T K) (x i):=by
  let L(i):=IntermediateField.adjoin F {x i}
  have cap(i):trdeg F (L i)≤1:=by simpa [L] using generated_degree (F:=F) ({x i}:Set K)
  obtain ⟨bad,cnt,avoid⟩:=scalar_bad_countable L (v 0) (v 1) (fun i=>rank_two_escapes (cap i) v ind) j
  refine ⟨bad,cnt,?_⟩;intro c hc z T i
  exact (Algebra.IsAlgebraic.transcendental_iff T (algebraicClosure T K)).mp (transcendence_swap (x i) z (free i) (avoid c hc i))
theorem clock_bad (v:Fin 3→K)(ind:AlgebraicIndependent F v)(x:ι→K)(free:∀i,Transcendental F (x i))
    (clock:∀i,Transcendental (IntermediateField.adjoin F {x i}) (v 0)) [Uncountable F]:
    ∃bad:Set F,bad.Countable ∧∀c∉bad,let T:=IntermediateField.adjoin F {v 0}
      let z:=v 1+algebraMap F K c*v 2
      ∀i,Transcendental (algebraicClosure (IntermediateField.adjoin T {z}) K) (x i):=by
  let T:=IntermediateField.adjoin F {v 0}
  have fr(i):Transcendental T (x i):=transcendence_swap _ _ (free i) (clock i)
  obtain ⟨bad,cnt,a⟩:=rows_bad (F:=T) x fr (fun i:Fin 2=>v i.succ) (parameters_over_clock v ind) (algebraMap F T)
  exact ⟨bad,cnt,a⟩
end EAC.ResultI.Weighted15.Leaf16.First
end
