module
public import WeightedLeafProducts16
public import Mathlib.FieldTheory.AlgebraicClosure
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Leaf16
variable {F K:Type} [Field F] [Field K] [Algebra F K] {ι:Type} [Countable ι]

/-- Each offending row rules out at most one constant slope; this selects
one projection before making *all* the countably many row tests. -/
theorem generic_scalar_pencil (L:ι→IntermediateField F K)(x y:K)
    (gen:∀i,¬(IsAlgebraic (L i) x ∧ IsAlgebraic (L i) y))
    {C:Type} [Field C] [Uncountable C](j:C→+*F):
    ∃c:C,∀i,Transcendental (L i) (x+algebraMap F K (j c)*y):=by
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
  obtain ⟨c,nc⟩:=(Set.nonempty_compl.mpr (fun e=>Set.not_countable_univ (α:=C) (e ▸ cnt)))
  exact ⟨c,fun i h=>nc (mem_iUnion.mpr ⟨i,h⟩)⟩

theorem rank_two_escapes {L:IntermediateField F K}(bound:trdeg F L≤1)(v:Fin 2→K)
    (ind:AlgebraicIndependent F v):¬(IsAlgebraic L (v 0)∧ IsAlgebraic L (v 1)):=by
  rintro ⟨h0,h1⟩
  let A:=algebraicClosure L K
  letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq fun _=>rfl
  let φ:A→ₐ[F]K:={__:=A.subtype,commutes':=fun _=>rfl}
  have mem(i):v i∈A:=by fin_cases i <;> exact mem_algebraicClosure_iff.mpr (by assumption)
  let w(i):A:=⟨v i,mem i⟩
  have hin:AlgebraicIndependent F w:=AlgebraicIndependent.of_comp φ ind
  have lo:(2:Cardinal)≤trdeg F A:=by simpa using hin.cardinalMk_le_trdeg
  have zero : trdeg L A=0:=trdeg_eq_zero_iff.mpr (inferInstanceAs (Algebra.IsAlgebraic L A))
  have same:trdeg F A=trdeg F L:=by rw [←trdeg_add_eq F L,zero,add_zero]
  rw [same] at lo
  exact (by norm_num : ¬(2:Cardinal)≤1) (lo.trans bound)

theorem simultaneous_generic_projection (L:ι→IntermediateField F K)(bd:∀i,trdeg F (L i)≤1)
    (v:Fin 2→K)(ind:AlgebraicIndependent F v){C:Type}[Field C][Uncountable C](j:C→+*F):
    ∃c:C,∀i,Transcendental (L i) (v 0+algebraMap F K (j c)*v 1):=
  generic_scalar_pencil L (v 0) (v 1) (fun i=>rank_two_escapes (bd i) v ind) j
end EAC.ResultI.Weighted15.Leaf16
end
