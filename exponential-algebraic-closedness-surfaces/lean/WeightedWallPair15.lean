module
public import WeightedProjectiveDirection15
@[expose] public section
noncomputable section
open Set Matrix Algebra
namespace EAC.ResultI.Weighted15
variable {K L I J:Type} [Field K] [Field L] [Algebra K L]

private def pairIndex : Fin 2 ≃ Unit⊕Unit where
  toFun:=![Sum.inl (),Sum.inr ()]
  invFun:=Sum.elim (fun _=>0) (fun _=>1)
  left_inv:=by intro i;fin_cases i <;> rfl
  right_inv:=by rintro (⟨⟩|⟨⟩) <;> rfl

theorem pair_iff_line (s t:L) :
    AlgebraicIndependent K (![s,t]:Fin 2→L) ↔
      Transcendental K s ∧ Transcendental (Algebra.adjoin K ({s}:Set L)) t := by
  let a:=fun _:Unit=>s
  let b:=fun _:Unit=>t
  have eq : Sum.elim b a ∘ (pairIndex.trans (Equiv.sumComm Unit Unit))=(![s,t]:Fin 2→L) := by
    funext j;fin_cases j <;> rfl
  rw [algebraicIndependent_equiv' _ eq, AlgebraicIndependent.sumElim_iff]
  have ra : range a=({s}:Set L) := by ext u;constructor; rintro ⟨_,rfl⟩;rfl; rintro rfl;exact ⟨(),rfl⟩
  rw [ra]
  simp [a,b]

theorem swap_independent (s t:L) (h:AlgebraicIndependent K (![s,t]:Fin 2→L)) :
    AlgebraicIndependent K (![t,s]:Fin 2→L) := by
  convert h.comp (Equiv.swap (0:Fin 2) 1) (Equiv.swap _ _).injective using 1
  funext j;fin_cases j <;> simp

theorem second_on_line {s t:L} (hs:Transcendental K s) (no:¬AlgebraicIndependent K (![s,t]:Fin 2→L)) :
    IsAlgebraic (Algebra.adjoin K ({s}:Set L)) t := by
  by_contra h
  exact no ((pair_iff_line s t).mpr ⟨hs,h⟩)

theorem line_trans {s t v:L} (h:IsAlgebraic (Algebra.adjoin K ({s}:Set L)) t)
    (j:IsAlgebraic (Algebra.adjoin K ({t}:Set L)) v) :
    IsAlgebraic (Algebra.adjoin K ({s}:Set L)) v :=
  j.adjoin_of_forall_isAlgebraic fun u hu=>by rwa [show u=t from hu.1]

/-- Each block moves and their JOINT projection has rank two, hence one
actual slow wall and one actual fast wall are independent. The joint
witnesses may be any functions algebraic over the coordinate banks, not
necessarily individual coordinates chosen in advance. -/
theorem independent_wall_pair (x:I→L) (y:J→L)
    (sx:∃i,Transcendental K (x i)) (sy:∃j,Transcendental K (y j))
    (u v:L) (rank:AlgebraicIndependent K (![u,v]:Fin 2→L))
    (hu:IsAlgebraic (Algebra.adjoin K (range x∪range y)) u)
    (hv:IsAlgebraic (Algebra.adjoin K (range x∪range y)) v) :
    ∃i j,AlgebraicIndependent K (![x i,y j]:Fin 2→L) := by
  obtain ⟨i₀,ti⟩:=sx;obtain ⟨j₀,tj⟩:=sy
  by_contra! no
  have yline j:=second_on_line ti (no i₀ j)
  have xline i:=second_on_line tj (fun h=>no i j₀ (swap_independent _ _ h))
  have all (a) (ha:a∈range x ∪ range y) : IsAlgebraic (Algebra.adjoin K {x i₀}) a := by
    rcases ha with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact line_trans (yline j₀) (xline i)
    · exact yline j
  have ul:=hu.adjoin_of_forall_isAlgebraic (t:={x i₀}) (fun a ha=>all a ha.1)
  have vl:=hv.adjoin_of_forall_isAlgebraic (t:={x i₀}) (fun a ha=>all a ha.1)
  have tu:Transcendental K u:=(pair_iff_line u v).mp rank |>.1
  have rev := second_on_line tu (t:=x i₀) (fun h=>((pair_iff_line _ _).mp (swap_independent _ _ h)).2 ul)
  exact ((pair_iff_line u v).mp rank).2 (line_trans rev vl)

end EAC.ResultI.Weighted15
end
