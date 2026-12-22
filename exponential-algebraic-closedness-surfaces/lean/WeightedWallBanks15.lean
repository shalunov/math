module
public import WeightedWallPair15
@[expose] public section
noncomputable section
open Set Algebra
namespace EAC.ResultI.Weighted15
variable {K L I J:Type} [Field K] [Field L] [Algebra K L]

theorem block_moves (x:I→L) (u:L) (hu:Transcendental K u)
    (span:IsAlgebraic (Algebra.adjoin K (range x)) u) : ∃i, Transcendental K (x i) := by
  by_contra! no
  have ae : (Algebra.adjoin K (range x)).IsAlgebraic := Algebra.isAlgebraic_adjoin_iff.mpr
    (by rintro _ ⟨i,rfl⟩;exact not_not.mp (no i))
  letI : Algebra.IsAlgebraic K (Algebra.adjoin K (range x)) := (Subalgebra.isAlgebraic_iff _).mp ae
  exact hu (span.restrictScalars K)

theorem crossing_wall_pair (slow:I→L) (fast:J→L) (s f:L)
    (si:IsAlgebraic (Algebra.adjoin K (range slow)) s)
    (fi:IsAlgebraic (Algebra.adjoin K (range fast)) f)
    (cross:AlgebraicIndependent K (![f,s]:Fin 2→L)) :
    ∃i j,AlgebraicIndependent K (![slow i,fast j]:Fin 2→L) := by
  have tr:=swap_independent _ _ cross
  apply independent_wall_pair slow fast (block_moves slow s ((pair_iff_line _ _).mp tr).1 si)
    (block_moves fast f ((pair_iff_line _ _).mp cross).1 fi) s f tr
  · exact si.tower_top_of_subalgebra_le (Algebra.adjoin_mono subset_union_left)
  · exact fi.tower_top_of_subalgebra_le (Algebra.adjoin_mono subset_union_right)

theorem curve_wall_pair (slow:I→L) (fast:J→L) (s f g:L)
    (si:IsAlgebraic (Algebra.adjoin K (range slow)) s)
    (fi:IsAlgebraic (Algebra.adjoin K (range fast)) f)
    (gi:IsAlgebraic (Algebra.adjoin K (range fast)) g)
    (st:Transcendental K s) (rank:AlgebraicIndependent K (![f,g]:Fin 2→L)) :
    ∃i j,AlgebraicIndependent K (![slow i,fast j]:Fin 2→L) := by
  apply independent_wall_pair slow fast (block_moves slow s st si)
    (block_moves fast f ((pair_iff_line _ _).mp rank).1 fi) f g rank <;>
    apply IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono subset_union_right) <;> assumption

end EAC.ResultI.Weighted15
end
