module
public import StrictSinglePriorGuard16
@[expose] public section
noncomputable section
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
theorem residual_den_mem (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b){a:Row b}(ha:a∈P.coeff.support):
    (displayTime B (P.coeff a)).den∈denominators B P:=by
  classical
  unfold denominators;simp only [Finset.mem_image];exact ⟨a,ha,rfl⟩
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
