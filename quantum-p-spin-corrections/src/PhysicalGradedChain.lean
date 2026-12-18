module

public import PhysicalOpen
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset Matrix
namespace Paper3.PhysicalGlue
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Total jump grade of a chain of M blocks. Each intermediate spin is summed by matrix
    multiplication; the antidiagonal imposes one total jump count on the whole chain. -/
def gradedBlockChain (G : ℕ → Matrix ι ι ℝ) : ℕ → ℕ → Matrix ι ι ℝ
  | 0,j => if j=0 then 1 else 0
  | m+1,j => ∑ ab ∈ Finset.antidiagonal j, G ab.1 * gradedBlockChain G m ab.2

theorem chain_entry (G : ℕ → Matrix ι ι ℝ) (m j : ℕ) (x y : ι) :
    gradedBlockChain G (m+1) j x y =
     ∑ z, ∑ ab ∈ Finset.antidiagonal j, G ab.1 x z * gradedBlockChain G m ab.2 z y := by
  simp only [gradedBlockChain,Matrix.sum_apply,mul_apply]
  exact sum_comm

#print axioms chain_entry
end Paper3.PhysicalGlue
