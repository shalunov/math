import RR.ReadName
import RR.Moments
import RR.Continuous
import RR.EffectiveRadius
open RR.Transport RR.Enum RR.Cube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic (exprAt)
open scoped Classical
namespace RR.Laws
noncomputable section

def bitReader (X : Record) (k : ℕ) :=
  (k.unpair.2 = 0 ∧ code (Nat.pair 0 k.unpair.1) 2 1 0 1 ∈ X) ∨
  (k.unpair.2 = 1 ∧ code (Nat.pair 0 k.unpair.1) 2 1 0 0 ∈ X)

theorem bit_test : Test bitReader := by
  have h (j : ℕ) : Num (fun k => code (Nat.pair 0 k.unpair.1) 2 1 0 j) := fun _ =>
    .pair (.pair (.const 0) .left) (.pair (.const 2) (.pair (.const 1)
      (.pair (.const 0) (.const j))))
  exact ((test_check fun _ => Check.eq .right (.const 0)).and (test_mem (h 1))).or
    ((test_check fun _ => Check.eq .right (.const 1)).and (test_mem (h 0)))

theorem read_base {a : Point} {b : Tape}
    (h : ∀ k, (a (Nat.pair 0 k)).val = (b k).toNat) : Reduces (graph b) (cuts a) := by
  refine ⟨_,bit_test,?_⟩
  ext k
  simp only [Set.mem_ofPred_eq,bitReader,bound_low,bound_high,h,graph,tapeNat]
  cases b k.unpair.1 <;> norm_num

def readMoment (X : Record) (p : ℕ) :=
  Nat.pair (rowSlot p.unpair.1 (ii p.unpair.2)) p.unpair.2.unpair.2 ∈ X

theorem read_moment_test : Test readMoment := test_mem fun _ =>
  .pair (.pair (.sum .left (.const 1)) (projL .right)) (projR .right)

def allCuts (T : Observables) (μ : ℕ → Law) : Record :=
  {p | p.unpair.2 ∈ realCuts (moments T (μ p.unpair.1))}

theorem read_moments {a : Point} {T : Observables} {μ : ℕ → Law}
    (h : ∀ i j, (a (rowSlot i j)).val = moments T (μ i) j) :
    Reduces (allCuts T μ) (cuts a) := by
  refine ⟨_,read_moment_test,?_⟩
  ext p
  simp only [Set.mem_ofPred_eq,readMoment,allCuts,cuts,Cube.gap,realCuts,ii,dd,uu,vv,side,
    Nat.unpair_pair,h]
  rfl

/-- All binary names and actual evaluator indices, with one fixed base for
the entire array. The numerical interpretation of law codes can be arbitrary. -/
theorem law_coding (b : Tape) (valid : ℕ → Prop) (ν : ℕ → Law) (T : Observables) :
    ∃ (a : Point) (μ : ℕ → Law), Reduces (graph b) (cuts a) ∧
      (∀ i j, (a (rowSlot i j)).val = moments T (μ i) j) ∧
      Reduces (allCuts T μ) (cuts a) ∧
      ∀ i, total Binary.decode (exprAt i) valid a →
        Mixture ν (values Binary.decode (exprAt i) valid a) (μ i) := by
  obtain ⟨a,μ,c,u,v⟩ := fixed_laws Binary.decode Binary.continuous Binary.surjective valid ν T b
  exact ⟨a,μ,read_base c,u,read_moments u,v⟩
end
end RR.Laws
