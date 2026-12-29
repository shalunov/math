import PFJ.Order
import Martin.RandomSlice

/-! Identification of the two public oracle models. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.FiniteSlices
open IUA41
open Martin.Computability
namespace PFJ

theorem oracle_id (x : Cantor) : oracleFunction x = fun n => Part.some (tapeNat x n) := by
  funext n
  simp only [oracleFunction,tapeNat]
  cases x n <;> rfl

theorem kh_reduce (x y : Cantor) : Reduces x y ↔ ActualTuringLe x y := by
  rw [reduces_iff_recursiveIn,oracle_id,oracle_id]
  rfl

theorem kh_same (x y : Cantor) : Martin.Equivalent x y ↔ actualDegree x = actualDegree y := by
  rw [actualDegree_eq_iff,Martin.Equivalent,kh_reduce,kh_reduce]

theorem kh_pair (x y : Cantor) : Martin.Computability.join x y = pair x y := by
  funext n
  rcases (show n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 by omega) with h|h
  · rw [h,join_even]
    exact (congrFun (even_pair x y) (n/2)).symm
  · rw [h,join_odd]
    exact (congrFun (odd_pair x y) (n/2)).symm

variable {f : Cantor → Cantor}

theorem kh_inv (hi : Inv f) : Martin.TuringInvariant f := by
  intro x y h
  exact (kh_same _ _).mpr (hi x y ((kh_same _ _).mp h))

theorem stable_real (hi : Inv f) (x : Cantor) :
    Stable (induced f) (actualDegree x) ↔ Martin.RandomSlice.Stable f x := by
  simp only [Stable,ConullAt,Martin.RandomSlice.Stable,Set.mem_ofPred_eq,dj_real,
    induced_real hi,kh_pair,kh_same]

theorem stable_borel (hf : Measurable f) (hi : Inv f) :
    DBorel {x | Stable (induced f) x} := by
  simp only [DBorel,Set.preimage_ofPred_eq,stable_real hi]
  exact Martin.RandomSlice.stable_measurable hf

theorem nondom_borel (hf : Measurable f) (hi : Inv f) :
    DBorel {x | x ≼ induced f x} := by
  simp only [DBorel,Set.preimage_ofPred_eq,induced_real hi,below_real]
  exact reduce_borel measurable_id hf

/-- A Borel enumeration that covers every reducible tape. An unsuccessful
program is allowed to contribute irrelevant extra values. -/
def tapeOf (c : OracleCode) (x : Cantor) : Cantor :=
  fun n => decide (1 ∈ OracleCode.eval (oracleFunction x) c n)

theorem tapeOf_measurable (c : OracleCode) : Measurable (tapeOf c) := by
  refine measurable_pi_iff.mpr fun n => measurable_to_bool ?_
  change MeasurableSet {x : Cantor | tapeOf c x n = true}
  simp only [tapeOf, decide_eq_true_eq]
  exact (OracleCode.halting_set_open c n 1).measurableSet

theorem tapeOf_covers {x y : Cantor} (h : ActualTuringLe x y) : ∃ c, tapeOf c y = x := by
  obtain ⟨c,hc⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp ((kh_reduce _ _).mpr h)
  refine ⟨c,?_⟩
  funext n
  simp only [tapeOf,hc,oracleFunction,Part.mem_some_iff]
  cases x n <;> decide

end PFJ
