import VThreads

/-! The actual uniform multiplicity, including the inherited denominator. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


variable (T : Trees) (e : Tolerances) (n : ℕ)

def exponent := n+2 + (2*Scale.R (n+1)^2+1+Encodable.encode (history T (n+1))) +
  1 + dim (n+1) + dim n * (rank T n+1)

theorem multiplicity :
    countAt (book T) e n =
      2^exponent T n * (angle T e n).q * Scale.p (n+1)^2 := by
  change ((run T e).step e n).k.val / height T e n = _
  rw [k_eq,(frame T e n).grid.multiplicity]
  change (2^(n+2)*(angle T e n).q * (budget T n).val) * (2 * Scale.p (n+1)^2) *
    2^dim (n+1) * height T e n = _
  rw [height_eq]
  change _ * (2^dim n)^(rank T n+1) = _
  unfold budget exponent
  dsimp only
  rw [← pow_mul]
  simp only [pow_add,pow_one]
  ring

theorem uniform_physical (w : Word Bits (n+1)) :
    let W := actual T e n
    ∀ j x, Fintype.card {i // W.letters w (i,j) = x} =
      2^exponent T n * (angle T e n).q * Scale.p (n+1)^2 :=
  fun j x => (count_real (book T) e n w j x).trans (multiplicity T e n)

theorem uniform_language (j : Row T (n+1)) (x : Row T n) :
    Fintype.card {z : Column T e n // old T e n j z = x} =
      2^exponent T n * (angle T e n).q * Scale.p (n+1)^2 := by
  let w := cut (bits T) (n+1)
  let y : Fin ((book T).program.phase e n).s.val := (fromOld T e n).symm x
  let E := Equiv.subtypeEquiv (p := fun z => old T e n j z = x)
    (q := fun i => (actual T e n).letters w (i,nativeRow T e n j) = y)
    (nativeCol T e n) (by
      intro z
      rw [← physical_read T e n j z w]
      exact (fromOld T e n).eq_symm_apply.symm)
  exact (Fintype.card_congr E).trans (uniform_physical T e n w (nativeRow T e n j) y)

end ToralAbC.Nested.Variable
