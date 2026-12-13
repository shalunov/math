module

public import Minkowski50.StaMin
public import Minkowski50.Mahler
public import Minkowski50.Nearest
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open MeasureTheory
variable {A : Mat n}

def tilde (A : Mat n) : Mat n := A.det • A.adjugateᵀ

lemma tilde_dual (h : |A.det| = 1) : tilde A = dual A := by
  have hi : A.det⁻¹ = A.det := inv_eq_of_mul_eq_one_right
    (by rw [←sq,← sq_abs,h,one_pow])
  rw [dual,Matrix.inv_def,Ring.inverse_eq_inv,hi,Matrix.transpose_smul,tilde]

def Window (n : ℕ) (a : ℝ) := {A : Mat n | Stable A ∧ a ≤ short (dual A)}
def Boxed (n : ℕ) (m : ℝ) :=
  {A : Mat n | ∀ i j, A i j ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m)}

lemma boxed_compact (n : ℕ) (m : ℝ) : IsCompact (Boxed n m) := by
  exact isCompact_pi_infinite (X:=fun _ : Fin n => Fin n → ℝ)
    (s:=fun _ => {v | ∀ j, v j ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m)})
    (fun _ => isCompact_pi_infinite (s:=fun _ => Set.Icc (-Real.sqrt m) (Real.sqrt m))
      (fun _ => isCompact_Icc))

lemma Width.boxed {m : ℝ} (h : Width A m) : A ∈ Boxed n m := by
  exact fun i j => abs_le.mp ((sq_coord (A.col j) i).trans (Real.sqrt_le_sqrt (h j)))

lemma cont_gram (p : Pack n) : Continuous (fun A : Mat n => gram A p) := by
  have hu : Continuous (fun A : Mat n => A*p.X) := continuous_id.matrix_mul continuous_const
  exact (hu.matrix_transpose.matrix_mul hu).matrix_det

lemma cont_squared : Continuous (@squared n) := by unfold squared;fun_prop

lemma window_closed (hn : 0 < n) (a : ℝ) : IsClosed (Window n a) := by
  let T := {z : Vec n // ZVec z ∧ z ≠ 0}
  have he : Window n a = {A : Mat n | |A.det| = 1} ∩
      {A : Mat n | ∀ p, 1 ≤ gram A p} ∩
      {A : Mat n | ∀ z : T, a ≤ squared (tilde A *ᵥ z.val)} := by
    ext A
    constructor
    · rintro ⟨hA,hc⟩
      refine ⟨⟨hA.1,stable_lower hA⟩,fun z => ?_⟩
      rw [tilde_dual hA.1]
      exact hc.trans (short_le _ z.2.1 z.2.2)
    · rintro ⟨⟨ha,hl⟩,h⟩
      refine ⟨stable_of_lower ha hl, short_ge hn _ ?_⟩
      rw [← tilde_dual ha]
      exact fun z hz hne => h ⟨z,hz,hne⟩
  rw [he,Set.setOf_forall (fun p (A : Mat n) => 1 ≤ gram A p),
    Set.setOf_forall (fun z : T => fun A : Mat n => a ≤ squared (tilde A *ᵥ z.val))]
  refine ((isClosed_eq continuous_id.matrix_det.abs continuous_const).inter
    (isClosed_iInter fun p => isClosed_le continuous_const (cont_gram p))).inter ?_
  refine isClosed_iInter fun z => isClosed_le continuous_const ?_
  have ht : Continuous (@tilde n) :=
    continuous_id.matrix_det.smul continuous_id.matrix_adjugate.matrix_transpose
  exact cont_squared.comp (ht.matrix_mulVec continuous_const)

end Inhomogeneous.Frame
end
