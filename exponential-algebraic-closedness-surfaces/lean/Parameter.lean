module
public import Basics
public import Mathlib.FieldTheory.IsAlgClosed.Classification
@[expose] public section
noncomputable section
open Set Cardinal Algebra Polynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] {n d : ℕ}

def pencil (z : Fin (n+1) → K) (s : ℂ) : K := ∑ i, s^i.val • z i

theorem finite_bad {z : Fin (n+1) → K} (hz : AlgebraicIndependent ℂ z)
    (y : Fin d → K) (hd : d ≤ n) :
    {s : ℂ | IsAlgebraic (Algebra.adjoin ℂ (range y)) (pencil z s)}.Finite := by
  classical
  let M := AlgebraicIndependent.matroid ℂ K
  let U := (Subalgebra.algebraicClosure (Algebra.adjoin ℂ (range y)) K).restrictScalars ℂ
  have outside : ∃ i, z i ∉ U.toSubmodule := by
    by_contra! h
    have hu : range z ⊆ M.closure (range y) := by
      rw [show M = _ from rfl, AlgebraicIndependent.matroid_closure_eq]
      rintro _ ⟨i,rfl⟩
      exact h i
    have hI : M.Indep (range z) := hz.to_subtype_range
    have hle := hI.cardinalMk_le_cRk_of_subset hu
    rw [M.cRk_closure, mk_range_eq _ hz.injective] at hle
    have hh := hle.trans ((M.cRk_le_cardinalMk _).trans (mk_range_le (f := y)))
    simp at hh
    omega
  obtain ⟨i,hi⟩ := outside
  obtain ⟨f,hf,hU⟩ := Submodule.exists_le_ker_of_notMem hi
  let p : ℂ[X] := ∑ j, C (f (z j)) * X ^ j.val
  have hp : p ≠ 0 := by
    have h : p.coeff i.val = f (z i) := by
      unfold p
      rw [finsetSum_coeff]
      simp [Fin.val_inj]
    intro he
    exact hf (h.symm.trans (by rw [he,coeff_zero]))
  apply (finite_setOfPred_isRoot hp).subset
  intro s hs
  have hv : pencil z s ∈ U.toSubmodule :=
    (Subalgebra.mem_algebraicClosure _ _).mpr hs
  have hl : f (pencil z s) = 0 := hU hv
  change p.eval s = 0
  simp only [pencil,map_sum,map_smul,smul_eq_mul] at hl
  rw [show p = _ from rfl,Polynomial.eval_finsetSum]
  simpa only [eval_mul,eval_C,eval_pow,eval_X, mul_comm] using hl

theorem choose_parameter {z : Fin (n+1) → K} (hz : AlgebraicIndependent ℂ z)
    {J : Type} [Countable J] {d : J → ℕ} (y : ∀ j, Fin (d j) → K)
    (hd : ∀ j, d j ≤ n) :
    ∃ s : ℂ, Transcendental ℂ (pencil z s) ∧
      ∀ j, Transcendental (Algebra.adjoin ℂ (range (y j))) (pencil z s) := by
  have := Complex.ofReal_injective.uncountable
  let e : Fin 0 → K := Fin.elim0
  let B := fun j => {s : ℂ | IsAlgebraic (Algebra.adjoin ℂ (range (y j))) (pencil z s)}
  have hb : (⋃ j, B j).Countable := Set.countable_iUnion fun j =>
    (finite_bad hz (y j) (hd j)).countable
  by_contra! he
  apply Set.not_countable_univ (α := ℂ)
  apply ((finite_bad hz e (Nat.zero_le _)).countable.union hb).mono
  intro s _
  by_cases hs : Transcendental ℂ (pencil z s)
  · obtain ⟨j,hj⟩ := he s hs
    exact Or.inr (mem_iUnion.mpr ⟨j,not_not.mp hj⟩)
  · exact Or.inl ((not_not.mp hs : IsAlgebraic ℂ _).extendScalars
      (FaithfulSMul.algebraMap_injective ℂ (Algebra.adjoin ℂ (range e))))

def line (a : K) := Algebra.adjoin ℂ (range (fun _ : Unit => a))
def constants (a : K) := Subalgebra.algebraicClosure (line a) K

theorem protected_tuple {y : Fin d → K} {a : K} (hy : AlgebraicIndependent ℂ y)
    (ha : Transcendental (Algebra.adjoin ℂ (range y)) a) :
    AlgebraicIndependent (constants a) y := by
  let w := fun _ : Unit => a
  have h : AlgebraicIndependent ℂ (Sum.elim w y) :=
    AlgebraicIndependent.sumElim_iff.mpr ⟨hy, algebraicIndependent_unique_type_iff.mpr ha⟩
  have hh : AlgebraicIndependent ℂ (Sum.elim y w) := by
    convert h.comp (Equiv.sumComm _ _) (Equiv.sumComm _ _).injective using 1
    funext j
    cases j <;> rfl
  have hi : AlgebraicIndependent (line a) y := (AlgebraicIndependent.sumElim_iff.mp hh).2
  unfold constants
  exact hi.extendScalars _
end EAC.ResultI
end
