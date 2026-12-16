module

public import RatePartial
public import RepairGates

@[expose] public section

/-! A classical relabeling of a full product basis and the familiar
single-site gate. Reindexing is only a change of coordinates. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def relabel (e : X ≃ Y) (M : Op Y) : Op X := M.submatrix e e

lemma relabel_prob (e : X ≃ Y) (ρ E : Op Y) :
    prob (relabel e ρ) (relabel e E) = prob ρ E := by
  simp only [prob,Matrix.trace,diag_apply,Matrix.mul_apply,relabel,submatrix_apply]
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma relabel_move (e : X ≃ Y) (ρ : Op Y) (E : Op X) :
    prob (relabel e ρ) E = prob ρ (relabel e.symm E) := by
  have h : relabel e (relabel e.symm E) = E := by
    ext a b;simp [relabel]
  exact (congrArg (prob (relabel e ρ)) h.symm).trans (relabel_prob _ _ _)

lemma relabel_state (e : X ≃ Y) {ρ : Op Y} (h : State ρ) : State (relabel e ρ) := by
  refine ⟨(h.1.posSemidef.submatrix _).nonneg,?_⟩
  have he : relabel e.symm 1 = 1 := by
    ext i j;simp [relabel,Matrix.one_apply]
  rw [relabel_move,he];exact h.2

lemma rest_iff (i : L) (x y : Product D) :
    rest i x = rest i y ↔ ∀ j, j ≠ i → x j = y j := by
  constructor
  · exact fun h j hj => congrFun h ⟨j,hj⟩
  · exact fun h => funext fun j => h j j.property

lemma act_update (i : L) (M : Op (D i)) (x y : Product D) :
    act i M x y = if Function.update x i (y i) = y then M (x i) (y i) else 0 := by
  have u : Function.update x i (y i) = y ↔ rest i x = rest i y := by
    rw [rest_iff]
    constructor
    · intro h j hj;simpa [hj] using congrFun h j
    · intro h;funext j
      by_cases hj : j=i
      · subst j; simp
      simp [hj,h j hj]
  simp only [act_apply,u]

lemma act_gate (i : L) (M : Op X) :
    Physical.gate i M = act (D:=fun _ : L => X) i M := by
  ext a b
  rw [Physical.gate,of_apply,act_update]
  have h (x : X) : Function.update a i x = b ↔ x=b i ∧ Function.update a i (b i) = b := by
    constructor
    · intro e;subst b;simp
    · rintro ⟨rfl,h⟩;exact h
  rw [sum_eq_single (b i)]
  · intro x _ hn
    exact if_neg fun e => hn ((h x).mp e).1
  · simp

#print axioms relabel_state
#print axioms act_gate
end Marginal.Seed
end
