module

public import RateRelabel

@[expose] public section

/-! Tensoring independent source runs. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Marginal.Seed
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

lemma tensor_trace (ρ : ∀ i, Op (D i)) : Matrix.trace (tensor ρ) = ∏ i, Matrix.trace (ρ i) := by
  simp only [Matrix.trace,diag_apply,tensor,of_apply,Fintype.prod_sum]

lemma tensor_state (ρ : ∀ i, Op (D i)) (h : ∀ i, State (ρ i)) : State (tensor ρ) := by
  let M : ∀ i, Op (D i) := fun i => CFC.sqrt (ρ i)
  have e : (tensor M)ᴴ * tensor M = tensor ρ := by
    rw [tensor_star,tensor_mul]
    apply congrArg tensor
    funext i
    have hh : (M i)ᴴ=M i := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
    rw [hh]; exact CFC.sqrt_mul_sqrt_self _ (h i).1
  refine ⟨e ▸ (posSemidef_conjTranspose_mul_self (tensor M)).nonneg,?_⟩
  rw [p_identity,tensor_trace]
  simp only [fun i => trace_re (h i),prod_const_one,Complex.one_re]

lemma tensor_single (ρ : ∀ i, Op (D i)) (h : ∀ i, State (ρ i)) (i : L) (E : Op (D i)) :
    prob (tensor ρ) (act i E) = prob (ρ i) E := by
  rw [prob,prob,act,tensor_mul,tensor_trace]
  congr 1
  rw [prod_eq_single i]
  · rw [local_same]
  · intro j _ hj
    rw [local_other _ _ hj,mul_one,trace_re (h j)]
  · simp

def copiesOf (L : Type) [Fintype L] [DecidableEq L] {M : Type}
    [Fintype M] [DecidableEq M] (ρ : Op (M → X)) : Op (L × M → X) :=
  relabel (Equiv.curry L M X) (tensor (D:=fun _ : L => M → X) (fun _ => ρ))

lemma copies_state (L : Type) [Fintype L] [DecidableEq L] {M : Type}
    [Fintype M] [DecidableEq M] {ρ : Op (M → X)} (h : State ρ) :
    State (copiesOf L ρ) := relabel_state _ (tensor_state _ (fun _ => h))

lemma curry_act {M : Type} [Fintype M] [DecidableEq M] (l : L) (i : M) (E : Op X) :
    relabel (Equiv.curry L M X).symm (act (D:=fun _ => X) (l,i) E) =
      act (D:=fun _ => M → X) l (act (D:=fun _ => X) i E) := by
  ext a b
  let u := (Equiv.curry L M X).symm
  have ht : rest (l,i) (u a) = rest (l,i) (u b) ↔
      rest l a = rest l b ∧ rest i (a l) = rest i (b l) := by
    simp only [rest_iff]
    constructor
    · intro e
      exact ⟨fun j hj => funext fun k => e (j,k) (by simp [hj]),
        fun k hk => e (l,k) (by simp [hk])⟩
    · rintro ⟨h,g⟩ ⟨j,k⟩ he
      change a j k = b j k
      by_cases hj : j=l
      · subst j;exact g k (by simpa using he)
      exact congrFun (h j hj) k
  change act (D:=fun _ => X) (l,i) E (u a) (u b) = _
  simp only [act_apply,ht]
  by_cases hr : rest l a = rest l b <;> simp [hr,u]

lemma copies_test {M : Type} [Fintype M] [DecidableEq M] {ρ : Op (M → X)}
    (hs : State ρ) (l : L) (i : M) (E : Op X) :
    prob (copiesOf L ρ) (act (D:=fun _ => X) (l,i) E) =
    prob ρ (act (D:=fun _ => X) i E) := by
  rw [copiesOf,relabel_move,curry_act]
  exact tensor_single _ (fun _ => hs) _ _

#print axioms copies_test
end Marginal.Seed
end
