module

public import RateFactors
public import RateRelabel
public import RateProject

@[expose] public section

/-! Factoring the target on a rectangular array of output sites:
reorder addresses once, for both individual and joint fidelity.
The density operator on the sites is otherwise arbitrary. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A X : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def repeated (A : Type) [Fintype A] (v : X → ℂ) (x : A → X) := ∏ i, v (x i)
lemma unit_repeated (A : Type) [Fintype A] [DecidableEq A] {v : X → ℂ} (h : UnitVec v) :
    UnitVec (repeated A v) := normalized_product (W:=fun _ : A => X) (fun _ => v) (fun _ => h)

def site (i : A) (E : Op X) : Op (A → X) := act (D:=fun _ => X) i E
def defects (v : X → ℂ) (ρ : Op (A → X)) := ∑ i : A, (1-prob ρ (site i (pure v)))
def loss (v : X → ℂ) (ρ : Op (A → X)) := 1-prob ρ (pure (repeated A v))

def grid (π : L → L) (D : L → Type) (A : Type) :
    (∀ c, A → Local π D c) ≃ (A → Product D) where
  toFun a i := (group π D).symm (fun c => a c i)
  invFun x c i := group π D (x i) c
  left_inv a := by funext c i;simp
  right_inv x := by funext i;simp

variable {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}
def splits (π : L → L) (v : Product D → ℂ) (w : ∀ c, Local π D c → ℂ) :=
  ∀ x y, pure v x y = ∏ c, pure (w c) (group π D x c) (group π D y c)

lemma grid_rest (i : A) (a b : ∀ c, A → Local π D c) :
    rest i (grid π D A a) = rest i (grid π D A b) ↔
    ∀ c, rest i (a c) = rest i (b c) := by
  simp only [rest_iff]
  constructor
  · intro h c j hj
    have e := (group π D).symm.injective (h j hj)
    exact congrFun e c
  · intro h j hj
    exact congrArg (group π D).symm (funext fun c => h c j hj)

lemma grid_site (h : splits π v w) (i : A) :
    relabel (grid π D A) (site i (pure v)) =
      tensor (D:=fun c => A → Local π D c) (fun c => site i (pure (w c))) := by
  ext a b
  unfold splits at h
  simp only [relabel,submatrix_apply,site,act_apply,tensor,of_apply,Fintype.prod_ite_zero,grid_rest,
    h]
  by_cases he : ∀ c, rest i (a c) = rest i (b c)
  · simp only [he,ite_true]
    simp [grid]
  simp [he]

lemma repeated_pure (v : X → ℂ) (x y : A → X) :
    pure (repeated A v) x y = ∏ i, pure v (x i) (y i) := by
  simp only [pure,of_apply,repeated,star_prod,prod_mul_distrib]

lemma grid_joint (h : splits π v w) (A : Type) [Fintype A] [DecidableEq A] :
    relabel (grid π D A) (pure (repeated A v)) =
      tensor (D:=fun c => A → Local π D c) (fun c => pure (repeated A (w c))) := by
  ext a b
  unfold splits at h
  simp only [relabel,submatrix_apply,tensor,of_apply,repeated_pure,h]
  rw [prod_comm]
  simp [grid]

lemma defects_within (h : splits π v w) (hw : ∀ c, UnitVec (w c)) {ρ : Op (A → Product D)}
    (hs : State ρ) (c : L) :
    defects (w c) (marginal c (relabel (grid π D A) ρ)) ≤ defects v ρ := by
  apply sum_le_sum
  intro i _
  apply sub_le_sub_left
  rw [← marginal_prob,← relabel_prob (grid π D A) ρ (site i (pure v)),grid_site h]
  exact prob_mono (relabel_state _ hs).1
    (tensor_dom (D:=fun c => A → Local π D c) (fun j => site i (pure (w j))) (fun j => project_act i (project_pure (hw j))) c)

lemma loss_sum (h : splits π v w) (hw : ∀ c, UnitVec (w c))
    {σ : Op (∀ c, A → Local π D c)} (hs : State σ) :
    loss v (relabel (grid π D A).symm σ) ≤ ∑ c, loss (w c) (marginal c σ) := by
  rw [loss,relabel_move,Equiv.symm_symm,grid_joint h]
  exact tensor_union _ (fun j => project_pure (unit_repeated _ (hw j))) hs

#print axioms defects_within
#print axioms loss_sum
end Marginal.Seed
end
