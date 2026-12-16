module

public import RateService
public import RateTensor
public import SeedUniform

@[expose] public section

/-! Correlated input to componentwise repair. The labels are components
of the *target*; no independence is required of the measured state.
Both fidelity and traffic add with one common small parameter. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

abbrev Patch (π : L → L) (D : L → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Zero (D i)] (w : ∀ c, Local π D c → ℂ) (A : Type) [Fintype A] [DecidableEq A] :=
  ∀ c, Service (fun i : Fiber π c => D i.val) (w c) A

def uses (P : Patch π D w A) := ∑ c, (P c).slots
def runPatch (P : Patch π D w A) (ρ : Op (A → Product D)) :=
  relabel (grid π D A).symm ((parallel (D:=fun c => A → Local π D c) (fun c => (P c).F)).run
    (relabel (grid π D A) ρ))

lemma patch_state (P : Patch π D w A) {ρ : Op (A → Product D)} (hs : State ρ) :
    State (runPatch P ρ) :=
  relabel_state _ (Ops.run_state _ (relabel_state _ hs))

lemma patch_loss (h : splits π v w) (hw : ∀ c, UnitVec (w c)) (P : Patch π D w A)
    {ρ : Op (A → Product D)} (hs : State ρ) :
    loss v (runPatch P ρ) ≤
      ∑ c, loss (w c) ((P c).F.run (marginal c (relabel (grid π D A) ρ))) := by
  let F : ∀ c, Ops (A → Local π D c) := fun c => (P c).F
  have hz := (parallel F).run_state (relabel_state (grid π D A) hs)
  refine (loss_sum h hw hz).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro c _
  rw [loss,loss,non_signalling F]

lemma budget_constant (D : L → Type) [∀ i, Fintype (D i)] :
    ∃ d : ℕ, ∀ i, Fintype.card (D i) ≤ 2^d := by
  refine ⟨∑ i, Fintype.card (D i),?_⟩
  intro i
  exact (single_le_sum (f:=fun i => Fintype.card (D i)) (fun j _ => Nat.zero_le _)
    (mem_univ i)).trans (Nat.lt_two_pow_self).le

theorem patch_exists (h : splits π v w) (hw : ∀ c, UnitVec (w c)) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
    ∃ P : Patch π D w A, (uses P:ℝ) ≤ η * Fintype.card A ∧
      ∀ ρ : Op (A → Product D), State ρ → defects v ρ ≤ ε * Fintype.card A →
      loss v (runPatch P ρ) ≤ η := by
  obtain ⟨d,hd⟩ := budget_constant D
  let δ := η / (Fintype.card L + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ;positivity
  have hζ : (Fintype.card L:ℝ)*δ ≤ η := by
    unfold δ;rw [← mul_div_assoc,div_le_iff₀ (by positivity)];nlinarith
  choose ζ hz hz' using fun c => service_exists (D:=fun i : Fiber π c => D i.val)
    d (fun i => hd i.val) (hw c) δ hδ
  obtain ⟨_,ε,_,hε,he⟩ := common_constants (fun _ : L => 0) ζ hz
  refine ⟨ε,hε,?_⟩
  intro A _ _ _
  choose P hp hp' using fun c => hz' c A
  refine ⟨P,?_,?_⟩
  · rw [uses,Nat.cast_sum]
    refine (sum_le_sum fun c _ => hp c).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hζ (by positivity)
  intro ρ hs hd'
  refine (patch_loss h hw P hs).trans (le_trans (b:=∑ _ : L, δ) ?_ ?_)
  · apply sum_le_sum
    intro c _
    exact hp' c _ (marginal_state _ (relabel_state _ hs))
      ((defects_within h hw hs c).trans (hd'.trans
        (mul_le_mul_of_nonneg_right (he c).2 (by positivity))))
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact hζ

#print axioms patch_exists
end Marginal.Seed
end
