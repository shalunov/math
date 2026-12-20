module
public import SKBranches

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
theorem term_delta (Γ : ℝ) (J : Bonds n) (u : ℕ) (z : ℂ) (S : Finset (Fin n))
    (ps : List (Pair n)) {A : Mat (Cube n)} (ha : Supported (reached S ps) A) :
    delta Γ J (pauliTerm Γ u z ps A J) =
      (∑ e ∈ incident (reached S ps), (pauliTerm Γ u (-z) (e::ps) (zz e*A) J +
        pauliTerm Γ u z (e::ps) (A*zz e) J)) +
      (∑ i ∈ reached S ps, (pauliTerm Γ (u+1) (-z) ps (X i*A) J +
        pauliTerm Γ (u+1) z ps (A*X i) J)) := by
  have sc (c : ℂ) : delta Γ J (c • A) = c • delta Γ J A := by
    rw [delta,delta,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  rw [pauliTerm,sc,sk_commutator Γ J ha,sub_eq_add_neg,smul_add,smul_neg,
    Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro e _
    rw [smul_sub,smul_sub,sub_eq_add_neg]
    simp only [skCoef,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv,
      pauliTerm,bare,List.length_cons,pow_succ,monom,smul_smul,← neg_smul]
    congr 1 <;> congr 1 <;> ring
  · apply sum_congr rfl
    intro i _
    rw [smul_sub,smul_sub,neg_sub,sub_eq_add_neg]
    simp only [pauliTerm,bare,pow_succ,smul_smul,← neg_smul]
    rw [add_comm]
    congr 1 <;> congr 1 <;> ring

theorem exp_delta {S : Finset (Fin n)} {Γ : ℝ} {k : ℕ} {F : Bonds n → Mat (Cube n)}
    (hf : Expanded S Γ k F) : Expanded S Γ (k+1) (fun J => delta Γ J (F J)) := by
  induction hf with
  | zero => simp only [delta,zero_mul,mul_zero,sub_zero];exact .zero
  | @add F G _ _ u v =>
    have d (J : Bonds n) : delta Γ J (F J + G J) = delta Γ J (F J) + delta Γ J (G J) := by
      simp only [delta,add_mul,mul_add];abel
    simp only [d];exact .add u v
  | @term u z ps A e h r a =>
    simp only [term_delta Γ _ u z S ps a]
    apply Expanded.add
    · apply exp_sum
      intro p m
      obtain ⟨r',a',b'⟩ := branch_bond r a m
      exact .add (.term (by rw [List.length_cons];omega) (by simp [h]) r' a')
        (.term (by rw [List.length_cons];omega) h r' b')
    · apply exp_sum
      intro i m
      obtain ⟨a',b'⟩ := branch_x a m
      exact .add (.term (by omega) (by simp [h]) r a') (.term (by omega) h r b')

/-- S is the designated set of sites. The leaves allow any supported Pauli string. -/
inductive Word (S : Finset (Fin n)) where
  | base (A : Mat (Cube n)) (h : Supported S A)
  | mul (a b : Word S)
  | adj (a : Word S)
  | ad (a : Word S)

variable {S : Finset (Fin n)}

noncomputable def Word.order : Word S → ℕ
  | .base _ _ => 0
  | .mul a b => a.order + b.order
  | .adj a => a.order
  | .ad a => a.order + 1

noncomputable def Word.eval (Γ : ℝ) (J : Bonds n) : Word S → Mat (Cube n)
  | .base A _ => A
  | .mul a b => a.eval Γ J * b.eval Γ J
  | .adj a => star (a.eval Γ J)
  | .ad a => delta Γ J (a.eval Γ J)

theorem expand_word (Γ : ℝ) (w : Word S) :
    Expanded S Γ w.order (fun J => w.eval Γ J) := by
  induction w with
  | base A h =>
    have q : (fun _ : Bonds n => A) = pauliTerm Γ 0 1 [] A := by
      funext J;simp [pauliTerm,bare,monom]
    simp only [Word.order,Word.eval,q]
    exact .term rfl norm_one (by rw [rooted];trivial) h
  | mul _ _ u v => exact exp_mul u v
  | adj _ u => exact exp_star u
  | ad _ u => exact exp_delta u

-- REPORTS
end SK
end
end
#check SK.term_delta
#print axioms SK.term_delta
#check SK.exp_delta
#print axioms SK.exp_delta
#check SK.expand_word
#print axioms SK.expand_word
