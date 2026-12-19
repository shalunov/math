module
public import IntegralPairs
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count

/- A real field with parameters, using pairs of reals for complex coordinates.
The flag enables one extra symbol, the principal complex logarithm.
All quantified variables are finite tuples of pairs. -/
variable {α : Type}

def extra (U : Set (α → ℂ)) (n : ℕ) : Set (α × Point n → ℂ) :=
  {f | (∃ g ∈ U, f = fun a => g a.1) ∨ ∃ j, f = fun a => coords a.2 j}

inductive Expr (b : Bool) (U : Set (α → ℂ)) : (α → ℂ) → Prop
  | var {f} : f ∈ U → Expr b U f
  | const (c : ℂ) : Expr b U (fun _ => c)
  | add {f g} : Expr b U f → Expr b U g → Expr b U (fun x => f x + g x)
  | mul {f g} : Expr b U f → Expr b U g → Expr b U (fun x => f x * g x)
  | div {f g} : Expr b U f → Expr b U g → Expr b U (fun x => f x / g x)
  | re {f} : Expr b U f → Expr b U (fun x => ((f x).re : ℂ))
  | log {f} : b = true → Expr b U f → Expr b U (fun x => Complex.log (f x))

inductive Form (b : Bool) : {α : Type} → Set (α → ℂ) → (α → Prop) → Prop
  | eq {α U} {f g : α → ℂ} : Expr b U f → Expr b U g → Form b U (fun x => f x = g x)
  | lt {α U} {f g : α → ℂ} : Expr b U f → Expr b U g → Form b U (fun x => (f x).re < (g x).re)
  | neg {α U} {P : α → Prop} : Form b U P → Form b U (fun x => ¬P x)
  | conj {α U} {P Q : α → Prop} : Form b U P → Form b U Q → Form b U (fun x => P x ∧ Q x)
  | ex {α U n} {P : α × Point n → Prop} :
      Form b (extra U n) P → Form b U (fun x => ∃ p, P (x,p))

variable {b : Bool} {U : Set (α → ℂ)} {ι : Type}

theorem Expr.poly {f : (ι → ℂ) → ℂ} (hf : Poly f) {v : α → ι → ℂ}
    (h : ∀ i, Expr b U (fun x => v x i)) : Expr b U (fun x => f (v x)) := by
  induction hf with
  | c z => exact .const _
  | x i => exact h i
  | add _ _ a c => exact a.add c
  | mul _ _ a c => exact a.mul c

theorem Expr.sum (s : Finset ι) (f : α → ι → ℂ)
    (h : ∀ i, Expr b U (fun x => f x i)) : Expr b U (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.const (b := b) (U := U) 0)
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Expr.monExpr {n : ℕ} {v : α → Vec n} (hv : ∀ i, Expr b U (fun x => v x i))
    (i : ExpIndex n) : Expr b U (fun x => mon (v x) i) := by
  have hp (j : Fin n) (k : ℕ) : Expr b U (fun x => v x j ^ k) := by
    induction k with
    | zero => simp only [pow_zero]; exact .const _
    | succ k ih => simp_rw [pow_succ]; exact ih.mul (hv j)
  unfold mon
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp; exact .const _
  | @insert j s hj ih => simp_rw [Finset.prod_insert hj]; exact (hp j _).mul ih

theorem Form.every (s : Finset ι) (P : α → ι → Prop) (h : ∀ i, Form b U (fun x => P x i)) :
    Form b U (fun x => ∀ i ∈ s, P x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
    simpa using Form.eq (Expr.const (U := U) (b := b) 0) (.const 0)
  | @insert i s hi ih =>
    simp_rw [Finset.forall_mem_insert]
    exact (h i).conj ih

theorem Form.all [Fintype ι] (P : α → ι → Prop) (h : ∀ i, Form b U (fun x => P x i)) :
    Form b U (fun x => ∀ i, P x i) := by
  simpa using Form.every Finset.univ P h

theorem Form.minimal (P : Pattern ι) (v : α → ι → ℂ)
    (h : ∀ i, Expr b U (fun x => v x i)) : Form b U (fun x => MinimalSums P (v x)) := by
  classical
  unfold MinimalSums
  apply Form.every
  intro u
  apply Form.conj (Form.eq (Expr.sum u v h) (.const 0))
  let S := u.powerset.filter (fun w => w ⊂ u ∧ w.Nonempty)
  have he (x) : (∀ w ⊂ u, w.Nonempty → ∑ i ∈ w, v x i ≠ 0) ↔
      (∀ w ∈ S, ∑ i ∈ w, v x i ≠ 0) := by
    exact ⟨fun f w hw => f w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2,
      fun f w hw hn => f w (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.1,hw,hn⟩)⟩
  simp_rw [he]
  exact Form.every S _ (fun w => (Form.eq (Expr.sum w v h) (.const 0)).neg)

end EAC.ResultI.Count
end
