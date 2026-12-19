module
public import Frontier11
@[expose] public section
noncomputable section
namespace EAC.ResultI.Count.HP.Path.RealSigns

/-- Polynomial functions of the current real parameters. -/
structure Params (α : Type) where
  test : (α → ℝ) → Prop
  const : ∀ c, test (fun _ => c)
  add : ∀ {f g}, test f → test g → test (fun x => f x + g x)
  mul : ∀ {f g}, test f → test g → test (fun x => f x * g x)

variable {α : Type} {A : Params α} {f g : α → ℝ} {P Q : α → Prop}

theorem Params.neg (A : Params α) (hf : A.test f) : A.test (fun x => -f x) := by
  simpa using A.mul (A.const (-1)) hf

inductive Poly (A : Params α) : (α × ℝ → ℝ) → Prop
  | coeff {f : α → ℝ} : A.test f → Poly A (fun z => f z.1)
  | var : Poly A Prod.snd
  | add {f g : α × ℝ → ℝ} : Poly A f → Poly A g → Poly A (fun x => f x + g x)
  | mul {f g : α × ℝ → ℝ} : Poly A f → Poly A g → Poly A (fun x => f x * g x)

def up (A : Params α) : Params (α × ℝ) where
  test := Poly A
  const c := .coeff (A.const c)
  add := Poly.add
  mul := Poly.mul

inductive Semi (A : Params α) : (α → Prop) → Prop
  | pos {f : α → ℝ} : A.test f → Semi A (fun x => 0 < f x)
  | neg {P : α → Prop} : Semi A P → Semi A (fun x => ¬ P x)
  | conj {P Q : α → Prop} : Semi A P → Semi A Q → Semi A (fun x => P x ∧ Q x)

/-- One scalar projection over parameter-dependent polynomial coefficients. -/
def ScalarProjection : Prop :=
  ∀ {α : Type} (A : Params α) {P : α × ℝ → Prop},
    Semi (up A) P → Semi A (fun x => ∃ y : ℝ, P (x,y))

theorem Semi.congr (h : Semi A P) (e : ∀ x, P x ↔ Q x) : Semi A Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem Semi.disj (h : Semi A P) (k : Semi A Q) : Semi A (fun x => P x ∨ Q x) :=
  (h.neg.conj k.neg).neg.congr fun _ => by tauto

theorem nonzero (h : A.test f) : Semi A (fun x => f x ≠ 0) :=
  ((Semi.pos h).disj (.pos (A.neg h))).congr fun _ => by simp only [neg_pos]; grind

/-- Under every continuation the expression admits a decomposition into fractions
    with a nonvanishing denominator on the relevant piece. -/
def Frac (A : Params α) (f : α → ℝ) :=
  ∀ P : α → ℝ → Prop,
    (∀ p q, A.test p → A.test q → Semi A (fun x => q x ≠ 0 ∧ P x (p x / q x))) →
    Semi A (fun x => P x (f x))

theorem regular (h : A.test f) : Frac A f := by
  intro P k
  simpa using k f _ h (A.const 1)

theorem Frac.add (h : Frac A f) (j : Frac A g) : Frac A (fun x => f x + g x) := by
  intro P k
  apply h (fun x u => P x (u + g x))
  intro p q hp hq
  apply j (fun x v => q x ≠ 0 ∧ P x (p x / q x + v))
  intro r s hr hs
  apply (k _ _ (A.add (A.mul hp hs) (A.mul hq hr)) (A.mul hq hs)).congr
  intro x
  by_cases a : q x = 0
  · simp [a]
  by_cases b : s x = 0
  · simp [b]
  simp [a,b,div_add_div _ _ a b]

theorem Frac.mul (h : Frac A f) (j : Frac A g) : Frac A (fun x => f x * g x) := by
  intro P k
  apply h (fun x u => P x (u * g x))
  intro p q hp hq
  apply j (fun x v => q x ≠ 0 ∧ P x (p x / q x * v))
  intro r s hr hs
  apply (k _ _ (A.mul hp hr) (A.mul hq hs)).congr
  intro x
  rw [div_mul_div_comm,mul_ne_zero_iff]
  tauto

theorem Frac.sub (h : Frac A f) (j : Frac A g) : Frac A (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add ((regular (A.const (-1))).mul j)

theorem Frac.inv (h : Frac A f) : Frac A (fun x => (f x)⁻¹) := by
  intro P k
  apply h (fun x u => P x u⁻¹)
  intro p q hp hq
  have zero : Semi A (fun x => P x 0) := by simpa using k _ _ (A.const 0) (A.const 1)
  apply ((nonzero hq).conj ((k _ _ hq hp).disj ((nonzero hp).neg.conj zero))).congr
  intro x
  by_cases b : p x = 0 <;> simp [b]

theorem Frac.div (h : Frac A f) (j : Frac A g) : Frac A (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using h.mul j.inv

theorem Frac.pos (h : Frac A f) : Semi A (fun x => 0 < f x) := by
  apply h (fun _ u => 0 < u)
  intro p q hp hq
  apply ((nonzero hq).conj (Semi.pos (A.mul hp hq))).congr
  intro x
  simp only [div_pos_iff,mul_pos_iff]

theorem Frac.lt (h : Frac A f) (j : Frac A g) : Semi A (fun x => f x < g x) :=
  (j.sub h).pos.congr fun _ => sub_pos

theorem Frac.eq (h : Frac A f) (j : Frac A g) : Semi A (fun x => f x = g x) :=
  ((h.lt j).neg.conj (j.lt h).neg).congr fun _ => by grind
end EAC.ResultI.Count.HP.Path.RealSigns
end
