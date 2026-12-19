module
public import Signs11
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path.RealSigns
open scoped Classical
variable {α : Type} {A : Params α} {p q : α × ℝ → ℝ}

def roots (p : α × ℝ → ℝ) (x : α) : Finset ℝ :=
  if h : {t : ℝ | p (x,t) = 0}.Finite then h.toFinset else ∅

def sgn (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0

/-- The scalar Tarski query over distinct real roots. The identically zero
    polynomial contributes the empty sum. -/
def query (p q : α × ℝ → ℝ) (x : α) : ℝ := ∑ y ∈ roots p x, sgn (q (x,y))

/-- Finite case split by signs of coefficients, expressed by continuations. -/
def Step (A : Params α) (f : α → ℝ) :=
  ∀ B : α → ℝ → Prop, (∀ c, Semi A (fun x => B x c)) → Semi A (fun x => B x (f x))

def TarskiQuery : Prop :=
  ∀ {α : Type} (A : Params α) {p q : α × ℝ → ℝ}, Poly A p → Poly A q → Step A (query p q)

theorem sgn_mul (u v : ℝ) : sgn u * sgn v = sgn (u*v) := by
  rcases lt_trichotomy u 0 with h|h|h <;> rcases lt_trichotomy v 0 with j|j|j <;>
    simp [sgn,mul_pos_iff,mul_neg_iff,h,j]; grind

inductive Mix (B : Params α) : (α → ℝ) → Prop
  | sign {f} : B.test f → Mix B (fun x => sgn (f x))
  | lin {f g} (a b : ℝ) : Mix B f → Mix B g → Mix B (fun x => a*f x + b*g x)

variable {f g : α → ℝ}

theorem Mix.mul_sign (hf : Mix A f) (hg : A.test g) :
    Mix A (fun x => f x * sgn (g x)) := by
  induction hf with
  | sign h => simpa only [sgn_mul] using (Mix.sign (A.mul h hg))
  | lin a b _ _ i j => simpa only [add_mul,mul_assoc] using i.lin a b j

theorem Mix.mul (hf : Mix A f) (hg : Mix A g) : Mix A (fun x => f x * g x) := by
  induction hg with
  | sign h => exact hf.mul_sign h
  | lin a b _ _ i j => simpa only [mul_add,mul_left_comm] using i.lin a b j

theorem Mix.one (A : Params α) : Mix A (fun _ => 1) := by
  simpa [sgn] using Mix.sign (A.const 1)

theorem Mix.indicator {P : α → Prop} (h : Semi A P) : Mix A (fun x => if P x then 1 else 0) := by
  induction h with
  | @pos u hu =>
    have i := Mix.sign hu
    have e (v : ℝ) : (1/2)*sgn v + (1/2)*(sgn v * sgn v) = if 0 < v then 1 else 0 := by
      unfold sgn
      split_ifs <;> norm_num
    simpa only [e] using i.lin (1/2) (1/2) (i.mul i)
  | neg _ ih =>
    have e (R : Prop) : (1:ℝ)*1 + (-1)*(if R then 1 else 0) = @ite ℝ (¬R) (Classical.propDecidable _) 1 0 := by
      by_cases h : R <;> simp [h]
    simpa only [e] using (Mix.one A).lin 1 (-1) ih
  | conj _ _ i j =>
    have e (R S : Prop) : (if R then (1:ℝ) else 0) * (if S then 1 else 0) =
        @ite ℝ (R ∧ S) (Classical.propDecidable _) 1 0 := by by_cases h : R <;> simp [h]
    simpa only [e] using i.mul j

theorem sum_mix (tq : TarskiQuery) (hp : Poly A p) (hq : Mix (up A) q) :
    Step A (fun x => ∑ y ∈ roots p x, q (x,y)) := by
  induction hq with
  | sign h => exact tq A hp h
  | @lin u v a b _ _ i j =>
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    intro B h
    apply i (fun x r => B x (a*r + b*(∑ y ∈ roots p x, v (x,y))))
    intro c
    exact j (fun x s => B x (a*c + b*s)) (fun d => h _)

theorem root_test (tq : TarskiQuery) (hp : Poly A p) {P : α × ℝ → Prop}
    (h : Semi (up A) P) : Semi A (fun x => ∃ y ∈ roots p x, P (x,y)) := by
  have hs := sum_mix tq hp (Mix.indicator h)
  have const (c : ℝ) : Semi A (fun _ => 0 < c) := .pos (A.const c)
  apply (hs (fun _ u => 0 < u) const).congr
  intro x
  simp only [Finset.sum_boole,Nat.cast_pos,Finset.card_pos]
  simp [Finset.Nonempty]
end EAC.ResultI.Count.HP.Path.RealSigns
end
