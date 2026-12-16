module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Exact one-defect search, including padding, query count and normalization. -/
open Real Finset
noncomputable section
namespace Marginal

variable {A : Type} [Fintype A]

def phase (S : A → Prop) [DecidablePred S] (v : A → ℝ) (a : A) : ℝ :=
  if S a then -v a else v a

def reflect (u v : A → ℝ) (a : A) : ℝ :=
  2 * (∑ b, u b * v b) * u a - v a

def iterate (u : A → ℝ) (S : A → Prop) [DecidablePred S] : ℕ → A → ℝ
| 0 => u
| t+1 => reflect u (phase S (iterate u S t))

lemma phase_iso (S : A → Prop) [DecidablePred S] (v w : A → ℝ) :
    ∑ a, phase S v a * phase S w a = ∑ a, v a * w a := by
  apply sum_congr rfl; intro i _
  by_cases h : S i <;> simp [phase,h]

lemma reflect_iso (u v w : A → ℝ) (hu : ∑ a, u a * u a = 1) :
    ∑ a, reflect u v a * reflect u w a = ∑ a, v a * w a := by
  let p := ∑ a, u a * v a
  let q := ∑ a, u a * w a
  have hx (a : A) : reflect u v a * reflect u w a =
      4*p*q*(u a*u a) - 2*p*(u a*w a) - 2*q*(u a*v a) + v a*w a := by
    change (2*p*u a-v a)*(2*q*u a-w a) = _
    ring
  simp only [hx,sum_add_distrib,sum_sub_distrib,← mul_sum,hu]
  change 4*p*q*1-2*p*q-2*q*p+_ = _
  ring

lemma iterate_unit (u : A → ℝ) (S : A → Prop) [DecidablePred S]
    (hu : ∑ a, u a * u a = 1) (t : ℕ) :
    ∑ i, iterate u S t i * iterate u S t i = 1 := by
  induction t with
  | zero => exact hu
  | succ t ih => simp only [iterate, reflect_iso _ _ _ hu, phase_iso, ih]

section Mark
variable [DecidableEq A]

lemma mark_invariant (u : A → ℝ) (i : A) (θ : ℝ)
    (hu : ∑ a, u a * u a = 1) (hi : u i = sin θ) (t : ℕ) (a : A) :
    cos θ * iterate u (· = i) t a =
    cos ((2*(t:ℝ)+1)*θ)*u a + sin (2*(t:ℝ)*θ)*(if a=i then 1 else 0) := by
  induction t generalizing a with
  | zero => simp [iterate]
  | succ t ih =>
    let φ := 2*(t:ℝ)*θ
    have hstep (b : A) :
        cos θ * phase (· = i) (iterate u (· = i) t) b =
          cos (φ+θ) * u b - sin (φ+2*θ)*(if b=i then 1 else 0) := by
      have hh := ih b
      rw [show (2*(t:ℝ)+1)*θ=φ+θ by dsimp [φ];ring] at hh
      by_cases hb : b=i
      · subst b
        simp only [phase,if_true,mul_neg,hh,hi,show 2*(t:ℝ)*θ=φ from rfl]
        rw [show φ+2*θ=φ+θ+θ by ring,sin_add,sin_add,cos_add]
        nlinarith [congrArg (fun v : ℝ => v * sin φ) (sin_sq_add_cos_sq θ)]
      · simp only [phase,hb,if_false,hh,mul_zero,sub_zero,add_zero]
    have hdot : cos θ * (∑ b, u b * phase (· = i) (iterate u (· = i) t) b) =
        cos (φ+θ) - sin (φ+2*θ) * sin θ := by
      rw [mul_sum]
      calc
        _ = ∑ b, (cos (φ+θ)*(u b*u b) - sin (φ+2*θ)*u b*(if b=i then 1 else 0)) := by
          apply sum_congr rfl; intro b _
          rw [mul_left_comm,hstep]
          ring
        _ = _ := by simp [sum_sub_distrib, ← mul_sum,hu,hi]
    have hangle : 2*(cos (φ+θ) - sin (φ+2*θ)*sin θ) - cos (φ+θ) =
        cos (φ+2*θ+θ) := by
      have hsub := cos_sub (φ+2*θ) θ
      rw [show φ+2*θ-θ=φ+θ by ring] at hsub
      rw [cos_add (φ+2*θ) θ]
      linarith
    rw [iterate,reflect,mul_sub,hstep]
    rw [← mul_assoc,mul_left_comm (cos θ) 2,hdot,Nat.cast_succ]
    rw [show (2*((t:ℝ)+1)+1)*θ=φ+2*θ+θ by dsimp [φ];ring,
        show 2*((t:ℝ)+1)*θ=φ+2*θ by dsimp [φ];ring,← hangle]
    ring

def angle (q : ℕ) : ℝ := π / (4*(q:ℝ)+2)

lemma exact_search (u : A → ℝ) (i : A) (q : ℕ) (hq : 0 < q)
    (hu : ∑ a, u a * u a = 1) (hi : u i = sin (angle q)) (a : A) :
    iterate u (· = i) q a = if a=i then 1 else 0 := by
  have h₀ : 0 < angle q := by unfold angle; positivity
  have h₁ : angle q < π/2 := by
    unfold angle
    exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith [show 0 < (q:ℝ) by exact_mod_cast hq])
  have hc := cos_pos_of_mem_Ioo (show angle q ∈ Set.Ioo (-(π/2)) (π/2)
    from ⟨by linarith,h₁⟩)
  have ht : (2*(q:ℝ)+1)*angle q = π/2 := by
    unfold angle
    field_simp
    ring
  have hu' := mark_invariant u i _ hu hi q a
  rw [ht,cos_pi_div_two,zero_mul,zero_add,
    show 2*(q:ℝ)*angle q = π/2-angle q by linarith,
    sin_pi_div_two_sub] at hu'
  exact mul_left_cancel₀ hc.ne' hu'

end Mark

def address (X : Type) (q : ℕ) [Fintype X] : Option X → ℝ
| none => √(1-(Fintype.card X:ℝ)*sin (angle q)^2)
| some _ => sin (angle q)

lemma address_unit (X : Type) [Fintype X] (q : ℕ) (hq : 0 < q)
    (h : Fintype.card X ≤ q^2) :
    ∑ a, address X q a * address X q a = 1 := by
  have h₀ : 0 ≤ angle q := by unfold angle; positivity
  have h₁ : angle q ≤ 1 / q := by
    unfold angle
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    nlinarith [pi_lt_four]
  have h₂ : 0 ≤ sin (angle q) := by
    apply sin_nonneg_of_nonneg_of_le_pi h₀
    unfold angle
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have h₃ := (le_div_iff₀ (by positivity : (0:ℝ)<q)).mp
      ((sin_le h₀).trans h₁)
  have h₄ : (Fintype.card X:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast h
  have hs : 0 ≤ 1 - (Fintype.card X:ℝ)*sin (angle q)^2 := by
    have h₅ := pow_le_pow_left₀ (show 0 ≤ sin (angle q)*(q:ℝ) by positivity) h₃ 2
    rw [mul_pow,one_pow,mul_comm] at h₅
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans h₅)
  rw [Fintype.sum_option]
  simp only [address,Real.mul_self_sqrt hs,sum_const,card_univ,nsmul_eq_mul]
  ring

#print axioms exact_search
#print axioms address_unit
end Marginal
end
