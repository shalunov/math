module
public import DefinableReduct14
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
@[expose] public section
noncomputable section
open Set Function FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
inductive Symbol : ℕ→Type
  | plus : Symbol 2 | minus : Symbol 2 | times : Symbol 2 | inv : Symbol 1
  | ltFlag : Symbol 2 | exp : Symbol 1 | atan : Symbol 1

def base : Language where
  Functions := Symbol
  Relations := fun _ => Empty
def interp : {n : ℕ}→Symbol n→(Fin n→ℝ)→ℝ
  | _,.plus,a => a 0+a 1
  | _,.minus,a => a 0-a 1
  | _,.times,a => a 0*a 1
  | _,.inv,a => (a 0)⁻¹
  | _,.ltFlag,a => if a 0<a 1 then 1 else 0
  | _,.exp,a => Real.exp (a 0)
  | _,.atan,a => Real.arctan (a 0)
instance : base.Structure ℝ where
  funMap := interp
  RelMap := fun e => e.elim

theorem atan_positive {z : ℂ} (h : 0<z.re) : Real.arctan (z.im/z.re)=z.arg := by
  rw [←Complex.tan_arg]
  have e := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  exact Real.arctan_tan e.1 e.2

/-- In the old reduct arctangent is *just* the imaginary part of log(1+i*t). -/
theorem old_atan {α : Type} (f : (α→ℝ)→ℝ) (hf : DF f) : DF (fun v => Real.arctan (f v)) := by
  let z := fun v => Complex.mk 1 (f v)
  have h : DC z := ⟨df_const 1,hf⟩
  have e : ∀v,Real.arctan (f v)=(z v).log.im := fun v => by
    simpa [z,Complex.log_im] using (atan_positive (z := z v) (by norm_num [z]))
  simpa only [e] using (dc_log h).2

theorem from_old : FInterpret base lang ℝ := by
  intro n s;cases s with
  | plus => exact df_add (df_input 0) (df_input 1)
  | minus => exact df_sub (df_input 0) (df_input 1)
  | times => exact df_mul (df_input 0) (df_input 1)
  | inv => exact df_inv (df_input 0)
  | ltFlag => exact df_op Fn.ltFlag _ (fun j => df_input j)
  | exp => exact df_un Fn.exp (df_input 0)
  | atan => exact old_atan _ (df_input 0)

abbrev D {α : Type} (f : (α→ℝ)→ℝ) := DFIn base f
abbrev P {α : Type} (p : (α→ℝ)→Prop) := DPIn base p
variable {α : Type} {f g : (α→ℝ)→ℝ}
theorem sym {n : ℕ} (s : Symbol n) (v : (α→ℝ)→Fin n→ℝ) (hv : ∀i,D (fun w => v w i)) :
    D (fun w => interp s (v w)) := (DefinableFun.fun_symbol (L := base) s).of_empty.comp hv
theorem dyad (s : Symbol 2) (h : D f) (k : D g) : D (fun w => interp s ![f w,g w]) :=
  sym s _ (fun j => by fin_cases j <;> first | exact h | exact k)
theorem c (a : ℝ) : D (fun _ : α→ℝ => a) := base.definableFun_const _ (mem_univ _)
theorem v (j : α) : D (fun w => w j) := DefinableFun.proj base
theorem mul (h : D f) (k : D g) : D (fun w => f w*g w) := dyad .times h k
theorem add (h : D f) (k : D g) : D (fun w => f w+g w) := dyad .plus h k
theorem sub (h : D f) (k : D g) : D (fun w => f w-g w) := dyad .minus h k
theorem div (h : D f) (k : D g) : D (fun w => f w/g w) := mul h (sym .inv _ (fun _ => k))
theorem lt (h : D f) (k : D g) : P (fun w => f w<g w) := by
  simpa [interp] using (dyad .ltFlag h k).ofPred_eq (c 1)
theorem atn (h : D f) : D (fun w => Real.arctan (f w)) := sym .atan _ (fun _ => h)

def ratio (sin : Bool) (q : ℝ) :=
  if sin then (2*q)/(1+q*q) else (1-q*q)/(1+q*q)
theorem doubleTrig (sin : Bool) (q : ℝ) : (if sin then Real.sin (2*Real.arctan q)
    else Real.cos (2*Real.arctan q))=ratio sin q := by
  have h := Real.tan_arctan q
  rw [Real.tan_eq_sin_div_cos,div_eq_iff (Real.cos_arctan_pos q).ne'] at h
  have k := Real.cos_sq_arctan q
  have d : 1+q*q≠0 := by nlinarith [sq_nonneg q]
  cases sin
  · simp only [Bool.false_eq_true,if_false,Real.cos_two_mul,ratio,k]
    field_simp;ring
  simp only [if_true,Real.sin_two_mul,ratio,h]
  rw [show 2*(q*Real.cos (Real.arctan q))*Real.cos (Real.arctan q) =
    2*q*Real.cos (Real.arctan q)^2 by ring,k]
  ring_nf

theorem half_angle {t : ℝ} (h : |t|<1) : ∃q, Real.arctan q=Real.pi*t/2 := by
  have e := abs_lt.mp h
  refine ⟨Real.tan (Real.pi*t/2), Real.arctan_tan ?_ ?_⟩
  · nlinarith [mul_pos Real.pi_pos (show 0<t+1 by linarith [e.1])]
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr e.2)]

theorem d_ratio (sin : Bool) (h : D f) : D (fun w => ratio sin (f w)) := by
  cases sin
  · exact div (sub (c 1) (mul h h)) (add (c 1) (mul h h))
  exact div (mul (c 2) h) (add (c 1) (mul h h))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
