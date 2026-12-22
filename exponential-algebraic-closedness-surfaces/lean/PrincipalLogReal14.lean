module
public import Unary
public import Mathlib.ModelTheory.Definability
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
@[expose] public section
noncomputable section
open Set FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14

def compactSin (u : ℝ) := if |u| ≤ 1 then Real.sin (Real.pi*u) else 0
def compactCos (u : ℝ) := if |u| ≤ 1 then Real.cos (Real.pi*u) else 0

/-- An actual first-order language on reals. Only exponential and TWO
restrictions of entire functions to [-1,1] are non-semialgebraic symbols. -/
inductive Fn : ℕ → Type
  | plus : Fn 2 | minus : Fn 2 | times : Fn 2 | inv : Fn 1 | ltFlag : Fn 2
  | exp : Fn 1 | sinR : Fn 1 | cosR : Fn 1
def lang : Language where
  Functions := Fn
  Relations := fun _ => Empty
def interpret : {n : ℕ} → Fn n → (Fin n → ℝ) → ℝ
  | _,.plus,a => a 0+a 1
  | _,.minus,a => a 0-a 1
  | _,.times,a => a 0*a 1
  | _,.inv,a => (a 0)⁻¹
  | _,.ltFlag,a => if a 0 < a 1 then 1 else 0
  | _,.exp,a => Real.exp (a 0)
  | _,.sinR,a => compactSin (a 0)
  | _,.cosR,a => compactCos (a 0)
instance : lang.Structure ℝ where
  funMap := interpret
  RelMap := fun h => h.elim

/-- Entire quantified graph, including the totalized value at zero and which
side of the cut owns negative real inputs. No unrestricted sine or cosine. -/
def graph (z w : ℂ) :=
  (z=0 ∧ w=0) ∨ -Real.pi < w.im ∧ w.im ≤ Real.pi ∧
    z.re = Real.exp w.re * compactCos (w.im/Real.pi) ∧
    z.im = Real.exp w.re * compactSin (w.im/Real.pi)

theorem trig_cut {t : ℝ} (hl : -Real.pi < t) (hu : t≤Real.pi) :
    compactCos (t/Real.pi) = Real.cos t ∧ compactSin (t/Real.pi) = Real.sin t := by
  have hp := Real.pi_pos
  have ht : |t/Real.pi| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_one hp,abs_le]
    exact ⟨hl.le,hu⟩
  simp [compactCos,compactSin,ht,hp.ne',mul_div_cancel₀]

theorem graph_iff (z w : ℂ) : graph z w ↔ z.log = w := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨hl,hu,hr,hi⟩)
    · exact Complex.log_zero
    obtain ⟨c,s⟩ := trig_cut hl hu
    have e : z = Complex.exp w := Complex.ext (by simpa only [Complex.exp_re,c] using hr)
      (by simpa only [Complex.exp_im,s] using hi)
    exact e ▸ Complex.log_exp hl hu
  rintro rfl
  by_cases e : z=0
  · exact Or.inl ⟨e,by simp [e]⟩
  have hl := Complex.neg_pi_lt_log_im z
  have hu := Complex.log_im_le_pi z
  obtain ⟨c,s⟩ := trig_cut hl hu
  have h := (Complex.exp_log e).symm
  exact Or.inr ⟨hl,hu,by simpa only [Complex.exp_re,c] using congrArg Complex.re h,
    by simpa only [Complex.exp_im,s] using congrArg Complex.im h⟩

abbrev DF {α : Type} (f : (α → ℝ) → ℝ) := (Set.univ : Set ℝ).DefinableFun lang f
abbrev DP {α : Type} (P : (α → ℝ) → Prop) := (Set.univ : Set ℝ).Definable lang {x | P x}
abbrev DC {α : Type} (z : (α → ℝ) → ℂ) :=
  DF (fun x => (z x).re) ∧ DF (fun x => (z x).im)

theorem df_const {α : Type} (c : ℝ) : DF (fun _ : α → ℝ => c) := lang.definableFun_const α (mem_univ _)
theorem df_input {α : Type} (i : α) : DF (fun x => x i) := DefinableFun.proj lang
theorem df_op {α : Type} {n : ℕ} (f : Fn n) (v : (α → ℝ) → Fin n → ℝ) (hv : ∀j,DF (fun a => v a j)) :
    DF (fun a => interpret f (v a)) := (DefinableFun.fun_symbol (L := lang) f).of_empty.comp hv
theorem df_un {α : Type} (f : Fn 1) {a : (α → ℝ) → ℝ} (h : DF a) :
    DF (fun v => interpret f (fun _ => a v)) := df_op f _ (fun _ => h)
theorem df_bin {α : Type} (f : Fn 2) {a b : (α → ℝ) → ℝ} (h : DF a) (k : DF b) :
    DF (fun v => interpret f ![a v,b v]) := df_op f _ (fun j => by fin_cases j <;> first | exact h | exact k)
theorem df_lt {α : Type} {a b : (α → ℝ) → ℝ} (h : DF a) (k : DF b) : DP (fun x => a x<b x) := by
  have H := (df_bin Fn.ltFlag h k).ofPred_eq (df_const 1)
  simpa [interpret] using H

end EAC.ResultI.Count.HP.Local.Real14
end
