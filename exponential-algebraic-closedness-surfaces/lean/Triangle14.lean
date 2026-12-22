module
public import ChartBank14
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceSigns

/-- The fibres are affine, including collapsed and orientation-reversing strips.
There is no regularity assumption on the three horizontal functions. -/
def fibre (A L S : ℝ → ℝ) (u : Space 2) : Space 2 := ![A (u 0),L (u 0)+S (u 0)*u 1]
def Triangular (g : Space 2 → Space 2) : Prop := ∃ A L S, g = fibre A L S

theorem raw_tri {I : Type} {F : (I → ℝ) → ℝ → Space 3} {r : ℕ} {g} (h : g ∈ rawCharts F r) : Triangular g := by
  obtain ⟨v,_,hv⟩ := h
  refine ⟨fun t => v (t^r) 0,fun t => v (t^r) 1,fun t => v (t^r) 2-v (t^r) 1,?_⟩
  funext u
  rw [hv]
  funext j; fin_cases j
  · rfl
  change (1-u 1)*_+u 1*_ = _+(_-_)*u 1
  ring

theorem tri_comp {f g : Space 2 → Space 2} (hf : Triangular f) (hg : Triangular g) : Triangular (f ∘ g) := by
  obtain ⟨A,L,S,rfl⟩ := hf
  obtain ⟨a,l,s,rfl⟩ := hg
  refine ⟨A ∘ a,fun t => L (a t)+S (a t)*l t,fun t => S (a t)*s t,?_⟩
  funext u j; fin_cases j
  · rfl
  change L (a (u 0)) + S (a (u 0))*(l _+s _*_) = L _ + S _*l _ + (S _*s _)*_
  ring

theorem tri_shrink (s : Fin 2 → Option Bool) : Triangular (shrink s) := by
  refine ⟨fun t => halfOffset (s 0)+halfSlope (s 0)*t,fun _ => halfOffset (s 1),fun _ => halfSlope (s 1),?_⟩
  funext u j; fin_cases j <;> rfl

theorem iter_affine (k : ℕ) (f : ℝ → ℝ) (l s t : ℝ) :
    iteratedDeriv k (fun y => f (l+s*y)) t = s^k * iteratedDeriv k f (l+s*t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih,deriv_const_mul_field]
    have h := deriv_comp_mul_left s (fun y => iteratedDeriv k f (l+y)) t
    change deriv (fun y => iteratedDeriv k f (l+s*y)) t = _ at h
    rw [h,deriv_comp_const_add]
    simp only [smul_eq_mul,pow_succ,iteratedDeriv_succ]
    ring

theorem update_fibre (x t a : ℝ) : Function.update (![x,t] : Space 2) 1 a = ![x,a] := by
  funext j; fin_cases j <;> simp [Function.update]

theorem vertical_iter (f : Space 2 → ℝ) (k : ℕ) (x t : ℝ) :
    SurfaceSigns.mixed f (List.replicate k 1) ![x,t] = iteratedDeriv k (fun v => f ![x,v]) t := by
  induction k generalizing t with
  | zero => simp [SurfaceSigns.mixed]
  | succ k ih =>
    simp only [List.replicate_succ,SurfaceSigns.mixed,delta,update_fibre,Matrix.cons_val_one,
      iteratedDeriv_succ,ih]
    rfl

/-- All actual vertical mixed derivatives obey the exact scaling law,
including zero-width fibres, without a smoothness premise. -/
theorem fibre_mixed (f : Space 2 → ℝ) (A L S : ℝ → ℝ) (k : ℕ) (x t : ℝ) :
    SurfaceSigns.mixed (f ∘ fibre A L S) (List.replicate k 1) ![x,t] =
      (S x)^k * SurfaceSigns.mixed f (List.replicate k 1) (fibre A L S ![x,t]) := by
  rw [vertical_iter]
  change iteratedDeriv k (fun v => f ![A x,L x+S x*v]) t =
    _ * SurfaceSigns.mixed _ _ ![A x,L x+S x*t]
  rw [vertical_iter]
  exact iter_affine k (fun v => f ![A x,v]) _ _ _
end EAC.ResultI.Count.HP.Uniform.Trace14
end
