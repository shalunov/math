import DDStationary
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable {X Y : Type} [Fintype X] [Fintype Y]

def av (f : X → ℝ) := (Fintype.card X:ℝ)⁻¹ * ∑ i, f i

theorem av_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)

theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem av_const [Nonempty X] (r : ℝ) : av (fun _ : X => r) = r := by
  have h : (Fintype.card X:ℝ) ≠ 0 := by positivity
  simp [av,h]

theorem av_flat [Nonempty X] [Nonempty Y] [DecidableEq Y]
    {f : X → Y} (hf : Flat f) (g : Y → ℝ) : av (fun x => g (f x)) = av g := by
  unfold av
  rw [← (Equiv.sigmaFiberEquiv f).sum_comp (fun x => g (f x)), Fintype.sum_sigma]
  have he (i : Y) (x : {x // f x = i}) : f x.val = i := x.property
  simp only [Equiv.sigmaFiberEquiv_apply,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (Fintype.card {x // f x = i}:ℝ)*Fintype.card Y = Fintype.card X :=
    by exact_mod_cast hf i
  have hx : (0:ℝ) < Fintype.card X := by positivity
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  field_simp
  linear_combination g i*h

theorem av_equiv (f : X ≃ Y) (g : Y → ℝ) : av (fun x => g (f x)) = av g := by
  unfold av
  rw [Fintype.card_congr f,Equiv.sum_comp]

theorem av_pair (f : X × Y → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← Finset.mul_sum,mul_inv_rev]
  ring

theorem av_indep (f : X → ℝ) (g : Y → ℝ) :
    av (fun z : X × Y => f z.1 * g z.2) = av f * av g := by
  unfold av
  rw [Fintype.sum_prod_type,← Fintype.sum_mul_sum,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  ring

theorem av_minor [Nonempty X] [Nonempty Y] (f : X → ℝ) (g : Y → ℝ)
    (hg : ∀ y, 0 ≤ g y) {s : X → Y} (hs : Injective s)
    (h : ∀ x, f x ≤ g (s x)) :
    (Fintype.card X:ℝ)*av f ≤ (Fintype.card Y:ℝ)*av g := by
  have hx : (Fintype.card X:ℝ) ≠ 0 := by positivity
  have hy : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  simp only [av,← mul_assoc,mul_inv_cancel₀ hx,mul_inv_cancel₀ hy,one_mul]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)).trans
  rw [← Finset.sum_image (f:=g) hs.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hg y)

end ToralAbC.Nested.Descent.Shift.Paired
