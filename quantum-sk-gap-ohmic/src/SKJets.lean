module
public import SKMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

noncomputable def jet (r s t : ℝ) (f : Moments) : ℕ → Moments
  | 0 => f
  | k+1 => fun a b c => (r:ℂ)*jet r s t f k (a+1) b c +
    (s:ℂ)*jet r s t f k a (b+1) c + (t:ℂ)*jet r s t f k a b (c+1)

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)
include hg hb

theorem jet_shift (d : ℝ) (k a b c : ℕ) :
    Tendsto (fun n => jet d 0 d (mom Γ β n false) k a (b+1) c +
      jet d 0 d (mom Γ β n false) k a b (c+1)) atTop (𝓝 0) := by
  induction k generalizing a b c with
  | zero => exact shift_moment hg hb a b c
  | succ k ih =>
    have e := ((ih (a+1) b c).add (ih a b (c+1))).const_mul (d:ℂ)
    rw [add_zero,mul_zero] at e
    exact e.congr' (Eventually.of_forall fun n => by simp only [jet,Complex.ofReal_zero];ring)

theorem jet_translate (h d : ℝ) (k a b c : ℕ) :
    Tendsto (fun n => jet d h (h+d) (mom Γ β n false) k a b c -
      jet d 0 d (mom Γ β n false) k a b c) atTop (𝓝 0) := by
  induction k generalizing a b c with
  | zero => simp [jet]
  | succ k ih =>
    have e := ((((ih (a+1) b c).const_mul (d:ℂ)).add
      ((ih a (b+1) c).const_mul (h:ℂ))).add
      ((ih a b (c+1)).const_mul ((h:ℂ)+d))).add ((jet_shift hg hb d k a b c).const_mul (h:ℂ))
    simp only [mul_zero,add_zero] at e
    exact e.congr' (Eventually.of_forall fun n => by simp only [jet,Complex.ofReal_zero,Complex.ofReal_add];ring)

theorem jet_swap (h d : ℝ) (k a b c : ℕ) :
    Tendsto (fun n => jet d h (h+d) (mom Γ β n false) k a b c -
      jet h d (h+d) (mom Γ β n true) k b a c) atTop (𝓝 0) := by
  induction k generalizing a b c with
  | zero => exact reordering hg hb.le a b c
  | succ k ih =>
    have e := (((ih (a+1) b c).const_mul (d:ℂ)).add
      ((ih a (b+1) c).const_mul (h:ℂ))).add ((ih a b (c+1)).const_mul ((h:ℂ)+d))
    simp only [mul_zero,add_zero] at e
    exact e.congr' (Eventually.of_forall fun n => by simp only [jet,Complex.ofReal_add];ring)

def rayJet (Γ β : ℝ) (n : ℕ) (h d : ℝ) (k : ℕ) :=
  if h < d then jet h d (h+d) (mom Γ β n true) k 0 0 0
  else jet d h (h+d) (mom Γ β n false) k 0 0 0

theorem jet_place (h d : ℝ) (k : ℕ) :
    Tendsto (fun n => rayJet Γ β n h d k -
      jet d 0 d (mom Γ β n false) k 0 0 0) atTop (𝓝 0) := by
  unfold rayJet
  split_ifs
  · have e := (jet_translate hg hb h d k 0 0 0).sub (jet_swap hg hb h d k 0 0 0)
    rw [sub_zero] at e
    exact e.congr' (Eventually.of_forall fun n => by ring)
  exact jet_translate hg hb h d k 0 0 0

def polyDiff (Γ β : ℝ) (n : ℕ) (h d R : ℝ) (N : ℕ) :=
  ∑ k ∈ range N, R^k / (k.factorial:ℝ) * ‖rayJet Γ β n h d k - rayJet Γ β n 0 d k‖

theorem poly_diff_limit (h d R : ℝ) (N : ℕ) :
    Tendsto (fun n => polyDiff Γ β n h d R N) atTop (𝓝 0) := by
  induction N with
  | zero => simp [polyDiff]
  | succ k ih =>
    have e := (jet_place hg hb h d k).sub (jet_place hg hb 0 d k)
    simp only [sub_sub_sub_cancel_right,sub_zero] at e
    have g := ih.add (e.norm.const_mul (R^k / (k.factorial:ℝ)))
    simpa only [polyDiff,sum_range_succ,norm_zero,mul_zero,add_zero] using g

-- REPORTS
end SK
end
end
#check SK.jet_shift
#print axioms SK.jet_shift
#check SK.jet_translate
#print axioms SK.jet_translate
#check SK.jet_swap
#print axioms SK.jet_swap
#check SK.jet_place
#print axioms SK.jet_place
#check SK.poly_diff_limit
#print axioms SK.poly_diff_limit
