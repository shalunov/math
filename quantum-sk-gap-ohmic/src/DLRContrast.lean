module
public import PosteriorTransfer


/-! Contrast -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

def splitP (a t : ℝ) := a/(a+t)
def spanP (a b c : ℝ) := ∀ t : ℝ, 0 < t → |splitP a t - splitP b t| ≤ c

variable {a b c d u v : ℝ}

theorem spanRefl (a : ℝ) : spanP a a 0 := fun t _ => by simp

theorem spanSymm (h : spanP a b u) : spanP b a u := by
  intro t p
  rw [abs_sub_comm]
  exact h t p

theorem spanAdd (h : spanP a b u) (k : spanP b c v) : spanP a c (u+v) := by
  intro t p
  exact (abs_sub_le _ _ _).trans (add_le_add (h t p) (k t p))

theorem spanScale (h : spanP a b u) (p : 0 < c) : spanP (c*a) (c*b) u := by
  intro t q
  have m (x : ℝ) : splitP (c*x) t = splitP x (t/c) := by
    unfold splitP
    rw [show c*x+t = c*(x+t/c) by field_simp,mul_div_mul_left _ _ p.ne']
  rw [m,m]
  exact h _ (div_pos q p)

theorem spanMul (h : spanP a b u) (k : spanP c d v) (p : 0 < c) (q : 0 < b) :
    spanP (a*c) (b*d) (u+v) := by
  have w := spanScale h p
  rw [mul_comm c a,mul_comm c b] at w
  exact spanAdd w (spanScale k q)

theorem spanExp (a b : ℝ) : spanP (Real.exp a) (Real.exp b) (|a-b|/4) := by
  intro t p
  let f := fun x => splitP (Real.exp x) t
  let d := fun x : ℝ => Real.exp x*t/(Real.exp x+t)^2
  have l (x : ℝ) (_ : x ∈ Set.univ) : HasDerivWithinAt f (d x) Set.univ x := by
    have w := Real.hasDerivAt_exp x
    have z := w.div (w.add_const t) (show Real.exp x + t ≠ 0 by positivity)
    rw [show Real.exp x*(Real.exp x+t) - Real.exp x*Real.exp x = Real.exp x*t by ring] at z
    exact z.hasDerivWithinAt
  have u (x : ℝ) (_ : x ∈ Set.univ) : ‖d x‖ ≤ 1/4 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d x by unfold d; positivity)]
    unfold d
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp x-t)]
  have z := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    l u (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using z

theorem spanBox (p : 0 < a) (q : 0 < b) (r : 0 < c)
    (l : c*Real.exp (-d) ≤ a) (m : a ≤ c*Real.exp d)
    (s : c*Real.exp (-d) ≤ b) (t : b ≤ c*Real.exp d) :
    spanP a b (d/2) := by
  have w {x : ℝ} (h : 0 < x) (f : c*Real.exp (-d) ≤ x) (g : x ≤ c*Real.exp d) :
      |Real.log x-Real.log c| ≤ d := by
    have i := Real.log_le_log (by positivity) f
    have j := Real.log_le_log h g
    rw [Real.log_mul r.ne' (Real.exp_pos _).ne',Real.log_exp] at i j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have y := spanExp (Real.log a) (Real.log b)
  rw [Real.exp_log p,Real.exp_log q] at y
  intro z v
  apply (y _ v).trans
  have f := w p l m
  have g := w q s t
  rw [abs_sub_comm (Real.log b)] at g
  linarith [abs_sub_le (Real.log a) (Real.log c) (Real.log b)]

def stepOdds (r : ℝ) (b : Bool) := step r true b / step r false b

theorem spanStep {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    spanP (stepOdds r true) (stepOdds r false) r := by
  intro t p
  obtain ⟨_,d,u,v⟩ := affine hr (w:=fun b => if b then 1 else t)
    (by intro x; split <;> positivity)
  have z (b : Bool) :
      outMean r (fun b => if b then 1 else t) b = 2*splitP (stepOdds r b) t - 1 := by
    have a := step_pos hr true b
    have c := step_pos hr false b
    simp only [outMean,part,Fintype.sum_bool,sg,↓reduceIte,Bool.false_eq_true,splitP,stepOdds]
    field_simp
    ring
  rw [← show (outMean r (fun b => if b then 1 else t) true -
      outMean r (fun b => if b then 1 else t) false)/2 =
      splitP (stepOdds r true) t - splitP (stepOdds r false) t by rw [z,z];ring,v,v]
  simp only [sg,↓reduceIte,Bool.false_eq_true]
  apply abs_le.mpr
  constructor <;> linarith [u.1,u.2,hr.1]

end Marked
end
end


#check Marked.spanRefl
#print axioms Marked.spanRefl
#check Marked.spanSymm
#print axioms Marked.spanSymm
#check Marked.spanAdd
#print axioms Marked.spanAdd
#check Marked.spanScale
#print axioms Marked.spanScale
#check Marked.spanMul
#print axioms Marked.spanMul
#check Marked.spanExp
#print axioms Marked.spanExp
#check Marked.spanBox
#print axioms Marked.spanBox
#check Marked.spanStep
#print axioms Marked.spanStep
