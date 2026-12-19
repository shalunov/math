module
public import Combine
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count

def turn : ℂ := 2 * ↑Real.pi * Complex.I
def height (H : ℝ) := (H + Real.pi) / (2 * Real.pi)

def winding (z : ℂ) : ℤ :=
  (Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z)).symm).choose

theorem log_period (z : ℂ) : z = Complex.log (Complex.exp z) + (winding z : ℂ) * turn :=
  (Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z)).symm).choose_spec

theorem winding_le {z : ℂ} {H : ℝ} (h : ‖z‖ ≤ H) : |(winding z : ℝ)| ≤ height H := by
  have hpi := Real.pi_pos
  have h₁ : z.im - (Complex.exp z).arg = (winding z : ℝ) * (2 * Real.pi) := by
    have h' := congrArg Complex.im (log_period z)
    simp [turn,Complex.mul_im,Complex.mul_re,Complex.log_im] at h'
    linarith
  unfold height
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  rw [← abs_mul,← h₁]
  exact (abs_sub _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans h)
    (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩))

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {P : Pattern (ExpIndex n)}

theorem polyAt (a : Aff q) :
    ∃ f : Vec n → ℂ, Poly f ∧ ∀ x e, At q x e → e a = f x := by
  obtain ⟨z,hz⟩ := a
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨_,Poly.x i,fun _ _ h => h i⟩
  | algebraMap r => exact ⟨_,Poly.c r,fun _ e _ => e.commutes r⟩
  | add x y hx hy h₁ h₂ =>
    obtain ⟨f,hf,ef⟩ := h₁
    obtain ⟨g,hg,eg⟩ := h₂
    exact ⟨_,hf.add hg,fun u e h => (map_add e (⟨x,hx⟩ : Aff q) ⟨y,hy⟩).trans
      (congrArg₂ (· + ·) (ef u e h) (eg u e h))⟩
  | mul x y hx hy h₁ h₂ =>
    obtain ⟨f,hf,ef⟩ := h₁
    obtain ⟨g,hg,eg⟩ := h₂
    exact ⟨_,hf.mul hg,fun u e h => (map_mul e (⟨x,hx⟩ : Aff q) ⟨y,hy⟩).trans
      (congrArg₂ (· * ·) (ef u e h) (eg u e h))⟩

section
variable (S : Finset (ExpIndex n)) (P : Pattern (ExpIndex n))

open Classical in
def ratios (y : Vec n) (i j : ↥S) := if pair P i.val j.val then mon y i.val / mon y j.val else 0

theorem ratios_graph (x : Vec n) (i j : ↥S) :
    ratios S P (expo x) i j = tag P x i.val j.val := by
  have hh : lin (row i.val j.val) x = lin (asRow i.val) x - lin (asRow j.val) x := by
    simp [row,lin,sub_mul,Finset.sum_sub_distrib]
  simp only [ratios,tag,hh,mon_exp,Complex.exp_sub]

def pad (u : ↥S → ↥S → ℂ) (i j : ExpIndex n) : ℂ :=
  if hi : i ∈ S then if hj : j ∈ S then u ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem pad_graph (hP : Groups S P) (x : Vec n) :
    pad S (ratios S P (expo x)) = tag P x := by
  classical
  ext i j
  by_cases h : pair P i j
  · obtain ⟨u,hu,hi,hj⟩ := h
    simp only [pad,dite_eq_left ((hP.1 u hu).2 hi),dite_eq_left ((hP.1 u hu).2 hj),ratios_graph]
  · simp [pad,ratios,tag,h]
end

namespace Display
variable (D : Display (q := q) F)
def coeffFn (i : ExpIndex n) := (polyAt (D.a i)).choose
theorem polynomial (i : ExpIndex n) : Poly (D.coeffFn i) := (polyAt (D.a i)).choose_spec.1

def star (E : Set (Point n)) (P : Pattern (ExpIndex n)) (p : Point n) :=
  p ∈ E ∧ (∀ i ∈ F.support, D.coeffFn i p.1 ≠ 0) ∧
  MinimalSums P (fun i => D.coeffFn i p.1 * mon p.2 i)

theorem to_star {E : Set (Point n)} {x : Vec n} (hx : graph x ∈ E) (hf : D.fits P x) :
    D.star E P (graph x) := by
  obtain ⟨e,he,hn,hm⟩ := hf
  have ee (i) : D.coeffFn i x = e (D.a i) := ((polyAt (D.a i)).choose_spec.2 x e he).symm
  refine ⟨hx,fun i hi => ?_,?_⟩
  · exact (ee i).symm ▸ hn i hi
  simp only [graph,ee,mon_exp]
  exact hm

/-- Real period projection before restriction to integer coordinates. -/
def incidence (E : Set (Point n)) (P : Pattern (ExpIndex n)) (r : Fin n → ℝ)
    (u : ↥F.support → ↥F.support → ℂ) :=
  ∃ p, D.star E P p ∧ (∀ j, p.1 j = Complex.log (p.2 j) + (r j : ℂ) * turn) ∧
    ratios F.support P p.2 = u

def Few (E : Set (Point n)) (P : Pattern (ExpIndex n)) (m : ℕ) :=
  Small 1 fun t u => 2 ≤ t^12 ∧ ∃ z : Fin n → ℤ,
    (∀ j, |(z j : ℝ)| ≤ height ((t^12)^m)) ∧
    D.incidence E P (fun j => (z j : ℝ)) u

theorem integral {E : Set (Point n)} {x : Vec n} (hx : graph x ∈ E) (hf : D.fits P x)
    {H : ℝ} (hh : ‖x‖ ≤ H) :
    ∃ z : Fin n → ℤ, (∀ j, |(z j : ℝ)| ≤ height H) ∧
      D.incidence E P (fun j => (z j : ℝ)) (ratios F.support P (expo x)) := by
  exact ⟨fun j => winding (x j),fun j => winding_le ((norm_le_pi_norm x j).trans hh),
    graph x,D.to_star hx hf,fun j => by rw [Complex.ofReal_intCast]; exact log_period _,rfl⟩
end Display
end EAC.ResultI.Count
end
