module
public import Steiner.Family

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


namespace Family

/-- The contact condition after clearing all positive denominators. -/
def D (s t p : ℝ) := (s*t+1)^2 - 4*(s+t)^2 - 4*(s+t)*p

def SignLaw (g d : ℝ) := (g = 0 ↔ d = 0) ∧ (g < 0 ↔ 0 < d) ∧ (0 < g ↔ d < 0)

lemma identify {s t p A B c u : ℝ} (ha : 1 < A) (hb : 1 < B)
    (hp : 0 < p) (hu : 0 < u) (uval : u = (s+t)/p) (ps : p^2 = t^2-1)
    (asq : A^2 = u^2 + s^2) (bsq : B^2 = u^2 + s^2) (cv : c = s^2-u^2) :
    SignLaw (gap A B c) (D s t p) := by
  have eq : B = A := (sq_eq_sq₀ (by linarith) (by linarith)).mp (bsq.trans asq.symm)
  subst B c
  have ga : gap A A (s^2-u^2) = (A-1+2*u) * (1+2*u-A) := by
    unfold gap
    linear_combination 2*asq
  have da : D s t p = p^2 * (A+1+2*u) * (A-(1+2*u)) := by
    unfold D
    rw [mul_assoc (p^2), show (A+1+2*u) * (A-(1+2*u)) = A^2 - (1+2*u)^2 by ring, asq, uval]
    field_simp
    linear_combination (1-s^2)*ps
  have gpos : 0 < A-1+2*u := by linarith
  have dpos : 0 < p^2 * (A+1+2*u) := mul_pos (sq_pos_of_pos hp) (by linarith)
  have negiff {a b : ℝ} (h : 0 < a) : a * b < 0 ↔ b < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left h, neg_pos]
  rw [ga, da]
  simp only [SignLaw, mul_eq_zero, ne_of_gt gpos, ne_of_gt dpos, false_or,
    negiff gpos, negiff dpos,
    mul_pos_iff_of_pos_left gpos, mul_pos_iff_of_pos_left dpos]
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

variable (w : Family)

lemma top : SignLaw (w.frame.δ 0 1) (D w.s w.t w.p) := by
  refine identify (w.frame.A_gt 0) (w.frame.A_gt 1) w.P w.up rfl w.psq ?_ ?_ ?_
  all_goals
    try rw [← Frame.c_diag]
    dsimp [Frame.c,frame,verts]
    rw [dot]; ring

lemma bottom : SignLaw (w.frame.δ 2 3) (D w.t w.s w.q) := by
  refine identify (w.frame.A_gt 2) (w.frame.A_gt 3) w.Q w.vp
    (by rw [v,add_comm]) w.qsq ?_ ?_ ?_
  all_goals
    try rw [← Frame.c_diag]
    dsimp [Frame.c,frame,verts]
    rw [dot]; ring

lemma cross : 0 < w.frame.δ 0 2 ∧ 0 < w.frame.δ 0 3 ∧
    0 < w.frame.δ 1 2 ∧ 0 < w.frame.δ 1 3 := by
  have := mul_pos w.sp w.tp
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply Frame.δ_pos
  · change ⟪vec w.u 0 w.s, vec 0 w.v (-w.t)⟫ < 1
    rw [dot]; linarith
  · change ⟪vec w.u 0 w.s, vec 0 (-w.v) (-w.t)⟫ < 1
    rw [dot]; linarith
  · change ⟪vec (-w.u) 0 w.s, vec 0 w.v (-w.t)⟫ < 1
    rw [dot]; linarith
  change ⟪vec (-w.u) 0 w.s, vec 0 (-w.v) (-w.t)⟫ < 1
  rw [dot]; linarith

theorem count : w.frame.h = (if D w.s w.t w.p = 0 then 1 else 0) +
    (if D w.t w.s w.q = 0 then 1 else 0) := by
  obtain ⟨a,b,c,e⟩ := w.cross
  rw [w.frame.h_sum]
  simp [a.ne',b.ne',c.ne',e.ne',w.top.1,w.bottom.1]

end Family
end Steiner
