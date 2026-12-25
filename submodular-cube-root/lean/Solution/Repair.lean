import Solution.Normal

/-! Undo the scale normalization and trim all additive errors, with rational
    outputs on the two tables used by the separator. -/
noncomputable section
open Finset
namespace Cube.Fit.Norm

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t q : I → ℚ}

/-- Extension to real scale arguments for the semantic LP.
Outside the scale list the default shrinks to zero. -/
def liftD (x : X V t → ℝ) (ε s : ℝ) (i : V) : ℝ :=
  if hs : RLP.realToRat s ∈ scal t then s * D x ⟨_,hs⟩ i else ε*s

def liftC (v : I → ℚ) (x : X V t → ℝ) (s : ℝ) (b c : I) : ℝ :=
  if hs : RLP.realToRat s ∈ scal t then s * C v x ⟨_,hs⟩ b c else 0

omit [DecidableEq V] in
lemma liftC_budget (v q : I → ℚ) (x : X V t → ℝ) :
    (∑ s ∈ levels (realVec t), s * ∑ b, realVec q b * ∑ c, realVec q c * liftC v x s b c) =
    ∑ s : S t, ∑ b, ∑ c, (s.val:ℝ)^2 * (q b:ℝ) * (q c:ℝ) * C v x s b c := by
  unfold realVec
  rw [RLP.level_cast, sum_image (Rat.cast_injective (α := ℝ)).injOn]
  rw [show univ.image t = scal t from rfl, sum_subtype (scal t) (p := fun s => s ∈ scal t) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro s _
  simp only [mul_sum, liftC, RLP.realToRat_cast, dite_eq_left s.property]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

lemma approx_scaled {x : X V t → ℝ} {ε : ℝ} (w : Scales (realVec v) (realVec t))
    (nn : ∀ i, 0 ≤ x i) (h : Valid A v t q x ε) (he : ε ≤ 1) :
    Approx A (realVec v) (realVec t) (realVec q) ε (liftD x ε)
      (fun j i => (t j:ℝ) * Y A x j i) (liftC v x) := by
  have tp (j : I) : (0:ℝ) < t j := w.pos j
  have dEq (j i) : liftD x ε (realVec t j) i = (t j:ℝ) * D x (atRow t j) i := by
    simp only [realVec,liftD,RLP.realToRat_cast,dite_eq_left (show t j ∈ scal t from (atRow t j).property),atRow]
  have cEq (j b c) : liftC v x (realVec t j) b c = (t j:ℝ) * C v x (atRow t j) b c := by
    simp only [realVec,liftC,RLP.realToRat_cast,dite_eq_left (show t j ∈ scal t from (atRow t j).property),atRow]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j i hi
    simp [Y,hi]
  · intro j i
    rw [dEq,realVec]
    linarith only [mul_le_mul_of_nonneg_left (h.bound j i) (tp j).le]
  · intro j
    rw [← mul_sum,realVec,realVec]
    have e := mul_le_mul_of_nonneg_right (h.low j) (tp j).le
    rw [add_mul,neg_mul,neg_mul,div_mul_cancel₀ _ (tp j).ne'] at e
    linarith only [e]
  · intro j
    rw [← mul_sum,realVec]
    linarith only [mul_le_mul_of_nonneg_left (h.high j) (tp j).le]
  · intro j b
    rw [← mul_sum,realVec,realVec]
    have e := mul_le_mul_of_nonneg_right (h.rows j b) (tp j).le
    rw [add_mul,div_mul_cancel₀ _ (tp j).ne'] at e
    linarith only [e]
  · intro j i
    apply mul_nonneg (tp j).le
    unfold Y
    split
    · exact nn _
    · exact le_rfl
  · intro s hs b c
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    rw [cEq]
    apply mul_nonneg (tp j).le
    unfold C
    split
    · exact nn _
    · exact le_rfl
  · intro s hs b c i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    rw [dEq,cEq,realVec]
    linarith only [mul_le_mul_of_nonneg_left (h.pair (atRow t j) b c i hi) (tp j).le]
  · rw [liftC_budget]
    linarith only [h.budget,he]

theorem repaired {x : X V t → ℚ} (w : Scales (realVec v) (realVec t))
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (h : Valid A v t q (realVec x) (1/(precision V : ℝ))) :
    ∃ ext d, (∀ s : ℚ, ext (s:ℝ) = realVec (deltaOut x s)) ∧
      LP A (realVec v) (realVec t) (realVec q) ext (fun j => realVec (yOut A x j)) d := by
  let ε := 1/(precision V:ℝ)
  have hp : (1:ℝ) ≤ precision V := by
    unfold precision
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have pp : (0:ℝ) < precision V := by linarith
  have he : 0 ≤ ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := (div_le_iff₀ pp).mpr (by simpa using hp)
  have he2 : (1+2*(Fintype.card V:ℝ))*ε ≤ 1/100 := by
    rw [show ε = _ from rfl,← mul_div_assoc,div_le_iff₀ pp]
    unfold precision
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have nn (i) : 0 ≤ realVec x i := by unfold realVec;exact_mod_cast (box i).1
  have hh := repair w (approx_scaled w nn h he1) he he2
  have yy : (fun j i => shrink ((t j:ℝ) * Y A (realVec x) j i) (2 * (ε * realVec t j))) =
      (fun j => realVec (yOut A x j)) := by
    funext j i
    by_cases hi : i ∈ A j <;> simp [realVec,shrink,Y,yOut,hi,ε]
  rw [yy] at hh
  refine ⟨_,_,?_,hh⟩
  intro s
  funext i
  by_cases hs : s ∈ scal t <;> simp [liftD,realVec,shrink,D,deltaOut,hs]

end Cube.Fit.Norm

