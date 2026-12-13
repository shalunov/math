module

public import Minkowski50.Period
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

lemma ZVec.circle_zero {v : Vec n} (h : ZVec v) : circle v = 0 := by
  funext i
  obtain ⟨z,hz⟩ := h i
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by simp [zsmul_eq_mul,hz]⟩

lemma lat_closed {A : Mat n} (hA : A.det ≠ 0) : IsClosed (lat A) := by
  have ha := isUnit_iff_ne_zero.mpr hA
  let p : Euc n → Tor n := fun y => circle (A⁻¹ *ᵥ y.ofLp)
  have hp : Continuous p := quotient_circle.continuous.comp
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))
  suffices h : lat A = {y | p y = 0} by rw [h]; exact isClosed_eq hp continuous_const
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    change circle (A⁻¹ *ᵥ A *ᵥ v) = 0
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ha,one_mulVec]
    exact ZVec.circle_zero hv
  · intro h
    have hi : ZVec (A⁻¹ *ᵥ y.ofLp - 0) :=
      circle_ker (show p y = circle 0 by rw [zzero.circle_zero]; exact h)
    rw [sub_zero] at hi
    refine ⟨_,hi,?_⟩
    rw [eImage,mulVec_mulVec,Matrix.mul_nonsing_inv _ ha,one_mulVec,WithLp.toLp_ofLp]

lemma nearest {A : Mat n} (hA : A.det ≠ 0) (y : Tor n) :
    ∃ x : Vec n, circle x = y ∧ Q A y = squared (A *ᵥ x) := by
  obtain ⟨x,rfl⟩ := quotient_circle.surjective y
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := (lat_closed hA).exists_infDist_eq_dist
    ⟨_,0,zzero,rfl⟩ (eImage A x)
  refine ⟨x-z,by rw [circle_sub,ZVec.circle_zero hz,sub_zero],?_⟩
  rw [Q_circle,q,he,sq_dist_iff]

lemma Q_le_sq (A : Mat n) (x : Vec n) : Q A (circle x) ≤ squared (A *ᵥ x) := by
  simpa [Q_circle] using q_le A x zzero

def shift (A : Mat n) (i : Fin n) (h : ℝ) : Tor n :=
  circle (A⁻¹ *ᵥ (Pi.single i h : Vec n))

def slopeQ (A : Mat n) (i : Fin n) (h : ℝ) (y : Tor n) : ℝ :=
  (Q A (y+shift A i h) - Q A y)/h

lemma cont_slopeQ (A : Mat n) (i : Fin n) (h : ℝ) : Continuous (slopeQ A i h) :=
  (((cont_Q A).comp (continuous_id.add continuous_const)).sub (cont_Q A)).div_const h

lemma squared_single (e : Vec n) (i : Fin n) (h : ℝ) :
    squared (e + (Pi.single i h : Vec n)) = squared e + 2*e i*h + h^2 := by
  suffices ht : squared (e + (Pi.single i h : Vec n)) =
      ∑ j, (e j^2 + if j = i then 2*e j*h + h^2 else 0) by
    rw [ht, squared,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_univ _),add_assoc]
  refine sum_congr rfl ?_
  intro j _
  simp only [Pi.add_apply,Pi.single_apply]
  split <;> ring

lemma Q_le_shift {A : Mat n} (hA : A.det ≠ 0) (i : Fin n) (h : ℝ) (x : Vec n) :
    Q A (circle x + shift A i h) ≤ squared (A *ᵥ x) + 2*(A *ᵥ x) i*h + h^2 := by
  unfold shift
  rw [← circle_add]
  refine (Q_le_sq _ _).trans ?_
  rw [mulVec_add,mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    one_mulVec,squared_single]

lemma shift_neg (A : Mat n) (i : Fin n) (h : ℝ) :
    shift A i (-h) = -shift A i h := by
  have hs : (Pi.single i (-h) : Vec n) = 0 - Pi.single i h := by
    ext j; by_cases hj : j = i <;> simp [Pi.single_apply,hj]
  rw [shift,shift,hs,mulVec_sub,mulVec_zero,circle_sub,zzero.circle_zero,zero_sub]

end Inhomogeneous
end
