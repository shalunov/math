module

public import Minkowski50.Variation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Minkowski50.RoundLink

@[expose] public section

/- The witness statement adapts the catalogue formulation by @tushargupta-hy
   to dimensions 1 through 50. See the project NOTICE. -/
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


lemma dual_pair (ha : A.det ≠ 0) (v : Vec n) :
    2 * squared v ≤ squared (A *ᵥ v) + squared (dual A *ᵥ v) := by
  have he : (dual A *ᵥ v) ⬝ᵥ (A *ᵥ v) = squared v := by
    rw [exact_dual ha];simp [dotProduct,squared,sq]
  rw [←he,squared,squared,dotProduct,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  nlinarith [sq_nonneg ((A *ᵥ v) i - (dual A *ᵥ v) i)]

lemma swing_short (hn : 0 < n) (ha : A.det ≠ 0) {H : Mat n} (ht : H.trace = 0)
    (hne : ∀ z, ZVec z → z ≠ 0 → short (dual A) = squared (dual A *ᵥ z) →
      form H (dual A *ᵥ z) < 0) :
    ∀ᶠ t in 𝓝[>] 0, short (dual A) ≤ short (dual (swing H t * A)) := by
  let c := short (dual A)
  let S := {z : Vec n | ZVec z ∧ z ≠ 0 ∧ squared (dual A *ᵥ z) ≤ 2*c}
  have hf : S.Finite := short_finite (dual_ne ha) _
  have hi : ∀ᶠ t in 𝓝[>] 0, ∀ z ∈ S,
      squared (swing H t *ᵥ (dual A *ᵥ z)) < 2 * squared (dual A *ᵥ z) - c := by
    apply (eventually_all_finite hf).mpr
    intro z hz
    rcases lt_or_eq_of_le (short_le (dual A) hz.1 hz.2.1) with hl|he
    · have hl' : squared (dual A *ᵥ z) < 2 * squared (dual A *ᵥ z) - c := by
        unfold c;linarith
      have hs := (swing_sq ht (dual A *ᵥ z)).continuousAt
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact hs.eventually (Iio_mem_nhds (by simpa using hl'))
    have hs := negative_right (swing_sq ht (dual A *ᵥ z))
      (mul_neg_of_pos_of_neg (by norm_num) (hne z hz.1 hz.2.1 he))
    filter_upwards [hs] with t h
    simp only [swing_zero,Matrix.one_mulVec] at h
    unfold c;linarith
  have hd : ∀ᶠ t in 𝓝 0, drift (swing H t) < 1/2 :=
    (drift_cont.continuousAt.tendsto.comp (swing_limit ht)).eventually
      (Iio_mem_nhds (by simp [drift]))
  filter_upwards [hi,hd.filter_mono nhdsWithin_le_nhds,
    (swing_det H hn).filter_mono nhdsWithin_le_nhds] with t h hd' ht'
  rw [dual_mul]
  apply short_ge hn
  intro z hz hz'
  rw [←Matrix.mulVec_mulVec]
  have hh := dual_pair (show (swing H t).det ≠ 0 by rw [ht'];norm_num) (dual A *ᵥ z)
  by_cases hb : squared (dual A *ᵥ z) ≤ 2*c
  · have hu := h z ⟨hz,hz',hb⟩
    change c ≤ _
    linarith
  change c ≤ _
  linarith [(drift_bounds (swing H t) hd'.le (dual A *ᵥ z)).2]

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


/-- Cauchy–Binet, keeping the signed Plücker coordinates. -/
def gramCost (v : Rows n r → ℝ) (B : Mat n) : ℝ :=
  ∑ h : Rows n r, (∑ g : Rows n r, (∏ j, B (h j) (g j)) * v g)^2

lemma gramCost_eq (X : Matrix (Fin n) (Fin r) ℝ) (B : Mat n) :
    gramCost (minor X) B = (r.factorial : ℝ) * vol (B*X) := by
  simpa only [Fintype.card_fin,gramCost,minor_mul] using (gram_formula (B*X)).symm

def nearCap (h : Rows n r) (B : Mat n) : ℝ :=
  ∑ g : Rows n r, |∏ j, B (h j) (g j)| * Real.sqrt (r.factorial:ℝ)

lemma nearCap_le {X : Matrix (Fin n) (Fin r) ℝ} (ha : A.det ≠ 0)
    (he : vol (A*X) ≤ 1) (h : Rows n r) :
    |minor X h| ≤ nearCap h A⁻¹ := by
  have hx : minor X h = ∑ g : Rows n r, (∏ j, A⁻¹ (h j) (g j)) * minor (A*X) g := by
    rw [←minor_mul, ←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.one_mul]
  rw [hx]
  apply (abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro g _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (minor_sq_le (A*X) g).trans
  rw [Fintype.card_fin]
  simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) r.factorial)

lemma inverse_cont_at (ha : A.det ≠ 0) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ha

lemma near_lower (ha : A.det ≠ 0) (r : ℕ) :
    ∀ᶠ B in 𝓝 A, ∀ X : Matrix (Fin n) (Fin r) ℝ, Z X → 1 < vol (A*X) →
      B.det ≠ 0 → 1 ≤ vol (B*X) := by
  let S : Set (Rows n r → ℝ) :=
    {v | ∀ h, (∃ z : ℤ, v h = z) ∧ |v h| ≤ nearCap h A⁻¹ + 1}
  have hf : S.Finite := Set.Finite.pi' fun h => small_Z (nearCap h A⁻¹ + 1)
  have hcost : ∀ᶠ B in 𝓝 A, ∀ v ∈ S, (r.factorial:ℝ) < gramCost v A →
      (r.factorial:ℝ) < gramCost v B := by
    apply (eventually_all_finite hf).mpr;intro v _
    by_cases h : (r.factorial:ℝ) < gramCost v A
    · have hc : Continuous (gramCost v) := by unfold gramCost;fun_prop
      exact (hc.continuousAt.eventually (Ioi_mem_nhds h)).mono (fun _ hb _ => hb)
    exact .of_forall (fun _ hh => (h hh).elim)
  have hcap : ∀ᶠ B in 𝓝 A, ∀ h : Rows n r, nearCap h B⁻¹ < nearCap h A⁻¹ + 1 := by
    apply eventually_all.mpr;intro h
    have hc : Continuous (nearCap h) := by unfold nearCap;fun_prop
    exact (hc.continuousAt.tendsto.comp (inverse_cont_at ha)).eventually
      (Iio_mem_nhds (by simp))
  filter_upwards [hcost,hcap] with B hb hc
  intro X hz hx hn
  by_contra! h
  have hS : minor X ∈ S :=
    fun j => ⟨(hz.cut j id).det,(nearCap_le hn h.le j).trans (hc j).le⟩
  have he := hb _ hS
  rw [gramCost_eq,gramCost_eq] at he
  have hpos : 0 < (r.factorial:ℝ) := by positivity
  exact (he (lt_mul_of_one_lt_right hpos hx)).not_ge
    (by simpa using mul_le_mul_of_nonneg_left h.le hpos.le)

lemma near_stable (ha : A.det ≠ 0) (hi : Inside A) :
    ∀ᶠ B in 𝓝 A, |B.det| = 1 → Stable B := by
  have he : ∀ᶠ B in 𝓝 A, ∀ r ∈ Set.Iic n, ∀ X : Matrix (Fin n) (Fin r) ℝ, Z X →
      1 < vol (A*X) → B.det ≠ 0 → 1 ≤ vol (B*X) :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun r _ => near_lower ha r
  filter_upwards [he] with B hb
  intro hd
  refine ⟨hd,?_⟩
  intro r hr hr' X hz G hG
  have hX : Full X := by
    apply Full.right (X:=B)
    rw [full_pos]
    exact lt_of_le_of_ne (vol_nn _) (Ne.symm hG)
  exact hb r hr'.le X hz (hi ⟨r,X,hz,hX⟩ hr hr') (det_abs_ne hd)

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


theorem perturb_improves (hn : 0 < n) (hs : Stable A) (hi : Inside A) (s : Selector A)
    (hbad : ∀ z, ZVec z → z ≠ 0 → short (dual A) = squared (dual A *ᵥ z) →
      form s.tensor (dual A *ᵥ z) < 0) :
    ∃ B : Mat n, Stable B ∧ short (dual A) ≤ short (dual B) ∧ M A < M B := by
  have ha := det_abs_ne hs.1
  have ht := s.trace_tensor hn
  have hnz : s.tensor ≠ 0 := by
    obtain ⟨z,hz,hz',he⟩ := shortest hn (dual_ne ha)
    have hf := hbad z hz hz' he
    intro h
    simp [form,h] at hf
  have hm := positive_right (swing_M ha ht s) (s.tensor_pos hn hnz)
  have he : Tendsto (fun t => swing s.tensor t * A) (𝓝 0) (𝓝 A) := by
    have hm' : Continuous (fun P : Mat n => P * A) := continuous_id.matrix_mul continuous_const
    simpa [Function.comp_def] using hm'.continuousAt.tendsto.comp (swing_limit ht)
  have hb := he.eventually (near_stable ha hi)
  have hg : ∀ᶠ t in 𝓝[>] 0, Stable (swing s.tensor t * A) := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
      (swing_det s.tensor hn).filter_mono nhdsWithin_le_nhds] with t hb' hd
    exact hb' (by rw [Matrix.det_mul,hd,one_mul,hs.1])
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := (hg.and ((swing_short hn ha ht hbad).and hm)).exists
  exact ⟨_,ht₁,ht₂,by simpa using ht₃⟩

theorem projection : ProjectionInput := by
  intro n hn _ A hs hi a ha ho s
  by_contra! hw
  have ht : ∀ z, ZVec z → z ≠ 0 → short (dual A) = squared (dual A *ᵥ z) →
      form s.tensor (dual A *ᵥ z) < 0 := by
    intro z hz hz' he
    rw [s.tensor_projection (det_abs_ne hs.1),←he,sub_neg]
    exact hw z hz hz' he
  obtain ⟨B,hb,hd,hm⟩ := perturb_improves (by omega) hs hi s ht
  have h := ho _ _ _ (show stableCases n (short (dual B)) (n-12*M B) (Cubic B) from
    ⟨B,hb,rfl,rfl,Iff.rfl⟩) (ha.trans hd)
  linarith

theorem fullFiber : FiberInput := fiber_of_projection projection

end Inhomogeneous.Frame
end

namespace Inhomogeneous
/-- Minkowski's conjecture on the inhomogeneous product of real linear forms
through dimension 50, in witness form. -/
theorem product50 :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_fiber Frame.fullFiber
end Inhomogeneous
