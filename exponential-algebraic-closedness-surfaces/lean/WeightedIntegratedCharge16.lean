module
public import WeightedWronskianCharge16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open scoped BigOperators ENNReal
variable {Z W A:Type} [Fintype Z] [Fintype W]
/-- Count the actual incidence pairs twice, with source/target divisor multiplicities. -/
theorem charge_incidence (charge:Z→W→Prop)[DecidableRel charge](m:Z→ℕ)(v:W→ℕ)(N B:ℕ)
    (many:∀z,N≤∑w:W,if charge z w then v w else 0)
    (few:∀w,(∑z:Z,if charge z w then m z else 0)≤B):
    N*(∑z,m z)≤B*(∑w,v w):=by
  classical
  calc N*∑z,m z=∑z,m z*N:=by rw [Finset.mul_sum];simp_rw [mul_comm N]
       _ ≤ ∑z,m z*∑w,if charge z w then v w else 0:=Finset.sum_le_sum fun z _=>Nat.mul_le_mul_left _ (many z)
       _ = ∑w,(∑z,if charge z w then m z else 0)*v w:=by
         simp_rw [Finset.mul_sum,Finset.sum_mul];rw [Finset.sum_comm]
         apply Finset.sum_congr rfl;intro w _;apply Finset.sum_congr rfl;intro z _
         by_cases h:charge z w <;> simp [h]
       _ ≤ ∑w,B*v w:=Finset.sum_le_sum fun w _=>Nat.mul_le_mul_right _ (few w)
       _ = _:=by rw [Finset.mul_sum]

theorem charge_over_slices [MeasurableSpace A](μ:Measure A)
    (bad test:A→ℕ)(N B:ℕ)
    (charts:∀ᵐ z ∂μ,∃g p:ℕ,∃m:Fin g→ℕ,∃v:Fin p→ℕ,∃r:Fin g→Fin p→Bool,
      bad z=∑j,m j ∧ test z=∑j,v j ∧ (∀j,N≤∑w,if r j w then v w else 0) ∧
      ∀w,(∑j,if r j w then m j else 0)≤B):
    (N:ℝ≥0∞)*(∫⁻ z,(bad z:ℝ≥0∞) ∂μ)≤(B:ℝ≥0∞)*(∫⁻ z,(test z:ℝ≥0∞) ∂μ):=by
  rw [←lintegral_const_mul' _ _ (by simp),←lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono_ae;filter_upwards [charts] with z hz
  obtain ⟨g,p,m,v,r,eq,eq',many,few⟩:=hz
  rw [eq,eq'];exact_mod_cast charge_incidence (fun i j=>r i j=true) m v N B many few
end EACJensen16
end
