import Decoder
import Density
import Block
import Mathlib.Analysis.Normed.Module.Completion

/-! The completed guests retain exactly the row estimates on finite sums. -/
noncomputable section
namespace IU179
universe u
open Cardinal UniformSpace UniformSpace.Completion
variable {E : Type u} [NormedAddCommGroup E] {T : Tables.{u}} {ι : Type u}

theorem Records.completion {p : ℝ} {v : T.Coord → E} (hv : Records T p v) :
    Records T p (fun i => (v i : Completion E)) := by
  intro m k x
  have he : ‖∑ i, (v (T.point m k x i) : Completion E)‖ = ‖∑ i, v (T.point m k x i)‖ := by
    change ‖∑ i, toCompl (v (T.point m k x i))‖ = _
    rw [← map_sum]
    exact norm_coe _
  rw [he]
  exact hv m k x

theorem densityFromSingles [NormedSpace ℝ E] {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hi : #ι ≤ θ) (f : (ι →₀ ℝ) →ₗ[ℝ] E) (hf : DenseRange f) :
    ∃ s : Set E, Dense s ∧ #s ≤ θ := by
  let v (i : ι) := f (Finsupp.single i 1)
  apply densityOfSpan hθ hi v
  apply Dense.mono _ hf
  rintro _ ⟨x,rfl⟩
  change f x ∈ Submodule.span ℝ (Set.range v)
  induction x using Finsupp.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | single_add i a x _ _ hx =>
    rw [map_add]
    apply Submodule.add_mem _ _ hx
    have he : Finsupp.single i a = a • Finsupp.single i (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := v) i))

namespace Tables
variable (S : Tables.{u})
open scoped Classical

def scale (i : S.Coord) := (S.weight i : ℝ) ^ (-(1/2 : ℝ))
theorem scale_pos (i : S.Coord) : 0 < S.scale i := by
  unfold scale weight
  positivity

theorem scale_row (m k : ℕ) (x : S.Tuple m) (i : S.Coord) (hi : i ∈ S.row m k x) :
    S.scale i = (↑(m+2 : ℕ) : ℝ) ^ (-(1/2 : ℝ)) := by
  rw [scale, S.row_weight m k x i hi]

theorem row_sum {A : Type*} [AddCommMonoid A] (m k : ℕ) (x : S.Tuple m)
    (v : S.Coord → A) : ∑ i, v (S.point m k x i) = ∑ i ∈ S.row m k x, v i :=
  (Finset.sum_image (S.point_inj _ _ _).injOn).symm

theorem primeRecords (q : ℕ) (hq : q.Prime) :
    letI := primeNorm S.allowed S.single S.scale S.scale_pos q
    Records S 4 (fun i => Finsupp.single i (1 : ZMod q)) := by
  let _ := primeNorm S.allowed S.single S.scale S.scale_pos q
  intro m k x
  rw [S.row_sum m k x (fun i => Finsupp.single i (1 : ZMod q))]
  exact ⟨fun h => primeMarked _ S.single _ S.scale_pos q hq (by omega) (S.row_card m k x)
    (S.scale_row m k x) (by simpa only [Finset.card_le_one, Finset.mem_inter] using S.marked m k x h),
    fun h => primeUnmarked _ S.single _ S.scale_pos q hq (by omega) (S.row_card m k x)
    (S.scale_row m k x) (S.unmarked m k x h)⟩

theorem realRecords (p : ℝ) (hp : 2 < p) :
    letI := realNorm S.allowed S.single S.scale S.scale_pos p hp
    Records S p (fun i => Finsupp.single i (1 : ℝ)) := by
  let _ := realNorm S.allowed S.single S.scale S.scale_pos p hp
  intro m k x
  rw [S.row_sum m k x (fun i => Finsupp.single i (1 : ℝ))]
  exact ⟨fun h => realMarked _ S.single _ S.scale_pos p hp (by omega) (S.row_card m k x)
    (S.scale_row m k x) (by simpa only [Finset.card_le_one, Finset.mem_inter] using S.marked m k x h),
    fun h => realUnmarked _ S.single _ S.scale_pos p hp (by omega) (S.row_card m k x)
    (S.scale_row m k x) (S.unmarked m k x h)⟩
end Tables
end IU179

#print axioms IU179.Records.completion
#print axioms IU179.densityFromSingles
#print axioms IU179.Tables.primeRecords
#print axioms IU179.Tables.realRecords
