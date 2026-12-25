import IURowPermutation211
import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

def mix (S : Set ℕ) (x y : Ω) : Ω := fun i => if i ∈ S then x i else y i
def flip (g : ℕ → ℕ) (x : Ω) : Ω := fun i j => x i j != (g i).testBit j

@[fun_prop] lemma mix_cont (S : Set ℕ) : Continuous (fun z : Ω × Ω => mix S z.1 z.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S <;> simp [mix,hi] <;> fun_prop

@[fun_prop] lemma mix_meas {X : Type*} [MeasurableSpace X] {x y : X → Ω}
    (S : Set ℕ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => mix S (x z) (y z)) :=
  (mix_cont S).measurable.comp (hx.prodMk hy)

lemma flip_cont : Continuous (fun z : (ℕ → ℕ) × Ω => flip z.1 z.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × ℕ => p.1 != p.2.testBit j)).comp
    (show Continuous (fun z : (ℕ → ℕ) × Ω => (z.2 i j,z.1 i)) by fun_prop)

lemma flip_invol (g : ℕ → ℕ) (x : Ω) : flip g (flip g x) = x := by
  funext i j
  simp [flip]

set_option maxHeartbeats 700000 in
lemma xor_law (z : Ω) : μ.map (fun x i j => x i j != z i j) = μ := by
  let b (i j : ℕ) (v : Bool) := v != z i j
  have m (i j) : Measurable (b i j) := measurable_of_countable _
  rw [Measure.infinitePi_map_pi _ (f := fun i (x : C) j => b i j (x j))
    (fun i => .of_eval fun j => (m i j).comp (measurable_pi_apply j))]
  congr 1
  funext i
  rw [Measure.infinitePi_map_pi _ (m i)]
  congr 1
  funext j
  rw [map_bernoulliMeasure' _ _ (m i j)]
  have h : unitInterval.symm (⟨1/2, by constructor <;> norm_num⟩ : unitInterval) =
      ⟨1/2, by constructor <;> norm_num⟩ := by
    ext
    change (1:ℝ) - 1/2 = 1/2
    norm_num
  simp only [bernoulliMeasure_def,h]
  cases e : z i j <;> simp only [b,e]
  · rfl
  · exact add_comm _ _

lemma flip_law (g : ℕ → ℕ) : μ.map (flip g) = μ := xor_law (fun i j => (g i).testBit j)
lemma flip_mp (g : ℕ → ℕ) : MeasurePreserving (flip g) μ μ :=
  ⟨(flip_cont.comp (continuous_const.prodMk continuous_id)).measurable, flip_law g⟩

end InvariantsUniversality.RowCore
