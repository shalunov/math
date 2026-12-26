module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Data.Nat.Pairing

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

variable {Z ι : Type*} [MeasurableSpace Z]

/-- Finite measure selects a countable family with exactly the same
essential union. Each selected set is an original candidate; the
witness does not choose a merely measurable envelope as a new candidate. -/
theorem countable_originalCarrierFamily_essentialUnion_1021
    [Nonempty ι] (μ : Measure Z) [IsFiniteMeasure μ]
    (D : ι → Set Z) (hD : ∀ i, MeasurableSet (D i)) :
    ∃ v : ℕ → ι, (∀ i, μ (D i \ (⋃ n, D (v n))) = 0) ∧
      ∀ A : Set Z, (∀ i, μ (D i \ A) = 0) → μ ((⋃ n, D (v n)) \ A) = 0 := by
  classical
  let U (v : ℕ → ι) := ⋃ n, D (v n)
  let M := Set.range (fun v : ℕ → ι => μ (U v))
  let i₀ : ι := Classical.choice inferInstance
  have hM : M.Nonempty := ⟨μ (U (fun _ => i₀)), ⟨fun _ => i₀, rfl⟩⟩
  have hBd : BddAbove M := ⟨∞,fun _ _ => le_top⟩
  obtain ⟨w, _, hw, hMem⟩ := exists_seq_tendsto_sSup hM hBd
  have pick (n : ℕ) : ∃ s : ℕ → ι, μ (U s) = w n := hMem n
  choose s hs using pick
  let v (n : ℕ) := s (Nat.unpair n).1 (Nat.unpair n).2
  have hIncl (n : ℕ) : U (s n) ⊆ U v := by
    intro z hz
    obtain ⟨m,hm⟩ := mem_iUnion.mp hz
    apply mem_iUnion.mpr
    exact ⟨Nat.pair n m, by simpa only [v,Nat.unpair_pair] using hm⟩
  have hMax : μ (U v) = sSup M := by
    apply le_antisymm
    · exact le_sSup (mem_range_self v)
    · exact le_of_tendsto' hw (fun n => (hs n).symm.trans_le (measure_mono (hIncl n)))
  have hUv : MeasurableSet (U v) := MeasurableSet.iUnion fun n => hD (v n)
  refine ⟨v, ?_, ?_⟩
  · intro i
    let v' : ℕ → ι
      | 0 => i
      | n+1 => v n
    have hPlus : U v ∪ D i ⊆ U v' := by
      rintro z (hz|hz)
      · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨n+1,hn⟩
      · exact mem_iUnion.mpr ⟨0,hz⟩
    have hLe : μ (U v ∪ D i) ≤ μ (U v) :=
      (measure_mono hPlus).trans ((le_sSup (mem_range_self v')).trans_eq hMax.symm)
    have hSplit := measure_inter_add_sdiff (μ := μ) (U v ∪ D i) hUv
    rw [inter_eq_right.mpr subset_union_left] at hSplit
    have hCancel :=
      ENNReal.le_of_add_le_add_left (measure_ne_top μ (U v))
        (show μ (U v) + μ ((U v ∪ D i) \ U v) ≤ μ (U v) + 0 by
          rw [hSplit,add_zero]
          exact hLe)
    have hSub : D i \ U v ⊆ (U v ∪ D i) \ U v := by
      intro z hz
      exact ⟨Or.inr hz.1, hz.2⟩
    exact measure_mono_null hSub (nonpos_iff_eq_zero.mp hCancel)
  · intro A hA
    rw [iUnion_sdiff]
    exact measure_iUnion_null_iff.mpr (fun n => hA (v n))

end InvariantsUniversality.InvariantChoice.Concentration1021
