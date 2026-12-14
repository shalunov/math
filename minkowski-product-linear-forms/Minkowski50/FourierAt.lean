module

public import Minkowski50.Freq
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50FourierAtMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50FourierAtHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50FourierAtProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}

lemma fourier_gap (f : Tor n → ℝ) (hf : Continuous f) (C : ℝ)
    (bound : ∀ S : Finset (Freq n), 0 ∉ S →
      ∑ k ∈ S, ‖mFourierCoeff (fun x => (f x:ℂ)) k‖ ≤ C) :
    ‖(f 0:ℂ) - mFourierCoeff (fun x => (f x:ℂ)) 0‖ ≤ C := by
  let F : C(Tor n,ℂ) := ⟨_,Complex.continuous_ofReal.comp hf⟩
  let b := mFourierCoeff F
  let c : Freq n → ℂ := fun k => if k = 0 then b 0 else 0
  let g := fun k => b k - c k
  have hc : HasSum c (b 0) := hasSum_ite_eq 0 _
  have hsum : ∀ S : Finset (Freq n), ∑ k ∈ S, ‖g k‖ ≤ C := by
    intro S
    calc
      _ = ∑ k ∈ S.erase 0, ‖g k‖ := by
        symm
        refine sum_subset (erase_subset _ _) ?_
        intro k hk hk'
        have h0 : k = 0 := by
          by_contra hne
          exact hk' (mem_erase.mpr ⟨hne,hk⟩)
        simp [g,c,h0]
      _ = ∑ k ∈ S.erase 0, ‖b k‖ := by
        refine sum_congr rfl (fun k hk => ?_)
        simp [g,c,(mem_erase.mp hk).1]
      _ ≤ _ := bound _ (notMem_erase _ _)
  have hg : Summable (fun k => ‖g k‖) :=
    summable_of_sum_le (fun k => norm_nonneg _) hsum
  have hb : Summable b := by
    have he : b = fun k => g k + c k := by ext k; simp [g]
    rw [he]
    exact hg.of_norm.add hc.summable
  have hf' : HasSum b (f 0:ℂ) := by
    simpa only [character_zero,smul_eq_mul,mul_one] using!
      hasSum_mFourier_series_apply_of_summable (f:=F) hb 0
  have hx : HasSum g ((f 0:ℂ) - b 0) := hf'.sub hc
  refine (hx.norm_le_of_bounded hg.hasSum (fun _ => le_rfl)).trans ?_
  exact tsum_le_of_sum_le' (by simpa using hsum ∅) hsum

end Inhomogeneous
end
