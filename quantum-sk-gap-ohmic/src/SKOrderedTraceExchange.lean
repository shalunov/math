module

public import SKMehlerTraceCalendar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Nat

namespace SK.PhysicalRenewal.Mehl

/-- A true longest positive calendar interval has the optimal elementary
lower bound from the actual total clock, uniform in the calendar geometry. -/
theorem some_calendar_longest {I : Type*} [Fintype I] [Nonempty I] (d : I→ℝ) :
    ∃ i, (∀ j,d j≤d i) ∧ (∑ j,d j) ≤ (Fintype.card I:ℝ)*d i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have h : ∀ j,d j≤d i := fun j => hi j (Finset.mem_univ _)
  refine ⟨i,h,?_⟩
  calc
    _ ≤ ∑ _ : I,d i := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp [nsmul_eq_mul]

/-- From the exact split-interval trace majorant, exchange the infinite
occupation trace with the infinite ordered spin series. All signed
coefficients are allowed; a finite occupation truncation or conditional
convergence premise is not used. -/
theorem ordered_trace_exchange {I : Type*} (v : ℕ→I→ℝ) (d : ℕ)
    {M W : ℝ} (hM : 0≤M) (hW : 0≤W)
    (h : ∀ n, (∑' i,ENNReal.ofReal |v n i|) ≤
      ENNReal.ofReal (M*((n:ℝ)+1)^d*(W^n/(n.factorial:ℝ)))) :
    Summable (fun p : ℕ×I => |v p.1 p.2|) ∧
      (∑' i,∑' n,v n i) = ∑' n,∑' i,v n i := by
  let g (n : ℕ) := M*((n:ℝ)+1)^d*(W^n/(n.factorial:ℝ))
  have hg₀ (n : ℕ) : 0≤g n := by unfold g; positivity
  have hg : Summable g := by
    have hh := ordered_word_series_absolute d hM hW (a:=g)
      (fun n => by change |g n|≤g n; rw [abs_of_nonneg (hg₀ n)])
    simp_rw [abs_of_nonneg (hg₀ _)] at hh
    exact hh
  have ht : (∑' p : ℕ×I, ENNReal.ofReal |v p.1 p.2|) ≠ ⊤ := by
    rw [ENNReal.tsum_prod']
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [←ENNReal.ofReal_tsum_of_nonneg hg₀ hg]
    exact ENNReal.ofReal_ne_top
  have hsR : Summable (fun p : ℕ×I => (ENNReal.ofReal |v p.1 p.2|).toReal) :=
    NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top ht)
  have hs : Summable (fun p : ℕ×I => |v p.1 p.2|) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hsR
  refine ⟨hs,?_⟩
  have hh : Summable (fun p : ℕ×I => v p.1 p.2) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hs
  have hs' : Summable (fun p : I×ℕ => v p.2 p.1) := (Equiv.prodComm I ℕ).summable_iff.mpr hh
  rw [←hs'.tsum_prod,←hh.tsum_prod]
  exact (Equiv.prodComm I ℕ).tsum_eq (fun p : ℕ×I => v p.1 p.2)

#print axioms some_calendar_longest
#print axioms ordered_trace_exchange
end SK.PhysicalRenewal.Mehl
