module
public import SKColdPeriodizedCutoffCover
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

variable {r : ℕ} [NeZero r]

/-- Each displacement index has two orientations. This is the actual summable
ordered coefficient, so aliases at any residue, including the diagonal,
are added with their full weights. -/
def summablePeriodRow (d : ℕ → ℕ) (J : ℕ → ℝ) (a b : ZMod r) : ℝ :=
  ∑' i : ℕ, ((if b=a+(d i:ZMod r) then J i else 0)+
            (if b=a-(d i:ZMod r) then J i else 0))

def summablePeriodAction (d : ℕ → ℕ) (J : ℕ → ℝ) (σ : ZMod r → Parity) : ℝ :=
  (∑ a, ∑ b, spinChar (σ a)*summablePeriodRow d J a b*spinChar (σ b))/2

omit [NeZero r] in
theorem periodRow_cutoff_limit (d : ℕ → ℕ) (J : ℕ → ℝ) (hJ : Summable fun i => |J i|)
    (a b : ZMod r) :
    Tendsto (fun n : ℕ => periodizedRange (fun i : Fin n => (d i:ZMod r))
      (fun i => J i) a b) atTop (𝓝 (summablePeriodRow d J a b)) := by
  let f := fun i : ℕ => ((if b=a+(d i:ZMod r) then J i else 0)+
            (if b=a-(d i:ZMod r) then J i else 0))
  have hf : Summable f := (hJ.mul_left 2).of_norm_bounded (fun i => by
    rw [Real.norm_eq_abs]
    dsimp [f]
    split <;> split <;> simp only [zero_add,add_zero,abs_zero,←two_mul,abs_mul,
      abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] <;> linarith [abs_nonneg (J i)])
  have he (n : ℕ) : periodizedRange (fun i : Fin n => (d i:ZMod r))
      (fun i => J i) a b = ∑ i ∈ range n,f i := by
    unfold periodizedRange
    calc
      _ = ∑ i : Fin n, f (i:ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [f]
        split_ifs <;> simp_all
      _ = _ := Fin.sum_univ_eq_sum_range f n
  simp_rw [he]
  exact hf.hasSum.tendsto_sum_nat

theorem periodAction_cutoff_limit (d : ℕ → ℕ) (J : ℕ → ℝ) (hJ : Summable fun i => |J i|)
    (σ : ZMod r → Parity) :
    Tendsto (fun n : ℕ => physicalPeriodAction (fun i : Fin n => d i)
      (fun i => J i) σ) atTop (𝓝 (summablePeriodAction d J σ)) := by
  unfold physicalPeriodAction summablePeriodAction
  apply Tendsto.div_const
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    ((periodRow_cutoff_limit d J hJ a b).const_mul _).mul_const _

theorem spinExpect_tendsto_action {V : Type} [Fintype V]
    {H : (V → Parity) → ℝ} {Hn : ℕ → (V → Parity) → ℝ}
    (hH : ∀ σ, Tendsto (fun n => Hn n σ) atTop (𝓝 (H σ))) (A : V → Parity) :
    Tendsto (fun n => spinExpect (Hn n) A) atTop (𝓝 (spinExpect H A)) := by
  have hp (B : V → Parity) :
      Tendsto (fun n => spinPartition (Hn n) B) atTop (𝓝 (spinPartition H B)) := by
    unfold spinPartition
    exact tendsto_finsetSum _ fun σ _ =>
      (Real.continuous_exp.continuousAt.tendsto.comp (hH σ)).mul_const _
  unfold spinExpect
  exact (hp A).div (hp 0) (spinPartition_empty_pos H).ne'

/-- Legitimate fixed-mesh infinite-cutoff passage for the exact periodized
Gibbs side of the cover. This is not a mesh-limit or an infinite-line Gibbs
existence statement. -/
theorem periodized_expectation_cutoff_limit (d : ℕ → ℕ) (J : ℕ → ℝ)
    (hJ : Summable fun i => |J i|) (b : ZMod r) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (spinExpect
      (physicalPeriodAction (fun i : Fin n => d i) (fun i => J i)) (endpointParity 0 b)))
      atTop (𝓝 (ENNReal.ofReal (spinExpect (summablePeriodAction d J) (endpointParity 0 b)))) :=
  ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (spinExpect_tendsto_action (periodAction_cutoff_limit d J hJ) _)

end SKCold.Current
end

#print axioms SKCold.Current.periodRow_cutoff_limit
#print axioms SKCold.Current.periodized_expectation_cutoff_limit
