module
public import SKHankel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem hankel_dense (hb : 0 < β) {c : ℝ → ℝ} (hc : Continuous c)
    (h : ∀ (r : ℕ) (t : Fin r → Tick β) (a : Fin r → ℚ),
      (∀ i, (t i).val ≤ β/2) → 0 ≤ hankel c (fun i => (t i).val) (fun i => (a i:ℝ))) :
    HankelPositive β c := by
  intro r t a ht
  have g (x : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun k => (q k:ℝ)) atTop (𝓝 x) := by
    obtain ⟨y,hy,ly⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose q eq using hy
    exact ⟨q,ly.congr fun k => (eq k).symm⟩
  choose q lq using fun i => g (a i)
  let v := fun (k : ℕ) (i : Fin r) => lowerTick hb k (t i)
  have e (i : Fin r) : t i ∈ Icc 0 β := ⟨(ht i).1,(ht i).2.trans (half_le_self hb.le)⟩
  have l (i : Fin r) : Tendsto (fun k => (v k i).val) atTop (𝓝 (t i)) := lower_tendsto hb (e i)
  have u : Tendsto (fun k => hankel c (fun i => (v k i).val) (fun i => (q i k:ℝ))) atTop
      (𝓝 (hankel c t a)) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((lq i).mul (lq j)).mul (hc.continuousAt.tendsto.comp ((l i).add (l j)))
  exact ge_of_tendsto' u fun k => h r (v k) (fun i => q i k)
    fun i => (lower_before hb k (e i)).trans (ht i).2

theorem conditional_hankel (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), HankelPositive β (profile Γ hb z) := by
  have e (r : ℕ) (t : Fin r → Tick β) (a : Fin r → ℚ) :
      ∀ᵐ z ∂(μ : Measure _), (∀ i, (t i).val ≤ β/2) →
        0 ≤ hankel (profile Γ hb z) (fun i => (t i).val) (fun i => (a i:ℝ)) := by
    rw [ae_all_iff]
    exact grid_hankel hl t _
  have p := ae_all_iff.mpr fun r => ae_all_iff.mpr fun t => ae_all_iff.mpr (e r t)
  exact p.mono fun z hz => hankel_dense hb (profile_cont hg hb z) hz

theorem profile_bound (hg : 0 ≤ Γ) {z} (hz : GridGood Γ hb z)
    {x : ℝ} (hx : x ∈ Icc 0 β) : profile Γ hb z x ∈ Band := by
  apply isClosed_Icc.mem_of_tendsto ((profile_cont hg hb z).continuousAt.tendsto.comp
    (lower_tendsto hb hx))
  exact Eventually.of_forall fun k => by
    change profile Γ hb z (lowerTick hb k x).val ∈ Band
    rw [profile_tick hg hz]
    exact (z _).property

-- REPORTS
end SK
end
end
#check SK.hankel_dense
#print axioms SK.hankel_dense
#check SK.conditional_hankel
#print axioms SK.conditional_hankel
#check SK.profile_bound
#print axioms SK.profile_bound
