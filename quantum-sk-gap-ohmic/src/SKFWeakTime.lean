module
public import SKFForwardLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem diagonal_continuous {E : Type} [TopologicalSpace E] [RegularSpace E]
    {Y : ℕ → ℝ → E} {q : ℝ → E}
    (a : ∀ s : ℝ, ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 s) →
      Tendsto (fun k => Y k (r k)) atTop (𝓝 (q s))) : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro s U hU
  obtain ⟨S,b,c,l⟩ := exists_mem_nhds_isClosed_subset hU
  by_contra u
  have f (n : ℕ) : ∃ x : ℝ, dist x s < 1/((n:ℝ)+1) ∧ q x ∉ S := by
    by_contra! e
    exact u (Metric.mem_nhds_iff.mpr ⟨1/((n:ℝ)+1),by positivity,fun x hx => l (e x hx)⟩)
  choose r h v using f
  have m : Tendsto r atTop (𝓝 s) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let P := fun (k n : ℕ) => Y k (r n) ∉ S
  have e (n) : ∀ᶠ k in atTop, P k n :=
    (a (r n) (fun _ => r n) tendsto_const_nhds).eventually_mem (c.isOpen_compl.mem_nhds (v n))
  let j := fun k => Nat.findGreatest (P k) k
  have p : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop n,e n] with k hk h'
    exact Nat.le_findGreatest (P:=P k) hk h'
  obtain ⟨k,hk,w⟩ := ((e 0).and ((a s (r ∘ j) (m.comp p)).eventually_mem b)).exists
  exact Nat.findGreatest_spec (P:=P k) (Nat.zero_le k) hk w

variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem forward_continuous (a : actualForward hg hb X α η) : Continuous η := by
  apply diagonal_continuous (Y:=fun k t => forwardGrid hg hb X α k (clockIndex k (timeClamp t)))
  intro s r h
  exact a s _ (tracks_floor (r:=timeClamp ∘ r) (fun _ => clamp_clock _)
    (((show Continuous timeClamp by unfold timeClamp;fun_prop).tendsto s).comp h))

theorem forward_initial (a : actualForward hg hb X α η) : (η 0).toMeasure = Measure.dirac 0 := by
  have t : tracks (fun _ => 0) (timeClamp 0) :=
    ⟨fun _ => Nat.zero_le _,by simp [level,timeClamp]⟩
  have v : Tendsto (fun k => forwardGrid hg hb X α k 0) atTop
      (𝓝 (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun _ => rfl)
  rw [tendsto_nhds_unique (a 0 _ t) v];rfl
-- REPORTS
end SK
end
end
#check SK.diagonal_continuous
#print axioms SK.diagonal_continuous
#check SK.forward_continuous
#print axioms SK.forward_continuous
#check SK.forward_initial
#print axioms SK.forward_initial
