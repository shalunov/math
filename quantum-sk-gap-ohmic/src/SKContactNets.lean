module
public import SKFarPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}
variable {n : ℕ} {r δ : ℝ}

theorem pressure_loss (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (e : ∀ g : Sample n, touched Γ β 1 0 (β^2/4) K D g ≤
      Real.exp (-(n*δ)) * volumeZ Γ β 1 0 K g) :
    contactValue β (correctedPressure n Γ β 1) K D ≤ physicalPressure n Γ β K - δ := by
  let L := shiftedMark (β^2/4) K D
  unfold contactValue correctedPressure physicalPressure quenched
  have k (x : ℝ) : (∫ _ : Sample n, x ∂disorder n) = x := by simp
  rw [one_pow,one_mul,← k (β^2/4 * ‖D‖^2),← k δ,
    ← integral_sub (pressure_int hg hb ..) (integrable_const _),
    ← integral_sub (pressure_int hg hb ..) (integrable_const _)]
  apply integral_mono ((pressure_int hg hb ..).sub (integrable_const _))
    ((pressure_int hg hb ..).sub (integrable_const _))
  intro g
  have u := e g
  rw [touched_exp hg hb hn] at u
  have z := Real.log_le_log (Real.exp_pos _) u
  rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (volume_pos hg hb ..).ne',Real.log_exp] at z
  have a : Real.log (volumeZ Γ β 1 0 K g) = n * samplePressure Γ β 1 0 g K := by
    rw [samplePressure,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [a] at z
  change contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D ≤ samplePressure Γ β 1 0 g K - δ
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith

theorem contact_net (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset Kern) (δ : ℝ), 0 < δ ∧ ∀ D, envelope β F K - δ < contactValue β F K D →
      ∃ J ∈ s, dist D J < ε := by
  let r := ε / 10
  let δ := β^2/4*r^2/2
  have hr : 0 < r := by unfold r;positivity
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨s,e⟩ := distant_net hg hb K hr hd (by unfold δ;ring)
  refine ⟨s,δ,hd,fun D v => ?_⟩
  by_contra! w
  apply not_le.mpr v
  apply le_of_tendsto_of_tendsto (pass_contact h K D) ((marked_pressure_limit hg hb h K).sub_const δ)
  filter_upwards [eventually_gt_atTop 0,e] with n hn z
  exact pressure_loss hg hb hn fun g => z g D (by rw [show 10*r = ε by unfold r;ring];exact w)

theorem maximizing_totallyBounded (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {u : ℕ → Kern} (q : Tendsto (fun j => contactValue β F K (u j)) atTop (𝓝 (envelope β F K))) :
    TotallyBounded (Set.range u) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨s,δ,d,r⟩ := contact_net hg hb h K he
  obtain ⟨N,qN⟩ := eventually_atTop.1 (q.eventually (lt_mem_nhds (sub_lt_self _ d)))
  refine ⟨↑s ∪ u '' Set.Iio N,s.finite_toSet.union ((Set.finite_Iio N).image _),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with a|a
  · exact Set.mem_iUnion₂.mpr ⟨u n,Or.inr ⟨n,a,rfl⟩,Metric.mem_ball_self he⟩
  obtain ⟨J,hJ,v⟩ := r (u n) (qN n a)
  exact Set.mem_iUnion₂.mpr ⟨J,Or.inl hJ,Metric.mem_ball.mpr v⟩

theorem contact_cont (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) : Continuous (contactValue β F K) := by
  have := corrected_cont hg hb h
  unfold contactValue shiftedMark
  fun_prop

theorem maximizing_subseq (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {u : ℕ → Kern} (q : Tendsto (fun j => contactValue β F K (u j)) atTop (𝓝 (envelope β F K))) :
    ∃ (D : Kern) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 D) ∧
      contactValue β F K D = envelope β F K := by
  have z := (maximizing_totallyBounded hg hb h q).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨D,_,φ,hφ,r⟩ := z.tendsto_subseq (x:=u) fun n => subset_closure (Set.mem_range_self n)
  exact ⟨D,φ,hφ,r,tendsto_nhds_unique (((contact_cont hg hb h K).tendsto D).comp r)
    (q.comp hφ.tendsto_atTop)⟩

theorem all_marks_attain (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) : ∃ D, contactValue β F K D = envelope β F K := by
  obtain ⟨u,_,q,t⟩ := exists_seq_tendsto_sSup (Set.range_nonempty _) (contact_bdd hg hb h K)
  choose v e using t
  obtain ⟨D,_,_,_,j⟩ := maximizing_subseq hg hb h (u:=v) (K:=K) (by simp_rw [e];exact q)
  exact ⟨D,j⟩

-- REPORTS
end SK
end
end
#check SK.pressure_loss
#print axioms SK.pressure_loss
#check SK.contact_net
#print axioms SK.contact_net
#check SK.maximizing_totallyBounded
#print axioms SK.maximizing_totallyBounded
#check SK.contact_cont
#print axioms SK.contact_cont
#check SK.maximizing_subseq
#print axioms SK.maximizing_subseq
#check SK.all_marks_attain
#print axioms SK.all_marks_attain
