module
public import SKContactNets

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem contact_compact (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K : Kern) :
    IsCompact {D | contactValue β F K D = envelope β F K} := by
  refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_eq (contact_cont hg hb h K) continuous_const)
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨s,δ,d,r⟩ := contact_net hg hb h K he
  refine ⟨↑s,s.finite_toSet,fun D hD => ?_⟩
  change contactValue β F K D = _ at hD
  obtain ⟨J,hJ,j⟩ := r D (by rw [hD];exact sub_lt_self _ d)
  exact Set.mem_iUnion₂.mpr ⟨J,hJ,Metric.mem_ball.mpr j⟩

theorem trial_lip (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K J D : Kern) :
    contactValue β F K D - contactValue β F J D ≤ ‖K-J‖ := by
  unfold contactValue shiftedMark
  rw [sub_sub_sub_cancel_right]
  exact (corrected_lip hg hb h _ _).trans_eq (by rw [add_sub_add_right_eq_sub])

theorem envelope_lip (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K J : Kern) :
    envelope β F K - envelope β F J ≤ ‖K-J‖ := by
  obtain ⟨D,e⟩ := all_marks_attain hg hb h K
  rw [← e]
  exact (sub_le_sub_left (le_ciSup (contact_bdd hg hb h J) D) _).trans (trial_lip hg hb h K J D)

theorem perturbed_subseq (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {u v : ℕ → Kern} (l : Tendsto u atTop (𝓝 K))
    (r : ∀ j, contactValue β F (u j) (v j) = envelope β F (u j)) :
    ∃ (D : Kern) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 D) ∧
      contactValue β F K D = envelope β F K := by
  apply maximizing_subseq hg hb h
  have a : Tendsto (fun j => envelope β F K - 2*‖u j-K‖) atTop (𝓝 (envelope β F K)) := by
    simpa using (((l.sub_const K).norm.const_mul 2).const_sub (envelope β F K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
    (fun j => ?_) (fun j => le_ciSup (contact_bdd hg hb h K) (v j))
  have x := envelope_lip hg hb h K (u j)
  rw [norm_sub_rev] at x
  dsimp
  linarith [trial_lip hg hb h (u j) K (v j),r j]

def FromRight (β : ℝ) (F : Kern → ℝ) (J D : Kern) :=
  ∃ (u : ℕ → ℝ) (v : ℕ → Kern), Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 D) ∧
    ∀ j, 0 < u j ∧ contactValue β F (u j • J) (v j) = envelope β F (u j • J)

theorem right_optimizers (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (J : Kern) :
    ∃ D : Kern, FromRight β F J D ∧ contactValue β F 0 D = envelope β F 0 := by
  let u : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have a : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l : Tendsto (fun j => u j • J) atTop (𝓝 0) := by simpa using a.smul_const J
  choose v q using fun j => all_marks_attain hg hb h (u j • J)
  obtain ⟨D,φ,b,c,e⟩ := perturbed_subseq hg hb h l q
  exact ⟨D,⟨u ∘ φ,v ∘ φ,a.comp b.tendsto_atTop,c,fun j => ⟨by unfold Function.comp u;positivity,q _⟩⟩,e⟩

theorem right_maximizes (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {J : Kern} (a : FromRight β F J D) {Y : Kern} (e : contactValue β F 0 Y = envelope β F 0) :
    inner ℝ Y J ≤ inner ℝ D J := by
  obtain ⟨u,v,_,l,r⟩ := a
  refine ge_of_tendsto' (l.inner tendsto_const_nhds) fun j => ?_
  have p := contact_compare hg hb h e (u j • J)
  have q := contact_compare hg hb h (r j).2 0
  rw [zero_sub,inner_neg_right,real_inner_smul_right] at p
  rw [sub_zero,real_inner_smul_right] at q
  apply le_of_mul_le_mul_left _ (r j).1
  linarith

theorem original_probe_optimizers (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (w : ℝ) :
    ∃ D, FromRight β F (probeMark hb w) D ∧ contactValue β F 0 D = envelope β F 0 ∧
      ∀ Y, contactValue β F 0 Y = envelope β F 0 → oscProbe β Y w ≤ oscProbe β D w := by
  obtain ⟨D,a,e⟩ := right_optimizers hg hb h (probeMark hb w)
  exact ⟨D,a,e,fun _ b => by rw [← probe_pair hb,← probe_pair hb];exact right_maximizes hg hb h a b⟩

-- REPORTS
end SK
end
end
#check SK.contact_compact
#print axioms SK.contact_compact
#check SK.trial_lip
#print axioms SK.trial_lip
#check SK.envelope_lip
#print axioms SK.envelope_lip
#check SK.perturbed_subseq
#print axioms SK.perturbed_subseq
#check SK.right_optimizers
#print axioms SK.right_optimizers
#check SK.right_maximizes
#print axioms SK.right_maximizes
#check SK.original_probe_optimizers
#print axioms SK.original_probe_optimizers
