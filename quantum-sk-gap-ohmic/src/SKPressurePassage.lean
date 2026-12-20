module
public import SKFiniteChoice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

variable {F : Kern → ℝ}

def CorrectedLimit (Γ β : ℝ) (F : Kern → ℝ) :=
  ∀ X, Tendsto (fun n => correctedPressure n Γ β 1 X) atTop (𝓝 (F X))

def envelope (β : ℝ) (F : Kern → ℝ) (K : Kern) :=
  ⨆ D, contactValue β F K D

theorem corrected_lip (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (X Y : Kern) :
    F X - F Y ≤ ‖X-Y‖ := by
  refine le_of_tendsto ((h X).sub (h Y)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have z := (quenched_lip hn hg hb 1 (-(1^2*β^2/4))).dist_le_mul X Y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at z
  exact (le_abs_self _).trans z

theorem contact_bdd (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K : Kern) :
    BddAbove (Set.range (contactValue β F K)) := by
  refine ⟨F K + β^2/4,?_⟩
  rintro _ ⟨D,rfl⟩
  have a := corrected_lip hg hb h (shiftedMark (β^2/4) K D) K
  rw [shiftedMark,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at a
  unfold contactValue shiftedMark
  linarith [mul_nonneg (sq_nonneg β) (sq_nonneg (‖D‖-1))]

theorem pass_contact (h : CorrectedLimit Γ β F) (K D : Kern) :
    Tendsto (fun n => contactValue β (correctedPressure n Γ β 1) K D) atTop
      (𝓝 (contactValue β F K D)) :=
  (h _).sub_const _

theorem finite_approx_pressure (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset Kern, ∀ᶠ n in atTop, ∃ D ∈ s, physicalPressure n Γ β K <
      contactValue β (correctedPressure n Γ β 1) K D + δ := by
  have c : Continuous (fun r : ℝ => β^2/4*(9*r)^2) := by fun_prop
  have t := (c.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at t
  obtain ⟨r,hr,he⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    (t.eventually (gt_mem_nhds (by positivity : 0 < δ/2)))).exists
  obtain ⟨s,hs⟩ := sample_choice hg hb K hr (by positivity : 0 < δ/6)
  refine ⟨s,?_⟩
  filter_upwards [hs] with n a
  obtain ⟨D,hD,u⟩ := a
  exact ⟨D,hD,by change β^2/4*(9*r)^2 < δ/2 at he;linarith⟩

theorem marked_pressure_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K : Kern) :
    Tendsto (fun n => physicalPressure n Γ β K) atTop (𝓝 (envelope β F K)) := by
  have b := contact_bdd hg hb h K
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨D,hD⟩ := (lt_ciSup_iff b).mp hx
    filter_upwards [(pass_contact h K D).eventually (lt_mem_nhds hD),eventually_gt_atTop 0] with n e hn
    exact e.trans_le (physical_contact_lower hn hg hb K D)
  intro x hx
  obtain ⟨y,l,r⟩ := exists_between hx
  obtain ⟨s,a⟩ := finite_approx_pressure hg hb K (sub_pos.mpr r)
  have u : ∀ᶠ n in atTop, ∀ D ∈ s, contactValue β (correctedPressure n Γ β 1) K D < y :=
    (eventually_all_finset s).mpr fun D _ =>
      (pass_contact h K D).eventually (gt_mem_nhds ((le_ciSup b D).trans_lt l))
  filter_upwards [a,u] with n ha hu
  obtain ⟨D,d,g⟩ := ha
  linarith [hu D d]

-- REPORTS
end SK
end
end
#check SK.corrected_lip
#print axioms SK.corrected_lip
#check SK.contact_bdd
#print axioms SK.contact_bdd
#check SK.pass_contact
#print axioms SK.pass_contact
#check SK.finite_approx_pressure
#print axioms SK.finite_approx_pressure
#check SK.marked_pressure_limit
#print axioms SK.marked_pressure_limit
