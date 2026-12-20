module
public import SKFenchelPoint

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

def ProbeContacts (hb : 0 < β) (F : Kern → ℝ) (K : Kern) :=
  ∀ w : ℝ, 0 < w → ∃ (u : ℕ → ℝ) (D : ℕ → Kern),
    Tendsto u atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 K) ∧ ∀ j, 0 < u j ∧
      contactValue β F (u j • probeMark hb w) (D j) = envelope β F (u j • probeMark hb w)

theorem probe_pair (hb : 0 < β) (D : Kern) (w : ℝ) :
    inner ℝ D (probeMark hb w) = oscProbe β D w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(osc_mem hb w).coeFn_toLp] with y h
  rw [Real.inner_apply,probeMark,h,mul_comm]

theorem contact_secants (hg : 0 ≤ Γ) (h : CorrectedLimit Γ β F)
    (a : ProbeContacts hb F K) : SecantUpper Γ hb K := by
  intro w hw δ hd
  obtain ⟨u,D,_,l,e⟩ := a w hw
  have q : Tendsto (fun j => inner ℝ (D j) (probeMark hb w)) atTop
      (𝓝 (inner ℝ K (probeMark hb w))) := l.inner tendsto_const_nhds
  rw [probe_pair] at q
  obtain ⟨j,hj⟩ := (q.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))).exists
  obtain ⟨p,z⟩ := e j
  have b := contact_compare hg hb h z 0
  rw [sub_zero,real_inner_smul_right] at b
  have t := (marked_pressure_limit hg hb h (u j • probeMark hb w)).sub
    (marked_pressure_limit hg hb h 0)
  exact ⟨u j,p,(t.eventually (gt_mem_nhds
    (b.trans_lt (mul_lt_mul_of_pos_left hj p)))).mono fun _ v => v.le⟩

theorem contact_selection (hg : 0 ≤ Γ) (h : CorrectedLimit Γ β F)
    (a : ProbeContacts hb F K) (m : Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2))) :
    PhysicalCenter hg hb K :=
  pressure_selects hg (contact_secants hg h a) m

-- REPORTS
end SK
end
end
#check SK.probe_pair
#print axioms SK.probe_pair
#check SK.contact_secants
#print axioms SK.contact_secants
#check SK.contact_selection
#print axioms SK.contact_selection
