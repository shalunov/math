module
public import SKProbeExtrema

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem floor_on_contacts (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (q : ∀ Y, contactValue β F 0 Y = envelope β F 0 → ‖K‖^2 ≤ ‖Y‖^2) :
    MomentFloor Γ β K := by
  intro x hx
  by_contra a
  choose N hN bad using frequently_atTop.mp (not_eventually.mp a)
  have l : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => hN k) tendsto_id
  obtain ⟨μ,r,φ,b,c⟩ := grid_compact hg hb N l
  have w : ‖K‖^2 ≤ ∫ z, unitMoment Γ hb z ∂(μ : Measure _) := by
    have e : (∫ _ : GridSpace β, ‖K‖^2 ∂(μ : Measure _)) = ‖K‖^2 := by simp
    rw [← e]
    apply integral_mono_ae (integrable_const _) (unit_integrable r)
    filter_upwards [grid_contact h r] with z hz
    obtain ⟨D,p,t,_⟩ := hz
    refine (q D t).trans_eq ?_
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p] with y hy
    rw [Real.inner_apply,sq,hy]
  have d := norm_passage (l.comp b.tendsto_atTop) c
  obtain ⟨k,k'⟩ := (d.eventually (lt_mem_nhds (hx.trans_le w))).exists
  exact bad (φ k) k'

theorem least_contact_floor (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) :
    ∃ K, contactValue β F 0 K = envelope β F 0 ∧
      (∀ Y, contactValue β F 0 Y = envelope β F 0 → ‖K‖^2 ≤ ‖Y‖^2) ∧ MomentFloor Γ β K := by
  obtain ⟨Y,e⟩ := all_marks_attain hg hb h 0
  obtain ⟨D,d,m⟩ := (contact_compact hg hb h 0).exists_isMinOn ⟨Y,e⟩
    (show Continuous (fun x : Kern => ‖x‖^2) by fun_prop).continuousOn
  exact ⟨D,d,fun _ a => m a,floor_on_contacts hg hb h (fun _ a => m a)⟩

theorem unique_contact_probes (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (u : ∀ Y, contactValue β F 0 Y = envelope β F 0 → Y = K) : ProbeContacts hb F K := by
  intro w _
  obtain ⟨D,a,e⟩ := right_optimizers hg hb h (probeMark hb w)
  rw [← u D e]
  exact a

theorem single_contact_selection (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (u : ∀ Y, contactValue β F 0 Y = envelope β F 0 → Y = K) :
    PhysicalCenter hg hb K ∧ Tendsto (meanSquareBlock Γ β K) atTop (𝓝 0) ∧
      ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
        (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] K ∧ SpectralLimit β c ν := by
  obtain ⟨a,b,c,ν,d,e,f,g,_⟩ := pressure_to_response hg h (unique_contact_probes hg hb h u)
    (floor_on_contacts hg hb h (fun Y q => by rw [u Y q]))
  exact ⟨a,b,c,ν,d,e,f,g⟩

-- REPORTS
end SK
end
end
#check SK.floor_on_contacts
#print axioms SK.floor_on_contacts
#check SK.least_contact_floor
#print axioms SK.least_contact_floor
#check SK.unique_contact_probes
#print axioms SK.unique_contact_probes
#check SK.single_contact_selection
#print axioms SK.single_contact_selection
