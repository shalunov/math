module
public import SKCloneSiteRenameFree
public import SKClonePanelPhysicalTilt
public import SKCloneOriginalSiteMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ}

theorem clone_site_marked_partition (e : Equiv.Perm (Fin n)) (Γ β l a : ℝ)
    (K : Kern) (g : Sample n) :
    volumeZ Γ β l a K (cloneSiteSampleEquiv e g)=volumeZ Γ β l a K g := by
  unfold volumeZ
  have h := (clone_site_free_preserving e Γ β).integral_comp'
    (pathWeight β l a K (cloneSiteSampleEquiv e g))
  change (∫ p,pathWeight β l a K (cloneSiteSampleEquiv e g) (cloneSiteHistory e p)
    ∂freeLoops n Γ β)=_ at h
  simp_rw [clone_site_mark_weight] at h
  exact h.symm

/-- Relabel all actual spin sites while carrying the SAME
    underlying Gaussian disorder sample through its exact bond
    permutation and retaining the true normalized diagonal mark. -/
theorem clone_site_marked_preserving (e : Equiv.Perm (Fin n)) (Γ β a : ℝ)
    (K : Kern) (g : Sample n) :
    MeasurePreserving (cloneSiteHistoryEquiv e) (clonePanelMarked Γ β a K g)
      (clonePanelMarked Γ β a K (cloneSiteSampleEquiv e g)) := by
  refine ⟨clone_site_history_meas e,?_⟩
  have hw : Measurable (fun p : History n=>ENNReal.ofReal
      (pathWeight β 1 a K (cloneSiteSampleEquiv e g) p)) :=
    ((weight_joint n β 1 a K).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have ht : ∀ p : History n, ENNReal.ofReal (pathWeight β 1 a K (cloneSiteSampleEquiv e g)
      ((cloneSiteHistoryEquiv e) p))=ENNReal.ofReal (pathWeight β 1 a K g p) := by
    intro p
    exact congrArg ENNReal.ofReal (clone_site_mark_weight e g p β 1 a K)
  unfold clonePanelMarked
  rw [Measure.map_smul _ (clone_site_free_preserving e Γ β).measurable.aemeasurable,clone_map_density_transport (clone_site_free_preserving e Γ β) hw ht,
    clone_site_marked_partition]

def cloneSiteReplicaEquiv {R : Type*} (e : Equiv.Perm (Fin n)) :
    (R→History n) ≃ᵐ (R→History n) :=
  MeasurableEquiv.piCongrRight (fun _ : R=>cloneSiteHistoryEquiv e)

theorem clone_site_marked_replicas_preserving {R : Type*} [Fintype R]
    (e : Equiv.Perm (Fin n)) (Γ β a : ℝ) {hΓ : 0≤Γ} {hβ : 0<β} (K : Kern) (g : Sample n) :
    MeasurePreserving (cloneSiteReplicaEquiv (R:=R) e)
      (Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g))
      (Measure.pi (fun _ : R=>clonePanelMarked Γ β a K (cloneSiteSampleEquiv e g))) := by
  have : IsProbabilityMeasure (clonePanelMarked Γ β a K g) := clone_panel_marked_probability hΓ hβ a K g
  have : IsProbabilityMeasure (clonePanelMarked Γ β a K (cloneSiteSampleEquiv e g)) :=
    clone_panel_marked_probability hΓ hβ a K _
  exact measurePreserving_pi _ _ (fun _ : R=>clone_site_marked_preserving e Γ β a K g)

def clone_original_full_overlap_panel {R : Type*} (β : ℝ) (p : R→History n) : R×R→Kern :=
  fun j=>Rblock β (p j.1) (p j.2)

theorem clone_site_overlap_panel_invariant {R : Type*} (e : Equiv.Perm (Fin n)) (β : ℝ)
    (p : R→History n) :
    clone_original_full_overlap_panel β (cloneSiteReplicaEquiv e p)=clone_original_full_overlap_panel β p := by
  funext r
  exact clone_site_Rblock e (p r.1) (p r.2) β

theorem clone_site_original_site_moment_rename {R ι : Type*} [Fintype ι]
    (e : Equiv.Perm (Fin n)) (β : ℝ) (r : ι→R) (p : R→History n) (i : Fin n) :
    cloneOriginalSiteMoment β r (cloneSiteReplicaEquiv e p) (e i)=cloneOriginalSiteMoment β r p i := by
  unfold cloneOriginalSiteMoment
  apply Finset.prod_congr rfl
  intro j _
  change timeMean β (e i) (cloneSiteHistory e (p (r j)))=timeMean β i (p (r j))
  rw [clone_site_mean,Equiv.symm_apply_apply]

def clone_original_annealed_site_test {R ι : Type*} [Fintype R] [Fintype ι]
    (Γ β a : ℝ) (K : Kern) (r : ι→R) (F : Sample n→(R→History n)→ℝ)
    (i : Fin n) :=
  ∫ g : Sample n,∫ p : R→History n,
    F g p * cloneOriginalSiteMoment β r p i ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
    ∂disorder n

/-- Exact finite annealed restoration-site equality for the actual
    marked many-body path measure, at the same sample and for any
    invariant test of the coupled histories. No independent
    restoration draw or conditional scalar cascade is used. -/
theorem clone_actual_annealed_permute_site {R ι : Type*} [Fintype R] [Fintype ι]
    (e : Equiv.Perm (Fin n)) {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (a : ℝ) (K : Kern) (r : ι→R) (F : Sample n→(R→History n)→ℝ)
    (hF : ∀ g p,F (cloneSiteSampleEquiv e g) (cloneSiteReplicaEquiv e p)=F g p)
    (i : Fin n) :
    clone_original_annealed_site_test Γ β a K r F (e i)=
      clone_original_annealed_site_test Γ β a K r F i := by
  unfold clone_original_annealed_site_test
  rw [← (clone_site_disorder e).integral_comp'
    (fun g=>∫ p : R→History n,F g p * cloneOriginalSiteMoment β r p (e i)
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g))]
  apply integral_congr_ae
  refine Eventually.of_forall fun g=>?_
  have H := (clone_site_marked_replicas_preserving (R:=R) e Γ β a (hΓ:=hΓ) (hβ:=hβ) K g).integral_comp'
    (fun p : R→History n=>F (cloneSiteSampleEquiv e g) p * cloneOriginalSiteMoment β r p (e i))
  simp_rw [hF,clone_site_original_site_moment_rename] at H
  exact H.symm

/-- Exact R102 inserted-site equality against any function of the
    true jointly sampled full overlap panel, including the
    indicator of each measurable overlap constraint. -/
theorem clone_actual_overlap_conditional_site_numerator {R ι : Type*} [Fintype R] [Fintype ι]
    {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) (r : ι→R)
    (F : (R×R→Kern)→ℝ) (i j : Fin n) :
    clone_original_annealed_site_test Γ β a K r (fun _ p=>F (clone_original_full_overlap_panel β p)) i =
      clone_original_annealed_site_test Γ β a K r (fun _ p=>F (clone_original_full_overlap_panel β p)) j := by
  have h := clone_actual_annealed_permute_site (Equiv.swap i j) hΓ hβ a K r
    (fun _ p=>F (clone_original_full_overlap_panel β p))
    (fun _ p=>congrArg F (clone_site_overlap_panel_invariant (Equiv.swap i j) β p)) i
  rw [Equiv.swap_apply_left] at h
  exact h.symm

end SK
end
end
#print axioms SK.clone_site_marked_preserving
#print axioms SK.clone_actual_annealed_permute_site
#print axioms SK.clone_actual_overlap_conditional_site_numerator
