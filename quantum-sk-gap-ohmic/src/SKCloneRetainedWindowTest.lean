module
public import SKCloneRetainedStatic
public import SKCloneWindowEvaluation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace
namespace SK

variable {I R : Type} [Fintype I] [Fintype R]

def cloneClip (x : ℝ) := max (-1) (min 1 x)

theorem clone_clip_abs (x : ℝ) : |cloneClip x|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem clone_clip_eq {x : ℝ} (hx : |x|≤1) : cloneClip x=x := by
  unfold cloneClip
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem clone_clip_cont : Continuous cloneClip := continuous_const.max (continuous_const.min continuous_id)

def cloneWindowRetainedVector (A : I→Kern) (k : I→ℕ×ℕ) (x : CloneRetained) (j : I) : ℝ :=
  cloneClip (inner ℝ (A j) (x.1 (k j)))

set_option linter.unusedSectionVars false in
theorem clone_retained_window_vector_cont (A : I→Kern) (k : I→ℕ×ℕ) :
    Continuous (cloneWindowRetainedVector A k) := by
  exact continuous_pi fun j=>clone_clip_cont.comp
    ((continuous_const : Continuous (fun _ : CloneRetained=>A j)).inner
      ((continuous_apply (k j)).comp continuous_fst))

def cloneWindowRetainedTest (A : I→Kern) (k : I→ℕ×ℕ) (F : (I→ℝ)→ℝ)
    (hF : Continuous F) (M : ℝ) (hM : ∀ x,(∀ j,|x j|≤1)→|F x|≤M) :
    CloneRetained→ᵇℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (hF.comp (clone_retained_window_vector_cont A k)) M
    (fun x=>by rw [Real.norm_eq_abs]; exact hM _ (fun _=>clone_clip_abs _))

theorem clone_actual_finite_replica_map {n : ℕ} {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (a : ℝ) (K : Kern) (r : R ↪ ℕ) (g : Sample n) :
    (cloneOriginalInfinite Γ β a K g).map (fun p s=>p (r s)) =
      Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) := by
  have hP : ∀ _ : ℕ,IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    fun _=>clone_panel_marked_probability hΓ hβ a K g
  have hP' : ∀ _ : R,IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    fun _=>clone_panel_marked_probability hΓ hβ a K g
  unfold cloneOriginalInfinite
  rw [@Measure.map_infinitePi_infinitePi_of_inj ℕ R (fun _=>History n) _
    (fun _=>clonePanelMarked Γ β a K g) hP r r.injective]
  exact @Measure.infinitePi_eq_pi R (fun _=>History n) _
    (fun _=>clonePanelMarked Γ β a K g) hP' _

/-- The exact selected bounded-continuous test of KMS Hilbert
windows is the annealed same-disorder physical smeared test, at
each finite volume. Only actual finite product marginals are used. -/
theorem clone_window_test_actual_integral {n : ℕ} {Γ β a : ℝ} (K : Kern) (hΓ : 0≤Γ)
    (hβ : 0<β) (i : Fin n)
    (r : R ↪ ℕ) (r₁ r₂ : I→R) (u v : I→ℝ)
    (hu : ∀ j,u j∈Icc (0:ℝ) 1) (hv : ∀ j,v j∈Icc (0:ℝ) 1)
    {ε : ℝ} (hε : 0<ε)
    (F : (I→ℝ)→ℝ) (hF : Continuous F) (M : ℝ)
    (hM : ∀ x,(∀ j,|x j|≤1)→|F x|≤M) :
    let E := fun j=>cloneAutomaticPinEntry (r₁ j) (r₂ j) hβ (hu j) (hv j) hε
    let A := fun j=>cloneWindowKern (clone_pin_rectangle_meas (u j) (v j) ε)
    let k := fun j=>(r (r₁ j),r (r₂ j))
    (∫ x,cloneWindowRetainedTest A k F hF M hM x ∂
      (cloneRetainedLaw hΓ hβ a K i : Measure CloneRetained)) =
    ∫ g : Sample n, ∫ p : R→History n, F (fun j=>clonePanelSmooth (E j) p)
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) ∂disorder n := by
  intro E A k
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ a K
  let G := cloneWindowRetainedTest A k F hF M hM
  let H (p : R→History n) := F (fun j=>clonePanelSmooth (E j) p)
  have hf : Tame H := by
    refine ⟨hF.measurable.comp (measurable_pi_lambda _ (fun j=>clonePanelSmooth_meas (n:=n) (E j))),M,?_⟩
    intro p
    apply hM
    intro j
    have := (E j).κ_probability
    exact clone_pin_smear_cap (E j).κ (p (E j).r₁) (p (E j).r₂)
  have hpre : (fun p : ℕ→History n=>G (cloneRetainedActual β i p)) =
      fun p=>H (fun s=>p (r s)) := by
    funext p
    change F (cloneWindowRetainedVector A k (cloneRetainedActual β i p)) =
      F (fun j=>clonePanelSmooth (E j) (fun s=>p (r s)))
    congr 1
    funext j
    change cloneClip (inner ℝ (A j) (Rblock β (p (r (r₁ j))) (p (r (r₂ j))))) = _
    have e := clone_automatic_pin_entry_hilbert (r₁ j) (r₂ j) hβ (hu j) (hv j) hε
      (fun s=>p (r s))
    change clonePanelSmooth (E j) (fun s=>p (r s)) =
      inner ℝ (A j) (Rblock β (p (r (r₁ j))) (p (r (r₂ j)))) at e
    rw [← e]
    apply clone_clip_eq
    have := (E j).κ_probability
    exact clone_pin_smear_cap (E j).κ (p (r (r₁ j))) (p (r (r₂ j)))
  change (∫ x,G x ∂((κ ∘ₘ disorder n).map (cloneRetainedActual β i))) = _
  rw [integral_map (clone_retained_actual_meas β i).aemeasurable
    G.continuous.measurable.aestronglyMeasurable,hpre,
    clone_integral_markov_comp (disorder n) κ (pair_tame (f:=H) hf
      (measurable_pi_lambda _ (fun j=>measurable_pi_apply (r j))))]
  apply integral_congr_ae
  filter_upwards with g
  change (∫ p,H (fun s=>p (r s)) ∂cloneOriginalInfinite Γ β a K g) = _
  rw [← integral_map (measurable_pi_lambda _ (fun j=>measurable_pi_apply (r j))).aemeasurable
    hf.1.aestronglyMeasurable,clone_actual_finite_replica_map hΓ hβ a K r g]

end SK
end
end
#print axioms SK.clone_window_test_actual_integral
