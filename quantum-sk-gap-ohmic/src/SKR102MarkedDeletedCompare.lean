module

public import SKR102MarkedDeletedDensity

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d : ℕ}
variable {F : (Fin d→Rail (n+1))→ℝ}

def r102MarkedUnweightedKernel (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    Kernel (Sample n) (Fin d→Duo n 1) :=
  ⟨fun J=>r102MarkedBathSample Γ β K J d,
    sequence_meas (r102_marked_before_meas hg hb K n) (r102_marked_before_probability hg hb K) d⟩

instance r102_marked_unweighted_kernel_markov (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    IsMarkovKernel (r102MarkedUnweightedKernel hg hb K n d) := by
  constructor
  intro J
  have := r102_marked_before_probability hg hb K J
  change IsProbabilityMeasure (r102MarkedBathSample Γ β K J d)
  infer_instance

def r102MarkedBathTuple (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :=
  disorder n ⊗ₘ r102MarkedUnweightedKernel hg hb K n d

instance r102_marked_bath_tuple_prob (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :
    IsProbabilityMeasure (r102MarkedBathTuple hg hb K n d) := by
  unfold r102MarkedBathTuple
  infer_instance

def r102MarkedBarePanelLaw (hg : 0≤Γ) (hb : 0<β) (K : Kern) (n d : ℕ) :=
  measuredPush (r102MarkedBathTuple hg hb K n d) (bare_panel_meas β n d)

def r102MarkedBareReading (Γ β : ℝ) (K : Kern) (J : Sample n) (F : (Fin d→Rail (n+1))→ℝ) :=
  ∫ z,F (readMany d (stitch β) z) ∂r102MarkedBathSample Γ β K J d

def r102MarkedAveragedRow (Γ β : ℝ) (K : Kern) (J : Sample n) (z : Fin d→Duo n 1) :=
  ∫ g,r102MarkedRowDensity Γ β K J g z ∂white (Fin n)

theorem r102_marked_rowD_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern) (J : Sample n) (d : ℕ) :
    Measurable (Function.uncurry (r102MarkedRowDensity (d:=d) Γ β K J)) := by
  have := r102_marked_before_probability hg hb K J
  have h : Measurable (r102MarkedRowZ Γ β K J d) :=
    (joint_row_action β n d).exp.stronglyMeasurable.integral_prod_right'
      (ν:=r102MarkedBathSample Γ β K J d) |>.measurable
  exact (joint_row_action β n d).exp.div (h.comp measurable_fst)

theorem r102_marked_rowD_tame (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern) (J : Sample n)
    (d : ℕ) (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    Tame (r102MarkedAveragedRow (d:=d) Γ β K J) := by
  refine ⟨(r102_marked_rowD_meas hg hb K J d).stronglyMeasurable.integral_prod_left'.measurable,
    Real.exp (rowBudget d β)/(Real.exp (-2*B))^d,fun z=>?_⟩
  obtain ⟨a,b⟩ := (r102_marked_deleted_density hg hb hn K J z B hB).2
  have h : 0≤r102MarkedAveragedRow Γ β K J z := (Real.exp_pos _).le.trans a
  rw [abs_of_nonneg h]
  exact b

theorem r102_marked_rowD_prod (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern) (J : Sample n)
    (d : ℕ) (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    Integrable (Function.uncurry (r102MarkedRowDensity (d:=d) Γ β K J))
      ((white (Fin n)).prod (r102MarkedBathSample Γ β K J d)) := by
  have := r102_marked_before_probability hg hb K J
  apply (integrable_prod_iff' (r102_marked_rowD_meas hg hb K J d).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z=>(r102_marked_deleted_density hg hb hn K J z B hB).1,?_⟩
  apply (tame_int (r102_marked_rowD_tame hg hb hn K J d B hB)).congr
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with g
  exact (Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le
    ((pow_pos (Real.exp_pos (-2*B)) d).le.trans (r102_marked_batch_mass_floor hg hb K J g d B hB)))).symm

theorem r102_marked_undo_tilt (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern) (J : Sample n)
    (u : Measurable F) (v : ∀ p,|F p|≤1) (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    (∫ g,r102MarkedJointSuccessor Γ β K J g F ∂white (Fin n)) =
      ∫ z,r102MarkedAveragedRow Γ β K J z*F (readMany d (stitch β) z)
        ∂r102MarkedBathSample Γ β K J d := by
  have := r102_marked_before_probability hg hb K J
  let W := fun z=>F (readMany d (stitch β) z)
  have w : Measurable W := u.comp (read_many_meas _ (stitch_m β))
  have a : Integrable (fun p : (Fin n→ℝ)×(Fin d→Duo n 1)=>
      r102MarkedRowDensity Γ β K J p.1 p.2*W p.2) ((white (Fin n)).prod (r102MarkedBathSample Γ β K J d)) := by
    apply (r102_marked_rowD_prod hg hb hn K J d B hB).mono
    · exact ((r102_marked_rowD_meas hg hb K J d).mul (w.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with p
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (v _)
  have r := integral_integral_swap (f:=fun g z=>r102MarkedRowDensity Γ β K J g z*W z) a
  simp only [integral_mul_const] at r
  refine Eq.trans ?_ r
  apply integral_congr_ae
  filter_upwards with g
  simp only [r102MarkedJointSuccessor,r102MarkedRowDensity,r102MarkedRowZ,div_mul_eq_mul_div,integral_div]
  rfl

theorem r102_marked_bare_tame (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (u : Measurable F) (v : ∀ p,|F p|≤1) :
    Tame (fun J=>r102MarkedBareReading Γ β K J F) := by
  let κ := r102MarkedUnweightedKernel hg hb K n d
  have k := pair_tame (r:=readMany d (stitch β)) (show Tame F from ⟨u,1,v⟩)
    (read_many_meas _ (stitch_m β))
  refine ⟨(k.1.stronglyMeasurable.integral_kernel (κ:=κ)).measurable,1,fun J=>?_⟩
  have := r102_marked_before_probability hg hb K J
  exact (abs_integral_le_integral_abs ..).trans
    ((integral_mono (tame_int k).abs (integrable_const 1) (fun _=>v _)).trans_eq (by simp))

theorem r102_marked_compare_deleted_lower (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern)
    (u : Measurable F) (v : ∀ p,|F p|≤1) (b : ∀ p,0≤F p) (J : Sample n) :
    Real.exp (-rowBudget d β)*r102MarkedBareReading Γ β K J F ≤
      ∫ g,r102MarkedJointSuccessor Γ β K J g F ∂white (Fin n) := by
  obtain ⟨B,hB⟩ := (local_tilt_tame β K 1).2
  have := r102_marked_before_probability hg hb K J
  have k := pair_tame (r:=readMany d (stitch β)) (show Tame F from ⟨u,1,v⟩)
    (read_many_meas _ (stitch_m β))
  have e := tame_int (μ:=r102MarkedBathSample Γ β K J d)
    (tame_mul (r102_marked_rowD_tame hg hb hn K J d B hB) k)
  rw [r102_marked_undo_tilt hg hb hn K J u v B hB,r102MarkedBareReading,←integral_const_mul]
  exact integral_mono ((tame_int k).const_mul _) e (fun z=>
    mul_le_mul_of_nonneg_right (r102_marked_deleted_density hg hb hn K J z B hB).2.1 (b _))

theorem r102_marked_annealed_comparison_lower (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern)
    (u : Measurable F) (v : ∀ p,|F p|≤1) (b : ∀ p,0≤F p) :
    Real.exp (-rowBudget d β)*(∫ J,r102MarkedBareReading Γ β K J F ∂disorder n) ≤
      ∫ g : Sample (n+1),∫ p,F (readMany d (rail β) p)
        ∂iidPaths (clonePanelMarked Γ β 0 K g) d ∂disorder (n+1) := by
  have a := r102_marked_successor_tame hg hb hn K u v
  have k := tame_int (μ:=disorder n) (r102_marked_bare_tame hg hb K u v)
  have e := tame_int (μ:=disorder n) (tame_avg a (white (Fin n)))
  rw [r102_marked_annealed_successor hg hb hn K u,integral_prod _ (tame_int a),←integral_const_mul]
  exact integral_mono (k.const_mul _) e (fun J=>r102_marked_compare_deleted_lower hg hb hn K u v b J)

theorem r102_marked_bare_event_lower (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (K : Kern)
    {U : Set (PinPanel d)} (e : MeasurableSet U) :
    Real.exp (-rowBudget d β)*(r102MarkedBarePanelLaw hg hb K n d).toMeasure.real U ≤
      (cloneRetainedLaw hg hb 0 K (lastSpin n)).toMeasure.real (markedProjection d ⁻¹' U) := by
  let G := U.indicator (1 : PinPanel d→ℝ)
  have g : Tame G :=
    ⟨measurable_const.indicator e,1,by intro x;simp only [G,indicator];split <;> norm_num⟩
  let F := fun z : MarkedPanel d=>G z.1
  have u : Measurable F := g.1.comp measurable_fst
  have v (p : MarkedPanel d) : |F p|≤1 := by
    by_cases h : p.1∈U <;> simp [F,G,h]
  have b (p : MarkedPanel d) : 0≤F p := by
    by_cases h : p.1∈U <;> simp [F,G,h]
  have l : (r102MarkedBarePanelLaw hg hb K n d).toMeasure.real U =
      ∫ J,r102MarkedBareReading Γ β K J
        (F ∘ decodeMarked (lastSpin n) (Fin.elim0 : Fin 0→Fin d)) ∂disorder n := by
    rw [←integral_indicator_one e,r102MarkedBarePanelLaw,measuredPush,ProbabilityMeasure.coe_mk,
      integral_map (bare_panel_meas β n d).aemeasurable g.1.aestronglyMeasurable,r102MarkedBathTuple,
      Measure.integral_compProd (tame_int (pair_tame g (bare_panel_meas β n d)))]
    rfl
  have r : (cloneRetainedLaw hg hb 0 K (lastSpin n)).toMeasure.real (markedProjection d ⁻¹' U) =
      ∫ x,F (markedRead (initialPins d) (Fin.elim0 : Fin 0→Fin d) x)
        ∂(cloneRetainedLaw hg hb 0 K (lastSpin n)).toMeasure := by
    rw [←integral_indicator_one ((marked_proj_cont d).measurable e)]
    apply integral_congr_ae (.of_forall fun x=>?_ )
    change (markedProjection d ⁻¹' U).indicator (1 : CloneRetained→ℝ) x =
      U.indicator (1 : PinPanel d→ℝ) (markedProjection d x)
    simp only [Set.indicator_apply,Set.mem_preimage,Pi.one_apply]
  rw [l,r,clone_primal_marked_read_marked_finite K hg hb (lastSpin n) (initialPins d)
    (Fin.elim0 : Fin 0→Fin d) (show Tame F from ⟨u,1,v⟩)]
  have f := r102_marked_annealed_comparison_lower hg hb hn K
    (u.comp (decode_marked_meas (lastSpin n) (Fin.elim0 : Fin 0→Fin d))) (fun _=>v _) (fun _=>b _)
  simpa only [Function.comp_apply,decode_original hb,iidPaths] using f

#print axioms SK.r102_marked_undo_tilt
#print axioms SK.r102_marked_annealed_comparison_lower
#print axioms SK.r102_marked_bare_event_lower
end SK
