module

public import SKR102ActualMarkedReplicaAccuracy
public import SKClonePrimalMarkedFiberDisintegration

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d m L : ℕ}
variable {F : (Fin d→Rail (n+1))→ℝ}

theorem r102_marked_successor_meas (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (u : Measurable F) :
    Measurable (fun x : Sample n×(Fin n→ℝ)=>r102MarkedJointSuccessor Γ β K x.1 x.2 F) := by
  let κ := cloneActualMarkedReplicasKernel (n:=n+1) (Fin d) hg hb 0 K
  have a := (((u.comp (read_many_meas d (rail_m (n:=n+1) β))).stronglyMeasurable.integral_kernel
    (κ:=κ)).measurable).comp (insert_bonds_meas n)
  convert a using 1
  funext x
  symm
  change (∫ p,F (readMany d (rail β) p) ∂iidPaths (clonePanelMarked Γ β 0 K (insertBonds x)) d)=_
  rw [r102_marked_replica_successor hg hb hn K _ u,bath_insert,fresh_insert]

theorem r102_marked_annealed_successor (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (u : Measurable F) :
    (∫ g : Sample (n+1),∫ p,F (readMany d (rail β) p)
      ∂iidPaths (clonePanelMarked Γ β 0 K g) d ∂disorder (n+1)) =
    ∫ x,r102MarkedJointSuccessor Γ β K x.1 x.2 F ∂(disorder n).prod (white (Fin n)) := by
  unfold white
  rw [←joint_deletion_law n,integral_map ((old_meas n).prodMk (fresh_meas n)).aemeasurable
      (r102_marked_successor_meas hg hb hn K u).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun g=>r102_marked_replica_successor hg hb hn K g u)

theorem r102_marked_successor_tame (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (u : Measurable F) (v : ∀ p,|F p|≤1) :
    Tame (fun x : Sample n×(Fin n→ℝ)=>r102MarkedJointSuccessor Γ β K x.1 x.2 F) := by
  refine ⟨r102_marked_successor_meas hg hb hn K u,1,fun x=>?_⟩
  have := r102_marked_before_probability hg hb K x.1
  change |r102MarkedJointSuccessor Γ β K x.1 x.2 F|≤1
  unfold r102MarkedJointSuccessor
  exact expo_bound (many_tame _ (row_action_tame ..))
    ⟨u.comp (read_many_meas _ (stitch_m β)),1,fun _=>v _⟩ (fun _=>v _)

def r102MarkedTrialReading (Γ β : ℝ) (K : Kern) (J : Sample n)
    (F : (Fin d→Rail (n+1))→ℝ) (L : ℕ) :=
  ∫ z,∫ g,physicalBatch β g F z ∂white (Fin n) ∂iidPaths (r102MarkedBathSample Γ β K J d) L

theorem r102_marked_trial_tame [NeZero L] (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (u : Measurable F) (v : ∀ p,|F p|≤1) :
    Tame (fun J=>r102MarkedTrialReading Γ β K J F L) := by
  have k : Tame (fun z : (Fin n→ℝ)×BathDraw n d L=>physicalBatch β z.1 F z.2) :=
    ⟨batch_meas β L u,1,fun z=>batch_cap β z.1 u v z.2⟩
  obtain ⟨h,C,b⟩ := tame_avg (tame_swap k) (white (Fin n))
  refine ⟨h.stronglyMeasurable.integral_kernel (κ:=r102MarkedSampledBathKernel hg hb K n d L)
    |>.measurable,C,?_⟩
  intro J
  have := r102_marked_before_probability hg hb K J
  have h' : Tame (fun z : BathDraw n d L=>∫ g,physicalBatch β g F z ∂white (Fin n)) :=
    ⟨h,C,b⟩
  exact (abs_integral_le_integral_abs ..).trans
    ((integral_mono (tame_int h').abs (integrable_const C) b).trans_eq (by simp))

theorem r102_marked_batch_error [NeZero L] (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (u : Measurable F) (v : ∀ p,|F p|≤1) (J : Sample n)
    (B : ℝ) (hB : ∀ t : History 1, |localMark β K t|≤B) :
    (r102MarkedTrialReading Γ β K J F L-(∫ g,r102MarkedJointSuccessor Γ β K J g F ∂white (Fin n)))^2 ≤
      4*Real.exp (2*(d:ℝ)^2*β^2)/((Real.exp (-2*B))^(2*d)*L) := by
  have := r102_marked_before_probability hg hb K J
  let μ := (white (Fin n)).prod (iidPaths (r102MarkedBathSample Γ β K J d) L)
  let err := fun z : (Fin n→ℝ)×BathDraw n d L=>
    physicalBatch β z.1 F z.2-r102MarkedJointSuccessor Γ β K J z.1 F
  have k : Tame (fun z : (Fin n→ℝ)×BathDraw n d L=>physicalBatch β z.1 F z.2) :=
    ⟨batch_meas β L u,1,fun z=>batch_cap β z.1 u v z.2⟩
  have t₀ := tame_row (r102_marked_successor_tame hg hb hn K u v) J
  have q := pair_tame (r:=@Prod.fst (Fin n→ℝ) (BathDraw n d L)) t₀ measurable_fst
  have h : Tame err := tame_sub k q
  have t := tame_sq h
  have i := tame_avg t (iidPaths (r102MarkedBathSample Γ β K J d) L)
  obtain ⟨a,b⟩ := r102_marked_row_second_uniform hg hb hn K J d
  let D := (Real.exp (-2*B))^(2*d)*L
  have hD : 0≤D := by dsimp [D];positivity
  have e : (∫ z,err z^2 ∂μ)≤4*Real.exp (2*(d:ℝ)^2*β^2)/D := by
    rw [show μ=(white (Fin n)).prod (iidPaths (r102MarkedBathSample Γ β K J d) L) from rfl,integral_prod _ (tame_int t)]
    refine (integral_mono (tame_int i) ((a.const_mul 4).div_const D)
      (fun g=>r102_marked_batch_variance hg hb K J g u v B hB)).trans ?_
    rw [integral_div,integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) hD
  have p := (sq_integral_le h μ).trans e
  change ((∫ z,physicalBatch β z.1 F z.2-r102MarkedJointSuccessor Γ β K J z.1 F ∂μ)^2)≤_ at p
  rw [integral_sub (tame_int k) (tame_int q),
    integral_prod_symm _ (tame_int k),integral_fun_fst (fun g=>r102MarkedJointSuccessor Γ β K J g F),
    probReal_univ,one_smul] at p
  exact p

theorem r102_marked_annealed_batch_error [NeZero L] (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (u : Measurable F) (v : ∀ p,|F p|≤1)
    (B : ℝ) (hB : ∀ t : History 1, |localMark β K t|≤B) :
    ((∫ J,r102MarkedTrialReading Γ β K J F L ∂disorder n) -
      (∫ g : Sample (n+1),∫ p,F (readMany d (rail β) p)
        ∂iidPaths (clonePanelMarked Γ β 0 K g) d ∂disorder (n+1)))^2 ≤
      4*Real.exp (2*(d:ℝ)^2*β^2)/((Real.exp (-2*B))^(2*d)*L) := by
  have a := r102_marked_successor_tame hg hb hn K u v
  have i := tame_avg a (white (Fin n))
  have j := r102_marked_trial_tame (L:=L) hg hb K u v
  have t := tame_sub j i
  have e := sq_integral_le t (disorder n)
  rw [r102_marked_annealed_successor hg hb hn K u,integral_prod _ (tame_int a)]
  rw [integral_sub (tame_int j) (tame_int i)] at e
  exact e.trans ((integral_mono (μ:=disorder n) (tame_int (tame_sq t))
    (integrable_const _) (fun J=>r102_marked_batch_error hg hb hn K u v J B hB)).trans_eq (by simp))

/-- At every original marked finite volume, the data-law batch approximates
the true retained marked test uniformly, with O(1/L) squared error. -/
theorem r102_marked_actual_panel_error [NeZero L] (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (r : Fin d↪ℕ) (w : Fin m→Fin d)
    (F₀ : MarkedPanel d→ᵇ ℝ) (v : ∀ p,|F₀ p|≤1)
    (B : ℝ) (hB : ∀ t : History 1, |localMark β K t|≤B) :
    ((∫ z,dataResponse β F₀ z ∂(r102MarkedPhysicalDataLaw hg hb K w L n).toMeasure) -
      (∫ x,F₀ (markedRead r w x) ∂(cloneRetainedLaw hg hb 0 K (lastSpin n)).toMeasure))^2 ≤
      4*Real.exp (2*(d:ℝ)^2*β^2)/((Real.exp (-2*B))^(2*d)*L) := by
  rw [r102_marked_data_law_identity hg hb hn K w F₀ v,
    clone_primal_marked_read_marked_finite K hg hb (lastSpin n) r w (weight_tame F₀)]
  have U := r102_marked_annealed_batch_error (L:=L) hg hb hn K
    (F₀.continuous.measurable.comp (decode_marked_meas (lastSpin n) w)) (fun _=>v _) B hB
  simpa only [r102MarkedTrialReading,Function.comp_apply,decode_original hb,iidPaths] using U

#print axioms SK.r102_marked_annealed_successor
#print axioms SK.r102_marked_annealed_batch_error
#print axioms SK.r102_marked_actual_panel_error
end SK
