module
public import SKCloneRetainedReflectionLower
public import SKCloneRetainedPin

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

set_option maxHeartbeats 800000
variable {I R : Type} [Fintype I] [Fintype R]

/-- Cylinder reflection on the literal marked path law, jointly over all
replicas of the same disorder sample. This is the finite input, not a
positivity condition on any limiting or conditioned law. -/
def R102MarkedFiniteHalfReflection (Γ β a : ℝ) (K : Kern) : Prop :=
  ∀ (n : ℕ) (g : Sample n) (R : Type) [Fintype R] (S : Finset ℝ),
    (∀ t∈S,t∈Icc 0 (β/2)) → ∀ F : (R→HalfPins S n)→ℝ,
    0≤∫ p,replicaReflect S β F p ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)

theorem r102_replica_reflect_integrable {n : ℕ} (μ : R→Measure (History n))
    [∀ a, IsProbabilityMeasure (μ a)] (β : ℝ)
    (S : Finset ℝ) (F : (R→HalfPins S n)→ℝ) :
    Integrable (replicaReflect S β F) (Measure.pi μ) := by
  let _ (a : R) : IsFiniteMeasure (μ a) := by infer_instance
  let _ (a : R) : SigmaFinite (μ a) := by infer_instance
  have hip (g h : R→HalfPins S n) :
      Integrable (fun p : R→History n=> (F g : ℂ)*(F h : ℂ)*
        ∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) (Measure.pi μ) :=
    (Integrable.fintype_prod (μ:=μ) (fun a=>obs_int _ (μ a))).const_mul _
  have h : Integrable (fun p=>(replicaReflect S β F p:ℂ)) (Measure.pi μ) := by
    simp_rw [replica_reflect_expansion]
    exact integrable_finsetSum _ (fun g _=>integrable_finsetSum _ (fun h _=>hip g h))
  exact h.re

theorem r102_actual_marked_weighted_reflection {n : ℕ} {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (g : Sample n) {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2))
    (t : I→↥S) (r : I→R) (b : I→ℝ) (P : (R→HalfPins S n)→ℝ) :
    0≤∫ p : R→History n,
      P (fun a=>forwardRead S (p a))*P (fun a=>reflectRead S β (p a))*
        reflectedReplicaQuadratic β (fun j=>(t j).1) r b p
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) := by
  let hp (_ : R) : IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    clone_panel_marked_probability hΓ hβ a K g
  simp_rw [weightedReplica_sum_identity]
  rw [integral_div,integral_finsetSum _ (fun i _=>@r102_replica_reflect_integrable R _ n (fun _=>clonePanelMarked Γ β a K g) hp _ _ _)]
  exact div_nonneg (sum_nonneg (fun i _=>hRP n g R S hs _)) (Nat.cast_nonneg _)

def r102MarkedWidth (m : ℕ) : ℝ := Real.exp (-2*(m:ℝ)-2)
def r102MarkedPinError (Γ β a : ℝ) (K : Kern) (m : ℕ) : ℝ :=
  (2*(‖K‖+|a|)+2*Γ*β+1)*clonePinWidth m

theorem r102_marked_width_pos (m : ℕ) : 0<r102MarkedWidth m := Real.exp_pos _
theorem r102_marked_error_nonneg {Γ β a : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (K : Kern) (m : ℕ) : 0≤r102MarkedPinError Γ β a K m := by
  unfold r102MarkedPinError
  exact mul_nonneg (by positivity) (clone_pin_width_pos _).le

theorem r102_marked_cropped_cost {Γ β a : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (K : Kern) (m : ℕ) {x : ℝ} (hx : x≤2*β*r102MarkedWidth m) :
    2*(‖K‖+|a|)+Γ*x*(Real.exp ((m:ℝ)+1+1)-1)+1≤
      ((m:ℝ)+1)*r102MarkedPinError Γ β a K m := by
  let v : ℝ := (m:ℝ)+1
  have hvm : 1≤v := by dsimp [v]; linarith only [show 0≤(m:ℝ) from Nat.cast_nonneg m]
  have hv : 0<v := zero_lt_one.trans_le hvm
  have hnon : 0≤Real.exp (v+1)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have he : r102MarkedWidth m*Real.exp (v+1)≤1 := by
    rw [r102MarkedWidth,← Real.exp_add,Real.exp_le_one_iff]
    dsimp [v]
    linarith only [show 0≤(m:ℝ) from Nat.cast_nonneg m]
  have hvw : 0≤r102MarkedWidth m := (r102_marked_width_pos m).le
  have hw : r102MarkedWidth m*(Real.exp (v+1)-1)≤1 := by
    rw [mul_sub,mul_one]
    linarith only [he,hvw]
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hΓ) hnon
  have hB := mul_le_mul_of_nonneg_left hw
    (show 0≤2*Γ*β by positivity)
  have hr : v*r102MarkedPinError Γ β a K m=2*(‖K‖+|a|)+2*Γ*β+1 := by
    change v*((2*(‖K‖+|a|)+2*Γ*β+1)*v⁻¹)=_
    rw [mul_left_comm,mul_inv_cancel₀ hv.ne',mul_one]
  change 2*(‖K‖+|a|)+Γ*x*(Real.exp (v+1)-1)+1≤v*r102MarkedPinError Γ β a K m
  rw [hr]
  linarith only [hA,hB,show Γ*(2*β*r102MarkedWidth m)*(Real.exp (v+1)-1)=
    2*Γ*β*(r102MarkedWidth m*(Real.exp (v+1)-1)) by ring]

theorem r102_marked_reflect_pins_smoothed_lower {n : ℕ} {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (hn : 0<n) (m : ℕ) (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (b : I→ℝ)
    (g : Sample n) :
    let E := cloneReflectPhysicalEntry hβ (r102_marked_width_pos m) u hu r;
    let C := (cloneReflectMass b)^3;
    let F := cloneReflectTest b;
    let J := Fintype.card (CloneReflectLeg I);
    -(4*r102MarkedPinError Γ β a K m*C*J+4*C*J*Real.exp (1-(n:ℝ))) ≤
      (∫ p : R→History n,F (fun j=>clonePanelSmooth (E j) p)
        ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)) := by
  intro E C F J
  have hC : 0≤C := pow_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) _
  have hm (j : CloneReflectLeg I) := clone_reflect_entry_support hβ (r102_marked_width_pos m) u hu r j
  have hB := clone_actual_joint_pin_test (a:=a) (ε:=r102MarkedPinError Γ β a K m)
    (u:=(m:ℝ)+1) (η:=1) (M:=C) (L:=C) hΓ hβ hn
    (r102_marked_error_nonneg hΓ hβ K m) (by positivity) hC K g E F
    (clone_reflect_test_cont b).measurable (clone_reflect_test_cap b) (clone_reflect_test_lip b)
    (fun j=>⟨(hm j).1,(hm j).2.1,(hm j).2.2.1⟩)
    (fun j=>⟨(hm j).2.2.2.1,(hm j).2.2.2.2.1,(hm j).2.2.2.2.2.1⟩)
    (fun j=>r102_marked_cropped_cost hΓ hβ K m (hm j).2.2.2.2.2.2.1)
    (fun j=>r102_marked_cropped_cost hΓ hβ K m (hm j).2.2.2.2.2.2.2)
  simp only [E,F,clone_reflect_physical_test hβ (r102_marked_width_pos m) u hu r b,mul_one] at hB
  have hPos := r102_actual_marked_weighted_reflection hΓ hβ hRP g
    (midpointPanelPins_half hβ.le hu) (midpointPanelOrdinaryPin β u) r b (midpointWitness β u r b)
  have hL := (abs_le.mp hB).2
  change 0≤∫ p : R→History n,
    midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a))*
      midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a))*
      reflectedReplicaQuadratic β u r b p ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) at hPos
  change (∫ p : R→History n,
    midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a))*
      midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a))*
      reflectedReplicaQuadratic β u r b p ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)) -
    (∫ p : R→History n,F (fun j=>clonePanelSmooth (E j) p)
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)) ≤
    4*r102MarkedPinError Γ β a K m*C*J+4*C*J*Real.exp (1-(n:ℝ)) at hL
  linarith only [hPos,hL]

end SK
end
end
#print axioms SK.r102_actual_marked_weighted_reflection
#print axioms SK.r102_marked_cropped_cost
#print axioms SK.r102_marked_reflect_pins_smoothed_lower
