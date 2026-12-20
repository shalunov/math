module
public import SKCloneReflectPhysicalPins
public import SKCloneRetainedWindowTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n : ℕ} {I R : Type} [Fintype I] [Fintype R]

def cloneReflectWindowCost (Γ β : ℝ) := 1+2*Γ*β*(Real.exp 2-1)

theorem clone_reflect_cost_pos {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) :
    0<cloneReflectWindowCost Γ β := by
  have e : 0≤Real.exp 2-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  dsimp [cloneReflectWindowCost]
  positivity

theorem clone_reflect_entry_support {β w : ℝ} (hβ : 0<β) (hw : 0<w)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R)
    (j : CloneReflectSide×(I×I)) :
    let E := cloneReflectPhysicalEntry hβ hw u hu r j
    0≤E.a ∧ E.a≤E.b ∧ E.b≤β ∧ 0≤E.c ∧ E.c≤E.e ∧ E.e≤β ∧
      E.b-E.a≤2*β*w ∧ E.e-E.c≤2*β*w := by
  have p := clone_reflected_pin_clock hβ.le hu r j
  have hU := clonePin_crop_clock (clone_reflected_unit_clock hβ p.1) hw
  have hV := clonePin_crop_clock (clone_reflected_unit_clock hβ p.2) hw
  let x := (cloneReflectedPin β u r j).1/β
  let y := (cloneReflectedPin β u r j).2/β
  change 0≤β*clonePinLeft x w ∧ β*clonePinLeft x w≤β*clonePinRight x w ∧
    β*clonePinRight x w≤β ∧ 0≤β*clonePinLeft y w ∧
    β*clonePinLeft y w≤β*clonePinRight y w ∧ β*clonePinRight y w≤β ∧
    β*clonePinRight x w-β*clonePinLeft x w≤2*β*w ∧
    β*clonePinRight y w-β*clonePinLeft y w≤2*β*w
  refine ⟨mul_nonneg hβ.le hU.1,mul_le_mul_of_nonneg_left (hU.2.1.trans hU.2.2.1) hβ.le,
    (mul_le_mul_of_nonneg_left hU.2.2.2.1 hβ.le).trans_eq (mul_one _),
    mul_nonneg hβ.le hV.1,mul_le_mul_of_nonneg_left (hV.2.1.trans hV.2.2.1) hβ.le,
    (mul_le_mul_of_nonneg_left hV.2.2.2.1 hβ.le).trans_eq (mul_one _),?_,?_⟩
  · rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hU.2.2.2.2.2 hβ.le).trans_eq (by ring)
  · rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hV.2.2.2.2.2 hβ.le).trans_eq (by ring)

theorem clone_reflect_pins_smoothed_lower {Γ β w : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (hw : 0<w) (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (b : I→ℝ)
    (g : Sample n) :
    let E := cloneReflectPhysicalEntry hβ hw u hu r;
    let K := (cloneReflectMass b)^3;
    let F := cloneReflectTest b;
    let J := Fintype.card (CloneReflectSide×(I×I));
    -(4*w*cloneReflectWindowCost Γ β*K*J+4*K*J*Real.exp (1-(n:ℝ)*w)) ≤
      (∫ p : R→History n,F (fun j=>clonePanelSmooth (E j) p)
        ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)) := by
  intro E K F J
  have hK : 0≤K := pow_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) _
  have hm (j : CloneReflectSide×(I×I)) := clone_reflect_entry_support hβ hw u hu r j
  have hcost {x : ℝ} (hx : x≤2*β*w) :
      2*(‖(0:Kern)‖+|(0:ℝ)|)+Γ*x*(Real.exp ((1:ℝ)+1)-1)+w≤
        1*(w*cloneReflectWindowCost Γ β) := by
    have he : 0≤Real.exp 2-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hΓ) he
    have e : (1:ℝ)+1=2 := by norm_num
    simp only [norm_zero,abs_zero,add_zero,mul_zero,zero_add,one_mul,e]
    unfold cloneReflectWindowCost
    nlinarith only [h]
  have hB := clone_actual_joint_pin_test (a:=0) (ε:=w*cloneReflectWindowCost Γ β) (u:=1)
    (η:=w) (M:=K) (L:=K) hΓ hβ hn
    (mul_nonneg hw.le (clone_reflect_cost_pos hΓ hβ).le) zero_le_one hK 0 g E F
    (clone_reflect_test_cont b).measurable (clone_reflect_test_cap b) (clone_reflect_test_lip b)
    (fun j=>⟨(hm j).1,(hm j).2.1,(hm j).2.2.1⟩)
    (fun j=>⟨(hm j).2.2.2.1,(hm j).2.2.2.2.1,(hm j).2.2.2.2.2.1⟩)
    (fun j=>hcost (hm j).2.2.2.2.2.2.1) (fun j=>hcost (hm j).2.2.2.2.2.2.2)
  simp only [E,F,clone_marked_zero_exact hΓ hβ g,clone_reflect_physical_test hβ hw u hu r b] at hB
  have hPos := actual_weighted_replica_reflection (energy g) hΓ hβ (midpointPanelPins_half hβ.le hu)
    (midpointPanelOrdinaryPin β u) r b (midpointWitness β u r b)
  have hL := (abs_le.mp hB).2
  change 0≤∫ p : R→History n,
    midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a))*
      midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a))*
      reflectedReplicaQuadratic β u r b p ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β) at hPos
  change (∫ p : R→History n,
    midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a))*
      midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a))*
      reflectedReplicaQuadratic β u r b p ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)) -
    (∫ p : R→History n,F (fun j=>clonePanelSmooth (E j) p)
      ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)) ≤
    4*(w*cloneReflectWindowCost Γ β)*K*J+4*K*J*Real.exp (1-n*w) at hL
  linarith only [hPos,hL,
    show 4*(w*cloneReflectWindowCost Γ β)*K*(J:ℝ)=4*w*cloneReflectWindowCost Γ β*K*J by ring]

end SK
end
end
#print axioms SK.clone_reflect_entry_support
#print axioms SK.clone_reflect_pins_smoothed_lower
