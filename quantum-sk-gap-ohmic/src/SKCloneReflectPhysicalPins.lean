module
public import SKCloneReflectionTest
public import SKCloneActualWindowChoice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {I R : Type*} [Fintype I] [Fintype R]

def cloneReflectedPin (β : ℝ) (u : I→ℝ) (r : I→R) :
    CloneReflectSide×(I×I)→ℝ×ℝ
  | (.forward,(j,k)) => (0,if r j=r k then reflectedFold β (u j+u k) else 0)
  | (.reflected,(j,k)) => (β,β-(if r j=r k then reflectedFold β (u j+u k) else 0))
  | (.cross,(j,k)) => (u j,β-u k)

theorem clone_fold_clock {β : ℝ} (hβ : 0≤β) {u : I→ℝ}
    (hu : ∀ i,u i∈Icc 0 (β/2)) (x : I×I) :
    reflectedFold β (u x.1+u x.2)∈Icc (0:ℝ) (β/2) :=
  midpointPanelPins_half hβ hu _ (midpointPanelFoldPin β u x).property

set_option linter.unusedSectionVars false in
theorem clone_reflected_pin_clock {β : ℝ} (hβ : 0≤β) {u : I→ℝ}
    (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (i : CloneReflectSide×(I×I)) :
    (cloneReflectedPin β u r i).1∈Icc (0:ℝ) β ∧
      (cloneReflectedPin β u r i).2∈Icc (0:ℝ) β := by
  rcases i with ⟨z,j,k⟩
  have h : (if r j=r k then reflectedFold β (u j+u k) else 0)∈Icc (0:ℝ) (β/2) := by
    split_ifs
    · exact clone_fold_clock hβ hu (j,k)
    · exact ⟨le_rfl,by positivity⟩
  have hh : β/2≤β := by linarith
  cases z
  · exact ⟨⟨le_rfl,hβ⟩,⟨h.1,h.2.trans hh⟩⟩
  · exact ⟨⟨hβ,le_rfl⟩,⟨sub_nonneg.mpr (h.2.trans hh),sub_le_self _ h.1⟩⟩
  · exact ⟨⟨(hu j).1,(hu j).2.trans hh⟩,
      ⟨sub_nonneg.mpr ((hu k).2.trans hh),sub_le_self _ (hu k).1⟩⟩

theorem clone_reflected_unit_clock {β z : ℝ} (hβ : 0<β) (hz : z∈Icc (0:ℝ) β) :
    z/β∈Icc (0:ℝ) 1 :=
  ⟨div_nonneg hz.1 hβ.le,(div_le_iff₀ hβ).mpr (by simpa using hz.2)⟩

def cloneReflectPhysicalEntry {β ε : ℝ} (hβ : 0<β) (hε : 0<ε)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R)
    (i : CloneReflectSide×(I×I)) : ClonePinEntry R :=
  cloneAutomaticPinEntry (r i.2.1) (r i.2.2) (u:=(cloneReflectedPin β u r i).1/β)
    (v:=(cloneReflectedPin β u r i).2/β) hβ
    (clone_reflected_unit_clock hβ (clone_reflected_pin_clock hβ.le hu r i).1)
    (clone_reflected_unit_clock hβ (clone_reflected_pin_clock hβ.le hu r i).2) hε

theorem clone_reflect_physical_raw {β ε : ℝ} (hβ : 0<β) (hε : 0<ε)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R)
    (i : CloneReflectSide×(I×I)) (p : R→History n) :
    clonePanelRaw (cloneReflectPhysicalEntry hβ hε u hu r i) p =
      actualReplicaPairAt p (r i.2.1) (r i.2.2)
        (cloneReflectedPin β u r i).1 (cloneReflectedPin β u r i).2 := by
  change crossQ 1 (p (r i.2.1)) (p (r i.2.2))
    (β*((cloneReflectedPin β u r i).1/β),β*((cloneReflectedPin β u r i).2/β)) = _
  simp only [mul_div_cancel₀ _ hβ.ne',crossQ,one_mul,actualReplicaPairAt]

set_option linter.unusedSectionVars false in
theorem clone_reflect_physical_forward {β : ℝ} (u : I→ℝ) (r : I→R) (p : R→History n) (i : I×I) :
    actualReplicaPairAt p (r i.1) (r i.2) (cloneReflectedPin β u r (.forward,i)).1
        (cloneReflectedPin β u r (.forward,i)).2 =
      recoverMidpointPanel β u r (fun a=>forwardRead (midpointPanelPins β u) (p a)) i := by
  rcases i with ⟨j,k⟩
  unfold actualReplicaPairAt recoverMidpointPanel
  by_cases h : r j=r k <;>
    simp [cloneReflectedPin,forwardRead,midpointPanelFoldPin,midpointPanelZeroPin,h]

set_option linter.unusedSectionVars false in
theorem clone_reflect_physical_reflected {β : ℝ} (u : I→ℝ) (r : I→R) (p : R→History n) (i : I×I) :
    actualReplicaPairAt p (r i.1) (r i.2) (cloneReflectedPin β u r (.reflected,i)).1
        (cloneReflectedPin β u r (.reflected,i)).2 =
      recoverMidpointPanel β u r (fun a=>reflectRead (midpointPanelPins β u) β (p a)) i := by
  rcases i with ⟨j,k⟩
  unfold actualReplicaPairAt recoverMidpointPanel
  by_cases h : r j=r k <;>
    simp [cloneReflectedPin,reflectRead,midpointPanelFoldPin,midpointPanelZeroPin,h]

theorem clone_reflect_physical_test {β ε : ℝ} (hβ : 0<β) (hε : 0<ε)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (b : I→ℝ)
    (p : R→History n) :
    cloneReflectTest b (fun i=>clonePanelRaw (cloneReflectPhysicalEntry hβ hε u hu r i) p) =
      midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a)) *
        midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a)) *
        reflectedReplicaQuadratic β u r b p := by
  unfold cloneReflectTest midpointWitness
  simp_rw [clone_reflect_physical_raw,clone_reflect_physical_forward,clone_reflect_physical_reflected]
  rfl

end SK
end
end
#print axioms SK.clone_reflected_pin_clock
#print axioms SK.clone_reflect_physical_raw
#print axioms SK.clone_reflect_physical_test
