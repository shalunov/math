module
public import JointGroupsCyclicFormExact
public import JointGroupsCyclicSizeExact
public import JointGroupsPrimeBasicsExact
public import UniformArrayCoreExact

@[expose] public section
universe u
namespace InvariantsUniversality.TopologicalBoundary
open scoped Classical Cardinal DirectSum commutatorElement
open IU.Root.Ch17.JointGroups IU.Root.Packing
noncomputable section

abbrev DiagonalCenter (_a : Cardinal.{u}) := ULift.{u} (IntCyclic 2)

def bitTwo {a : Cardinal.{u}} (i j : Slot a) : DiagonalCenter a :=
  if i=j then ⟨intCyclicOne 2⟩ else 0

abbrev DiagonalInputs (a : Cardinal.{u}) := ⨁ _ : Slot a, IntCyclic 2

def diagonalForm (a : Cardinal.{u}) : DiagonalInputs a →+ DiagonalInputs a →+ DiagonalCenter a :=
  @formsOnCyclicSums (Slot a) (Slot a) (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => 2) (fun _ => 2) (bitTwo (a:=a))

abbrev DiagonalGroup (a : Cardinal.{u}) := PairingGroup (diagonalForm a)

def diagonalGen {a : Cardinal.{u}} (i : Slot a) : DiagonalInputs a :=
  let : DecidableEq (Slot a) := Classical.decEq _
  DirectSum.of (fun _ => IntCyclic 2) i (intCyclicOne 2)

def diagonalLeft {a : Cardinal.{u}} (i : Slot a) : DiagonalGroup a := ⟨diagonalGen i,0,0⟩
def diagonalRight {a : Cardinal.{u}} (i : Slot a) : DiagonalGroup a := ⟨0,diagonalGen i,0⟩

theorem cyclicTwo_one_ne_zero : intCyclicOne 2 ≠ 0 := by
  intro h
  change QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℤ)) 1 = 0 at h
  have hmem := (QuotientAddGroup.eq_zero_iff _).mp h
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  change k * 2 = 1 at hk
  omega

theorem center_killed {a : Cardinal.{u}} (x : DiagonalCenter a) : 2 • x = 0 :=
  ULift.ext (intCyclic_nsmul 2 x.down)

theorem diagonalForm_read {a : Cardinal.{u}} (i j : Slot a) :
    diagonalForm a (diagonalGen i) (diagonalGen j) = bitTwo i j := by
  have h := @formsOnCyclicSums_generator (Slot a) (Slot a) (Classical.decEq _) (Classical.decEq _) _ _
    (fun _ => 2) (fun _ => 2) (bitTwo (a:=a)) i j
  change diagonalForm a (diagonalGen i) (diagonalGen j) = clippedValue 2 2 (bitTwo i j) at h
  have hK : (2:ℤ) • bitTwo i j = 0 := by
    change Int.ofNat 2 • bitTwo i j = 0
    rw [Int.ofNat_eq_natCast,natCast_zsmul]
    exact center_killed (bitTwo i j)
  exact h.trans (by simp [clippedValue,hK])

theorem diagonal_commutator {a : Cardinal.{u}} (i j : Slot a) :
    ⁅diagonalLeft i,diagonalRight j⁆ =
      PairingGroup.centerEmbedding (diagonalForm a) (Multiplicative.ofAdd (bitTwo i j)) := by
  rw [PairingGroup.commutator_coordinates]
  apply PairingGroup.extensionality
  · rfl
  · rfl
  · change diagonalForm a (diagonalGen i) (diagonalGen j) - diagonalForm a 0 0 = _
    rw [map_zero,sub_zero,diagonalForm_read]
    rfl

theorem diagonal_commutator_ne_one {a : Cardinal.{u}} (i j : Slot a) :
    ⁅diagonalLeft i,diagonalRight j⁆ ≠ 1 ↔ i=j := by
  rw [diagonal_commutator,← (PairingGroup.centerEmbedding _).map_one,
    (PairingGroup.centerEmbedding_injective (t:=diagonalForm a)).ne_iff]
  change bitTwo i j ≠ 0 ↔ _
  have hn : (⟨intCyclicOne 2⟩ : DiagonalCenter a) ≠ 0 := fun h =>
    cyclicTwo_one_ne_zero (congrArg ULift.down h)
  by_cases e : i=j <;> simp [e,bitTwo,hn]

theorem diagonal_exact_size (a : Cardinal.{u}) (ha : ℵ₀ ≤ a) : Cardinal.mk (DiagonalGroup a) = a := by
  have hI : Cardinal.mk (DiagonalInputs a) ≤ a :=
    cyclicSum_card_le _ ha (Cardinal.mk_ord_toType a).le
  have hd : Cardinal.lift.{u} (Cardinal.mk (IntCyclic 2)) ≤ a := by
    rw [intCyclic_card_of_pos (by decide : 0<2),Cardinal.lift_natCast]
    exact (Cardinal.natCast_lt_aleph0 (n:=2)).le.trans ha
  let e : DiagonalGroup a ≃ (DiagonalInputs a × DiagonalInputs a) × DiagonalCenter a :=
    ⟨fun v => ((v.left,v.right),v.center),fun v => ⟨v.1.1,v.1.2,v.2⟩,fun _ => rfl,fun _ => rfl⟩
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_congr e]
    exact slot_card_pair ha (slot_card_pair ha hI hI) (by rwa [Cardinal.mk_uLift])
  · have hi : Function.Injective (diagonalLeft (a:=a)) := by
      intro i j hEq
      have h := (diagonal_commutator_ne_one i i).mpr rfl
      rw [hEq] at h
      exact ((diagonal_commutator_ne_one j i).mp h).symm
    simpa only [Slot,Cardinal.mk_ord_toType] using Cardinal.mk_le_of_injective hi

theorem diagonal_exponent_divides_four (a : Cardinal.{u}) : ExponentDivides 4 (DiagonalGroup a) := by
  intro x
  apply PairingGroup.extensionality
  · rw [PairingGroup.pow_left,show (4:ℕ)=2*2 by rfl,mul_smul,primeAxes_nsmul]
    rfl
  · rw [PairingGroup.pow_right,show (4:ℕ)=2*2 by rfl,mul_smul,primeAxes_nsmul]
    rfl
  · rw [PairingGroup.pow_center,show (4:ℕ).choose 2 = 6 by decide]
    rw [show (4:ℕ)=2*2 by rfl,show (6:ℕ)=3*2 by rfl,mul_smul,mul_smul,
      center_killed,center_killed]
    rfl

theorem diagonal_exact_exponent_four (a : Cardinal.{u}) (ha : ℵ₀ ≤ a) :
    ExponentDivides 4 (DiagonalGroup a) ∧ ∃ x : DiagonalGroup a, x^2 ≠ 1 := by
  let : Nonempty (Slot a) := Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_ord_toType a).trans_ne
    (ne_of_gt (Cardinal.aleph0_pos.trans_le ha)))
  let i := Classical.choice ‹Nonempty (Slot a)›
  refine ⟨diagonal_exponent_divides_four a,⟨⟨diagonalGen i,diagonalGen i,0⟩,?_⟩⟩
  intro h
  have e := congrArg PairingGroup.center h
  rw [PairingGroup.pow_center,smul_zero,zero_add] at e
  change (2:ℕ).choose 2 • diagonalForm a (diagonalGen i) (diagonalGen i) = 0 at e
  rw [show (2:ℕ).choose 2 = 1 by decide,one_smul,diagonalForm_read,bitTwo,ite_eq_left rfl] at e
  exact cyclicTwo_one_ne_zero (congrArg ULift.down e)

end
end InvariantsUniversality.TopologicalBoundary
#print axioms InvariantsUniversality.TopologicalBoundary.diagonal_exact_size
#print axioms InvariantsUniversality.TopologicalBoundary.diagonal_exact_exponent_four
