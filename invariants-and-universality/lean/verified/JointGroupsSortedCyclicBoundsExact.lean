module
public import JointGroupsSortedProfileWindowsExact
public import JointGroupsSortedBitLowerExact
public import JointGroupsSameSigDisplayExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem sorted_set_number_lower {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (f : P.Sym) (hf : 2 ≤ P.arity f)
    (hSome : ∃ q, SortedSetCover P a b q) :
    uniformBitNumber a b ≤ SortedSetNumber P a b :=
  coverNumber_antitone hSome (fun q h => sorted_set_cover_forces_binary_colors ha hab f hf q h)

theorem signature_single_host_thresholds_exact (P : SortedOperationSignature.{u})
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (hLarge : ∃ f : P.Sym, 2 ≤ P.arity f) (hEq : ArrayNumber 2 a b (Slot b) = uniformBitNumber a b) :
    uniformBitNumber a b ≤ SortedSetNumber P a b ∧
    SortedSetNumber P a b ≤ (uniformBitNumber a b) ^ ℵ₀ ∧
    SortedOrdinaryNumber P a b = SortedSetNumber P a b ∧ SortedPureNumber P a b = SortedSetNumber P a b ∧
    (SortedSetNumber P a b = 1 ↔ uniformBitNumber a b = 1) ∧
    (SortedOrdinaryNumber P a b = 1 ↔ uniformBitNumber a b = 1) ∧
    (SortedPureNumber P a b = 1 ↔ uniformBitNumber a b = 1) := by
  obtain ⟨f,hf⟩ := hLarge
  obtain ⟨D⟩ := profile_decoders_of_bit_eq (P:=P) ha hab hEq
  have hc := profile_schedule_cover ha hab hpow (stageProfile_card (ha.trans hab) hpow) D
    (infiniteProfileWindows P) (infinite_profileSchedule_bound P (uniformBitNumber_pos ha hab))
  have hl := sorted_set_number_lower ha hab f hf ⟨_,hc⟩
  have hu : SortedSetNumber P a b ≤ _ := csInf_le (OrderBot.bddBelow _) hc
  obtain ⟨hO,hP⟩ := (preserving_signature_exact P ha hab).2.1 hpow
  have hs : SortedSetNumber P a b = 1 ↔ uniformBitNumber a b = 1 := by
    constructor
    · intro h
      exact le_antisymm (hl.trans_eq h) (uniformBitNumber_pos ha hab)
    · intro h
      refine le_antisymm ?_ ((uniformBitNumber_pos ha hab).trans hl)
      simpa only [h,Cardinal.one_power] using hu
  exact ⟨hl,hu,hO.symm,hP.symm,hs,by rw [← hO]; exact hs,by rw [← hP]; exact hs⟩

theorem finite_acyclic_signature_threshold_exact (P : SortedOperationSignature.{u})
    [Fintype P.sorts] [Finite P.Sym] {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (hLarge : ∃ f : P.Sym, 2 ≤ P.arity f) (hEq : ArrayNumber 2 a b (Slot b) = uniformBitNumber a b)
    (hA : SortedAcyclic P) :
    SortedSetNumber P a b = uniformBitNumber a b ∧
    SortedOrdinaryNumber P a b = uniformBitNumber a b ∧
    SortedPureNumber P a b = uniformBitNumber a b := by
  obtain ⟨f,hf⟩ := hLarge
  obtain ⟨D⟩ := profile_decoders_of_bit_eq (P:=P) ha hab hEq
  have hc := profile_schedule_cover ha hab hpow (stageProfile_card (ha.trans hab) hpow) D
    (finiteProfileWindows P hA) (finite_profileSchedule_bound P hA (uniformBitNumber_one_or_infinite ha hab))
  have hl := sorted_set_number_lower ha hab f hf ⟨_,hc⟩
  have hs : SortedSetNumber P a b = uniformBitNumber a b :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) hc) hl
  obtain ⟨hO,hP⟩ := (preserving_signature_exact P ha hab).2.1 hpow
  exact ⟨hs,hO.symm.trans hs,hP.symm.trans hs⟩

#print axioms signature_single_host_thresholds_exact
#print axioms finite_acyclic_signature_threshold_exact
end
end IU.Root.Ch17.JointGroups
