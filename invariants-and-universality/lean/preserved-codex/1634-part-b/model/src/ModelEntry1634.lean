import PositiveReceiver1634

/-! Independent tests of the three stages, through the single
published-import entrypoint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Cardinal Order EastonGround EastonBV IU1634 IU1634.Borel
open IU.Model1636 IU.Root.Ch17.JointGroups

#check IU1634.lmsw56_a
#check IU1634.fourProjections
#check IU1634.linkedComparisons
#check IU1634.groundSeparation
#check IU1634.positiveReceiver
#check IU1634.ordinaryPositiveReceiver
#print IU1634.PositiveCase
#print IU1634.realizedDecoder
#print IU1634.Borel.namedBits
#print IU.Model1636.Intermediate
#print IU.Model1636.FinalData
#print IU1633.Names.NamedFSigma

example (hGCH : ∀ a : Cardinal.{0}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (producer : ∀ {Λ θ ν : Cardinal.{0}}, IU1635.Hyp Λ θ ν → IU1635.LockedBlock Λ θ ν) :
    PartA.{0} ∧ BeforeReals.{0} ∧ LastCase.{0} ∧
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Intermediate (PosetRO g.Full) L ∧ Arithmetic (Ending g.Full) ∧
      (∃ F : IU1634.Borel.Decoder (Ending g.Full), realUniversal F = ⊤) ∧
        allBorel (Ending g.Full) = ⊥ := by
  obtain ⟨r,g,L,hi,hc,_,h⟩ := linkedComparisons hGCH (producer (lowHyp hGCH))
  exact ⟨r.m3,r.initial,r.plain,g,L,hi,hc.arithmetic,h⟩

example {L : IntervalLadderSystem lam nu} (hi : Intermediate Prop L) :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B) (W : Name B),
      Power B ℵ₀ (ℵ_ 2) ∧ Power B (ℵ_ 1) (ℵ_ 3) ∧ Power B (ℵ_ 2) (ℵ_ 3) ∧
      realUniversal (realizedDecoder W) = ⊤ ∧ namedBits (realizedDecoder W) ∧
      allBorel B = ⊤ := by
  obtain ⟨B,inst,nt,W,hp,_⟩ := positiveReceiver hi
  exact ⟨B,inst,nt,W,hp.continuum,hp.subsets,hp.higher,hp.real,hp.tests,positiveBorel hp⟩

#print axioms IU1634.lmsw56_a
#print axioms IU1634.linkedComparisons
#print axioms IU1634.groundSeparation
#print axioms IU1634.positiveReceiver
#print axioms IU1634.ordinaryPositiveReceiver
#print axioms IU.Model1636.receive_realization
#print axioms IU.Model1636.from_positive
#print axioms IU.Model1636.receive_hosts
