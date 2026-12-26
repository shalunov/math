import IU1636Receivers
import ModelArithmetic1634

/-! The §16.3.6 intermediate result and the Cohen comparisons.
The witness g is shared literally between Intermediate and the
alternative real forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631 Borel
open IU.Model1636 IU.Root.Ch17.JointGroups

/-- Use the precise locked-row hypothesis. Both alternatives have the
displayed powers on their own algebras. The positive-model intermediate
statement remains on the algebra where the producer proved it. -/
theorem linkedComparisons
    (hGCH : ∀ a : Cardinal.{0}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (block : IU1635.LockedBlock K2.{0} K3 K1) :
    Receiver.{0} ∧
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Intermediate (PosetRO g.Full) L ∧
      CohenFacts g.Full ∧ Nontrivial (Ending g.Full) ∧
      (∃ F : Borel.Decoder (Ending g.Full), realUniversal F = ⊤) ∧ allBorel (Ending g.Full) = ⊥ := by
  have hpos := block.2.2
  rw [k3_eq,k1_eq] at hpos
  obtain ⟨g,L,_,_,hs,hc,hcc,hu,hI⟩ := from_positive hGCH hpos
  have hp : IU1635.Powers g.Full (succ nu) theta nu := by
    apply Eq.mpr (congrArg (fun a => IU1635.Powers g.Full a theta nu) succ_nu)
    exact ⟨hI.2.1,hI.2.2.1⟩
  exact ⟨receiver hGCH block,g,L,hI,sameGraphAlternative hGCH block.1 g hs hc hcc hu hp⟩

/-- The ordinary hypothesis of the realization receiver cannot hold
in the original GCH ground. Its ℵ₁ power would be both ℵ₂ and ℵ₃. -/
theorem groundSeparation
    (hGCH : ∀ a : Cardinal.{0}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (L : IntervalLadderSystem lam nu) : ¬ Intermediate Prop L := by
  intro hi
  have he : (2 : Cardinal.{0}) ^ nu = lam := (hGCH _ (aleph0_le_aleph 1)).trans succ_nu
  exact lam_lt_theta.ne (he.symm.trans (prop_power hi.2.1))

end IU1634
end
#print axioms IU1634.linkedComparisons
#print axioms IU1634.groundSeparation
