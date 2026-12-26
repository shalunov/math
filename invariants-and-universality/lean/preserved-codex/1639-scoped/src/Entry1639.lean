import Rows1639
import StageHost1639
import Extension1639
import SectionLower1639

/-! Conditional receiver for §16.3.9, lines 3500–3560.

The first theorem works in a single universe with the final powers, a
guessing system, and the binary list bounds. It applies to all sets of
group equations at once. The second calculation is over the preparation,
with CH and a universal induced graph. It is intentionally separate.
The imported cohen_step and add_decoders compute the forcing facts
on the actual Add completion over that preparation. No construction
of the preparation is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups
open IU.Root.Ch17.JointGroups.Boundary EastonBV IU1631
namespace IU1639
universe u

theorem from_binary_lists
    (hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    (existsList : binaryList (ℵ_ 2 : Cardinal.{u}) (ℵ_ 3).ord)
    (noShorter : ∀ τ : Ordinal.{u}, τ < (ℵ_ 3).ord → ¬binaryList (ℵ_ 2) τ) :
    (ℵ_ 2 : Cardinal.{u}) < 2 ^ ℵ₀ ∧
    ∀ E : Equations, SharpAt (ℵ_ 2 : Cardinal.{u}) E (value E) ∧
      joint true (ℵ_ 2 : Cardinal.{u}) E = value E ∧
      joint false (ℵ_ 2 : Cardinal.{u}) E = value E := by
  have hu := (binary_exact (κ := ℵ_ 2) (δ := ℵ_ 3) second_regular.1).mpr
    ⟨existsList,noShorter⟩
  exact ⟨(rows hc hp hq L hu).1, all_varieties hc hp hq L hu⟩

/-- One and the same small forcing supports the named decoder, the
countable sequence bound and the ground host calculation. The final
quantifier over C checks the original equations after any further forcing. -/
theorem from_ground_graph {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
    (hd : DensityLE B (ℵ_ 2)) (hc : CCC B) :
    #(ℕ → IU1632.Index B (Slot (ℵ_ 2))) = ℵ_ 2 ∧
    (∃ L : Name B, (square (ℵ_ 2)).coversTruth (ℵ_ 2) (1 : Cardinal.{u}).ord L = ⊤) ∧
    ∀ E : Equations, GroupLaw.{u} E →
      ∃ (H : Type u) (_ : Group H) (hs : #H ≤ ℵ_ 2),
        GroupModels E H ∧ ReceivesAll (ℵ_ 2) E H ∧
        ∀ (C : Type u) [CompleteBooleanAlgebra C] [Nontrivial C],
          lawsAt (ℵ_ 2) (asSet (fun n : NatKey.{u} => bit C (n.down ∈ encode E)))
            (asSet (bit C ∘ (guestCode (toOrdinalSlots hs)).1))
            (asSet (bit C ∘ (guestCode (toOrdinalSlots hs)).2)) = ⊤ := by
  obtain ⟨ht,L,hL⟩ := stage_decoder second_regular.1 (prepared ch G hg) hd hc
  exact ⟨(stage_from_graph ch G hg hd hc).1,⟨L,hL⟩,
    ground_host_of_decoder second_regular.1 (ch_power ch) ht ⊤ bot_lt_top L hL.ge⟩
end IU1639

#check @IU1639.from_binary_lists
#check @IU1639.from_ground_graph
#print axioms IU1639.from_binary_lists
#print axioms IU1639.from_ground_graph
#print axioms IU1639.bounded_decoders

#check @IU1639.cohen_step
#check @IU1639.add_decoders
#check @IU1639.add_section_lower
#check @IU1639.all_varieties
#print axioms IU1639.cohen_step
#print axioms IU1639.add_decoders
#print axioms IU1639.add_section_lower
#print axioms IU1639.all_varieties
#check @IU1639.eventually_ground_hosts
#print axioms IU1639.eventually_ground_hosts
