import Numbers1639
import Prepared1639
import Counterexamples1639

/-! The calculation inside a universe with the specified cardinal arithmetic,
interval ladder and binary square spectrum. The hypotheses concern only
cardinals, ordinals and tables. No group family is assumed. The existence
of such a forcing extension is a separate step. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u

def value (E : Equations) : Cardinal.{u} := by
  classical
  exact if AbelianLaw.{u} E then 1 else if GroupLaw.{u} E then ℵ_ 3 else ℵ_ 4

theorem rows (hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    (hu : ArrayNumber 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{u} = ℵ_ 3) :
    (ℵ_ 2 : Cardinal.{u}) < 2 ^ ℵ₀ ∧
    ∀ E : Equations,
      (AbelianLaw.{u} E → SharpAt (ℵ_ 2 : Cardinal.{u}) E 1) ∧
      (GroupLaw.{u} E → ¬ AbelianLaw.{u} E → SharpAt (ℵ_ 2 : Cardinal.{u}) E (ℵ_ 3)) ∧
      (¬ GroupLaw.{u} E → SharpAt (ℵ_ 2 : Cardinal.{u}) E (ℵ_ 4)) := by
  have hb : HypothesisB (ℵ_ 2 : Cardinal.{u}) ℵ₁ :=
    ⟨aleph0_lt_aleph_one.le, first_lt_second, second_lt_fourth.trans_eq hp.symm, ⟨L⟩⟩
  refine ⟨second_lt_third.trans_eq hc.symm,fun E => ⟨first_bound second_regular.1,?_,?_⟩⟩
  · rw [← succ_two] at hc hu ⊢
    exact middle_bound second_regular.1 hc hu
  · intro hn
    rw [← hp]
    exact last_bound second_regular (aleph0_lt_aleph_one.trans first_lt_second) hb
      (hq.trans hp.symm) hn

/-- One fixed set of hypotheses for the whole class of equation sets, with
attainment, both minima, and the obstruction against a smaller family. -/
theorem all_varieties (hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    (hu : ArrayNumber 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{u} = ℵ_ 3) :
    ∀ E : Equations, SharpAt (ℵ_ 2 : Cardinal.{u}) E (value E) ∧
      joint true (ℵ_ 2 : Cardinal.{u}) E = value E ∧
      joint false (ℵ_ 2 : Cardinal.{u}) E = value E := by
  intro E
  obtain ⟨ha,hm,hn⟩ := (rows hc hp hq L hu).2 E
  suffices h : SharpAt (ℵ_ 2 : Cardinal.{u}) E (value E) from ⟨h,h.numbers⟩
  unfold value
  split
  · exact ha ‹_›
  split
  · exact hm ‹_› ‹_›
  · exact hn ‹_›

end IU1639
