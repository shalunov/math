import IU4102CanonicalLiftCorrect
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RankedRoster (w C i f : V) : Prop := graph f (el w) (row C i)

def rankedRosterF (w C i f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (w+3))
    (both (rowF (C+3) (i+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (f+1) 0)))

theorem rankedRosterS (s : Nat → V) (w C i f : Nat) :
    sat (rankedRosterF w C i f) s ↔ RankedRoster (s w) (s C) (s i) (s f) := by
  simp only [rankedRosterF,RankedRoster,graph,el,andS,sat,exS,rowS,pairS,totalS,push]

def typedStageProgram (p : F) : F := both (rankedRosterF 3 4 1 0) p

theorem typedStageRead (p : F) (s : Nat → V) (i R y : V) :
    FuncStep (typedStageProgram p) s i R y ↔
      RankedRoster (s 0) (s 1) i y ∧ FuncStep p s i R y := by
  simp only [FuncStep,typedStageProgram,andS,rankedRosterS,push]

/-- The actual earlier values are typed by the stage formula. Internal
functional recursion can therefore call a step proved on typed history,
without assuming that an external ordinal recursion belongs to the model. -/
theorem typedRosterRecursion (H : ZF V) {a : V} (ha : ord a) (p : F) (s : Nat → V)
    (step : ∀ i R, le i a → fam R (el i) →
      (∀ j y, val R j y → RankedRoster (s 0) (s 1) j y) →
      ∃ y, RankedRoster (s 0) (s 1) i y ∧ ∀ z, FuncStep p s i R z ↔ z = y) :
    ∃ G, RecGraph (typedStageProgram p) s a G ∧
      ∀ i g, val G i g → RankedRoster (s 0) (s 1) i g := by
  have tot : RecTotal (typedStageProgram p) s a := by
    intro i R ia hr
    obtain ⟨y,y',e⟩ := step i R ia hr.1 (by
      intro j z v
      obtain ⟨r,_,rz⟩ := hr.2 j z (typed hr.1 v).1 v
      exact ((typedStageRead p s j r z).mp rz).1)
    refine ⟨y,fun z => (typedStageRead p s i R z).trans ⟨?_,?_⟩⟩
    · exact fun h => (e z).mp h.2
    · intro z'
      subst z
      exact ⟨y',(e y).mpr rfl⟩
  obtain ⟨G,hG⟩ := internalFunctionalRecursion H ha tot a (.inr rfl)
  refine ⟨G,hG,?_⟩
  intro i g v
  obtain ⟨r,_,rg⟩ := hG.2 i g (typed hG.1 v).1 v
  exact ((typedStageRead p s i r g).mp rg).1

end IU4102.Native
