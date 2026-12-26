import IU851Recovery
import IU851Pullback
import IU851Internal

/-! Reduction only. This module does not assert a missing-mass theorem. -/
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u

/-- The unresolved representation clause of the internal zero-one
criterion, stated on probability graphs. No test extremality is needed. -/
def ZeroOneClause (M : Model.{u}) : Prop :=
  AD M → ∀ Y q κ, Surjection M Y q → CountableFibres M Y q → BinaryLaw M Y κ →
    (LawCommutation M Y κ ↔ LawRepresentation M Y q κ)

/-- The internal ultrafilters and binary laws are inverse parametrizations.
This theorem isolates the open clause, without postulating it. -/
theorem representation_851_exact_reduction (M : Model.{u}) :
    Representation851 M ↔ ZeroOneClause M := by
  constructor
  · intro rep ad Y q κ onto small law
    have u := binary_ultra law
    have t := rep ad Y q (fullSets M Y κ) onto small u
    have transported := (laws_commute_iff u).symm.trans
      (t.trans (laws_represent_iff Y q (fullSets M Y κ)))
    rwa [recover_law law] at transported
  · intro criterion ad Y q W onto small u
    have law : BinaryLaw M Y (kappa M Y W) :=
      ⟨kappa_probability ad u,kappa_binary Y W⟩
    exact (laws_commute_iff u).trans
      ((criterion ad Y q _ onto small law).trans (laws_represent_iff Y q W).symm)

/-- The completed graph is itself internal and restricts to the very same
probability on Borel sets. Evaluating at q-preimages uses no lift of q. -/
theorem representation_graph_iff (M : Model.{u}) (Y q W : M.obj) :
    Represents M Y q W ↔
    ∃ μ g, BorelProb M μ ∧ CompletionGraph M μ g ∧
      (∀ B z, M.atPair μ B z ↔ Borel M B ∧ M.atPair g B z) ∧
      ∀ A, M.sub A Y → M.atPair g (pre M q A) (ind M W A) ∧
        read M g (pre M q A) = ind M W A := by
  constructor
  · rintro ⟨μ,m,h⟩
    obtain ⟨g,e⟩ := completion_exists m
    exact ⟨μ,g,m,e,e.restrict m,fun A a => ⟨(e.at_iff _ _).mpr (h A a),
      e.value m (h A a)⟩⟩
  · rintro ⟨μ,g,m,e,_,h⟩
    exact ⟨μ,m,fun A a => (e.at_iff _ _).mp (h A a).1⟩

theorem commutation_set_iff (M : Model.{u}) (Y W : M.obj) (h : Ultra M Y W) :
    Commutes M Y W ↔
    ∃ coin, Fair M coin ∧ ∀ H, Rel M Y H →
      ∃ G, M.mem G W ∧ ∀ y, M.mem y G ↔ M.mem y Y ∧
        AEEqual M coin (hit M Y W H) (col M H y) := by
  constructor
  · rintro ⟨coin,f,e⟩
    exact ⟨coin,f,fun H d => (often_sections f.1 h H).mp (e H d)⟩
  · rintro ⟨coin,f,e⟩
    exact ⟨coin,f,fun H d => (often_sections f.1 h H).mpr (e H d)⟩

end IU851
