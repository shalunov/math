import IU11121Model
import SharpGroundRealization
set_option autoImplicit false
set_option warningAsError true
open IU16410
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

theorem sharp_ground_membership (M : Presentation O) (g : Generic O G)
    (a b : V.obj) :
    (extension M g).mem (check M g a) (check M g b) ↔ V.mem a b := by
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := ((extension_spec M g).1 _ _).mp h
    exact (extension_spec M g).2.1 eq ▸ hx
  · intro h
    exact ((extension_spec M g).1 _ _).mpr ⟨a,h,rfl⟩

theorem sharp_ground_pair (M : Presentation O) (g : Generic O G) (a b : V.obj) :
    check M g (V.pair a b) = (extension M g).pair (check M g a) (check M g b) := by
  apply (extension M g).laws.ext
  intro x
  refine ((extension_spec M g).1 _ _).trans ?_
  refine Iff.trans ?_ ((extension M g).laws.pair_spec
    (check M g a) (check M g b) x).symm
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨a,(V.laws.pair_spec _ _ _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨b,(V.laws.pair_spec _ _ _).mpr (Or.inr rfl),rfl⟩

/-- Verify an actual ground realization of the named schematic slice
against all internal subsets of the original genuine extension. -/
theorem sharp_original_ground_certificate (M : Presentation O) (g : Generic O G)
    {D R f U : V.obj}
    (points : ∀ i, V.mem i D → ∃ x, V.mem x U ∧ V.atPair f i x)
    (relations : ∀ i x k y, V.mem i D → V.mem x U → V.atPair f i x →
        V.mem k D → V.mem y U → V.atPair f k y → V.atPair R k i → V.mem y x) :
    (internalMinimalFormula 0 1).holds (extension M g).mem
      (push (check M g D) (fun _ => check M g R)) := by
  refine sharp_ground_evaluation_preserved (V := V) (E := extension M g)
    (check M g) (extension_spec M g).1 (sharp_ground_membership M g) ?_ points relations
  intro a b
  simp only [Sets.ordered, Sets.singleton, sharp_ground_pair M g]

end IU13B2.Dyadic.InternalTree.Loom
