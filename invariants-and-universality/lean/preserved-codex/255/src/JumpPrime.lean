import JumpClass

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- Equality of sets of classes, separately at each coordinate.
Repetitions and the order of the enumeration play no role. -/
abbrev Lists (T : ℕ → Target) := ∀ n, ℕ → (T n).Y

def ProductJump (T : ℕ → Target) (u v : Lists T) : Prop :=
  ∀ n, (T n).represented (u n) = (T n).represented (v n)

def Prime (L : Type) [Countable L] : Prop :=
  ∀ (T : ℕ → Target) (f : CellBase L → Lists T), Measurable f →
    (∀ x y, sameP x y → ProductJump T (f x) (f y)) →
    ∃ r : CellBase L → CellBase L, Copy r ∧ Measurable r ∧
      (∀ x y, sameP (r x) (r y) ↔ sameP x y) ∧
      ∀ n, ∃ C : Set (Quotient (T n).E), C.Countable ∧
        ∀ x, (T n).represented (f (r x) n) = C

/-- The two containments use different parts of recurrent choice.
Every read is hit. Conversely an occurrence over the current class
returns to the actual list by the homomorphism property. -/
theorem prime {L : Type} [Countable L] (h : RecurrentChoice L (fun i => i+1)) :
    Prime L := by
  classical
  intro T f hf hom
  let G (n i : ℕ) := (T n).entry (fun x => f x n) ((measurable_pi_apply n).comp hf)
    (fun x y hxy => hom x y hxy n) i
  let F (k : ℕ) := G (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨r,hr,D,hD,ho⟩ := h F
  refine ⟨r,hr,hr.1.measurable,hr.same,fun n => ?_⟩
  have data (i : ℕ) : ∃ A : Finset (T n).Y,
      (∀ x, ∃ y ∈ A, (T n).E.r (f (r x) n i) y) ∧
      ∀ y ∈ A, ∀ x, ∃ z, sameP z x ∧ (T n).E.r (f (r z) n i) y := by
    have d (k : ℕ) : ∃ A : Finset (F k).Y,
        (∀ x, ∃ y ∈ A, (r x,y) ∈ (F k).R) ∧
        ∀ y ∈ A, ∀ x, ∃ z, sameP z x ∧ (r z,y) ∈ (F k).R :=
      ⟨D k,(hD k).2,ho k⟩
    have di := d (Nat.pair n i)
    have fg : F (Nat.pair n i) = G n i := by unfold F; rw [Nat.unpair_pair]
    rw [fg] at di
    exact di
  choose A hit occ using data
  let C := ⋃ i, Quotient.mk (T n).E '' (A i : Set (T n).Y)
  refine ⟨C,Set.countable_iUnion (fun i => (A i).countable_toSet.image _),fun x => ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hit i x
    exact mem_iUnion.2 ⟨i,⟨y,hy,(Quotient.sound hxy).symm⟩⟩
  · intro q hq
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.1 hq
    obtain ⟨z,hz,hzy⟩ := occ i y hy x
    rw [← hom (r z) (r x) ((hr.same z x).2 hz) n]
    exact ⟨i,Quotient.sound hzy⟩

end InvariantsUniversality.LeastSupports.IdealJumpPortable
