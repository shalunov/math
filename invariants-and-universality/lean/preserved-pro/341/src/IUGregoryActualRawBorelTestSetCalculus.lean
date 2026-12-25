import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open Set Function MeasureTheory
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

abbrev RawBorelTest {Z : Type u} [MeasurableSpace Z] (P : Z→Prop) :=
  MeasurableSet {z | P z}

namespace RawBorelTest

variable {Z : Type u} [MeasurableSpace Z] {P Q : Z→Prop}

theorem of_pointwise {B : Z→Prop} (h : RawBorelTest P) (e : ∀ z,P z↔B z) : RawBorelTest B := by
  change MeasurableSet {z | B z}
  have eq : {z | P z}={z | B z} := Set.ext e
  rw [←eq]
  exact h

theorem conjunction (p : RawBorelTest P) (q : RawBorelTest Q) : RawBorelTest (fun z=>P z ∧ Q z) := p.inter q

theorem disjunction (p : RawBorelTest P) (q : RawBorelTest Q) : RawBorelTest (fun z=>P z ∨ Q z) := p.union q

theorem negate (p : RawBorelTest P) : RawBorelTest (fun z=>¬P z) := p.compl

theorem impliesTest (p : RawBorelTest P) (q : RawBorelTest Q) : RawBorelTest (fun z=>P z→Q z) :=
  (disjunction (negate p) q).of_pointwise (fun z=>by
    constructor
    · rintro (no|yes) hp
      · exact False.elim (no hp)
      · exact yes
    · intro h
      by_cases yes : P z
      · exact Or.inr (h yes)
      · exact Or.inl yes)

theorem iffTest (p : RawBorelTest P) (q : RawBorelTest Q) : RawBorelTest (fun z=>P z↔Q z) :=
  (conjunction (impliesTest p q) (impliesTest q p)).of_pointwise
    (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)

theorem constTest (p : Prop) : RawBorelTest (fun _ : Z=>p) := by
  by_cases h : p <;> simp [RawBorelTest,h]

theorem allTest {I : Type v} [Countable I] {P : I→Z→Prop}
    (h : ∀ i,RawBorelTest (P i)) : RawBorelTest (fun z=>∀ i,P i z) := by
  have e : {z | ∀ i,P i z}=⋂ i,{z | P i z} := by ext z; simp
  change MeasurableSet {z | ∀ i,P i z}
  rw [e]
  exact MeasurableSet.iInter h

theorem existsTest {I : Type v} [Countable I] {P : I→Z→Prop}
    (h : ∀ i,RawBorelTest (P i)) : RawBorelTest (fun z=>∃ i,P i z) := by
  have e : {z | ∃ i,P i z}=⋃ i,{z | P i z} := by ext z; simp
  change MeasurableSet {z | ∃ i,P i z}
  rw [e]
  exact MeasurableSet.iUnion h

theorem numericEq (a b : Z→ℕ) (ha : Measurable a) (hb : Measurable b) :
    RawBorelTest (fun z=>a z=b z) := by
  apply of_pointwise (P:=fun z=>∃ i : ℕ,a z=i ∧ b z=i)
  · exact existsTest (fun i=>((measurableSet_singleton i).preimage ha).inter
      ((measurableSet_singleton i).preimage hb))
  · exact fun _=>⟨fun ⟨_,h₁,h₂⟩=>h₁.trans h₂.symm,fun h=>⟨_,h,rfl⟩⟩

end RawBorelTest

end InvariantsUniversality.GregoryFragment
