import HostStructures
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Theorem 9.9.1. The public Scott diagrams index all relation symbols by
arity and number. The isomorphism classes are the actual structural labels. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott

theorem iso_refl (M : Diagram) : Isomorphic M M :=
  ⟨Equiv.refl _,fun t => by simp⟩

theorem iso_symm {M N : Diagram} (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun t => ?_⟩
  simpa [List.map_map, Function.comp_def] using (he (t.map e.symm)).symm

theorem iso_trans {M N P : Diagram} (h : Isomorphic M N) (k : Isomorphic N P) :
    Isomorphic M P := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f,fun t => by rw [he,hf,List.map_map]; rfl⟩

def CountableOrbitLaw (η : Measure Diagram) : Prop :=
  ∀ f : Diagram → Word → ℝ, (∀ u, Measurable fun M => f M u) →
    (∀ M N, Isomorphic M N → ∀ u, ∃ v, f M u = f N v) →
    ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ M ∂η, ∀ u, f M u ∈ S

def diagramSetoid : Setoid Diagram where
  r := Isomorphic
  iseqv := ⟨iso_refl,fun h => iso_symm h,fun h k => iso_trans h k⟩

abbrev IsoType := Quotient diagramSetoid

def typeOfDiagram (M : Diagram) : IsoType := Quotient.mk _ M

theorem same_type {M N : Diagram} :
    typeOfDiagram M = typeOfDiagram N ↔ Isomorphic M N :=
  Quotient.eq

variable {X Y : Type*}

def typeCell (A : X → Diagram) (c : IsoType) : Set X :=
  {x | typeOfDiagram (A x) = c}

def matchSet (A : X → Diagram) (B : Y → Diagram) : Set (X × Y) :=
  {p | Isomorphic (A p.1) (B p.2)}

def typeRect (A : X → Diagram) (B : Y → Diagram) (c : IsoType) : Set (X × Y) :=
  typeCell A c ×ˢ typeCell B c

variable [MeasurableSpace X] [MeasurableSpace Y]

def commonTypes (π : Measure (X × Y)) (A : X → Diagram) (B : Y → Diagram) : Set IsoType :=
  {c | 0 < π.fst (typeCell A c) ∧ 0 < π.snd (typeCell B c)}

def StructuralMatches (π : Measure (X × Y)) : Prop :=
  ∀ (A : X → Diagram) (B : Y → Diagram), Measurable A → Measurable B →
    π (matchSet A B) = ∑' c : commonTypes π A B, π (typeRect A B c.val)

end InvariantsUniversality.StructuralCollision
