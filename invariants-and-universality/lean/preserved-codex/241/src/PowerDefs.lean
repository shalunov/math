import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas

/-! §2.4.1. Relations and copies, with Borel structures supplied by the ambient spaces. -/
namespace InvariantsUniversality.ThirdPower
open Set Filter Topology
universe u v
variable {X : Type u} {Y : Type v}

def power (E : X → X → Prop) (x y : ℕ → X) : Prop := ∀ i, E (x i) (y i)

def Hom (P : X → X → Prop) (H : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ x y, P x y → H (f x) (f y)

def Red (P : X → X → Prop) (H : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ x y, P x y ↔ H (f x) (f y)

/-- The image of a single Borel self-reduction is sent into one class. -/
def Perp [MeasurableSpace X] [MeasurableSpace Y] (P : X → X → Prop) (H : Y → Y → Prop) : Prop :=
  ∀ f : X → Y, Measurable f → Hom P H f →
    ∃ r : X → X, Measurable r ∧ Red P P r ∧ ∀ x y, H (f (r x)) (f (r y))

/-- The printed continuous self-reduction hypothesis. -/
def Embeds [TopologicalSpace X] [MeasurableSpace X] (P : X → X → Prop) : Prop :=
  ∀ C : Set X, MeasurableSet C → C ∈ residual X →
    ∃ r : X → X, Continuous r ∧ Red P P r ∧ ∀ x, r x ∈ C

def cls [TopologicalSpace X] (E : X → X → Prop) (x : X) : Set X :=
  closure {z | E z x}

def SigmaThree [TopologicalSpace Y] (H : Y → Y → Prop) : Prop :=
  ∀ y, ∃ G : ℕ → Set Y, (∀ n, IsGδ (G n)) ∧ {z | H z y} = ⋃ n, G n

/-- Literal closed tail product, including the slot k. -/
abbrev Tail (C : ℕ → Set X) (k : ℕ) := (i : {n : ℕ // k ≤ n}) → ↥(C i)

def paste {C : ℕ → Set X} {k : ℕ} (a : ℕ → X) (v : Tail C k) (i : ℕ) : X :=
  if h : k ≤ i then (v ⟨i,h⟩).val else a i

theorem paste_initial {C : ℕ → Set X} {k i : ℕ} (a : ℕ → X) (v : Tail C k) (h : i < k) :
    paste a v i = a i := by
  simp only [paste, dite_eq_right (Nat.not_le.mpr h)]

theorem paste_tail {C : ℕ → Set X} {k i : ℕ} (a : ℕ → X) (v : Tail C k) (h : k ≤ i) :
    paste a v i = (v ⟨i,h⟩).val := by
  simp only [paste, dite_eq_left h]

theorem power_equivalence {E : X → X → Prop} (e : Equivalence E) : Equivalence (power E) :=
  ⟨fun _ _ => e.refl _, fun h i => e.symm (h i), fun h g i => e.trans (h i) (g i)⟩

theorem power_borel [MeasurableSpace X] {E : X → X → Prop}
    (m : MeasurableSet {p : X × X | E p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | power E p.1 p.2} := by
  simp only [power, ofPred_forall]
  exact MeasurableSet.iInter fun i => m.preimage
    (f := fun p : (ℕ → X) × (ℕ → X) => (p.1 i, p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Literal range formulation of directed relative primeness (L890–892). -/
theorem perp_iff_range [Nonempty X] [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → X → Prop} {H : Y → Y → Prop} (h : Equivalence H) :
    Perp P H ↔ ∀ f : X → Y, Measurable f → Hom P H f →
      ∃ r : X → X, Measurable r ∧ Red P P r ∧ ∃ y, f '' range r ⊆ {z | H z y} := by
  constructor
  · intro d f mf hf
    obtain ⟨r,mr,rr,same⟩ := d f mf hf
    obtain ⟨x⟩ : Nonempty X := inferInstance
    refine ⟨r,mr,rr,f (r x),?_⟩
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact same a x
  · intro d f mf hf
    obtain ⟨r,mr,rr,y,s⟩ := d f mf hf
    have hy (x : X) : H (f (r x)) y := s ⟨_, mem_range_self x, rfl⟩
    exact ⟨r,mr,rr,fun a b => h.trans (hy a) (h.symm (hy b))⟩

end InvariantsUniversality.ThirdPower
