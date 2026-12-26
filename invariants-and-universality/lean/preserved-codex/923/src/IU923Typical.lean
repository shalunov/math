import IU923Basis
import IU923Exchange
import IU923CatQuant
import IU923Dichotomy
import IU923Large
import IU923Mass
import IU923UnaryCode
import IU923Cantor
import IU923Transport

/-! Effective typicality predicates and their basis arguments.
The compact case uses only the Baire-space basis theorem of §9.2.1.
A separate exchange argument supplies the needed category assertion. -/

namespace IU923
open Set Filter MeasureTheory
open InvariantsUniversality.RowPermutation

def ByCategory (P : W → Set B) : Set B := {y | ¬ IsMeagre {x | y ∈ P x}}
def ByMeasure (P : W → Set B) : Set B := {y | 0 < μ {x | y ∈ P x}}

variable {P : W → Set B}

theorem horizontal_measurable (h : light cp (fun p => p.2 ∈ P p.1)) (y : B) :
    MeasurableSet {x | y ∈ P x} :=
  (field_measurable h).preimage (f := fun x : W => (x,y)) (by fun_prop)

theorem horizontal_invariant (hi : ∀ x z, F x z → P x = P z) (y : B) :
    ∀ x z, F x z → (x ∈ {x | y ∈ P x} ↔ z ∈ {x | y ∈ P x}) := by
  intro x z h
  change y ∈ P x ↔ y ∈ P z
  rw [hi x z h]

theorem light_by_category (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) :
    light id (fun y => y ∈ ByCategory P) := by
  refine ⟨proj_nonmeagre h.1, (proj_nonmeagre (P := fun x => (P x)ᶜ) h.2).congr ?_⟩
  intro y
  exact not_congr (category_dichotomy (horizontal_measurable h y)
    (horizontal_invariant hi y)).symm

theorem light_by_measure (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) :
    light id (fun y => y ∈ ByMeasure P) := by
  refine ⟨proj_positive h.1, (proj_positive (P := fun x => (P x)ᶜ) h.2).congr ?_⟩
  intro y
  rw [pos_iff_ne_zero]
  exact not_congr (measure_dichotomy (horizontal_measurable h y)
    (horizontal_invariant hi y)).symm

theorem category_basis {A : Set B} (h : light id (fun y => y ∈ A))
    (hn : ¬IsMeagre A) : ∃ y ∈ A, hyp y := by
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := cantor_basis (light_encodeB h) (Or.inl (nonmeagre_encodeB hn))
  exact ⟨y,hy,hyp_of_encodeB he⟩

theorem typical_category (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) (hc : ∀ x, ¬ IsMeagre (P x)) :
    ∃ y ∈ ByCategory P, hyp y :=
  category_basis (light_by_category h hi) (large_category (field_measurable h) hc)

theorem typical_section (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) (hk : ∀ x, IsSigmaCompact (P x)) :
    ∃ z, ByCategory P = P z := by
  have hp := residual_sections (Exchange.typical_equal h hi hk)
  obtain ⟨z,hz⟩ := (dense_of_mem_residual hp).nonempty
  refine ⟨z, ?_⟩
  ext y
  change (¬ IsMeagre {x | y ∈ P x}) ↔ y ∈ P z
  constructor
  · intro hn
    by_contra hy
    apply hn
    filter_upwards [hz] with x hx
    change P z = P x at hx
    change y ∉ P x
    rwa [← hx]
  · intro hy
    apply not_isMeagre_of_mem_residual
    filter_upwards [hz] with x hx
    change P z = P x at hx
    rwa [← hx]

theorem typical_sigma (h : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z)
    (hk : ∀ x, (P x).Nonempty ∧ IsSigmaCompact (P x)) :
    ∃ y ∈ ByCategory P, hyp y := by
  obtain ⟨z,hz⟩ := typical_section h hi (fun x => (hk x).2)
  exact sigma_basis (light_by_category h hi)
    (by rw [hz]; exact (hk z).2) (by rw [hz]; exact (hk z).1)

end IU923
