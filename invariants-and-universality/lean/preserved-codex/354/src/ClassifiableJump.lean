import ClassifiableCodes
import ClassifiableGalvin
import HostJump

/-! Exact range semantics and both Borel directions on the original jump.
The one-coordinate tag in bitList can be read without an ordering or any
multiplicity information. -/
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory

def BireducesCantor {A : Type*} [MeasurableSpace A] (E : Setoid A) : Prop :=
  (∃ f : A → ℕ → Bool, Measurable f ∧ ∀ a b, E.r a b ↔ f a = f b) ∧
  (∃ g : (ℕ → Bool) → A, Measurable g ∧ ∀ x y, E.r (g x) (g y) ↔ x = y)

variable {X : Type*}

theorem jump_range_iff (F : Setoid X) (c : X → ℕ)
    (red : ∀ x y, F.r x y ↔ c x = c y) (a b : ℕ → X) :
    (hostJump F).r a b ↔ range (c ∘ a) = range (c ∘ b) := by
  have inc (u v : ℕ → X) :
      (∀ i, ∃ j, F.r (u i) (v j)) ↔ range (c ∘ u) ⊆ range (c ∘ v) := by
    constructor
    · rintro h _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := h i
      exact ⟨j,((red _ _).mp hj).symm⟩
    · intro h i
      obtain ⟨j,hj⟩ := h (mem_range_self i)
      exact ⟨j,(red _ _).mpr hj.symm⟩
  exact (and_congr (inc a b) (inc b a)).trans Subset.antisymm_iff.symm

theorem jump_reserved_bits (F : Setoid X) (c : X → ℕ) (r : ℕ → X) (sec : RightInverse r c)
    (red : ∀ x y, F.r x y ↔ c x = c y) (x y : ℕ → Bool) :
    (hostJump F).r (bitList r x) (bitList r y) ↔ x = y := by
  rw [jump_range_iff F c red]
  exact ⟨fun h => bitList_recovers c r sec x y h.subset,fun h => h ▸ rfl⟩

theorem classHits_range (c : X → ℕ) (r : ℕ → X) (sec : RightInverse r c) (z : ℕ → Bool) :
    z ∈ range (classHits c) ↔ ∃ i, z i = true := by
  classical
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨c (a 0),decide_eq_true (show ∃ j, c (a j) = c (a 0) from ⟨0,rfl⟩)⟩
  · intro pos
    obtain ⟨a,ha⟩ := (realized_class_ranges c r sec {i | z i = true}).mpr pos
    refine ⟨a,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [classHits,decide_eq_true_eq]
    exact Set.ext_iff.mp ha i

variable [MeasurableSpace X]

theorem jump_countable_bireduction (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    [Countable (Quotient F)] [Infinite (Quotient F)] :
    BireducesCantor (hostJump F) := by
  obtain ⟨c,r,mc,_,sec,red,_⟩ := class_index F mF
  exact ⟨⟨classHits c,classHits_measurable mc,fun a b =>
    (jump_range_iff F c red a b).trans (classHits_exact c a b).symm⟩,
    ⟨bitList r,bitList_measurable r,jump_reserved_bits F c r sec red⟩⟩

theorem countable_jump_base_arrow [StandardBorelSpace X] (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    [Countable (Quotient F)] [Infinite (Quotient F)] :
    BorelHostArrow (hostJump F) F := by
  obtain ⟨c,r,mc,_,sec,red,_⟩ := class_index F mF
  obtain ⟨g,mg,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℕ
  exact arrow_via_cantor _ _ (bitList r) (bitList_measurable r)
    (jump_reserved_bits F c r sec red) (g ∘ c) (mg.comp mc)
    (fun x y => (red x y).trans inj.eq_iff.symm)

#print axioms jump_range_iff
#print axioms jump_reserved_bits
#print axioms classHits_range
#print axioms jump_countable_bireduction
#print axioms countable_jump_base_arrow
end InvariantsUniversality.HomogeneousHost
