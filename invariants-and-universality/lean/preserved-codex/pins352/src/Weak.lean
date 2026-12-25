import Growth
import GroundCount

open Set Filter Function Cardinal
open InvariantsUniversality.HomogeneousHost
namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] {F : Setoid X}

/-- Both colors exclude even an arbitrary Borel reduction with homogeneous
range. The range need not be Borel or invariant. -/
theorem no_homogeneous_copy (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (gap : uCard.{u,x} F < vCard.{u,x} F)
    (H : Set (ℕ → X)) (hom : HomogeneousOn (jump F).r (Comparable F) H) :
    ¬ ∃ f : (ℕ → X) → ℕ → X, Measurable f ∧ (∀ x, f x ∈ H) ∧
       ∀ p q, (jump F).r p q ↔ (jump F).r (f p) (f q) := by
  rintro ⟨f,mf,inside,red⟩
  have low := (u_min.{u,x} mF).1
  have bound : BoundOn (uCard.{u,x} F) F univ :=
    (supports_iff_host _ F mF).mp low.2
  have pulled : HomogeneousOn (jump F).r (fun a b => Comparable F (f a) (f b)) univ := by
    rcases hom with k | k
    · exact Or.inl fun a _ b _ n => k _ (inside a) _ (inside b) (mt (red a b).mpr n)
    · exact Or.inr fun a _ b _ n => k _ (inside a) _ (inside b) (mt (red a b).mpr n)
  have up := induced_upper F mF _ low.1 bound (jump F) f mf red univ MeasurableSet.univ pulled
  have support := (supports_iff_host _ _ (meas_jump F mF)).mpr up
  have le : uCard.{u,x} (jump F) ≤ uCard.{u,x} F :=
    (u_min (meas_jump F mF)).2 ⟨low.1,support⟩
  rw [(exact_growth mF (low.1.trans gap.le)).2.1] at le
  exact gap.not_ge le

theorem weak_failure (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (gap : uCard.{u,x} F < vCard.{u,x} F) :
    ¬ BorelHostArrow (jump F) (jump F) := by
  intro arrow
  obtain ⟨H,_,hom,copy⟩ := arrow (Comparable F) (meas_comparable F mF)
    (comparable_symm F) (fun _ _ _ _ => comparable_invariant F)
  exact no_homogeneous_copy mF gap H hom copy

theorem pinned_uncountable (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (pin : GroundOn.{u,x} F univ) (unc : Uncountable (Quotient F)) :
    ¬ BorelHostArrow (jump F) (jump F) := by
  have h := (countable_bound_iff_ground F mF MeasurableSet.univ).mpr pin
  have bound := (supports_iff_host _ F mF).mpr h
  have le : uCard.{u,x} F ≤ ℵ₀ := (u_min mF).2 ⟨le_rfl,bound⟩
  exact weak_failure mF (le.trans_lt (uncountable_virtual mF unc))

end Pins
#print axioms Pins.no_homogeneous_copy
#print axioms Pins.weak_failure
#print axioms Pins.pinned_uncountable
