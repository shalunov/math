import IU13B1Guards

/-! Polarity, old-input guards, and the two Borel column corrections.
All predicates here are ambient descriptive-set lemmas. -/
namespace IU13B.Guards
open Set IU13B.Projective InvariantsUniversality.BorelWadge
open scoped Classical

variable {X : Type} [MeasurableSpace X] {L : Set X} {first : X → Stream}
  {b : X → C} {U : Set (C × C)}

theorem both_borel (l : MeasurableSet L) (r : Measurable first) (m : Measurable b)
    (u : MeasurableSet U) : MeasurableSet (ask L first b U) ∧
    MeasurableSet (ask L first b Uᶜ) ∧ MeasurableSet (guarded L first b U) ∧
    MeasurableSet (guarded L first b Uᶜ) :=
  ⟨(test_borel l r m u).1,(test_borel l r m u.compl).1,
    (test_borel l r m u).2,(test_borel l r m u.compl).2⟩

omit [MeasurableSpace X] in
theorem same_test {S : Stock} {G : Set R} (f : S.Meets G)
    {t : X} {x y : C} (r : first t = f.stream) (hx : S.Old x) :
    (t,x,y) ∈ guarded L first b U ↔ (t,x,y) ∈ ask L first b U := by
  obtain ⟨j,hj,_⟩ := f.cover hx
  constructor
  · exact fun z => z.1
  · intro z
    refine ⟨z,?_,j,?_⟩
    · change safe (first t)
      rw [r]
      exact f.fixed
    · change x ∈ K (first t) j
      rw [r]
      exact hj

def corrected (S : Set C) (D V : Set Square) :=
  ((Prod.fst ⁻¹' S)ᶜ ∩ V) ∪ (Prod.fst ⁻¹' S ∩ D)

theorem correction_borel {S : Set C} (c : S.Countable) {D : Set Square}
    (m : ∀ x, MeasurableSet {y | (x,y) ∈ D}) : MeasurableSet (Prod.fst ⁻¹' S ∩ D) := by
  have eq : Prod.fst ⁻¹' S ∩ D = ⋃ x ∈ S, ({x} : Set C) ×ˢ {y | (x,y) ∈ D} := by
    ext p
    constructor
    · rintro ⟨h,k⟩
      exact mem_iUnion.mpr ⟨p.1,mem_iUnion.mpr ⟨h,rfl,k⟩⟩
    · intro h
      obtain ⟨x,k⟩ := mem_iUnion.mp h
      obtain ⟨s,t,u⟩ := mem_iUnion.mp k
      change p.1 = x at t
      subst x
      exact ⟨s,u⟩
  rw [eq]
  exact MeasurableSet.biUnion c fun x _ => (measurableSet_singleton _).prod (m x)

theorem corrected_sigma {S : Set C} (c : S.Countable) {D V : Set Square}
    (m : ∀ x, MeasurableSet {y | (x,y) ∈ D}) (v : Sigma2 V) :
    Sigma2 (corrected S D V) :=
  ((borel_sigma (measurable_fst c.measurableSet).compl).inter v).union
    (borel_sigma (correction_borel c m))

theorem corrected_exact {S : Set C} {D V : Set Square}
    (t : ∀ x, x ∉ S → ∀ y, ((x,y) ∈ D ↔ (x,y) ∈ V)) :
    corrected S D V = D := by
  ext p
  change (p.1 ∉ S ∧ p ∈ V ∨ p.1 ∈ S ∧ p ∈ D) ↔ p ∈ D
  by_cases a : p.1 ∈ S
  · simp [a]
  · exact (or_iff_left (fun h => a h.1)).trans
      ((and_iff_right a).trans (t _ a _).symm)

end IU13B.Guards
