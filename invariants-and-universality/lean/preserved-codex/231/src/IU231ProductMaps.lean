import IU231Masks
import Mathlib.Probability.ProductMeasure

/-! The three independent inputs are written ((x,y),z). Taking
a = ∅ in leftPair gives the read (x,z). -/
open Set Function Filter Topology MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Resampling
noncomputable section
variable {X : ℕ → Type*}

abbrev Bank (X : ℕ → Type*) := ∀ i, X i
abbrev Pair (X : ℕ → Type*) := Bank X × Bank X
abbrev Triple (X : ℕ → Type*) := Pair X × Bank X

def leftPair (a : Set ℕ) (t : Triple X) : Pair X := (splice a t.1.1 t.1.2,t.2)
def rightPair (b : Set ℕ) (t : Triple X) : Pair X := (t.1.1,splice b t.1.2 t.2)

section Top
variable [∀ i, TopologicalSpace (X i)]

theorem openOnto_splice (a : Set ℕ) :
    IsOpenQuotientMap (fun p : Pair X => splice a p.1 p.2) :=
  ⟨surjective_splice a, continuous_splice a, isOpenMap_splice a⟩

theorem openOnto_leftPair (a : Set ℕ) : IsOpenQuotientMap (leftPair (X := X) a) :=
  (openOnto_splice a).prodMap IsOpenQuotientMap.id

theorem openOnto_rightPair (b : Set ℕ) : IsOpenQuotientMap (rightPair (X := X) b) :=
  (IsOpenQuotientMap.id.prodMap (openOnto_splice b)).comp
    (Homeomorph.prodAssoc (Bank X) (Bank X) (Bank X)).isOpenQuotientMap

end Top

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_splice (a : Set ℕ) :
    Measurable (fun p : Pair X => splice a p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ∈ a <;> simp only [splice,h,ite_true,ite_false] <;> fun_prop

/-- A finite cylinder splits into the product of its off-mask and
on-mask restrictions. No assumption on the probabilities of their sides. -/
theorem splice_cylinder (a : Set ℕ) (s : Finset ℕ) (D : ∀ i, Set (X i)) :
    (fun p : Pair X => splice a p.1 p.2) ⁻¹' (s : Set ℕ).pi D =
      ((s.filter (· ∉ a) : Finset ℕ) : Set ℕ).pi D ×ˢ
      ((s.filter (· ∈ a) : Finset ℕ) : Set ℕ).pi D := by
  ext p
  simp only [mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_filter]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa only [splice,ite_eq_right hi.2] using h i hi.1,
      fun i hi => by simpa only [splice,ite_eq_left hi.2] using h i hi.1⟩
  · rintro ⟨h,k⟩ i hi
    by_cases ha : i ∈ a
    · simpa only [splice,ite_eq_left ha] using k i ⟨hi,ha⟩
    · simpa only [splice,ite_eq_right ha] using h i ⟨hi,ha⟩

theorem preserving_splice (a : Set ℕ) :
    MeasurePreserving (fun p : Pair X => splice a p.1 p.2)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  refine ⟨measurable_splice a,Measure.eq_infinitePi μ ?_⟩
  intro s D mD
  rw [Measure.map_apply (measurable_splice a) (MeasurableSet.pi s.countable_toSet
    (fun i _ => mD i)),splice_cylinder, Measure.prod_prod,
    Measure.infinitePi_pi μ (fun i _ => mD i), Measure.infinitePi_pi μ (fun i _ => mD i),
    mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun i => i ∈ a) (fun i => μ i (D i))

abbrev pairLaw := (Measure.infinitePi μ).prod (Measure.infinitePi μ)
abbrev tripleLaw := (pairLaw μ).prod (Measure.infinitePi μ)

theorem preserving_leftPair (a : Set ℕ) :
    MeasurePreserving (leftPair a) (tripleLaw μ) (pairLaw μ) := by
  let u := fun p : Pair X => splice a p.1 p.2
  change MeasurePreserving (Prod.map u (id : Bank X → Bank X)) _ _
  refine ⟨(measurable_splice a).prodMap measurable_id,?_⟩
  rw [tripleLaw,← Measure.map_prod_map _ _ (measurable_splice a) measurable_id,
    Measure.map_id,(preserving_splice μ a).map_eq]

theorem preserving_rightPair (b : Set ℕ) :
    MeasurePreserving (rightPair b) (tripleLaw μ) (pairLaw μ) := by
  let m := Measure.infinitePi μ
  let u := fun p : Pair X => splice b p.1 p.2
  have p : MeasurePreserving (Prod.map (id : Bank X → Bank X) u) (m.prod (m.prod m)) (m.prod m) := by
    refine ⟨measurable_id.prodMap (measurable_splice b),?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_splice b),
       Measure.map_id,(preserving_splice μ b).map_eq]
  exact p.comp (measurePreserving_prodAssoc m m m)

end
#print axioms openOnto_splice
#print axioms openOnto_leftPair
#print axioms openOnto_rightPair
#print axioms splice_cylinder
#print axioms preserving_splice
#print axioms preserving_leftPair
#print axioms preserving_rightPair
end InvariantsUniversality.Resampling
