import IU743SingleRowPairs
import IU743PrimeSmoothReadback

/-! One fixed comparison supplies the two fixed-class statements. We
section its Borel witness separately for measure and category. The
original local producers then operate on each common intersection. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

noncomputable section

def fixedClassAt {Y : Type*} (R : Y → Y → Prop) (u : Cantor → Y)
    (l : Filter Cantor) : Prop :=
  ∃ z : Cantor, MeasurableSet {x | R (u x) (u z)} ∧ {x | R (u x) (u z)} ∈ l

def bothFixedClasses {Y : Type*} (R : Y → Y → Prop) (u : Cantor → Y) : Prop :=
  fixedClassAt R u (ae JPCube.fairHaar) ∧ fixedClassAt R u (residual Cantor)

variable {I J : BitIdeal ℕ} {ι : Type*} {Y : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
  (f : Observation Y H (primeControlRelation I J))

/-- Both exact bounded-rank pair events for each original observation. -/
theorem native_prime_bounded_pairs (hI : I.ContainsFinite) (hJ : J.ContainsFinite)
    (i : ι) (g : Y i → StructureTape) (mg : Measurable g)
    (red : ∀ x y, (H i).r x y ↔ structureIso (g x) (g y)) (a : CountableRank) :
    StructureRankZeroPair (g ∘ f.eval i) a ∈ ae fairPair ∧
    StructureRankZeroPair (g ∘ f.eval i) a ∈ residual CantorPair := by
  let u : Observation (fun _ : Unit => Y i) (fun _ => H i) (primeControlRelation I J) :=
    ⟨fun _ => f.eval i,fun _ => f.b i,fun _ => f.respects i⟩
  obtain ⟨hs,hr⟩ := native_prime_single_row_inputs u (fun _ => g) (fun _ => red) hI hJ ()
  exact single_row_bounded_pair_agreement (mg.comp (f.b i)) hs hr a

/-- A native structure control uses one countable depth for both
readings, and Scott Borelness for the actual target classes. -/
theorem native_prime_both_classes (hI : I.ContainsFinite) (hJ : J.ContainsFinite)
    (i : ι) (g : Y i → StructureTape) (mg : Measurable g)
    (red : ∀ x y, (H i).r x y ↔ structureIso (g x) (g y)) :
    bothFixedClasses (H i).r (f.eval i) := by
  let u : Observation (fun _ : Unit => Y i) (fun _ => H i) (primeControlRelation I J) :=
    ⟨fun _ => f.eval i,fun _ => f.b i,fun _ => f.respects i⟩
  obtain ⟨hs,hr⟩ := native_prime_single_row_inputs u (fun _ => g) (fun _ => red) hI hJ ()
  obtain ⟨a,S,mS,hμ,hc,_,hi⟩ := single_row_one_fixed_comparison (mg.comp (f.b i)) hs hr
  have borel (z : Cantor) : MeasurableSet {x | (H i).r (f.eval i x) (f.eval i z)} :=
    (structureClass_borel_from_native_classification mg red (f.eval i z)).preimage (f.b i)
  have read (z x : Cantor) (h : (z,x) ∈ S) : (H i).r (f.eval i x) (f.eval i z) :=
    (H i).symm ((red _ _).mpr (hi (z,x) h))
  constructor
  · obtain ⟨z,hz⟩ := ((Measure.ae_prod_iff_ae_ae mS).mp hμ).exists
    exact ⟨z,borel z,hz.mono (read z)⟩
  · obtain ⟨z,hz⟩ := (dense_of_mem_residual ((comeager_pair_iff_sections mS).mp hc)).nonempty
    exact ⟨z,borel z,mem_of_superset hz (fun x hx => read z x hx)⟩

variable [Countable ι]
  (E : ι → PrintedUniformExperiment Cantor (primeControlRelation I J))
  (c : FibreControls Y H (primeControlRelation I J) f (fun i => (E i).toLocal))

private theorem typical_control_intersection (l : Filter Cantor) [CountableInterFilter l]
    (h : ∀ i, fixedClassAt (H i).r (f.eval i) l) :
    ∃ z, MeasurableSet (nativeControlIntersection f z) ∧ nativeControlIntersection f z ∈ l := by
  choose z m hz using h
  refine ⟨z,?_,eventually_countable_forall.mpr hz⟩
  have eq : nativeControlIntersection f z =
      ⋂ i, {x | (H i).r (f.eval i x) (f.eval i (z i))} := by
    ext x
    simp only [nativeControlIntersection, mem_ofPred_eq, mem_iInter]
  rw [eq]
  exact MeasurableSet.iInter m

include c

theorem prime_both_laws_of_fixed_classes (hJ : J.ContainsFinite)
    (h : ∀ i, bothFixedClasses (H i).r (f.eval i)) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) := by
  constructor
  · obtain ⟨z,m,hz⟩ := typical_control_intersection f _ (fun i => (h i).1)
    obtain ⟨S,mS,hS,_,p,e⟩ := prime_smooth_Haar_laws_on_control_intersection f E c hJ z m hz
    exact ⟨S,mS,hS,p,e⟩
  · obtain ⟨z,m,hz⟩ := typical_control_intersection f _ (fun i => (h i).2)
    obtain ⟨S,mS,hS,_,p,e⟩ := prime_smooth_category_laws_on_control_intersection f E c hJ z m hz
    exact ⟨S,mS,hS,p,e⟩

theorem prime_both_laws_of_native_classification (hI : I.ContainsFinite) (hJ : J.ContainsFinite)
    (g : ∀ i, Y i → StructureTape) (mg : ∀ i, Measurable (g i))
    (red : ∀ i x y, (H i).r x y ↔ structureIso (g i x) (g i y)) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) :=
  prime_both_laws_of_fixed_classes f E c hJ fun i =>
    native_prime_both_classes f hI hJ i (g i) (mg i) (red i)

end

#print axioms native_prime_bounded_pairs
#print axioms native_prime_both_classes
#print axioms prime_both_laws_of_fixed_classes
#print axioms prime_both_laws_of_native_classification
end InvariantsUniversality.PrimeExtension
