import IUPrintedDiffuse743PrimeLocalLaws

/-! Category readback using the earlier prime category rank theorem.
The stage is the literal composed ideal. The outer-ideal hypothesis
is exactly the no-proper-extension property of the chosen rank. -/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable {I J : BitIdeal ℕ} {ι : Type*} [Countable ι] {Y : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
  (f : Observation Y H (primeControlRelation I J))
  (E : ι → PrintedUniformExperiment Cantor (primeControlRelation I J))
  (c : FibreControls Y H (primeControlRelation I J) f (fun i => (E i).toLocal))
  {a : Ordinal.{0}} (ha : 1 ≤ a)
  (hI : ∀ T : BitIdeal ℕ, T.Proper → I.sets ⊆ T.sets → ¬ PrimePi a T.codes)

include c ha hI

theorem prime_category_laws_on_control_intersection (z : ι → Cantor)
    (m : MeasurableSet (nativeControlIntersection f z))
    (h : nativeControlIntersection f z ∈ residual Cantor) :
    ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ residual Cantor ∧
      S ⊆ nativeControlIntersection f z ∧ primeFixedLawsOn E S := by
  obtain ⟨code,mc,inv,_,best⟩ := prime_local_smooth_optimizer f E c z m
  have rank : PrimePi a {p : Cantor × Cantor | p.1 = p.2} :=
    PrimePi.mono (PrimePi.rankOne.mpr (isClosed_eq continuous_fst continuous_snd)) ha
  obtain ⟨u,hu⟩ := primeCompose_category_constancy (F := @Eq Cantor)
    rank ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ mc hI inv
  let S := nativeControlIntersection f z ∩ {x | code x = u}
  have hs : S ∈ residual Cantor := inter_mem h hu
  obtain ⟨x,hx,hxu⟩ := (dense_of_mem_residual hs).nonempty
  refine ⟨S,m.inter (measurableSet_eq_fun mc measurable_const),hs,inter_subset_left,?_⟩
  change code x = u at hxu
  have b := best x hx
  rw [hxu] at b
  exact b

/-- Potential-rank observations, including a predecessor whenever the
stage reduction into its rank presentation is supplied. No constancy
statement is assumed for these observations or for the optimizer code. -/
theorem prime_category_fixed_laws_of_rank_reductions
    {U : ι → Type*} [∀ i, TopologicalSpace (U i)] [∀ i, SecondCountableTopology (U i)]
    [∀ i, MeasurableSpace (U i)] [∀ i, BorelSpace (U i)]
    (R : ∀ i, U i → U i → Prop) (eR : ∀ i, Equivalence (R i))
    (rank : ∀ i, PrimePi a {p : U i × U i | R i p.1 p.2})
    (g : ∀ i, Y i → U i) (mg : ∀ i, Measurable (g i))
    (red : ∀ i x y, (H i).r x y ↔ R i (g i x) (g i y)) :
    ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ residual Cantor ∧ primeFixedLawsOn E S := by
  have classAt (i : ι) : ∃ z : Cantor, {x | (H i).r (f.eval i x) (f.eval i z)} ∈
      residual Cantor := by
    obtain ⟨u,h⟩ := primeCompose_category_constancy (F := R i) (J := J) (rank i) (eR i)
      ((mg i).comp (f.b i)) hI (fun x y e => (red i _ _).mp (f.respects i x y e))
    obtain ⟨z,hz⟩ := (dense_of_mem_residual h).nonempty
    exact ⟨z,h.mono fun _ hx => (red i _ _).mpr ((eR i).trans hx ((eR i).symm hz))⟩
  choose z hz using classAt
  have m : MeasurableSet (nativeControlIntersection f z) := by
    have eq : nativeControlIntersection f z =
        ⋂ i, f.eval i ⁻¹' {y | (H i).r y (f.eval i (z i))} := by
      ext x
      simp only [nativeControlIntersection, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [eq]
    exact MeasurableSet.iInter fun i =>
      (class_borel_from_borel_graph_reduction (mg i) (rank i).measurableSet
        (red i) (f.eval i (z i))).preimage (f.b i)
  have h : nativeControlIntersection f z ∈ residual Cantor := eventually_countable_forall.mpr hz
  obtain ⟨S,mS,hS,_,p⟩ := prime_category_laws_on_control_intersection f E c ha hI z m h
  exact ⟨S,mS,hS,p⟩

theorem prime_category_fixed_laws_of_native_bounded_pairs
    (g : ∀ i, Y i → StructureTape) (mg : ∀ i, Measurable (g i))
    (classifies : ∀ i x y, (H i).r x y ↔ structureIso (g i x) (g i y))
    (hRank : ∀ i b, StructureRankZeroPair (g i ∘ f.eval i) b ∈ residual CantorPair) :
    ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ residual Cantor ∧ primeFixedLawsOn E S := by
  obtain ⟨z,m,h⟩ := nativeControlIntersection_category_of_bounded_pairs f g mg classifies hRank
  obtain ⟨S,mS,hS,_,p⟩ := prime_category_laws_on_control_intersection f E c ha hI z m h
  exact ⟨S,mS,hS,p⟩

end

#print axioms prime_category_laws_on_control_intersection
#print axioms prime_category_fixed_laws_of_rank_reductions
#print axioms prime_category_fixed_laws_of_native_bounded_pairs

end InvariantsUniversality.PrimeExtension
