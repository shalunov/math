import IUPrintedDiffuse743HaarThreshold
import IUPrintedDiffuse743PrimeCategoryLaws
import IU743OriginalDiffuseMarginals

/-! Entry point for both parts of Corollary 7.4.3.
The analytic-target necessity and both Haar iff statements are imported
unchanged. Here the prime extension at the rank chosen for Bα is applied
to the default-extended optimizer tuple itself, as in bridge.tex 576–583. -/

open Set Function Filter MeasureTheory Ordinal Topology
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension

noncomputable section

universe u v w

/-- Corollary 7.4.3 on the original Dα, with the tuple of feasible
laws and the pointwise optimum expanded. The two tuples and two
sets are quantified separately. -/
theorem printed_two_diffuse_marginals_prime_7_4_3
    (a : CountableRank) {ι : Type w} [Countable ι]
    {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
    (f : Observation Y H (originalStage a).control)
    (E : ι → PrintedUniformExperiment Cantor (originalStage a).control)
    (c : FibreControls Y H (originalStage a).control f (fun i => (E i).toLocal))
    (h : ∀ i, originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank)
      a (H i)) :
    (∃ S : Set Cantor, MeasurableSet S ∧ S ∈ ae JPCube.fairHaar ∧
      (∃ p : ∀ i, Measure (E i).toLocal.Space, (∀ i, p i ∈ (E i).toLocal.Q) ∧
        ∀ i x, x ∈ S → p i (JointSection (E i).toLocal.S x) =
          ⨆ q : (E i).toLocal.Q, q.val (JointSection (E i).toLocal.S x)) ∧
      ∃ e : Cantor → Cantor, Continuous e ∧ Injective e ∧ range e ⊆ S ∧
        (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
        ∀ x y, (originalStage a).control.r (e x) (e y) ↔ (originalStage a).control.r x y) ∧
    (∃ T : Set Cantor, MeasurableSet T ∧ T ∈ residual Cantor ∧
      ∃ p : ∀ i, Measure (E i).toLocal.Space, (∀ i, p i ∈ (E i).toLocal.Q) ∧
        ∀ i x, x ∈ T → p i (JointSection (E i).toLocal.S x) =
          ⨆ q : (E i).toLocal.Q, q.val (JointSection (E i).toLocal.S x)) := by
  let L := Classical.choice exists_primeEquivalenceCodeBank
  let s := originalStage a
  have hs : 1 ≤ s.rank.val :=
    (show 1 ≤ (nextCountableRank a).val from
      by simp [nextCountableRank]).trans
      (actualPrimeStage_spec L a).1
  have hc (i : ι) := original_stage_both_classes L a f i (h i)
  have mb (z : ι → Cantor) (m : ∀ i, MeasurableSet {x | (H i).r (f.eval i x) (f.eval i (z i))}) :
      MeasurableSet (nativeControlIntersection f z) := by
    have e : nativeControlIntersection f z =
        ⋂ i, {x | (H i).r (f.eval i x) (f.eval i (z i))} := by
      ext x
      simp only [nativeControlIntersection, mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter m
  constructor
  · choose z m hz using fun i => (hc i).1
    obtain ⟨code,mc,inv,_,best⟩ := prime_local_smooth_optimizer f E c z (mb z m)
    have rank : PrimePi s.rank.val {p : Cantor × Cantor | p.1 = p.2} :=
      PrimePi.mono (PrimePi.rankOne.mpr (isClosed_eq continuous_fst continuous_snd)) hs
    obtain ⟨u,hu⟩ := primeCompose_Haar_constancy (F := @Eq Cantor)
      rank ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ mc s.outer inv
    let S := nativeControlIntersection f z ∩ {x | code x = u}
    have ms : MeasurableSet S := (mb z m).inter (measurableSet_eq_fun mc measurable_const)
    have hS : S ∈ ae JPCube.fairHaar := inter_mem (eventually_countable_forall.mpr hz) hu
    have full : ∀ᵐ x ∂JPCube.fairHaar, x ∈ S := hS
    obtain ⟨x,hx,hxu⟩ := full.exists
    refine ⟨S,ms,hS,?_,primeCompose_has_actual_column_copy s.I s.J ms (.inr ?_)⟩
    · change code x = u at hxu
      have optimal := best x hx
      rw [hxu] at optimal
      exact optimal
    · rw [measure_congr (show S =ᵐ[JPCube.fairHaar] univ from
        full.mono fun _ hx => propext (iff_of_true hx trivial)), measure_univ]
      exact zero_lt_one
  · choose z m hz using fun i => (hc i).2
    obtain ⟨T,mT,hT,_,opt⟩ := prime_category_laws_on_control_intersection f E c hs s.outer z
      (mb z m) (eventually_countable_forall.mpr hz)
    exact ⟨T,mT,hT,opt⟩

end

#check printed_two_diffuse_marginals_prime_7_4_3
#print axioms printed_two_diffuse_marginals_prime_7_4_3

end InvariantsUniversality.PrimeExtension
