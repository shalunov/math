import IU743SmoothSingleRow
import IUPrintedDiffuse743PrimeLocalLaws

/-! The last step of the proof of Corollary 7.4.3 on the prime composition.
First restrict to the chosen control classes. The entire tuple of local
laws has a smooth code, so only finite bit invariance is needed at this
step. The two typical sets, and the laws on them, are chosen separately. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable {I J : BitIdeal ℕ}

/-- Finite differences touch finitely many columns in each row. -/
theorem primeCompose_of_finite_diff (hJ : J.ContainsFinite) {x y : Cantor}
    (h : (bitsDiff x y).Finite) : (primeCompose I J).Rel x y := by
  apply primeCompose_finite_per_row_preserves hJ
  intro n
  apply (h.image (fun i => (jpColumn i).2)).subset
  rintro m ⟨k,hk⟩
  exact ⟨tripleIndex n m k,hk,by simp⟩

def primeColumnCopyIn (I J : BitIdeal ℕ) (S : Set Cantor) : Prop :=
  ∃ e : Cantor → Cantor, Continuous e ∧ Injective e ∧ range e ⊆ S ∧
    (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
    (∀ x y, (primeCompose I J).Rel (e x) (e y) ↔ (primeCompose I J).Rel x y)

variable {ι : Type*} [Countable ι] {Y : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
  (f : Observation Y H (primeControlRelation I J))
  (E : ι → PrintedUniformExperiment Cantor (primeControlRelation I J))
  (c : FibreControls Y H (primeControlRelation I J) f (fun i => (E i).toLocal))
  (hJ : J.ContainsFinite)

/-- A single set for all experiments, with the copy in the very set
on which the original feasible laws attain the pointwise suprema. -/
def primeCommonFixedLaws (L : Filter Cantor) : Prop :=
  ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ L ∧ primeFixedLawsOn E S ∧ primeColumnCopyIn I J S

include c hJ

theorem prime_smooth_Haar_laws_on_control_intersection (z : ι → Cantor)
    (m : MeasurableSet (nativeControlIntersection f z))
    (h : nativeControlIntersection f z ∈ ae JPCube.fairHaar) :
    ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ ae JPCube.fairHaar ∧
      S ⊆ nativeControlIntersection f z ∧ primeFixedLawsOn E S ∧ primeColumnCopyIn I J S := by
  obtain ⟨code,mc,inv,_,best⟩ := prime_local_smooth_optimizer f E c z m
  obtain ⟨u,hu⟩ := (smooth_single_row_typical code mc
    (fun x y e => inv x y (primeCompose_of_finite_diff hJ e))).1
  let S := nativeControlIntersection f z ∩ {x | code x = u}
  have hs : S ∈ ae JPCube.fairHaar := inter_mem h hu
  have ms : MeasurableSet S := m.inter (measurableSet_eq_fun mc measurable_const)
  have hs' : ∀ᵐ x ∂JPCube.fairHaar, x ∈ S := hs
  obtain ⟨x,hx,hxu⟩ := hs'.exists
  refine ⟨S,ms,hs,inter_subset_left,?_,primeCompose_has_actual_column_copy I J ms (.inr ?_)⟩
  · change code x = u at hxu
    have b := best x hx
    rw [hxu] at b
    exact b
  · rw [measure_congr (show S =ᵐ[JPCube.fairHaar] univ from
      hs'.mono fun _ hx => propext (iff_of_true hx trivial)), measure_univ]
    exact zero_lt_one

theorem prime_smooth_category_laws_on_control_intersection (z : ι → Cantor)
    (m : MeasurableSet (nativeControlIntersection f z))
    (h : nativeControlIntersection f z ∈ residual Cantor) :
    ∃ S : Set Cantor, MeasurableSet S ∧ S ∈ residual Cantor ∧
      S ⊆ nativeControlIntersection f z ∧ primeFixedLawsOn E S ∧ primeColumnCopyIn I J S := by
  obtain ⟨code,mc,inv,_,best⟩ := prime_local_smooth_optimizer f E c z m
  obtain ⟨u,hu⟩ := (smooth_single_row_typical code mc
    (fun x y e => inv x y (primeCompose_of_finite_diff hJ e))).2
  let S := nativeControlIntersection f z ∩ {x | code x = u}
  have hs : S ∈ residual Cantor := inter_mem h hu
  have ms : MeasurableSet S := m.inter (measurableSet_eq_fun mc measurable_const)
  obtain ⟨x,hx,hxu⟩ := (dense_of_mem_residual hs).nonempty
  refine ⟨S,ms,hs,inter_subset_left,?_,primeCompose_has_actual_column_copy I J ms (.inl ?_)⟩
  · change code x = u at hxu
    have b := best x hx
    rw [hxu] at b
    exact b
  · intro hmeagre
    have hn : Sᶜ ∈ residual Cantor := hmeagre
    obtain ⟨y,hy,hny⟩ := (dense_of_mem_residual (inter_mem hs hn)).nonempty
    exact hny hy

section Native

variable (g : ∀ i, Y i → StructureTape) (mg : ∀ i, Measurable (g i))
  (classifies : ∀ i x y, (H i).r x y ↔ structureIso (g i x) (g i y))

include mg classifies

theorem prime_smooth_Haar_readback_of_native_bounded_pairs
    (hRank : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ ae fairPair) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) := by
  obtain ⟨z,m,h,_⟩ := nativeControlIntersection_Haar_of_bounded_pairs f g mg classifies hRank
  obtain ⟨S,mS,hS,_,p,e⟩ := prime_smooth_Haar_laws_on_control_intersection f E c hJ z m h
  exact ⟨S,mS,hS,p,e⟩

theorem prime_smooth_category_readback_of_native_bounded_pairs
    (hRank : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ residual CantorPair) :
    primeCommonFixedLaws E (residual Cantor) := by
  obtain ⟨z,m,h⟩ := nativeControlIntersection_category_of_bounded_pairs f g mg classifies hRank
  obtain ⟨S,mS,hS,_,p,e⟩ := prime_smooth_category_laws_on_control_intersection f E c hJ z m h
  exact ⟨S,mS,hS,p,e⟩

theorem prime_smooth_readback_of_native_bounded_pairs
    (hH : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ ae fairPair)
    (hC : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ residual CantorPair) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) :=
  ⟨prime_smooth_Haar_readback_of_native_bounded_pairs f E c hJ g mg classifies hH,
    prime_smooth_category_readback_of_native_bounded_pairs f E c hJ g mg classifies hC⟩

end Native

/-- For controls Borel reducible to equality, finite bit invariance gives
both typical classes directly, with no bounded pair agreement premise. -/
theorem prime_smooth_readback_of_equality_reductions
    (g : ∀ i, Y i → Cantor) (mg : ∀ i, Measurable (g i))
    (red : ∀ i x y, (H i).r x y ↔ g i x = g i y) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) := by
  have typ (i : ι) := smooth_single_row_typical (g i ∘ f.eval i) ((mg i).comp (f.b i))
    (fun x y e => (red i _ _).mp (f.respects i x y (primeCompose_of_finite_diff hJ e)))
  have borel (z : ι → Cantor) : MeasurableSet (nativeControlIntersection f z) := by
    have eq : nativeControlIntersection f z =
        ⋂ i, {x | g i (f.eval i x) = g i (f.eval i (z i))} := by
      ext x
      simp only [nativeControlIntersection, mem_ofPred_eq, mem_iInter, red]
    rw [eq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((mg i).comp (f.b i)) measurable_const
  constructor
  · have cls (i : ι) : ∃ z : Cantor, ∀ᵐ x ∂JPCube.fairHaar, (H i).r (f.eval i x) (f.eval i z) := by
      obtain ⟨u,hu⟩ := (typ i).1
      obtain ⟨z,hz⟩ := hu.exists
      exact ⟨z,hu.mono fun _ hx => (red i _ _).mpr (hx.trans hz.symm)⟩
    choose z hz using cls
    have h : nativeControlIntersection f z ∈ ae JPCube.fairHaar := eventually_countable_forall.mpr hz
    obtain ⟨S,mS,hS,_,p,e⟩ :=
      prime_smooth_Haar_laws_on_control_intersection f E c hJ z (borel z) h
    exact ⟨S,mS,hS,p,e⟩
  · have cls (i : ι) : ∃ z : Cantor, ∀ᶠ x in residual Cantor, (H i).r (f.eval i x) (f.eval i z) := by
      obtain ⟨u,hu⟩ := (typ i).2
      obtain ⟨z,hz⟩ := (dense_of_mem_residual hu).nonempty
      exact ⟨z,hu.mono fun _ hx => (red i _ _).mpr (hx.trans hz.symm)⟩
    choose z hz using cls
    have h : nativeControlIntersection f z ∈ residual Cantor := eventually_countable_forall.mpr hz
    obtain ⟨S,mS,hS,_,p,e⟩ :=
      prime_smooth_category_laws_on_control_intersection f E c hJ z (borel z) h
    exact ⟨S,mS,hS,p,e⟩

end

#print axioms primeCompose_of_finite_diff
#print axioms prime_smooth_Haar_laws_on_control_intersection
#print axioms prime_smooth_category_laws_on_control_intersection
#print axioms prime_smooth_Haar_readback_of_native_bounded_pairs
#print axioms prime_smooth_category_readback_of_native_bounded_pairs
#print axioms prime_smooth_readback_of_native_bounded_pairs
#print axioms prime_smooth_readback_of_equality_reductions

end InvariantsUniversality.PrimeExtension
