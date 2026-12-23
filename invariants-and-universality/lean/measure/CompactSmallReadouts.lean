
module
public import SmallFeatureMarginals
import all SmallFeatureMarginals
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import all MinimaxRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section CompactFeatureAlgebra
variable {S X V J : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace V] [T2Space V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

def compactFeatureMonomial (f : J→C(S,ℝ)) (w : List J) : C(S,ℝ) := (w.map f).prod

theorem compactFeatureMonomial_unit (f : J→C(S,ℝ)) (h : ∀ j x,0≤f j x ∧ f j x≤1)
    (w : List J) (x : S) : 0≤compactFeatureMonomial f w x ∧ compactFeatureMonomial f w x≤1 := by
  induction w with
  | nil => simp [compactFeatureMonomial]
  | cons j w hw =>
    change 0≤f j x*compactFeatureMonomial f w x ∧ f j x*compactFeatureMonomial f w x≤1
    exact ⟨mul_nonneg (h j x).1 hw.1,by nlinarith [mul_le_mul (h j x).2 hw.2 hw.1 (by norm_num : (0:ℝ)≤1)]⟩

@[expose] def narrowReadTestCLM (a : ActualNarrowRadonLaw S) : C(S,ℝ)→L[ℝ]ℝ := by
  let m : C(S,ℝ)→ₗ[ℝ]ℝ :=
    { toFun := fun f => ∫ x, f x ∂a.law
      map_add' := fun f g => by
        exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => by
        change (∫ x, c•f x ∂a.law)=c•(∫ x, f x ∂a.law)
        exact integral_smul c _ }
  refine m.mkContinuous (a.law.real univ) fun f => ?_
  have hVal : m f=∫ x, f x ∂a.law := by rfl
  rw [hVal]
  have hb : (‖∫ x, f x ∂a.law‖)≤∫ _ : S, ‖f‖ ∂a.law :=
    norm_integral_le_of_norm_le (integrable_const ‖f‖) (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  have hC : (∫ _ : S, ‖f‖ ∂a.law)=a.law.real univ*‖f‖ :=
    by simpa only [smul_eq_mul] using (integral_const (μ:=a.law) ‖f‖)
  exact hb.trans_eq hC

theorem narrowReadTestCLM_apply (a : ActualNarrowRadonLaw S) (f : C(S,ℝ)) :
    narrowReadTestCLM a f=actualNarrowRead a f := by
  simp only [narrowReadTestCLM,LinearMap.mkContinuous_apply]
  rfl

abbrev CompactFeatureUnit := Set.Icc (0:ℝ) 1
abbrev CompactFeatureRecord (X J : Type*) := X × (J→CompactFeatureUnit)

namespace CompactFeature
scoped instance (priority := 1100) compactFeatureRecordMeasurable (X J : Type*)
    [TopologicalSpace X] : MeasurableSpace (CompactFeatureRecord X J) := borel _
scoped instance compactFeatureRecordBorel (X J : Type*) [TopologicalSpace X] :
    BorelSpace (CompactFeatureRecord X J) := ⟨rfl⟩
end CompactFeature
open scoped CompactFeature

def compactFeatureMap (p : C(S,X)) (u : J→C(S,ℝ)) (hu : ∀ j x,0≤u j x ∧ u j x≤1) :
    C(S,CompactFeatureRecord X J) :=
  ⟨fun x => (p x,fun j => ⟨u j x,hu j x⟩),
    p.continuous.prodMk (continuous_pi fun j => (u j).continuous.subtype_mk _)⟩

def compactFeatureBase (g : C(X,ℝ)) : C(CompactFeatureRecord X J,ℝ) :=
  ⟨fun x => g x.1,g.continuous.comp continuous_fst⟩

def compactFeatureCoordinate (j : J) : C(CompactFeatureRecord X J,ℝ) :=
  ⟨fun x => (x.2 j).1,continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)⟩

def compactFeatureTensorMonoid (X J : Type*) [TopologicalSpace X] :
    Submonoid C(CompactFeatureRecord X J,ℝ) where
  carrier := {f | ∃ (g : C(X,ℝ)) (w : List J),
    f=compactFeatureBase g * compactFeatureMonomial compactFeatureCoordinate w}
  one_mem' := ⟨1,[],by ext x; simp [compactFeatureBase,compactFeatureMonomial]⟩
  mul_mem' := by
    rintro _ _ ⟨g,u,rfl⟩ ⟨h,v,rfl⟩
    refine ⟨g*h,u++v,?_⟩
    ext x
    simp only [compactFeatureMonomial,List.map_append,List.prod_append,ContinuousMap.mul_apply,
      compactFeatureBase]
    change g x.1 * _ * (h x.1 * _) = g x.1*h x.1*(_*_)
    ring

theorem compactFeatureTensorMonoid_separates :
    (Algebra.adjoin ℝ (compactFeatureTensorMonoid X J : Set C(CompactFeatureRecord X J,ℝ))).SeparatesPoints := by
  intro a b hab
  by_cases h : a.1=b.1
  · obtain ⟨j,hj⟩ : ∃ j, a.2 j≠b.2 j := by
      by_contra hn
      exact hab (Prod.ext h (funext fun j => not_ne_iff.mp (fun hj => hn ⟨j,hj⟩)))
    refine ⟨compactFeatureCoordinate j,⟨compactFeatureCoordinate j,Algebra.subset_adjoin ?_,rfl⟩,?_⟩
    · refine ⟨1,[j],?_⟩
      ext x
      simp [compactFeatureBase,compactFeatureMonomial]
    · exact fun he => hj (Subtype.ext he)
  · obtain ⟨g,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
      (s:={a.1}) (t:={b.1}) isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h)
    refine ⟨compactFeatureBase g,⟨compactFeatureBase g,Algebra.subset_adjoin ?_,rfl⟩,?_⟩
    · refine ⟨g,[],?_⟩
      ext x
      simp [compactFeatureBase,compactFeatureMonomial]
    · change g a.1≠g b.1
      rw [h0 (mem_singleton _),h1 (mem_singleton _)]
      norm_num

theorem compactFeatureTensorMonoid_determine (a b : ActualNarrowRadonLaw (CompactFeatureRecord X J))
    (he : ∀ (g : C(X,ℝ)) (w : List J),
      actualNarrowRead a (compactFeatureBase g * compactFeatureMonomial compactFeatureCoordinate w) =
      actualNarrowRead b (compactFeatureBase g * compactFeatureMonomial compactFeatureCoordinate w)) :
    a=b := by
  let L := compactFeatureTensorMonoid X J
  let M := Algebra.adjoin ℝ (L : Set C(CompactFeatureRecord X J,ℝ))
  let T := LinearMap.ker ((narrowReadTestCLM a-narrowReadTestCLM b).toLinearMap)
  have hL : (L : Set C(CompactFeatureRecord X J,ℝ)) ⊆ T := by
    rintro f ⟨g,w,rfl⟩
    have h0 : (narrowReadTestCLM a - narrowReadTestCLM b) (compactFeatureBase g *
        compactFeatureMonomial compactFeatureCoordinate w)=0 := by
      rw [sub_apply,narrowReadTestCLM_apply,narrowReadTestCLM_apply,sub_eq_zero]
      exact he g w
    exact LinearMap.mem_ker.mpr h0
  have hM : M.toSubmodule≤T := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq L]
    exact Submodule.span_le.mpr hL
  have hTc : IsClosed (T : Set C(CompactFeatureRecord X J,ℝ)) :=
    isClosed_eq (narrowReadTestCLM a-narrowReadTestCLM b).continuous continuous_const
  have hTop : M.topologicalClosure=⊤ := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    M compactFeatureTensorMonoid_separates
  have he' : (M.topologicalClosure : Set C(CompactFeatureRecord X J,ℝ))⊆T :=
    closure_minimal hM hTc
  apply actualNarrowRead_injective
  funext f
  have hf : f∈T := he' (by rw [hTop]; trivial)
  rw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,sub_apply,narrowReadTestCLM_apply,
    narrowReadTestCLM_apply,sub_eq_zero] at hf
  exact hf

theorem compact_feature_maps_are_determined (p : C(S,X)) (u : J→C(S,ℝ))
    (hu : ∀ j x,0≤u j x ∧ u j x≤1) (a b : ActualNarrowRadonLaw S)
    (hM : ∀ w : List J, nonnegativeWeightedMarginal p (compactFeatureMonomial u w) a =
      nonnegativeWeightedMarginal p (compactFeatureMonomial u w) b) :
    actualNarrowPush (compactFeatureMap p u hu) a=actualNarrowPush (compactFeatureMap p u hu) b := by
  apply compactFeatureTensorMonoid_determine
  intro g w
  have hProd : (compactFeatureMonomial compactFeatureCoordinate w).comp (compactFeatureMap p u hu) =
      compactFeatureMonomial u w := by
    induction w with
    | nil => ext x; rfl
    | cons j w h =>
      ext x
      change u j x * (compactFeatureMonomial compactFeatureCoordinate w) (compactFeatureMap p u hu x)=_
      rw [show (compactFeatureMonomial compactFeatureCoordinate w) (compactFeatureMap p u hu x)=_
        from congrArg (fun f : C(S,ℝ) => f x) h]
      rfl
  have he : (compactFeatureBase g*compactFeatureMonomial compactFeatureCoordinate w).comp (compactFeatureMap p u hu) =
      compactFeatureMonomial u w * g.comp p := by
    ext x
    change g (p x)*(compactFeatureMonomial compactFeatureCoordinate w) (compactFeatureMap p u hu x)=_
    rw [show (compactFeatureMonomial compactFeatureCoordinate w) (compactFeatureMap p u hu x)=_
      from congrArg (fun f : C(S,ℝ) => f x) hProd]
    exact mul_comm _ _
  have h0 : ∀ x,0≤compactFeatureMonomial u w x := fun x => (compactFeatureMonomial_unit u hu w x).1
  rw [actualNarrowPush_read,actualNarrowPush_read,he,← test_with_weightedMarginal p _ h0 a g,
    ← test_with_weightedMarginal p _ h0 b g,hM w]

#print axioms compact_feature_maps_are_determined
end CompactFeatureAlgebra

section AssembleSmallReads
open scoped CompactFeature
variable {S X Y I : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (P : Y→ActualNarrowRadonLaw S) (p : C(S,X))
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
variable (hP : ∀ i,(actualNarrowFamily P i).map p=μ) (hFull : GeneratedCompleteLiftFamily (actualNarrowFamily P) p μ)

theorem normalized_continuous_read_separates (a b : ActualNarrowRadonLaw S)
    (hm : a.law univ=b.law univ) (h : a≠b) :
    ∃ f : C(S,ℝ), (∀ x,0≤f x ∧ f x≤1) ∧ actualNarrowRead a f≠actualNarrowRead b f := by
  obtain ⟨f,hf⟩ : ∃ f : C(S,ℝ),actualNarrowRead a f≠actualNarrowRead b f := by
    by_contra hn
    exact h (actualNarrowRead_injective (funext fun f => not_ne_iff.mp (fun hf=>hn ⟨f,hf⟩)))
  let d : ℝ := 1/(2*(‖f‖+1))
  have hd : 0<d := by positivity
  let g := d•(f+ContinuousMap.const S ‖f‖)
  have hu (x : S) : 0≤g x ∧ g x≤1 := by
    have hf' : |f x|≤‖f‖ := f.norm_coe_le_norm x
    obtain ⟨hl,hh⟩ := abs_le.mp hf'
    change 0≤d*(f x+‖f‖) ∧ d*(f x+‖f‖)≤1
    refine ⟨mul_nonneg hd.le (by linarith),?_⟩
    calc
      _ ≤ d*(2*(‖f‖+1)) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = 1 := by unfold d; field_simp
  refine ⟨g,hu,fun he => hf ?_⟩
  have hConst (z : ActualNarrowRadonLaw S) : actualNarrowRead z (ContinuousMap.const S ‖f‖) =
      z.law.real univ*‖f‖ := by
    simpa only [actualNarrowRead,ContinuousMap.const_apply,smul_eq_mul] using (integral_const (μ:=z.law) ‖f‖)
  have hG (z : ActualNarrowRadonLaw S) : actualNarrowRead z g =
      d*(actualNarrowRead z f+z.law.real univ*‖f‖) := by
    rw [← narrowReadTestCLM_apply,show g=d•(f+ContinuousMap.const S ‖f‖) from rfl,map_smul,map_add,
      narrowReadTestCLM_apply,narrowReadTestCLM_apply,hConst,smul_eq_mul]
  rw [hG a,hG b,show a.law.real univ=b.law.real univ from congrArg ENNReal.toReal hm] at he
  exact add_right_cancel (mul_left_cancel₀ hd.ne' he)

include hP in
theorem compact_network_extreme_readouts (N : I→Set (ActualNarrowRadonLaw S))
    (hN : IsRelativeIndexedNetwork (actualBoundary P) N) :
    ∃ f : (I×I)→C(S,ℝ), (∀ i x,0≤f i x ∧ f i x≤1) ∧
      ∀ a∈actualBoundary P, ∀ b∈actualBoundary P,
        (∀ i,actualNarrowRead a (f i)=actualNarrowRead b (f i))→a=b := by
  classical
  let OK (r : I×I) (f : C(S,ℝ)) :=
    (∀ x,0≤f x ∧ f x≤1) ∧
    ∀ x∈N r.1, ∀ y∈N r.2, actualNarrowRead x f<actualNarrowRead y f
  let f r := if h : ∃ g,OK r g then h.choose else 0
  have hf (r) : ∀ x,0≤f r x ∧ f r x≤1 := by
    dsimp only [f]
    split_ifs with h
    · exact h.choose_spec.1
    · simp
  have hSep (a b : ActualNarrowRadonLaw S) (ha : a∈actualBoundary P) (hb : b∈actualBoundary P)
      (hne : a≠b) : ∃ i,actualNarrowRead a (f i)≠actualNarrowRead b (f i) := by
    obtain ⟨j,hj⟩ := ha.1
    obtain ⟨k,hk⟩ := hb.1
    have hMapA : a.law.map p=μ := hj ▸ hP j
    have hMapB : b.law.map p=μ := hk ▸ hP k
    have hma := congrArg (fun m : Measure X => m univ) hMapA
    have hmb := congrArg (fun m : Measure X => m univ) hMapB
    rw [Measure.map_apply p.continuous.measurable MeasurableSet.univ,preimage_univ] at hma hmb
    obtain ⟨g,hg,hG⟩ := normalized_continuous_read_separates a b (hma.trans hmb.symm) hne
    have H {u v} (hu : u∈actualBoundary P) (hv : v∈actualBoundary P)
        (hlt : actualNarrowRead u g<actualNarrowRead v g) :
        ∃ i,actualNarrowRead u (f i)<actualNarrowRead v (f i) := by
      obtain ⟨z,huZ,hvZ⟩ := exists_between hlt
      obtain ⟨i,hi,hi'⟩ := hN u hu {x | actualNarrowRead x g<z}
        (isOpen_lt (actualNarrowRead_continuous g) continuous_const) huZ
      obtain ⟨j,hj,hj'⟩ := hN v hv {x | z<actualNarrowRead x g}
        (isOpen_lt continuous_const (actualNarrowRead_continuous g)) hvZ
      have h' : ∃ F,OK (i,j) F := ⟨g,hg,fun x hx y hy =>
        (show actualNarrowRead x g<z from hi' hx).trans (hj' hy)⟩
      exact ⟨(i,j),by dsimp only [f]; rw [dite_eq_left h']; exact h'.choose_spec.2 u hi v hj⟩
    rcases lt_or_gt_of_ne hG with hLt|hGt
    · obtain ⟨i,hi⟩ := H ha hb hLt
      exact ⟨i,hi.ne⟩
    · obtain ⟨i,hi⟩ := H hb ha hGt
      exact ⟨i,hi.ne'⟩
  refine ⟨f,hf,fun a ha b hb he => ?_⟩
  by_contra h
  obtain ⟨i,hi⟩ := hSep a b ha hb h
  exact hi (he i)

include hP hFull in
theorem compact_small_readout_embedding (hC : IsCompact (range P)) (i₀ : Y)
    (N : I→Set (ActualNarrowRadonLaw S)) (hN : IsRelativeIndexedNetwork (actualBoundary P) N) :
    ∃ f : (I×ℕ×List (I×I))→C(S,ℝ),
      IsEmbedding (fun a : range P => fun i => actualNarrowRead a.1 (f i)) := by
  classical
  obtain ⟨D,a,b,hD,hSing,hOff⟩ := compact_pair_covers_disagreement P p μ hP hFull hC i₀
  obtain ⟨B,hDense⟩ := compact_boundary_network_subcut_density P p μ hP hFull D hD a b hSing N hN
  obtain ⟨u,hu,hUSep⟩ := compact_network_extreme_readouts P p μ hP N hN
  choose g Bad hE0 hEsmall hg hExact using fun (i : I) (n : ℕ) =>
    radon_urysohn_approx_patch μ (B i).1 (B i).2.1 (ENNReal.ofReal (1/(n+1:ℕ):ℝ))
      (ENNReal.ofReal_pos.mpr (by positivity))
  let f (i : I×ℕ×List (I×I)) := compactFeatureMonomial u i.2.2 * (g i.1 i.2.1).comp p
  let q := compactFeatureMap p u hu
  have hFac : (p : S→X)=(Prod.fst : CompactFeatureRecord X (I×I)→X)∘q := rfl
  have hQ : InjOn (actualNarrowPush q) (range P) := by
    apply compact_observation_narrow_extremes_separate P q
      (continuous_fst.measurable) hFac hP hFull hC
    intro a b ha hb he
    refine hUSep a ha b hb fun j => ?_
    have hRead := congrArg (fun r => actualNarrowRead r (compactFeatureCoordinate j)) he
    rw [actualNarrowPush_read,actualNarrowPush_read] at hRead
    exact hRead
  let E (a : range P) (i : I×ℕ×List (I×I)) := actualNarrowRead a.1 (f i)
  have hE : Continuous E := continuous_pi fun i =>
    (actualNarrowRead_continuous (f i)).comp continuous_subtype_val
  have hEI : Injective E := by
    intro a b hab
    obtain ⟨i,hi⟩ := a.2
    obtain ⟨j,hj⟩ := b.2
    have ha : a.1.law.map p=μ := hi ▸ hP i
    have hb : b.1.law.map p=μ := hj ▸ hP j
    have ho : a.1.law.restrict (p⁻¹'Dᶜ)=b.1.law.restrict (p⁻¹'Dᶜ) := hi ▸ hj ▸ hOff i j
    apply Subtype.ext (hQ a.2 b.2 ?_)
    apply compact_feature_maps_are_determined p u hu a.1 b.1
    intro w
    exact weighted_marginal_separated_by_small_base_reads p μ hD B hDense g Bad
      (fun i n => ⟨hg i n,hExact i n⟩) (fun i n => ⟨hE0 i n,hEsmall i n⟩)
      _ (compactFeatureMonomial_unit u hu w) a.1 b.1 ha hb ho
      (fun i n => congrFun hab (i,n,w))
  letI : CompactSpace (range P) := isCompact_iff_compactSpace.mp hC
  exact ⟨f,(hE.isClosedEmbedding hEI).isEmbedding⟩

#print axioms compact_small_readout_embedding
end AssembleSmallReads

end
end InvariantsAndUniversality.MeasureGeometry
