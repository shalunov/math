
module
public import MinimaxRecovery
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

section PhysicalPairExtreme
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)] {p : S→X} {q : S→V} {t : V→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

def LiftRangeMidpointExtreme (a : Measure S) (P : Y→Measure S) : Prop :=
  a∈range P ∧ ∀ b ∈ range P, ∀ c ∈ range P, b+c=a+a → b=a ∧ c=a

def actualCommonObservationPairs (P : Y→Measure S) (q : S→V) : Set (Measure S × Measure S) :=
  {r | r.1∈range P ∧ r.2∈range P ∧ r.1.map q=r.2.map q}

def physicalPairIsMidpoint (r s z : Measure S × Measure S) : Prop :=
  r.1+s.1=z.1+z.1 ∧ r.2+s.2=z.2+z.2

def CommonObservationPairExtreme (r : Measure S × Measure S) (P : Y→Measure S) (q : S→V) : Prop :=
  r∈actualCommonObservationPairs P q ∧
    ∀ a ∈ actualCommonObservationPairs P q, ∀ b ∈ actualCommonObservationPairs P q, physicalPairIsMidpoint a b r → a=r ∧ b=r

include hq in
theorem observation_midpoint_splits (a : Measure S) [IsFiniteMeasure a]
    (b c : Measure V) [IsFiniteMeasure b] [IsFiniteMeasure c]
    (h : b+c=a.map q+a.map q) :
    ∃ u v : Measure S, u.map q=b ∧ v.map q=c ∧ u+v=a+a ∧ u≪a ∧ v≪a := by
  let d := a.map q
  have hbc (r : Measure V) (hr : r≤b+c) : r≪d := by
    apply (Measure.absolutelyContinuous_of_le hr).trans
    rw [h]
    refine Measure.AbsolutelyContinuous.mk fun E hE hZ => ?_
    rw [Measure.add_apply]
    exact add_eq_zero.mpr ⟨hZ,hZ⟩
  let f := b.rnDeriv d
  let g := c.rnDeriv d
  let u := a.withDensity (f∘q)
  let v := a.withDensity (g∘q)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  refine ⟨u,v,?_,?_,?_,withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous _ _⟩
  · unfold u
    rw [density_map_comp hq _ hf,Measure.withDensity_rnDeriv_eq _ _ (hbc b (Measure.le_add_right le_rfl))]
  · unfold v
    rw [density_map_comp hq _ hg,Measure.withDensity_rnDeriv_eq _ _ (hbc c (Measure.le_add_left le_rfl))]
  · have he : f+g =ᵐ[d] (1:V→ℝ≥0∞)+1 := by
      have hfg := Measure.rnDeriv_add b c d
      have hdd := Measure.rnDeriv_add d d d
      change (b+c).rnDeriv d =ᵐ[d] f+g at hfg
      rw [show b+c=d+d from h] at hfg
      exact (hfg.symm.trans hdd).trans ((Measure.rnDeriv_self d).add (Measure.rnDeriv_self d))
    have hEq : (f∘q)+(g∘q) =ᵐ[a] (1:S→ℝ≥0∞)+1 := ae_of_ae_map hq.aemeasurable he
    unfold u v
    rw [← withDensity_add_left (hf.comp hq),withDensity_congr_ae hEq,
      withDensity_add_left (hf:=show Measurable (1:S→ℝ≥0∞) from measurable_const),withDensity_one]

include hq ht hpt hP hFull in
theorem physical_observation_midpoint_replay (r a b : Measure S)
    (hr : r∈range P) (ha : a∈range P) (hb : b∈range P)
    (hEq : a.map q+b.map q=r.map q+r.map q) :
    ∃ u∈range P, ∃ v∈range P, u.map q=a.map q ∧ v.map q=b.map q ∧ u+v=r+r := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  letI : IsFiniteMeasure r := hi ▸ inferInstanceAs (IsFiniteMeasure (P i))
  letI : IsFiniteMeasure a := hj ▸ inferInstanceAs (IsFiniteMeasure (P j))
  letI : IsFiniteMeasure b := hk ▸ inferInstanceAs (IsFiniteMeasure (P k))
  obtain ⟨u,v,hu,hv,hSum,hAC,hBC⟩ := observation_midpoint_splits hq r (a.map q) (b.map q) hEq
  have hG : CountablyGeneratedAC P r := hi ▸ CountablyGeneratedAC.generator P i
  have hU : u∈range P := by
    letI := measure_solidHull_finite hq hu.le
    refine hFull u (countablyGeneratedAC_of_absCont hG hAC) ?_
    rw [hpt,← Measure.map_map ht hq,hu,Measure.map_map ht hq,← hpt,← hj,hP]
  have hV : v∈range P := by
    letI := measure_solidHull_finite hq hv.le
    refine hFull v (countablyGeneratedAC_of_absCont hG hBC) ?_
    rw [hpt,← Measure.map_map ht hq,hv,Measure.map_map ht hq,← hpt,← hk,hP]
  exact ⟨u,hU,v,hV,hu,hv,hSum⟩

include hq ht hpt hP hFull in
theorem physical_pair_extreme_iff (r : Measure S × Measure S)
    (hr : r∈actualCommonObservationPairs P q) :
    CommonObservationPairExtreme r P q ↔ LiftRangeMidpointExtreme r.1 P ∧ LiftRangeMidpointExtreme r.2 P := by
  constructor
  · intro he
    refine ⟨⟨hr.1,fun a ha b hb hab => ?_⟩,⟨hr.2.1,fun a ha b hb hab => ?_⟩⟩
    · have hqEq : a.map q+b.map q=r.2.map q+r.2.map q := by
        rw [← Measure.map_add _ _ hq,hab,Measure.map_add _ _ hq,hr.2.2]
      obtain ⟨u,hU,v,hV,hu,hv,hSum⟩ :=
        physical_observation_midpoint_replay hq ht hpt hP hFull r.2 a b hr.2.1 ha hb hqEq
      have h := he.2 (a,u) ⟨ha,hU,hu.symm⟩ (b,v) ⟨hb,hV,hv.symm⟩ ⟨hab,hSum⟩
      exact ⟨congrArg Prod.fst h.1,congrArg Prod.fst h.2⟩
    · have hqEq : a.map q+b.map q=r.1.map q+r.1.map q := by
        rw [← Measure.map_add _ _ hq,hab,Measure.map_add _ _ hq,← hr.2.2]
      obtain ⟨u,hU,v,hV,hu,hv,hSum⟩ :=
        physical_observation_midpoint_replay hq ht hpt hP hFull r.1 a b hr.1 ha hb hqEq
      have h := he.2 (u,a) ⟨hU,ha,hu⟩ (v,b) ⟨hV,hb,hv⟩ ⟨hSum,hab⟩
      exact ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2⟩
  · rintro ⟨h1,h2⟩
    refine ⟨hr,fun a ha b hb hab => ?_⟩
    have hA := h1.2 a.1 ha.1 b.1 hb.1 hab.1
    have hB := h2.2 a.2 ha.2.1 b.2 hb.2.1 hab.2
    exact ⟨Prod.ext hA.1 hB.1,Prod.ext hA.2 hB.2⟩

#print axioms observation_midpoint_splits
#print axioms physical_pair_extreme_iff
end PhysicalPairExtreme

section CompactPairNarrow
variable {S X V Y : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace V] [T2Space V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
variable [MeasurableSpace X]

structure ActualNarrowRadonLaw (S : Type*) [TopologicalSpace S] [MeasurableSpace S] where
  law : Measure S
  finite : IsFiniteMeasure law
  regular : law.Regular

attribute [instance] ActualNarrowRadonLaw.finite ActualNarrowRadonLaw.regular

def actualNarrowRead (a : ActualNarrowRadonLaw S) (f : C(S,ℝ)) : ℝ := ∫ x, f x ∂a.law

instance : TopologicalSpace (ActualNarrowRadonLaw S) :=
  TopologicalSpace.induced actualNarrowRead inferInstance

theorem actualNarrowRead_injective : Injective (actualNarrowRead (S:=S)) := by
  intro a b h
  have he : a.law=b.law := Measure.ext_of_integral_eq_on_compactlySupported
    (fun f => congrFun h f.toContinuousMap)
  cases a
  cases b
  cases he
  rfl

theorem actualNarrowRead_embedding : IsEmbedding (actualNarrowRead (S:=S)) :=
  ⟨⟨rfl⟩,actualNarrowRead_injective⟩

instance : T2Space (ActualNarrowRadonLaw S) := actualNarrowRead_embedding.t2Space

theorem actualNarrowRead_continuous (f : C(S,ℝ)) :
    Continuous (fun a : ActualNarrowRadonLaw S => actualNarrowRead a f) :=
  (continuous_apply f).comp actualNarrowRead_embedding.continuous

def actualNarrowPush (q : C(S,V)) (a : ActualNarrowRadonLaw S) : ActualNarrowRadonLaw V := by
  letI := Measure.InnerRegular.map_of_continuous (μ:=a.law) q.continuous
  exact ⟨a.law.map q,inferInstance,inferInstance⟩

theorem actualNarrowPush_read (q : C(S,V)) (a : ActualNarrowRadonLaw S) (f : C(V,ℝ)) :
    actualNarrowRead (actualNarrowPush q a) f = actualNarrowRead a (f.comp q) := by
  unfold actualNarrowRead
  exact integral_map q.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable

theorem actualNarrowPush_continuous (q : C(S,V)) :
    Continuous (actualNarrowPush q) := by
  apply actualNarrowRead_embedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro f
  simpa only [Function.comp_apply,actualNarrowPush_read] using actualNarrowRead_continuous (f.comp q)

theorem actualNarrowLaw_ext {a b : ActualNarrowRadonLaw S} (he : a.law=b.law) : a=b := by
  cases a
  cases b
  cases he
  rfl

theorem integral_raw_midpoint (a b c : ActualNarrowRadonLaw S) (h : a.law+b.law=c.law+c.law)
    (f : C(S,ℝ)) :
    actualNarrowRead a f+actualNarrowRead b f=actualNarrowRead c f+actualNarrowRead c f := by
  unfold actualNarrowRead
  have hA := f.continuous.continuousOn.integrableOn_compact (μ:=a.law) isCompact_univ
  have hB := f.continuous.continuousOn.integrableOn_compact (μ:=b.law) isCompact_univ
  have hC := f.continuous.continuousOn.integrableOn_compact (μ:=c.law) isCompact_univ
  rw [← integral_add_measure (integrableOn_univ.mp hA) (integrableOn_univ.mp hB),h,
    integral_add_measure (integrableOn_univ.mp hC) (integrableOn_univ.mp hC)]

theorem compact_affine_max_midpoint_extreme {L I : Type*} [TopologicalSpace L] [T2Space L]
    (K : Set L) (hK : IsCompact K) (hN : K.Nonempty)
    (f : I→L→ℝ) (hf : ∀ i,Continuous (f i))
    (hSep : ∀ x∈K, ∀ y∈K, (∀ i,f i x=f i y) → x=y)
    (H : L→L→L→Prop)
    (hF : ∀ {x y z}, H x y z → ∀ i, f i x+f i y=f i z+f i z)
    (a : L→ℝ) (ha : Continuous a)
    (hA : ∀ {x y z}, H x y z → a x+a y=a z+a z) :
    ∃ z∈K, IsMaxOn a K z ∧ ∀ x∈K, ∀ y∈K, H x y z → x=z ∧ y=z := by
  obtain ⟨o,ho,hMax⟩ := hK.exists_isMaxOn hN ha.continuousOn
  let M := K ∩ {v | a v=a o}
  have hM : IsCompact M := hK.inter_right (isClosed_eq ha continuous_const)
  have hMN : M.Nonempty := ⟨o,ho,rfl⟩
  obtain ⟨z,hz,hEx⟩ := compact_coordinate_midpoint_extreme M hM hMN f hf
    (fun x hx y hy h => hSep x hx.1 y hy.1 h) H hF
  refine ⟨z,hz.1,?_,fun x hx y hy h => ?_⟩
  · intro x hx
    exact (hMax hx).trans_eq hz.2.symm
  · have he := hA h
    have hx' : a x≤a o := hMax hx
    have hy' : a y≤a o := hMax hy
    have hz' : a z=a o := hz.2
    rw [hz'] at he
    have hxe : a x=a o := by linarith
    have hye : a y=a o := by linarith
    exact hEx x ⟨hx,hxe⟩ y ⟨hy,hye⟩ h

variable {p : S→X} {t : V→X} {μ : Measure X} [IsFiniteMeasure μ]
variable (P : Y→ActualNarrowRadonLaw S) (q : C(S,V))
def actualNarrowFamily (i : Y) : Measure S := (P i).law
instance (i : Y) : IsFiniteMeasure (actualNarrowFamily P i) := (P i).finite

def actualNarrowObservationPairs : Set (ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) :=
  (range P ×ˢ range P) ∩ {z | actualNarrowPush q z.1=actualNarrowPush q z.2}

theorem actualNarrowObservationPairs_compact (hC : IsCompact (range P)) :
    IsCompact (actualNarrowObservationPairs P q) :=
  (hC.prod hC).inter_right
    (isClosed_eq ((actualNarrowPush_continuous q).comp continuous_fst)
      ((actualNarrowPush_continuous q).comp continuous_snd))

theorem actualNarrowObservationPairs_mem (a b : ActualNarrowRadonLaw S) :
    (a,b)∈actualNarrowObservationPairs P q ↔
      (a.law,b.law)∈actualCommonObservationPairs (actualNarrowFamily P) q := by
  constructor
  · rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,he⟩
    exact ⟨⟨i,congrArg ActualNarrowRadonLaw.law hi⟩,⟨j,congrArg ActualNarrowRadonLaw.law hj⟩,
      congrArg ActualNarrowRadonLaw.law he⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩,he⟩
    exact ⟨⟨⟨i,actualNarrowLaw_ext hi⟩,⟨j,actualNarrowLaw_ext hj⟩⟩,actualNarrowLaw_ext he⟩

variable (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,((P i).law).map p=μ) (hFull : GeneratedCompleteLiftFamily (actualNarrowFamily P) p μ)

include ht hpt hP hFull in
theorem compact_observation_narrow_extremes_separate (hC : IsCompact (range P))
    (hSep : ∀ a b : ActualNarrowRadonLaw S, LiftRangeMidpointExtreme a.law (actualNarrowFamily P) →
      LiftRangeMidpointExtreme b.law (actualNarrowFamily P) → actualNarrowPush q a=actualNarrowPush q b → a=b) :
    Set.InjOn (actualNarrowPush q) (range P) := by
  intro a ha b hb hab
  by_contra hNE
  obtain ⟨f,hf⟩ : ∃ f : C(S,ℝ), actualNarrowRead a f≠actualNarrowRead b f := by
    by_contra h
    exact hNE (actualNarrowRead_injective (funext fun f => not_ne_iff.mp
      (fun h' => h ⟨f,h'⟩)))
  let K := actualNarrowObservationPairs P q
  let G (i : C(S,ℝ) ⊕ C(S,ℝ)) (r : ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) : ℝ :=
    Sum.elim (actualNarrowRead r.1) (actualNarrowRead r.2) i
  let H (u v r : ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) : Prop :=
    physicalPairIsMidpoint (u.1.law,u.2.law) (v.1.law,v.2.law) (r.1.law,r.2.law)
  have hG (i) : Continuous (G i) := by
    cases i with
    | inl f => exact (actualNarrowRead_continuous f).comp continuous_fst
    | inr f => exact (actualNarrowRead_continuous f).comp continuous_snd
  have hGsep (u : ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) (_ : u∈K)
      (v : ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) (_ : v∈K)
      (he : ∀ i, G i u=G i v) : u=v := Prod.ext
    (actualNarrowRead_injective (funext fun f => he (Sum.inl f)))
    (actualNarrowRead_injective (funext fun f => he (Sum.inr f)))
  have hH {u v r} (h : H u v r) (i) : G i u+G i v=G i r+G i r := by
    cases i with
    | inl f => exact integral_raw_midpoint u.1 v.1 r.1 h.1 f
    | inr f => exact integral_raw_midpoint u.2 v.2 r.2 h.2 f
  let L (r : ActualNarrowRadonLaw S × ActualNarrowRadonLaw S) := actualNarrowRead r.1 f-actualNarrowRead r.2 f
  have hLC : Continuous L := ((actualNarrowRead_continuous f).comp continuous_fst).sub
    ((actualNarrowRead_continuous f).comp continuous_snd)
  have hLA {u v r} (h : H u v r) : L u+L v=L r+L r := by
    have h1 := hH h (Sum.inl f)
    have h2 := hH h (Sum.inr f)
    dsimp only [G,Sum.elim_inl,Sum.elim_inr] at h1 h2
    dsimp only [L]
    linarith
  have hA : (a,b)∈K := ⟨⟨ha,hb⟩,hab⟩
  have hB : (b,a)∈K := ⟨⟨hb,ha⟩,hab.symm⟩
  obtain ⟨r,hr,hMax,hEx⟩ := compact_affine_max_midpoint_extreme K
    (actualNarrowObservationPairs_compact P q hC) ⟨(a,b),hA⟩ G hG hGsep H hH L hLC hLA
  have hExt : CommonObservationPairExtreme (r.1.law,r.2.law) (actualNarrowFamily P) q := by
    refine ⟨(actualNarrowObservationPairs_mem P q _ _).mp hr,fun u hu v hv h => ?_⟩
    obtain ⟨i,hi⟩ := hu.1
    obtain ⟨j,hj⟩ := hu.2.1
    obtain ⟨k,hk⟩ := hv.1
    obtain ⟨l,hl⟩ := hv.2.1
    let U := (P i,P j)
    let V' := (P k,P l)
    have hU : (U.1.law,U.2.law)=u := Prod.ext hi hj
    have hV : (V'.1.law,V'.2.law)=v := Prod.ext hk hl
    have hEnt : H U V' r := by unfold H; rwa [hU,hV]
    have he := hEx U ((actualNarrowObservationPairs_mem P q _ _).mpr (hU.symm ▸ hu))
      V' ((actualNarrowObservationPairs_mem P q _ _).mpr (hV.symm ▸ hv)) hEnt
    exact ⟨hU.symm.trans (congrArg (fun s => (s.1.law,s.2.law)) he.1),
      hV.symm.trans (congrArg (fun s => (s.1.law,s.2.law)) he.2)⟩
  have he := (physical_pair_extreme_iff q.continuous.measurable ht hpt hP hFull _ hExt.1).mp hExt
  have hrEq := hSep r.1 r.2 he.1 he.2 hr.2
  have hz : L r=0 := by dsimp only [L]; rw [hrEq,sub_self]
  have ha' := (hMax hA).trans_eq hz
  have hb' := (hMax hB).trans_eq hz
  exact hf (le_antisymm (sub_nonpos.mp ha') (sub_nonpos.mp hb'))

#print axioms compact_observation_narrow_extremes_separate
end CompactPairNarrow

end
end InvariantsAndUniversality.MeasureGeometry
