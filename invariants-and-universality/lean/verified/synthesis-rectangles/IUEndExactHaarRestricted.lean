import IUEndExactNativeSpine

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f

theorem endExactHaar_success_of_member
    {A : Set FairTape} (mA : MeasurableSet A) (t : FairTape) (ht : t∈A) :
    endMenuHaarLaw t (xorDifference ⁻¹' A)=1 := by
  have e : replayShift ⁻¹' (xorDifference ⁻¹' A)=A ×ˢ Set.univ := by
    ext p
    change xorDifference (replayShift p)∈A ↔ p∈A×ˢ Set.univ
    rw [xorDifference_replayShift]
    simp
  rw [endMenuHaarLaw,Measure.map_apply measurable_replayShift (measurable_xorDifference mA), e,Measure.prod_prod,
    Measure.dirac_apply_of_mem ht,measure_univ,mul_one]

theorem endExact_class_labels_jointly_Borel
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    (K : Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : MeasurableSet {p : X×X | K.r p.1 p.2}) :
    MeasurableSet {p : X×FairTape | p.2∈e '' {y | K.r p.1 y}} := by
  let g (p : X×X) := (p.1,e p.2)
  have mg : Measurable g := measurable_fst.prodMk (he.measurable.comp measurable_snd)
  have hg : Injective g := by
    intro a b h
    exact Prod.ext (show a.1=b.1 from congrArg (Prod.fst : X×FairTape→X) h)
      (he.injective (congrArg (Prod.snd : X×FairTape→FairTape) h))
  convert (mg.measurableEmbedding hg).measurableSet_image.2 mK using 1
  ext ⟨x,t⟩
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨(x,y),hy,Prod.ext rfl h⟩
  · rintro ⟨⟨x',y⟩,h,heq⟩
    have e₀ := congrArg (Prod.fst : X×FairTape→X) heq
    exact ⟨y,(show x'=x from e₀) ▸ h,congrArg (Prod.snd : X×FairTape→FairTape) heq⟩

/-- Exact restricted equivalence in 18.1.1 for the literal Haar
translation experiments with unit pointwise value and a fixed law
required to score strictly positively everywhere on the copy. -/
theorem endExact_Haar_only_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
    ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
      (∀ j x y,F.r x y→(K j).r x y) → Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
      ∀ (A : J→X→Set FairTape),
        (∀ j,MeasurableSet {p : X×FairTape | p.2∈A j p.1}) →
        (∀ j x,(A j x).Nonempty) → (∀ j x y,(K j).r x y→A j x=A j y) →
        ∃ (r : Diagram D→X) (q : J→Measure (FairTape×FairTape)),Measurable r ∧
          (∀ x y,Prefix D b x y ↔ F.r (r x) (r y)) ∧
          (∀ j,(q j).fst=fair ℕ ∧ (q j).snd=fair ℕ) ∧
          ∀ j z,0<q j (xorDifference ⁻¹' A j (r z)) := by
  classical
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  constructor
  · intro hcut K hKa hKc hRule A mA neA heA
    obtain ⟨center,g,mg,hg,hC⟩ := endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hKc hRule
    choose t ht using fun j=>neA j center
    refine ⟨g,fun j=>endMenuHaarLaw (t j),mg,hg,fun j=>endMenuHaarLaw_marginals (t j),?_⟩
    intro j z
    have mz : MeasurableSet (A j (g z)) := (measurable_const.prodMk measurable_id) (mA j)
    rw [endExactHaar_success_of_member mz (t j) ((heA j center (g z) (hC j z)) ▸ ht j)]
    exact zero_lt_one
  · intro H
    by_contra hfail
    let := upgradeStandardBorel X
    obtain ⟨K,e,he,mK,hK,hRule,hAll⟩ := endExact_ordinal_countertests.{u,v,w,z,f,0} hc hb₀ hb S T Q hQ F hE hfail
    let A j x := e '' {y | (K j).r x y}
    have hConst (j : J) (x y : X) (h : (K j).r x y) : A j x=A j y := by
      show e '' {s | (K j).r x s} = e '' {s | (K j).r y s}
      apply congrArg (fun s : Set X => e '' s)
      ext s
      exact ⟨fun hx=>(K j).trans ((K j).symm h) hx,fun hy=>(K j).trans h hy⟩
    obtain ⟨g,q,mg,hg,hq,hVal⟩ := H K (fun j=>(mK j).analyticSet) hK hRule A
      (fun j=>endExact_class_labels_jointly_Borel (K j) e he (mK j))
      (fun j x=>⟨e x,x,(K j).refl x,rfl⟩) hConst
    have fin (j : J) : IsFiniteMeasure (q j) := by
      refine ⟨?_⟩
      rw [← Measure.fst_univ,(hq j).1,measure_univ]
      exact ENNReal.one_lt_top
    exact (hAll g mg hg).2.1 ⟨q,fin,hVal⟩

#print axioms endExact_Haar_only_iff

end
end InvariantsUniversality.Chapter18
