import IUEndExactNativeSpine

open Set Function Ordinal Order MeasureTheory Topology TopologicalSpace
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f

def endExact_affineTestReading (m d : ℝ) (p : unitInterval) : ℝ := m*p.val+d

theorem endExact_affineTestReading_continuous (m d : ℝ) :
    Continuous (endExact_affineTestReading m d) :=
  (continuous_const.mul continuous_subtype_val).add continuous_const

theorem endExact_signedUnit_mem {x y : unitInterval} {s t : ℝ}
    (hs : 0≤s) (ht : 0≤t) (h : s+t=1) : s*x.val+t*y.val∈Set.Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg hs x.property.1) (mul_nonneg ht y.property.1)
  · linarith [mul_le_mul_of_nonneg_left x.property.2 hs,mul_le_mul_of_nonneg_left y.property.2 ht]

theorem endExact_affineTest_mix {X : Type*} (F K : Setoid X)
    (a x : X) (m d : X→Bool→ℝ) :
    JointQuotaMix (fun i : endExactClassQuotaIndex (U:=fun _=>Bool) F K a x =>
      endExact_affineTestReading (m i.1.1 i.1.2) (d i.1.1 i.1.2)) := by
  intro p q s t hs ht h
  refine ⟨⟨s*p.val+t*q.val,endExact_signedUnit_mem hs ht h⟩,fun i=>?_⟩
  simp only [endExact_affineTestReading]
  have hd : s*d i.1.1 i.1.2+t*d i.1.1 i.1.2=d i.1.1 i.1.2 := by
    rw [← add_mul,h,one_mul]
  linarith only [hd,
    show m i.1.1 i.1.2*(s*p.val+t*q.val) =
      s*(m i.1.1 i.1.2*p.val)+t*(m i.1.1 i.1.2*q.val) by ring]

def endExact_affineClassTests {X : Type f} [TopologicalSpace X]
    (F K : Setoid X) (m d c : X→Bool→ℝ) : Prop :=
  (∀ a,AnalyticSet {p : X×Compacts unitInterval | K.r a p.1 ∧
    ∃ i : Bool,p.2=endExactQuotaLevel (endExact_affineTestReading (m p.1 i) (d p.1 i)) (c p.1 i)
      (endExact_affineTestReading_continuous _ _).upperSemicontinuous}) ∧
  ∀ a x,K.r a x → ∀ q : endExactClassQuotaIndex (U:=fun _=>Bool) F K a x→₀ℚ,
    (∀ i,0≤q i) → quotaMass q=1 →
    quotaWeight q (fun i=>c i.1.1 i.1.2) ≤
      quotaSupport (fun p=>quotaWeight q (fun i=>endExact_affineTestReading (m i.1.1 i.1.2) (d i.1.1 i.1.2) p))

theorem endExact_affineClassTests_sharp
    {X : Type f} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (F K : Setoid X) (mK : MeasurableSet {p : X×X | K.r p.1 p.2})
    (e : X→FairTape) (he : Injective e) :
    endExact_affineClassTests F K (fun _ i=>if i then -1 else 1)
      (fun _ _=>0) (fun x i=>endExactAffineReading i (endExactAffineClassLabel K e x)) := by
  classical
  have eq (i : Bool) (p : unitInterval) :
      endExact_affineTestReading (if i then -1 else 1) 0 p=endExactAffineReading i p := by
    cases i <;> simp [endExact_affineTestReading,endExactAffineReading]
  constructor
  · intro a
    let S : Set X := {x | K.r a x}
    let p₀ := endExactAffineClassLabel K e a
    have hS : AnalyticSet S := ((measurable_const.prodMk measurable_id) mK).analyticSet
    let H (i : Bool) := (fun x : X=>(x,endExactAffineCompact p₀ i)) '' S
    have hH (i : Bool) : AnalyticSet (H i) :=
      hS.image_of_continuous (continuous_id.prodMk continuous_const)
    have E : {p : X×Compacts unitInterval | K.r a p.1 ∧
        ∃ i : Bool,p.2=endExactQuotaLevel
            (endExact_affineTestReading (if i then -1 else 1) 0)
            (endExactAffineReading i (endExactAffineClassLabel K e p.1))
            (endExact_affineTestReading_continuous _ _).upperSemicontinuous} = ⋃ i,H i := by
      ext ⟨x,p⟩
      have hq (i : Bool) :
          endExactQuotaLevel (endExact_affineTestReading (if i then -1 else 1) 0)
            (endExactAffineReading i (endExactAffineClassLabel K e x))
            (endExact_affineTestReading_continuous _ _).upperSemicontinuous =
          endExactAffineCompact (endExactAffineClassLabel K e x) i := by
        apply Compacts.ext
        ext y
        change (_ ≤ endExact_affineTestReading _ _ y) ↔ (_ ≤ endExactAffineReading _ y)
        rw [eq]
      simp only [mem_ofPred_eq,mem_iUnion, hq]
      constructor
      · rintro ⟨hk,i,hx⟩
        have hr := (endExactAffineClassLabel_iff K e he a x).mpr hk
        refine ⟨i,x,hk,Prod.ext rfl ?_⟩
        exact (congrArg (fun s=>endExactAffineCompact s i) hr).trans hx.symm
      · rintro ⟨i,y,hy,eqp⟩
        have hyx : y=x := congrArg Prod.fst eqp
        subst y
        have hr := (endExactAffineClassLabel_iff K e he a x).mpr hy
        exact ⟨hy,i,(congrArg Prod.snd eqp).symm.trans (congrArg (fun s=>endExactAffineCompact s i) hr)⟩
    rw [E]
    exact AnalyticSet.iUnion hH
  · intro a x h
    let J := endExactClassQuotaIndex (U:=fun _=>Bool) F K a x
    let m (i : X) (d : Bool) := if d then (-1:ℝ) else 1
    let g (i : J) := endExact_affineTestReading (m i.1.1 i.1.2) 0
    let c (i : J) := endExactAffineReading i.1.2 (endExactAffineClassLabel K e i.1.1)
    apply (compact_quotas_iff_rational_support_tests g c
      (fun _=>(endExact_affineTestReading_continuous _ _).upperSemicontinuous)
      (endExact_affineTest_mix F K a x m (fun _ _=>0))).1
    refine ⟨endExactAffineClassLabel K e x,fun i=>?_⟩
    change endExactAffineReading i.1.2 (endExactAffineClassLabel K e i.1.1) ≤
      endExact_affineTestReading (if i.1.2 then -1 else 1) 0 (endExactAffineClassLabel K e x)
    rw [eq,(endExactAffineClassLabel_iff K e he x i.1.1).mpr (K.trans (K.symm h) i.2.2)]

/-- Restricting the certificate to two affine inequalities on the actual
unit interval preserves the exact arithmetic criterion. -/
theorem endExact_affineOnly_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    let := upgradeStandardBorel X
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
    ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
      (∀ j x y,F.r x y→(K j).r x y) → Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
      ∀ (m d c : J→X→Bool→ℝ), (∀ j,endExact_affineClassTests F (K j) (m j) (d j) (c j)) →
      ∃ (g : Diagram D→X) (p : J→unitInterval),Measurable g ∧
        (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
        ∀ j x i,c j (g x) i≤endExact_affineTestReading (m j (g x) i) (d j (g x) i) (p j) := by
  let := upgradeStandardBorel X
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec M.schedule
  constructor
  · intro hcut K hKa hK hRules m d c h
    let G := endMenuLiftedFS.{u,f} M.L b
    let Z := ULift.{f} (FS M.L b).carrier
    let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
    let _ : StandardBorelSpace (FS M.L b).carrier := fsStandard M.L b
    let := upgradeStandardBorel (FS M.L b).carrier
    let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ (FS M.L b).carrier).isClosedEmbedding.polishSpace
    let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{f} (FS M.L b).carrier))
    have hGb : MeasurableSet {p : Z×Z | G.r p.1 p.2} :=
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
    obtain ⟨center,g,mg,hg,hClass⟩ :=
      endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hK hRules
    obtain ⟨inD,minD,hinD⟩ := (M.initial b hb₀ le_rfl).1
    obtain ⟨outD,moutD,houtD⟩ := (M.initial b hb₀ le_rfl).2
    let R : BorelRelCopy G F :=
      ⟨g∘inD∘ULift.down,mg.comp (minD.comp measurable_down),fun x y=>
        ((hinD _ _).trans (hg _ _)).symm⟩
    have rK (j : J) (z : Z) : (K j).r center (R.run z) := hClass j (inD z.down)
    let Valid (j : J) (z : Z) (p : unitInterval) := ∀ i,c j (R.run z) i≤
      endExact_affineTestReading (m j (R.run z) i) (d j (R.run z) i) p
    have loc (j : J) : ∃ k : Z→unitInterval,Measurable k ∧
        (∀ x y,G.r x y→k x=k y) ∧ ∀ z,Valid j z (k z) :=
      endExact_compact_quotas_local_on_joint_copy F (K j) center G hGb.analyticSet R.run R.b
        (fun x y h'=>(R.rel x y).2 h') (rK j)
        (fun x i=>endExact_affineTestReading (m j x i) (d j x i)) (c j)
        (fun _ _=>(endExact_affineTestReading_continuous _ _).upperSemicontinuous)
        ((h j).1 center) (fun x _=>endExact_affineTest_mix F (K j) center x (m j) (d j)) ((h j).2 center)
    obtain ⟨l,p,ok⟩ := endExact_mixed_native_simultaneous G (endMenuLiftedFS_prime hcB hb₀ M)
      (fun _ : J=>unitInterval) Valid loc
    let H := R.run∘l.run∘ULift.up∘outD
    refine ⟨H,p,R.b.comp (l.b.comp (measurable_up.comp moutD)),?_,fun j z=>ok j (ULift.up (outD z))⟩
    intro x y
    exact (houtD x y).trans ((l.rel (ULift.up (outD x)) (ULift.up (outD y))).symm.trans ((R.rel _ _).symm))
  · intro H
    by_contra hfail
    obtain ⟨K,e,he,mK,hK,hRule,hAll⟩ := endExact_ordinal_countertests.{u,v,w,z,f,0} hc hb₀ hb S T Q hQ F hE hfail
    let m (_ : J) (_ : X) (i : Bool) := if i then (-1:ℝ) else 1
    let d (_ : J) (_ : X) (_ : Bool) : ℝ := 0
    let c (j : J) (x : X) (i : Bool) := endExactAffineReading i (endExactAffineClassLabel (K j) e x)
    obtain ⟨g,p,mg,hg,h⟩ := H K (fun j=>(mK j).analyticSet) hK hRule m d c
      (fun j=>endExact_affineClassTests_sharp F (K j) (mK j) e he.injective)
    apply (hAll g mg hg).1
    refine ⟨p,fun j x i=>?_⟩
    have hh := h j x i
    cases i <;> simpa [m,d,c,endExact_affineTestReading,endExactAffineReading] using hh

#print axioms endExact_affineOnly_iff

#print axioms endExact_affineClassTests_sharp

end
end InvariantsUniversality.Chapter18
