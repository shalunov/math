import IUMarkedPowerPCPStock
import IUMarkedFreezeClassificationClauseIIStock
import IUPrintedErasureFirstReflectionStock

/-!
§9.4.1(iv), marked-roster classification (mr:classification).
The PCP* bound cited in marked-roster.tex, line 173, is the observation
after Shani, Definition 4.18 (countable-products.pdf, p. 19), applying
the countable-set coding of Proposition 4.6(1) to the raw projections.
-/

namespace InvariantsUniversality.MarkedFreeze
open Set Function MeasureTheory MarkedRank
open HKLColoring (graphOf exists_invariant_borel_separator)
open Chapter4.Interval.ErasureReflection (analytic_countable_sections_borel_envelope)

noncomputable section

/-- For one raw projection, keep a countable Borel invariant list of
possible values which includes the projection and stays inside its
coordinate class. The raw projection graph itself is only analytic. -/
private theorem pcpStarCoordinateList {P Y : Type*}
    [MeasurableSpace P] [StandardBorelSpace P] [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid P) (F : Setoid Y) (p : P → Y)
    (hE : MeasurableSet (graphOf E)) (hF : MeasurableSet (graphOf F)) (hp : Measurable p)
    (hom : ∀ x y, E x y → F (p x) (p y))
    (hc : ∀ x, {z | ∃ y, E x y ∧ p y = z}.Countable) :
    ∃ c : P → RankOne, Measurable c ∧
      (∀ x y, E x y → jOne (c x) (c y)) ∧
      (∀ x y, jOne (c x) (c y) → F (p x) (p y)) := by
  let := upgradeStandardBorel P
  let := upgradeStandardBorel Y
  let A : Set (P × Y) := {q | ∃ y, E q.1 y ∧ p y = q.2}
  have hA : AnalyticSet A := by
    have he : A = (fun q : P × P => (q.1, p q.2)) '' graphOf E := by
      ext ⟨x,z⟩
      constructor
      · rintro ⟨y,hxy,rfl⟩
        exact ⟨(x,y),hxy,rfl⟩
      · rintro ⟨⟨x',y⟩,hxy,e⟩
        have ex : x' = x := congrArg Prod.fst e
        subst x'
        exact ⟨y,hxy,congrArg Prod.snd e⟩
    rw [he]
    exact hE.analyticSet_image (measurable_fst.prodMk (hp.comp measurable_snd))
  obtain ⟨B,hB,hsub,hcount⟩ := analytic_countable_sections_borel_envelope hA hc
  -- Impose the coordinate class constraint before invariant separation.
  let C : Set (P × Y) := B ∩ {q | F (p q.1) q.2}
  have hC : MeasurableSet C :=
    hB.inter (hF.preimage ((hp.comp measurable_fst).prodMk measurable_snd))
  let R : Setoid (P × Y) := {
    r a b := E a.1 b.1 ∧ a.2 = b.2
    iseqv := ⟨fun _ => ⟨E.refl _,rfl⟩, fun h => ⟨E.symm h.1,h.2.symm⟩,
      fun h k => ⟨E.trans h.1 k.1,h.2.trans k.2⟩⟩ }
  have hR : MeasurableSet (graphOf R) :=
    (hE.preimage ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hsep : ∀ a ∈ A, ∀ b ∈ Cᶜ, ¬ R a b := by
    rintro a ⟨y,hay,hy⟩ b hb ⟨hab,e⟩
    have hby := E.trans (E.symm hab) hay
    have ey : p y = b.2 := hy.trans e
    exact hb ⟨hsub ⟨y,hby,ey⟩,show F (p b.1) b.2 from ey ▸ hom b.1 y hby⟩
  obtain ⟨H,hAH,hdis,hH,hinv⟩ :=
    exists_invariant_borel_separator hR.analyticSet hA hC.compl.analyticSet hsep
  have hHC : H ⊆ C := disjoint_compl_right_iff_subset.mp hdis
  have hcnt (x : P) : {z | (x,z) ∈ H}.Countable :=
    (hcount x).mono (fun _ h => (hHC h).1)
  have hself (x : P) : (x,p x) ∈ H := hAH ⟨x,E.refl x,rfl⟩
  obtain ⟨e,he,hcover⟩ := LusinNovikov.exists_total_borel_enumerator hH hcnt
    (fun x => ⟨p x,hself x⟩)
  obtain ⟨f,hf,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let c (x : P) : RankOne := f ∘ (fun n => e n x)
  have exactRange (x y : P) : jOne (c x) (c y) ↔ ∀ z, (x,z) ∈ H ↔ (y,z) ∈ H := by
    unfold jOne c
    rw [range_comp,range_comp,hi.image_injective.eq_iff,Set.ext_iff]
    exact forall_congr' fun z => iff_congr (hcover x z).symm (hcover y z).symm
  refine ⟨c,measurable_pi_iff.mpr (fun n => hf.comp (he n)),?_,?_⟩
  · intro x y hxy
    exact (exactRange x y).mpr fun z =>
      ⟨fun h => hinv (x,z) h (y,z) ⟨hxy,rfl⟩,
       fun h => hinv (y,z) h (x,z) ⟨E.symm hxy,rfl⟩⟩
  · intro x y hxy
    exact (hHC (((exactRange x y).mp hxy (p y)).mpr (hself y))).2

/-- The comparison on the actual Borel restriction of the product. -/
def pcpStarRel {X : ℕ → Type*} (F : ∀ i, Setoid (X i)) (D : Set (∀ i, X i))
    (x y : D) : Prop := ∀ i, F i (x.val i) (y.val i)

/-- Shani's PCP* upper bound used in §9.4.1(iv). No Borel enumerations
of raw projections or countability of ambient factor classes are assumed. -/
theorem pcpStar_to_jOne {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] {F : ∀ i, Setoid (X i)} {D : Set (∀ i, X i)}
    (h : IsPCPStar F D) : BorelRed (pcpStarRel F D) jOne := by
  let : StandardBorelSpace D := h.1.standardBorel
  let E : Setoid D := {
    r := pcpStarRel F D
    iseqv := ⟨fun _ i => (F i).refl _, fun hxy i => (F i).symm (hxy i),
      fun hxy hyz i => (F i).trans (hxy i) (hyz i)⟩ }
  let p (i : ℕ) (x : D) := x.val i
  have hp (i : ℕ) : Measurable (p i) := (measurable_pi_apply i).comp measurable_subtype_coe
  have hE : MeasurableSet (graphOf E) := by
    rw [show graphOf E = ⋂ i, {q : D × D | F i (p i q.1) (p i q.2)} by
      ext q
      simp only [graphOf,mem_ofPred_eq,mem_iInter]
      rfl]
    exact MeasurableSet.iInter fun i => (h.2.1 i).preimage
      (((hp i).comp measurable_fst).prodMk ((hp i).comp measurable_snd))
  choose c hc preserve reflect using fun i =>
    pcpStarCoordinateList E (F i) (p i) hE (h.2.1 i) (hp i)
      (fun _ _ hxy => hxy i) (fun x => h.2.2 x i)
  refine ⟨fun x => joinRanges (fun i => c i x),measurable_joinRanges.comp
    (measurable_pi_iff.mpr hc),fun x y => ?_⟩
  rw [joinRanges_exact]
  exact ⟨fun hxy i => preserve i x y hxy, fun hxy i => reflect i x y (hxy i)⟩

/-- A presentation of the degree requires reductions in both directions. -/
def markedPCPStar (I : BorelNatIdeal) : Prop :=
  ∃ (X : ℕ → Type) (_m : ∀ i, MeasurableSpace (X i)) (_s : ∀ i, StandardBorelSpace (X i))
    (F : ∀ i, Setoid (X i)) (D : Set (∀ i, X i)),
    IsPCPStar F D ∧ BorelRed (IdealHead I) (pcpStarRel F D) ∧
      BorelRed (pcpStarRel F D) (IdealHead I)

end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.pcpStar_to_jOne
