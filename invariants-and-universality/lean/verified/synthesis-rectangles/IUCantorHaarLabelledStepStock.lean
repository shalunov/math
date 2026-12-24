import IUCantorHaarTrialBaseStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

set_option maxHeartbeats 700000 in
theorem inherited_anchorPair_tendsto {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) {S : Finset Cantor} {u v : AnchorSlot S}
    (h : ((anchorSlotParent u).val,(anchorSlotParent v).val)∈goodDyadicPairs F)
    (hu : fairHaar (dyadicVerticalSection (SDiff.sdiff F (goodDyadicPairs F))
      (anchorSlotParent u).val)=0)
    (hv : fairHaar (dyadicVerticalSection (SDiff.sdiff F (goodDyadicPairs F))
      (anchorSlotParent v).val)=0)
    (hNe : anchorSlotParent u≠anchorSlotParent v) :
    Tendsto (fun L=>(parentOddTapeLaw (↑S : Type)).real
        {ω | (anchorSlotPoint L ω u,anchorSlotPoint L ω v)∉goodDyadicPairs F}) atTop (𝓝 0) := by
  rcases u with a|u <;> rcases v with b|v
  · have h' : (a.val,b.val)∈goodDyadicPairs F := h
    have he (L : ℕ) : {ω : ParentOddTapes (↑S : Type) |
        (anchorSlotPoint L ω (Sum.inl a),anchorSlotPoint L ω (Sum.inl b))∉goodDyadicPairs F} = ∅ := by
      ext ω; simp [anchorSlotPoint,h']
    simpa only [he,measureReal_empty] using (tendsto_const_nhds (x:=(0 : ℝ)))
  · have h' : (a.val,v.1.val)∈goodDyadicPairs F := h
    have hu' : fairHaar (dyadicVerticalSection (SDiff.sdiff F (goodDyadicPairs F)) a.val)=0 := hu
    change Tendsto (fun L=>(parentOddTapeLaw (↑S : Type)).real
      {ω | freshCantorChild L Subtype.val v ω∉dyadicVerticalSection (goodDyadicPairs F) a.val}) atTop (𝓝 0)
    exact mapped_bad_tendsto (parentOddTapeLaw (↑S : Type))
      (fun L=>haarCylinderProbability L v.1.val)
      (fun L=>freshCantorChild_preserving L Subtype.val v)
      (dyadicVerticalSection_measurable (goodDyadicPairs_measurable mF) a.val)
      (haar_sectional_goodPair_tendsto mF sF h' hu')
  · have hs := (goodDyadicPairs_symmetric mF sF _).mp h
    have hT := mapped_bad_tendsto _
      (fun L=>haarCylinderProbability L u.1.val)
      (fun L=>freshCantorChild_preserving L Subtype.val u)
      (dyadicVerticalSection_measurable (goodDyadicPairs_measurable mF) b.val)
      (haar_sectional_goodPair_tendsto mF sF hs hv)
    have he (L : ℕ) :
        {ω | freshCantorChild L Subtype.val u ω∉dyadicVerticalSection (goodDyadicPairs F) b.val} =
        {ω | (anchorSlotPoint L ω (Sum.inr u),anchorSlotPoint L ω (Sum.inl b))∉goodDyadicPairs F} := by
      ext ω
      exact not_congr (goodDyadicPairs_symmetric mF sF (b.val,freshCantorChild L Subtype.val u ω))
    simpa only [he] using hT
  · exact mapped_bad_tendsto _
      (fun L=>(haarCylinderProbability L u.1.val).prod (haarCylinderProbability L v.1.val))
      (fun L=>freshCantorPair_preserving L Subtype.val (fun e=>hNe (congrArg Prod.fst e)))
      (goodDyadicPairs_measurable mF) (haar_joint_goodPair_tendsto mF sF h)

theorem sectionVariation_small_bad_tendsto {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    {S : Finset Cantor} (u : (↑S : Type)×Fin 4)
    (h : Tendsto (fun L=>∫ x, sectionVariation F u.1.val x
      ∂haarCylinderProbability L u.1.val) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun L=>(parentOddTapeLaw (↑S : Type)).real
      {ω | δ<sectionVariation F u.1.val (freshCantorChild L Subtype.val u ω)}) atTop (𝓝 0) := by
  have hT := bounded_integral_bad_tendsto
    (fun L=>haarCylinderProbability L u.1.val) (sectionVariation_measurable mF _)
    (fun y=>⟨ENNReal.toReal_nonneg,measureReal_le_one⟩) h hδ
  have he (L : ℕ) : (parentOddTapeLaw (↑S : Type)).real
      {ω | δ<sectionVariation F u.1.val (freshCantorChild L Subtype.val u ω)} =
      (haarCylinderProbability L u.1.val).real {y | δ<sectionVariation F u.1.val y} := by
    rw [measureReal_def,measureReal_def]
    exact congrArg ENNReal.toReal ((freshCantorChild_preserving L Subtype.val u).measure_preimage
      ((sectionVariation_measurable mF u.1.val) (measurableSet_Ioi (a:=δ))).nullMeasurableSet)
  simpa only [he] using hT

theorem cantor_eventually_finite_cylinder_separation (S : Finset Cantor) :
    ∀ᶠ L : ℕ in atTop, ∀ a∈S,∀ b∈S,a≠b →
      Disjoint (PiNat.cylinder a L) (PiNat.cylinder b L) := by
  refine S.eventually_all.mpr fun a ha=> S.eventually_all.mpr fun b hb=> ?_
  by_cases h : a=b
  · exact Eventually.of_forall fun _ hd=>(hd h).elim
  obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ k,a k=b k from fun he=>h (funext he))
  filter_upwards [eventually_ge_atTop (k+1)] with L hL _
  rw [Set.disjoint_left]
  intro x hx hy
  have hlt := (Nat.lt_succ_self k).trans_le hL
  exact hk ((PiNat.mem_cylinder_iff.mp hx k hlt).symm.trans (PiNat.mem_cylinder_iff.mp hy k hlt))

theorem commonHaarSection_step_bound {F : ℕ→Set (Cantor×Cantor)} (m : ℕ)
    {S : Finset Cantor} (L : ℕ) (ω : ParentOddTapes (↑S : Type))
    {d δ : ℝ}
    (hδ : (Fintype.card ((↑S : Type)×Fin 4) : ℝ)*δ≤d)
    (h : ∀ u : (↑S : Type)×Fin 4, sectionVariation (F m) u.1.val
      (freshCantorChild L Subtype.val u ω)≤δ) :
    fairHaar.real (SDiff.sdiff (commonHaarSection F m S)
      (commonHaarSection F m (S∪freshFinset S L ω)))≤d := by
  let V (u : (↑S : Type)×Fin 4) :=
    SDiff.sdiff (dyadicVerticalSection (F m) u.1.val)
      (dyadicVerticalSection (F m) (freshCantorChild L Subtype.val u ω))
  have hSub : SDiff.sdiff (commonHaarSection F m S)
      (commonHaarSection F m (S∪freshFinset S L ω))⊆⋃ u,V u := by
    intro y hy
    have hyS := mem_commonHaarSection.mp hy.1
    by_contra hn
    apply hy.2
    refine mem_commonHaarSection.mpr fun a ha=>?_ 
    rcases Finset.mem_union.mp ha with ha|ha
    · exact hyS a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact Classical.byContradiction fun h=>hn (mem_iUnion.mpr
      ⟨u,hyS u.1.val u.1.property,h⟩)
  refine (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le V).trans ?_)
  calc
    (∑ u,fairHaar.real (V u)) ≤ ∑ _ : (↑S : Type)×Fin 4,δ := by
      refine Finset.sum_le_sum fun u _=> ?_
      have hsub : V u⊆symmDiff (dyadicVerticalSection (F m) (freshCantorChild L Subtype.val u ω))
          (dyadicVerticalSection (F m) u.1.val) := subset_union_right
      exact (measureReal_mono (μ:=fairHaar) hsub).trans (h u)
    _ = (Fintype.card ((↑S : Type)×Fin 4) : ℝ)*δ := by simp
    _ ≤ d := hδ

structure LabelledHaarAnchors (F : ℕ→Set (Cantor×Cantor)) where
  anchors : Finset Cantor
  live : anchors.Nonempty
  regular : ∀ a∈anchors, GoodHaarAnchor F a
  pairLabel : Cantor → Cantor → ℕ
  labelled : ∀ a∈anchors,∀ b∈anchors,a≠b → (a,b)∈goodDyadicPairs (F (pairLabel a b))

def HaarAnchorTransition {F : ℕ→Set (Cantor×Cantor)} (S T : LabelledHaarAnchors F) (L : ℕ) : Prop :=
  FiniteAnchorAdvance S.anchors T.anchors L ∧
    ∀ a∈S.anchors,∀ b∈S.anchors,a≠b → ∀ x∈T.anchors,∀ y∈T.anchors,
      x∈PiNat.cylinder a L → y∈PiNat.cylinder b L → T.pairLabel x y = S.pairLabel a b

theorem haar_labelled_anchor_step {F : ℕ→Set (Cantor×Cantor)} (mF : ∀ m, MeasurableSet (F m))
    (sF : ∀ m, SwapInvariant (F m)) (hF : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈⋃ m,F m)
    (S : LabelledHaarAnchors F) (J : Finset ℕ) (q : ℕ) {d : ℝ} (hd : 0<d) :
    ∃ L≥q,∃ T : LabelledHaarAnchors F,HaarAnchorTransition S T L ∧
      ∀ m∈J, fairHaar.real (SDiff.sdiff (commonHaarSection F m S.anchors)
        (commonHaarSection F m T.anchors))≤d := by
  let I := (↑S.anchors : Type)
  let U := I×Fin 4
  let W := ParentOddTapes I
  let Slot := AnchorSlot S.anchors
  let μ := parentOddTapeLaw I
  let ε : ℝ := d / (Fintype.card U + 1)
  have hε : 0<ε := by dsimp [ε]; positivity
  let labels (u v : Slot) := S.pairLabel (anchorSlotParent u).val (anchorSlotParent v).val
  let badPair (L : ℕ) (u v : Slot) : Set W :=
    {ω | anchorSlotParent u≠anchorSlotParent v ∧
      (anchorSlotPoint L ω u,anchorSlotPoint L ω v)∉goodDyadicPairs (F (labels u v))}
  let badVariation (L : ℕ) (m : ↑J) (u : U) : Set W :=
    {ω | ε<sectionVariation (F m.val) u.1.val (freshCantorChild L Subtype.val u ω)}
  let All := (Slot×Slot) ⊕ ((↑J : Type)×U)
  let bad (L : ℕ) (j : All) : Set W :=
    j.elim (fun v=>badPair L v.1 v.2) (fun u=>badVariation L u.1 u.2)
  let good (L : ℕ) : Set W :=
    {ω | Injective (anchorSlotPoint L ω : Slot→Cantor) ∧
       (∀ u : Slot, GoodHaarAnchor F (anchorSlotPoint L ω u)) ∧
       (∀ u v : Slot, u≠v → (anchorSlotPoint L ω u,anchorSlotPoint L ω v)∈goodPairBank F)}
  have hg (L : ℕ) : ∀ᵐ ω ∂μ, ω∈good L :=
    (anchorSlot_injective_ae S.anchors L).and
      (anchorSlot_goodPair_ae mF sF hF S.anchors S.regular
        (fun a ha b hb hne=>mem_iUnion.mpr ⟨S.pairLabel a b,S.labelled a ha b hb hne⟩) L)
  have hb (i : All) : Tendsto (fun L=>μ.real (bad L i)) atTop (𝓝 0) := by
    rcases i with ⟨u,v⟩|⟨m,u⟩
    · by_cases h : anchorSlotParent u=anchorSlotParent v
      · simp [bad,badPair,h]
      · simpa [bad,badPair,h] using inherited_anchorPair_tendsto (mF (labels u v)) (sF (labels u v))
          (S.labelled _ (anchorSlotParent u).property _ (anchorSlotParent v).property
            (fun e=>h (Subtype.ext e)))
          ((S.regular _ (anchorSlotParent u).property).2.1 (labels u v))
          ((S.regular _ (anchorSlotParent v).property).2.1 (labels u v)) h
    · exact sectionVariation_small_bad_tendsto (mF m.val) u
        ((S.regular u.1.val u.1.property).2.2 m.val) ε hε
  have hsep := cantor_eventually_finite_cylinder_separation S.anchors
  obtain ⟨q',hq'⟩ := eventually_atTop.mp hsep
  obtain ⟨L,hL,ω,hω,hBad⟩ := simultaneous_finite_measure_tests μ bad good hg hb (max q q')
  let A := S.anchors∪freshFinset S.anchors L ω
  have hS : FiniteAnchorAdvance S.anchors A L := freshFinset_advance S.anchors L ω
  let read (x : Cantor) : Slot :=
    if hx : x∈A then ((anchorSlot_eq_freshFinset L ω x).mp hx).choose
    else Sum.inl ⟨S.live.choose,S.live.choose_spec⟩
  have hread (x : Cantor) (hx : x∈A) : anchorSlotPoint L ω (read x)=x := by
    simp only [read,dite_eq_left hx]
    exact ((anchorSlot_eq_freshFinset L ω x).mp hx).choose_spec
  have hp (x : Cantor) (hx : x∈A) :
      x∈PiNat.cylinder (anchorSlotParent (read x)).val L := by
    have hh := anchorSlot_in_cylinder L ω (read x)
    rw [hread x hx] at hh
    exact hh
  have hAA (x y : Cantor) (hx : x∈A) (hy : y∈A) (hne : x≠y) : (x,y)∈goodPairBank F := by
    rw [← hread x hx,← hread y hy]
    exact hω.2.2 _ _ (fun e=>hne ((hread x hx).symm.trans ((congrArg (anchorSlotPoint L ω) e).trans (hread y hy))))
  let newLabel (x y : Cantor) : ℕ :=
    if anchorSlotParent (read x)≠anchorSlotParent (read y) then labels (read x) (read y)
    else if h : ∃ m,(x,y)∈goodDyadicPairs (F m) then h.choose else 0
  have nGood (x : Cantor) (hx : x∈A) : GoodHaarAnchor F x :=
    hread x hx ▸ hω.2.1 (read x)
  have nLabel (x y : Cantor) (hx : x∈A) (hy : y∈A) (hne : x≠y) :
      (x,y)∈goodDyadicPairs (F (newLabel x y)) := by
    by_cases h : anchorSlotParent (read x)≠anchorSlotParent (read y)
    · simp only [newLabel,ite_eq_left h]
      exact Classical.byContradiction fun hn => hBad (Sum.inl (read x,read y))
        ⟨h,by simpa only [hread x hx,hread y hy] using hn⟩
    · have he := mem_iUnion.mp (hAA x y hx hy hne)
      simp only [newLabel,ite_eq_right h,dite_eq_left he]
      exact he.choose_spec
  let T : LabelledHaarAnchors F := ⟨A,S.live.mono hS.1,nGood,newLabel,fun x hx y hy=>nLabel x y hx hy⟩
  have hUnique (a x : Cantor) (ha : a∈S.anchors) (hx : x∈A)
      (hd : x∈PiNat.cylinder a L) : anchorSlotParent (read x) = ⟨a,ha⟩ := by
    by_contra h
    have hh := hq' L ((le_max_right _ _).trans hL) _ (anchorSlotParent (read x)).property
      _ ha (fun e=>h (Subtype.ext e))
    exact Set.disjoint_left.mp hh (hp x hx) hd
  have hCard : (Fintype.card U : ℝ)*ε≤d := by
    dsimp [ε]
    have hN : (0:ℝ)<Fintype.card U+1 := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    nlinarith [hd.le]
  refine ⟨L,(le_max_left _ _).trans hL,T,⟨hS,?_⟩,?_⟩
  · intro a ha b hb hne x hx y hy hcx hcy
    change newLabel x y=_
    have e1 := hUnique a x ha hx hcx
    have e2 := hUnique b y hb hy hcy
    simp [newLabel, labels,e1,e2,hne]
  · intro m hm
    exact commonHaarSection_step_bound m L ω hCard
      (fun u=>le_of_not_gt (hBad (Sum.inr (⟨m,hm⟩,u))))

#print axioms inherited_anchorPair_tendsto
#print axioms commonHaarSection_step_bound
#print axioms haar_labelled_anchor_step

end
end InvariantsUniversality.Chapter4.Eggleston
