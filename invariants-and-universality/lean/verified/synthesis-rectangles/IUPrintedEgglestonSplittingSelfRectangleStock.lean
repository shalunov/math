import IUCantorHaarLabelledStepStock
import IUPrintedEgglestonCategoryStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def dyadicBudget (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem dyadicBudget_pos (n : ℕ) : 0<dyadicBudget n :=
  pow_pos (by norm_num) _

theorem dyadicBudget_le_one (n : ℕ) : dyadicBudget n≤1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadicBudget_shrinks (n : ℕ) : dyadicBudget (n+1)<dyadicBudget n := by
  unfold dyadicBudget
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (by norm_num) _) (by norm_num)

structure HaarAnchorFusion (F : ℕ→Set (Cantor×Cantor)) where
  geometry : CantorFusion
  width_monotone : Monotone geometry.width
  states : ℕ→LabelledHaarAnchors F
  state_anchors : ∀ n, (states n).anchors=geometry.anchors n
  transition : ∀ n, HaarAnchorTransition (states n) (states (n+1)) (geometry.width n)
  sectionIndex : ℕ → ℕ
  sectionStart : ∀ j, 1-dyadicBudget j < fairHaar.real (commonHaarSection F (sectionIndex j) (geometry.anchors j))
  sectionRate : ∀ n j, j≤n → fairHaar.real (SDiff.sdiff
      (commonHaarSection F (sectionIndex j) (geometry.anchors n))
      (commonHaarSection F (sectionIndex j) (geometry.anchors (n+1))))≤
    dyadicBudget n-dyadicBudget (n+1)

theorem build_haarAnchorFusion (F : ℕ→Set (Cantor×Cantor)) (hF : Monotone F)
    (cF : ∀ m, IsClosed (F m)) (sF : ∀ m, SwapInvariant (F m))
    (fulF : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈⋃ m,F m) :
    Nonempty (HaarAnchorFusion F) := by
  let mF (m : ℕ) := (cF m).measurableSet
  let I := LabelledHaarAnchors F × ℕ × (ℕ→ℕ)
  have hStart (n : ℕ) (S : LabelledHaarAnchors F) :
      ∃ m, 1-dyadicBudget n<fairHaar.real (commonHaarSection F m S.anchors) := by
    have hε : 0≤1-dyadicBudget n := sub_nonneg.mpr (dyadicBudget_le_one n)
    have hl : ENNReal.ofReal (1-dyadicBudget n) < 1 := by
      rw [←ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).mpr (sub_lt_self _ (dyadicBudget_pos n))
    obtain ⟨m,hm⟩ := commonHaarSection_gain hF cF S.anchors S.regular _ hl
    have hh : (ENNReal.ofReal (1-dyadicBudget n)).toReal <
        (fairHaar (commonHaarSection F m S.anchors)).toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hm
    exact ⟨m,by simpa [measureReal_def,ENNReal.toReal_ofReal hε] using hh⟩
  let update (n : ℕ) (s : I) : ℕ→ℕ :=
    Function.update s.2.2 n ((hStart n s.1).choose)
  let step (n : ℕ) (s : I) := haar_labelled_anchor_step mF sF fulF s.1
    ((Finset.range (n+1)).image (update n s)) (max n s.2.1) (sub_pos.mpr (dyadicBudget_shrinks n))
  let next (n : ℕ) (s : I) : I :=
    ((step n s).choose_spec.2.choose,(step n s).choose,update n s)
  obtain ⟨a,ha⟩ := (haar_goodAnchor_ae F mF sF fulF).exists
  let a0 : LabelledHaarAnchors F := ⟨{a},Finset.singleton_nonempty a,by simpa using ha,fun _ _=>0,by simp⟩
  let s : ℕ→I := Nat.rec (a0,0,fun _=>0) next
  let sL (n : ℕ) := (step n (s n)).choose
  have sLt (n : ℕ) : max n (s n).2.1≤sL n := (step n (s n)).choose_spec.1
  have hM (n : ℕ) : sL n≤sL (n+1) := (le_max_right _ _).trans (sLt (n+1))
  have hStep (n : ℕ) : HaarAnchorTransition (s n).1 (s (n+1)).1 (sL n) :=
    (step n (s n)).choose_spec.2.choose_spec.1
  let G : CantorFusion := ⟨fun n=>(s n).1.anchors,a0.live,sL,fun n=>(le_max_left _ _).trans (sLt n),
    fun n=>(hStep n).1.1,fun n=>(hStep n).1.2.1,fun n=>(hStep n).1.2.2⟩
  let M (j : ℕ) := update j (s j) j
  have stable (n : ℕ) : ∀ j≤n,update n (s n) j=M j := by
    induction n with
    | zero =>
      intro j hj
      have : j=0 := by omega
      subst j
      rfl
    | succ n ih =>
      intro j hj
      by_cases h : j=n+1
      · subst j
        rfl
      · have hjn : j≤n := by omega
        have e : (s (n+1)).2.2 = update n (s n) := rfl
        change Function.update (s (n+1)).2.2 (n+1) _ j=M j
        rw [Function.update_of_ne h,e,ih j hjn]
  refine ⟨⟨G,monotone_nat_of_le_succ hM,fun n=>(s n).1,fun _=>rfl,hStep,M,?_,?_⟩⟩
  · intro j
    change 1-dyadicBudget j < fairHaar.real (commonHaarSection F
      (Function.update (s j).2.2 j ((hStart j (s j).1).choose) j) ((s j).1.anchors))
    simpa only [Function.update_self] using (hStart j (s j).1).choose_spec
  · intro n j hj
    have hm : M j∈(Finset.range (n+1)).image (update n (s n)) :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),stable n j hj⟩
    exact (step n (s n)).choose_spec.2.choose_spec.2 (M j) hm

namespace HaarAnchorFusion

theorem limit_pair_condition {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F)
    (cF : ∀ m, IsClosed (F m)) {G : Set (Cantor×Cantor)} (fG : ∀ m,F m⊆G) :
    DistinctSquareCondition E.geometry.limit G := by
  intro x y hx hy hne
  let A := E.geometry
  let a := A.chooseAnchor hx
  let b := A.chooseAnchor hy
  obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ k,x k=y k from fun h=>hne (funext h))
  let m (n : ℕ) := (E.states n).pairLabel (a n) (b n)
  have hab (n : ℕ) (hn : k+1≤n) : a n≠b n :=
    A.chooseAnchor_ne_of_coordinate hx hy k hk ((Nat.lt_succ_self k).trans_le (hn.trans (A.grows n)))
  have hChoice (n : ℕ) (hn : k+1≤n) : m (n+1)=m n := by
    refine (E.transition n).2 (a n) ?_ (b n) ?_ (hab n hn) (a (n+1)) ?_ (b (n+1)) ?_
      (A.chooseAnchor_descent E.width_monotone hx n) (A.chooseAnchor_descent E.width_monotone hy n) <;>
      rw [E.state_anchors] <;> first | exact A.chooseAnchor_mem hx _ | exact A.chooseAnchor_mem hy _
  have same (n : ℕ) (hn : k+1≤n) : m n=m (k+1) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hChoice n hn).trans ih
  have hV : ∀ᶠ n : ℕ in atTop,(a n,b n)∈F (m (k+1)) := by
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    rw [←same n hn]
    exact goodDyadicPairs_subset _ ((E.states n).labelled (a n)
      (E.state_anchors n ▸ A.chooseAnchor_mem hx n) (b n)
      (E.state_anchors n ▸ A.chooseAnchor_mem hy n) (hab n hn))
  have hLim : Tendsto (fun n=>(a n,b n)) atTop (𝓝 (x,y)) :=
    (A.chooseAnchor_tendsto hx).prodMk_nhds (A.chooseAnchor_tendsto hy)
  exact fG _ ((cF _).mem_of_tendsto hLim hV)

def stableSection {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F) (j : ℕ) : Set Cantor :=
  ⋂ n, commonHaarSection F (E.sectionIndex j) (E.geometry.anchors n)

theorem stableSection_closed {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F)
    (cF : ∀ m, IsClosed (F m)) (j : ℕ) : IsClosed (E.stableSection j) :=
  isClosed_iInter fun n=>commonHaarSection_closed cF _ (E.geometry.anchors n)

theorem stableSection_mass {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F)
    (cF : ∀ m, IsClosed (F m)) (j : ℕ) :
    1-2*dyadicBudget j≤fairHaar.real (E.stableSection j) := by
  let C (n : ℕ) := commonHaarSection F (E.sectionIndex j) (E.geometry.anchors n)
  have aC : Antitone C := (commonHaarSection_antitone _).comp_monotone E.geometry.anchors_perm
  have mC (n : ℕ) := (commonHaarSection_closed cF (E.sectionIndex j) (E.geometry.anchors n)).measurableSet
  have h (n : ℕ) (hn : j≤n) :
      1-2*dyadicBudget j+dyadicBudget n≤fairHaar.real (C n) := by
    induction n, hn using Nat.le_induction with
    | base => linarith [E.sectionStart j]
    | succ n hn ih =>
      have hs := E.sectionRate n j hn
      change fairHaar.real (SDiff.sdiff (C n) (C (n+1)))≤_ at hs
      rw [measureReal_sdiff (aC (Nat.le_succ n)) (mC (n+1))] at hs
      linarith
  have hl : Tendsto (fun n=>fairHaar.real (C n)) atTop (𝓝 (fairHaar.real (E.stableSection j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n=>(mC n).nullMeasurableSet) aC ⟨0,measure_ne_top _ _⟩)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards [eventually_ge_atTop j] with n hn
  linarith [h n hn,dyadicBudget_pos n]

theorem stableSection_pair {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F)
    (cF : ∀ m, IsClosed (F m)) (j : ℕ) {x y : Cantor}
    (hx : x∈E.geometry.limit) (hy : y∈E.stableSection j) :
    (x,y)∈F (E.sectionIndex j) :=
  (cF _).mem_of_tendsto ((E.geometry.chooseAnchor_tendsto hx).prodMk_nhds tendsto_const_nhds)
    (Eventually.of_forall fun n=>mem_commonHaarSection.mp (mem_iInter.mp hy n)
      (E.geometry.chooseAnchor hx n) (E.geometry.chooseAnchor_mem hx n))

theorem stableSection_union_ae {F : ℕ→Set (Cantor×Cantor)} (E : HaarAnchorFusion F)
    (cF : ∀ m, IsClosed (F m)) : ∀ᵐ y ∂fairHaar, y∈⋃ j,E.stableSection j := by
  let B := ⋃ j,E.stableSection j
  have hLim : Tendsto (fun j=>1-2*dyadicBudget j) atTop (𝓝 (1 : ℝ)) := by
    simpa [dyadicBudget] using (tendsto_const_nhds (x:=(1 : ℝ))).sub
      ((tendsto_const_nhds (x:=(2 : ℝ))).mul dyadicBudget_tendsto)
  have hMass : 1≤fairHaar.real B :=
    le_of_tendsto hLim (Eventually.of_forall fun j=>(E.stableSection_mass cF j).trans
      (measureReal_mono (subset_iUnion E.stableSection j)))
  have hOne : fairHaar B=1 := by
    apply le_antisymm prob_le_one
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top _ _)).mp
      (by simpa only [measureReal_def,ENNReal.toReal_one] using hMass)
  exact (ae_mem_iff_measure_eq (MeasurableSet.iUnion
    (fun j=>(E.stableSection_closed cF j).measurableSet)).nullMeasurableSet).mpr
    (hOne.trans measure_univ.symm)

end HaarAnchorFusion

def IsCantorFσ (H : Set Cantor) : Prop := ∃ C : ℕ→Set Cantor,(∀ n,IsClosed (C n)) ∧ H=⋃ n,C n

theorem printed_splitting_self_rectangle_measure {G : Set (Cantor×Cantor)}
    (hG : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈G) :
    ∃ T : Set CantorNode,∃ H : Set Cantor,IsCantorFσ H ∧
      (∀ᵐ y ∂fairHaar,y∈H) ∧ SplittingSelfRectangle G H T := by
  obtain ⟨F,mF,fF,fulF⟩ := haar_symmetric_compact_exhaustion hG
  let cF (n : ℕ) := (fF n).1.isClosed
  let fG (n : ℕ) := (fF n).2.1
  obtain ⟨E⟩ := build_haarAnchorFusion F mF cF (fun n=>(fF n).2.2) fulF
  let K := E.geometry.limit
  let H := K ∪ ⋃ j,E.stableSection j
  let T := cantorPrefixTree K
  refine ⟨T,H,?_,(E.stableSection_union_ae cF).mono fun _ h=>Or.inr h,
    E.geometry.limit_prefixTree_splits E.width_monotone,?_⟩
  · let C : ℕ→Set Cantor := fun n=>match n with
      | 0 => K
      | j+1 => E.stableSection j
    refine ⟨C,?_ ,?_⟩
    · intro j
      cases j with
      | zero => exact E.geometry.limit_closed
      | succ j => exact E.stableSection_closed cF j
    · ext y
      constructor
      · rintro (h|h)
        · exact mem_iUnion.mpr ⟨0,h⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨j+1,hj⟩
      · intro hy
        obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        cases j with
        | zero => exact Or.inl hj
        | succ j => exact Or.inr (mem_iUnion.mpr ⟨j,hj⟩)
  · have hBody : CantorTreeBody T=K := cantorPrefixTree_body E.geometry.limit_closed
    rw [hBody]
    refine ⟨subset_union_left,?_⟩
    intro x y hx hy hne
    rcases hy with hy|hy
    · exact E.limit_pair_condition cF fG hx hy hne
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact fG _ (E.stableSection_pair cF j hx hj)

theorem printed_splitting_self_rectangles_4_7_1 (G : Set (Cantor×Cantor)) :
    (G∈residual (Cantor×Cantor) →
      ∃ T : Set CantorNode, ∃ H : Set Cantor, IsGδ H ∧ Dense H ∧ SplittingSelfRectangle G H T) ∧
    ((∀ᵐ p ∂fairHaar.prod fairHaar,p∈G) →
      ∃ T : Set CantorNode,∃ H : Set Cantor,IsCantorFσ H ∧
        (∀ᵐ y ∂fairHaar,y∈H) ∧ SplittingSelfRectangle G H T) :=
  ⟨printed_splitting_self_rectangle_category,printed_splitting_self_rectangle_measure⟩

#print axioms build_haarAnchorFusion
#print axioms HaarAnchorFusion.stableSection_mass
#print axioms printed_splitting_self_rectangles_4_7_1

end
end InvariantsUniversality.Chapter4.Eggleston
