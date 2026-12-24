import IUPrintedActualOrdinaryVertexTrialsStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
variable (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)

abbrev IsOrdinaryNextLeg (l b : Bool) : Prop :=
  b≠l ∨ (U.endpointPair l).extra l=false

theorem IsOrdinaryNextLeg.notExtra {l b : Bool} (H : U.IsOrdinaryNextLeg l b) :
    (U.endpointPair l).extra b=false := by
  rcases H with hb|h
  · cases l <;> cases b
    · exact (hb rfl).elim
    · exact U.no_extra_on_middle_left
    · exact U.no_extra_on_middle_right
    · exact (hb rfl).elim
  · by_cases hb : b=l
    · simpa [hb] using h
    · cases l <;> cases b
      · exact (hb rfl).elim
      · exact U.no_extra_on_middle_left
      · exact U.no_extra_on_middle_right
      · exact (hb rfl).elim

theorem nextOrdinary_childAt_plain {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) :
    (U.endpointPair l).childAt k r b = .plain := by
  have h1 : k.1+1<r.1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact lt_add_one _
  have h0 := (lt_add_one k.1).trans h1
  simp [PairWindowSpec.childAt,h0.ne',h1.ne',H.notExtra]

def nextOrdinaryVertexTrial {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (n : ℕ) : ℕ :=
  (actualPairRankPosition S (U.endpointPair l) k r b).symm
    (p,Eq.mpr (congrArg PairChildSpec.Digit (U.nextOrdinary_childAt_plain k hr l b H)) n)

theorem nextOrdinaryVertexTrial_injective {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) :
    Injective (U.nextOrdinaryVertexTrial S k hr l b H p) := by
  intro i j h
  have he := (actualPairRankPosition S (U.endpointPair l) k r b).symm.injective h
  have hf := congrArg Prod.snd he
  exact ((Equiv.cast (congrArg PairChildSpec.Digit (U.nextOrdinary_childAt_plain k hr l b H))).symm).injective hf

theorem nextOrdinaryVertexTrial_parentSlot {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (n : ℕ) :
    (scheduleNode S r).parentSlot (U.nextOrdinaryVertexTrial S k hr l b H p n) = p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k r b)]
  change ((actualPairRankPosition S (U.endpointPair l) k r b)
    ((actualPairRankPosition S (U.endpointPair l) k r b).symm _)).1=p
  simp

theorem nextOrdinaryVertexTrial_actualParent {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (n : ℕ)
    (P : ParentSpec r) (hP : parentSpec ((printedDiagramSpec S).shape r) = some P) :
    P.parent (U.nextOrdinaryVertexTrial S k hr l b H p n) = (scheduleNode S r).physicalParentCode p := by
  rw [(printedDiagramAddressData S).nodeParent] at hP
  change (scheduleNode S r).parent=some P at hP
  rw [←NodeChart.parentSlot_isParent (scheduleNode S r) hP,
    U.nextOrdinaryVertexTrial_parentSlot S k hr l b H]

theorem nextOrdinary_pred_eq {q r : Rank a} (h : q.1+1=r.1) (hr : r.1=k.1+2) :
    q.1=k.1+1 := by
  apply Order.succ_injective
  simpa only [Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using h.trans hr

theorem nextOrdinary_rank_gt {r : Rank a} (hr : r.1=k.1+2) : k.1<r.1 := by
  rw [hr,←one_add_one_eq_two,←add_assoc]
  exact (lt_add_one _).trans (lt_add_one _)

theorem nextOrdinary_rank_not_limit {r : Rank a} (hr : r.1=k.1+2) : ¬ IsSuccLimit r.1 := by
  intro H
  apply H.succ_ne (k.1+1)
  simpa [Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using hr.symm

theorem nextOrdinary_incoming_reflect (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hr : r.1=k.1+2)
    (l b : Bool) (H : U.IsOrdinaryNextLeg l b) (i j x y : ℕ)
    (e : Quot.mk (U.bitSiteStep S k q r h) (l,b,i,j)=Quot.mk (U.bitSiteStep S k q r h) (l,b,x,y)) :
    (i,j)=(x,y) := by
  have hq : q.1=k.1+1 := nextOrdinary_pred_eq k h hr
  have ee := congrArg (U.nextPhysicalNameOnQuotient S gap k q r h hq hr) e
  change U.nextPhysicalBitName S k q r hq hr (l,b,i,j) =
    U.nextPhysicalBitName S k q r hq hr (l,b,x,y) at ee
  by_cases he : b=l
  · subst b
    rw [U.nextPhysicalBitName_endpoint,U.nextPhysicalBitName_endpoint] at ee
    have hNot : ¬ (U.endpointPair l).extra l=true := by simp [H.notExtra]
    simp only [actualEndpointNextOwner,dite_eq_right hNot] at ee
    obtain ⟨_,er,ei⟩ := PrintedThreeTowerBit.endpointAbove.inj ee
    refine Prod.ext ei ((U.endpointSuccessorPosition S k q hq l).injective ?_)
    exact U.endpointRow_jointInjective l (scheduleNode S q).physicalParentCode er
  · have hb : b = !l := by cases l <;> cases b <;> simp_all
    subst b
    rw [U.nextPhysicalBitName_middle,U.nextPhysicalBitName_middle] at ee
    dsimp only [actualMiddleNextOwner] at ee
    obtain ⟨er,ei⟩ := PrintedThreeTowerBit.middleAbove.inj ee
    have eI : i=x := by
      cases l
      · exact ei
      · exact ((U.switchWholeTower S k).perm r).symm.injective ei
    refine Prod.ext eI ((U.middleSuccessorPosition S k q hq l).injective ?_)
    exact U.bitRow_jointInjective (scheduleNode S q).physicalParentCode er
abbrev NextOrdinarySlot {r : Rank a} (F : OrdinaryVertexPattern r) := F.lower ⊕ F.upper

def nextOrdinaryTrialSite {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) : NextOrdinarySlot F → ActualMasterSite U S k
  | .inl i => .bit i.1.1.1 r i.1.1.2
      (Quot.mk _ (l,b,U.nextOrdinaryVertexTrial S k hr l b H p n,i.1.2))
  | .inr i => .bit r i.1.1.1 i.1.1.2
      (Quot.mk _ (l,b,i.1.2,U.nextOrdinaryVertexTrial S k hr l b H p n))

theorem nextOrdinaryTrialSite_no_aliases (gap : PrintedWidthTwo (L:=L) a) {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) :
    Injective (fun z : ℕ × NextOrdinarySlot F=>U.nextOrdinaryTrialSite S k hr l b H p F z.1 z.2) := by
  let t := U.nextOrdinaryVertexTrial S k hr l b H p
  have ht := U.nextOrdinaryVertexTrial_injective S k hr l b H p
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  rcases x with i|i <;> rcases y with j|j
  · obtain ⟨eq,_,eb⟩ := ActualMasterSite.bit.inj e
    have he : i.1.1 = j.1.1 := Subtype.ext eq
    have zz : Quot.mk (U.bitSiteStep S k i.1.1.1 r i.1.1.2) (l,b,t n,i.1.2) =
        Quot.mk (U.bitSiteStep S k i.1.1.1 r i.1.1.2) (l,b,t m,j.1.2) := by
      have ee (q v : OrdinaryIncoming r) (h : q=v)
          (z₁ z₂ : ℕ) (H : HEq (Quot.mk (U.bitSiteStep S k q.1 r q.2) (l,b,t n,z₁))
            (Quot.mk (U.bitSiteStep S k v.1 r v.2) (l,b,t m,z₂))) :
          Quot.mk (U.bitSiteStep S k q.1 r q.2) (l,b,t n,z₁) =
            Quot.mk (U.bitSiteStep S k q.1 r q.2) (l,b,t m,z₂) := by
        subst v
        exact eq_of_heq H
      exact ee _ _ he _ _ eb
    have e' := U.nextOrdinary_incoming_reflect S k gap _ _ i.1.1.2 hr l b H _ _ _ _ zz
    have eV : i=j := Subtype.ext (Prod.ext he (congrArg (fun z : ℕ×ℕ=>z.2) e'))
    exact Prod.ext (ht (congrArg Prod.fst e')) (by rw [eV])
  · have eq := (ActualMasterSite.bit.inj e).1
    exact ((lt_add_one i.1.1.1.1).ne' (i.1.1.2.trans (congrArg Subtype.val eq.symm))).elim
  · have eq := (ActualMasterSite.bit.inj e).1
    exact ((lt_add_one j.1.1.1.1).ne' (j.1.1.2.trans (congrArg Subtype.val eq))).elim
  · obtain ⟨_,eq,eb⟩ := ActualMasterSite.bit.inj e
    have he : i.1.1 = j.1.1 := Subtype.ext eq
    have zz : Quot.mk (U.bitSiteStep S k r i.1.1.1 i.1.1.2) (l,b,i.1.2,t n) =
        Quot.mk (U.bitSiteStep S k r i.1.1.1 i.1.1.2) (l,b,j.1.2,t m) := by
      have ee (q v : OrdinaryOutgoing r) (h : q=v)
          (z₁ z₂ : ℕ) (H : HEq (Quot.mk (U.bitSiteStep S k r q.1 q.2) (l,b,z₁,t n))
            (Quot.mk (U.bitSiteStep S k r v.1 v.2) (l,b,z₂,t m))) :
          Quot.mk (U.bitSiteStep S k r q.1 q.2) (l,b,z₁,t n) =
            Quot.mk (U.bitSiteStep S k r q.1 q.2) (l,b,z₂,t m) := by
        subst v
        exact eq_of_heq H
      exact ee _ _ he _ _ eb
    have hgt : k.1+2 < i.1.1.1.1 := hr ▸ (lt_add_one r.1).trans_eq i.1.1.2
    have e' := U.ordinary_physical_bit_reflect S k _ _ i.1.1.2
      (nextOrdinary_rank_gt k hr) hgt.ne' l b _ _ _ _ zz
    have eV : i=j := Subtype.ext (Prod.ext he (congrArg Prod.fst e'))
    exact Prod.ext (ht (congrArg Prod.snd e')) (by rw [eV])
def nextOrdinaryTrialOpen {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : NextOrdinarySlot F) :
    Set ((U.nextOrdinaryTrialSite S k hr l b H p F n x).Fibre) :=
  match x with
  | .inl i => {F.lowerValue i}
  | .inr i => {F.upperValue i}

theorem nextOrdinaryTrialOpen_isOpen {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : NextOrdinarySlot F) : IsOpen (U.nextOrdinaryTrialOpen S k hr l b H p F n x) := by
  rcases x with i|j
  · change IsOpen ({F.lowerValue i} : Set Bool)
    exact isOpen_discrete _
  · change IsOpen ({F.upperValue j} : Set Bool)
    exact isOpen_discrete _

theorem nextOrdinaryTrialOpen_nonempty {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : NextOrdinarySlot F) : (U.nextOrdinaryTrialOpen S k hr l b H p F n x).Nonempty := by
  rcases x with i|j
  · exact singleton_nonempty _
  · exact singleton_nonempty _

theorem nextOrdinaryTrial_matches_actual_pattern {r : Rank a} (hr : r.1=k.1+2) (l b : Bool)
    (H : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (A : ActualMasterBank U S k) :
    (∀ j, A (U.nextOrdinaryTrialSite S k hr l b H p F n j)∈U.nextOrdinaryTrialOpen S k hr l b H p F n j) ↔
    U.OrdinaryVertexRealizes S k A l b F (U.nextOrdinaryVertexTrial S k hr l b H p n) := by
  constructor
  · intro h
    exact ⟨fun j=>h (.inl j),fun j=>h (.inr j),fun j=>(nextOrdinary_rank_not_limit k hr j.1.1.down).elim⟩
  · rintro ⟨hl,hu,_⟩ (j|j)
    · exact hl j
    · exact hu j
theorem nextOrdinary_actual_vertex_trial_residual (gap : PrintedWidthTwo (L:=L) a)
    {r : Rank a} (hr : r.1=k.1+2) (l b : Bool) (Hleg : U.IsOrdinaryNextLeg l b)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ) :
    {A : ActualMasterBank U S k | ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
      (U.nextOrdinaryVertexTrial S k hr l b Hleg p n)} ∈ residual _ := by
  let q := U.nextOrdinaryTrialSite S k hr l b Hleg p F
  have hI := U.nextOrdinaryTrialSite_no_aliases S k gap hr l b Hleg p F
  let idx (x : ActualMasterSite U S k) : ℕ :=
    if hx : ∃ z : ℕ×NextOrdinarySlot F,q z.1 z.2=x then hx.choose.1 else 0
  have hi (n : ℕ) (j : NextOrdinarySlot F) : idx (q n j)=n := by
    have e : ∃ z : ℕ×NextOrdinarySlot F,q z.1 z.2=q n j := ⟨(n,j),rfl⟩
    change (if hx : ∃ z : ℕ×NextOrdinarySlot F,q z.1 z.2=q n j then hx.choose.1 else 0)=n
    rw [dite_eq_left e]
    exact congrArg Prod.fst (@hI e.choose (n,j) e.choose_spec)
  have h := printedMixedFreshTrial_residual ActualMasterSite.Fibre q
    (U.nextOrdinaryTrialOpen S k hr l b Hleg p F) (U.nextOrdinaryTrialOpen_isOpen S k hr l b Hleg p F)
    (U.nextOrdinaryTrialOpen_nonempty S k hr l b Hleg p F)
    (fun n j i he=>congrArg Prod.snd (@hI (n,j) (n,i) he)) idx hi N
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∃ n≥N,∀ j,A (q n j)∈U.nextOrdinaryTrialOpen S k hr l b Hleg p F n j := h
  exact H.mono fun A ⟨n,hn,hj⟩ =>
    ⟨n,hn,(U.nextOrdinaryTrial_matches_actual_pattern S k hr l b Hleg p F n A).1 hj⟩

/-- An actual single master bank generically works for each ordinary
vertex test in both actual adjacent pair legs. In particular, using
a master bank in a larger residual intersection preserves this result. -/
theorem all_nextOrdinary_actual_vertex_trials_residual [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (r : Rank a) (hr : r.1=k.1+2) (l b : Bool) (Hleg : U.IsOrdinaryNextLeg l b)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
        (U.nextOrdinaryVertexTrial S k hr l b Hleg p n)} ∈ residual _ := by
  let (r : Rank a) : Countable (scheduleNode S r).physicalParent :=
    (scheduleNode S r).physicalParentCode.injective.countable
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∀ (r : {r : Rank a // r.1=k.1+2}) (l b : Bool) (Hleg : U.IsOrdinaryNextLeg l b)
        (p : (scheduleNode S r.1).physicalParent) (F : OrdinaryVertexPattern r.1) (N : ℕ),
        ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
          (U.nextOrdinaryVertexTrial S k r.2 l b Hleg p n) := by
    refine eventually_countable_forall.mpr fun r=>eventually_countable_forall.mpr fun l=>
      eventually_countable_forall.mpr fun b=>eventually_countable_forall.mpr fun Hleg=>
      eventually_countable_forall.mpr fun p=>
      eventually_countable_forall.mpr fun F=>eventually_countable_forall.mpr fun N=>?_
    exact U.nextOrdinary_actual_vertex_trial_residual S k gap r.2 l b Hleg p F N
  exact H.mono fun A h r hr l b Hleg p F N=>h ⟨r,hr⟩ l b Hleg p F N
theorem nextOrdinary_vertex_trial_actual_chart_avoiding {r : Rank a} (hr : r.1=k.1+2)
    (A : ActualMasterBank U S k) (l b : Bool) (Hleg : U.IsOrdinaryNextLeg l b) (p : (scheduleNode S r).physicalParent)
    (F : OrdinaryVertexPattern r) (D : Finset ℕ)
    (H : ∀ N,∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
      (U.nextOrdinaryVertexTrial S k hr l b Hleg p n)) :
    ∃ i, i∉D ∧ (scheduleNode S r).parentSlot i=p ∧
      (∀ j : F.lower,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.bit b j.1.1.1 r j.1.1.2 i j.1.2))=F.lowerValue j) ∧
      (∀ j : F.upper,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.bit b r j.1.1.1 j.1.1.2 j.1.2 i))=F.upperValue j) ∧
      (∀ j : F.path.toFinset,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.path b r j.1.1.down i))∈ordinaryPathCylinder j.1.2) := by
  let f := U.nextOrdinaryVertexTrial S k hr l b Hleg p
  have hf := U.nextOrdinaryVertexTrial_injective S k hr l b Hleg p
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (D.preimage f hf.injOn)
  obtain ⟨n,hn,hl,hu,hp⟩ := H N
  refine ⟨f n,?_,U.nextOrdinaryVertexTrial_parentSlot S k hr l b Hleg p n,?_,?_,?_⟩
  · intro H
    exact (not_lt_of_ge hn) (Finset.mem_range.mp (hN (Finset.mem_preimage.mpr H)))
  · intro j
    rw [U.ordinaryActualAdjacentChart_bit]
    exact hl j
  · intro j
    rw [U.ordinaryActualAdjacentChart_bit]
    exact hu j
  · intro j
    rw [U.ordinaryActualAdjacentChart_path]
    exact hp j
end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.nextOrdinary_incoming_reflect
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.nextOrdinaryVertexTrial_actualParent
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.nextOrdinaryTrialSite_no_aliases
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_nextOrdinary_actual_vertex_trials_residual
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.nextOrdinary_vertex_trial_actual_chart_avoiding
