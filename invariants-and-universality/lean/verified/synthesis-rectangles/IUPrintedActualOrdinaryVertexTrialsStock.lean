import IUPrintedActualMasterBankStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem ordinary_physical_bit_reflect (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1) (hq : k.1<q.1) (hr : r.1≠k.1+2)
    (l b : Bool) (i j x y : ℕ)
    (e : Quot.mk (U.bitSiteStep S k q r h) (l,b,i,j)=Quot.mk (U.bitSiteStep S k q r h) (l,b,x,y)) :
    (i,j)=(x,y) := by
  have E := congrArg (U.independentPhysicalBitEquiv S k q r h hq hr) e
  cases l <;> cases b
  · exact congrArg Prod.snd E
  · exact congrArg Prod.snd E
  · have e' : (((U.switchWholeTower S k).perm r).symm i,
               ((U.switchWholeTower S k).perm q).symm j)=
              (((U.switchWholeTower S k).perm r).symm x,
               ((U.switchWholeTower S k).perm q).symm y) := congrArg Prod.snd E
    exact Prod.ext (((U.switchWholeTower S k).perm r).symm.injective (congrArg Prod.fst e'))
      (((U.switchWholeTower S k).perm q).symm.injective (congrArg Prod.snd e'))
  · exact congrArg Prod.snd E

theorem ordinary_physical_path_reflect (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hk : k.1<r.1) (l b : Bool) (i j : ℕ)
    (e : Quot.mk (U.vertexSiteStep S k r) (l,b,i)=Quot.mk (U.vertexSiteStep S k r) (l,b,j)) :
    i=j := by
  have E := U.vertexQuotient_reflectsLocalOwners S k r l b b i j e
  have hkr : ¬ r.1<k.1 := not_lt_of_ge hk.le
  exact (PrintedVertexOwner.side.inj
    (by simpa only [PairWindowSpec.vertexOwner, hkr, ite_false, hk.ne', Subtype.ext_iff]
      using E : PrintedVertexOwner.side b i=PrintedVertexOwner.side b j)).2

abbrev OrdinaryIncoming (r : Rank a) := {q : Rank a // q.1+1=r.1}
abbrev OrdinaryOutgoing (r : Rank a) := {q : Rank a // r.1+1=q.1}
abbrev OrdinaryPathWord (r : Rank a) := PLift (IsSuccLimit r.1) × List ℕ

structure OrdinaryVertexPattern (r : Rank a) where
  lower : Finset (OrdinaryIncoming r × ℕ)
  lowerValue : lower → Bool
  upper : Finset (OrdinaryOutgoing r × ℕ)
  upperValue : upper → Bool
  path : Option (OrdinaryPathWord r)

instance ordinaryVertexPattern_countable [Countable (Rank a)] (r : Rank a) :
    Countable (OrdinaryVertexPattern r) := by
  let f (p : OrdinaryVertexPattern r) :
      (Σ s : Finset (OrdinaryIncoming r × ℕ),s→Bool) ×
      (Σ s : Finset (OrdinaryOutgoing r × ℕ),s→Bool) × Option (OrdinaryPathWord r) :=
    (⟨p.lower,p.lowerValue⟩,⟨p.upper,p.upperValue⟩,p.path)
  exact Function.Injective.countable (f:=f) (by
    rintro ⟨l,lv,u,uv,p⟩ ⟨l',lv',u',uv',p'⟩ h
    have h1 : (Sigma.mk l lv : Σ s : Finset (OrdinaryIncoming r × ℕ),s→Bool) = ⟨l',lv'⟩ := congrArg Prod.fst h
    have h2 : (Sigma.mk u uv : Σ s : Finset (OrdinaryOutgoing r × ℕ),s→Bool) = ⟨u',uv'⟩ := congrArg (Prod.fst ∘ Prod.snd) h
    have h3 : p=p' := congrArg (Prod.snd ∘ Prod.snd) h
    cases h1
    cases h2
    cases h3
    rfl)

def ordinaryPathCylinder (w : List ℕ) : Set (ℕ→ℕ) :=
  {x | ∀ i : Fin w.length, x i = w[i]}

theorem ordinaryPathCylinder_open (w : List ℕ) : IsOpen (ordinaryPathCylinder w) := by
  have he : ordinaryPathCylinder w = ⋂ i : Fin w.length, (fun x : ℕ→ℕ=>x i) ⁻¹' {w[i]} := by
    ext x
    simp [ordinaryPathCylinder]
  rw [he]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.val)

theorem ordinaryPathCylinder_nonempty (w : List ℕ) : (ordinaryPathCylinder w).Nonempty := by
  exact ⟨fun n=>if hn : n<w.length then w[n] else 0,fun i=>dite_eq_left i.isLt⟩

variable (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)

theorem ordinary_rank_after_split {r : Rank a} (hk : k.1+2<r.1) : k.1<r.1 := by
  have h : k.1<k.1+2 := by
    rw [←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one _).trans (lt_add_one _)
  exact h.trans hk

theorem ordinary_lower_after_split {r : Rank a} (hk : k.1+2<r.1) (q : OrdinaryIncoming r) :
    k.1<q.1.1 := by
  by_contra! h
  have h' : r.1 ≤ k.1+1 := q.2 ▸ add_le_add_left h 1
  have h'' : k.1+1<k.1+2 := by
    rw [←one_add_one_eq_two,←add_assoc]
    exact lt_add_one _
  exact (not_lt_of_ge (h'.trans h''.le)) hk

theorem ordinary_childAt_plain {r : Rank a} (hk : k.1+2<r.1) (l b : Bool) :
    (U.endpointPair l).childAt k r b = .plain := by
  have h1 : k.1+1<r.1 := by
    refine lt_trans ?_ hk
    rw [←one_add_one_eq_two,←add_assoc]
    exact lt_add_one _
  simp [PairWindowSpec.childAt,(ordinary_rank_after_split k hk).ne',h1.ne',hk.ne']

def ordinaryPhysicalVertexTrial {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ) : ℕ :=
  (actualPairRankPosition S (U.endpointPair l) k r b).symm
    (p,Eq.mpr (congrArg PairChildSpec.Digit (U.ordinary_childAt_plain k hk l b)) n)

theorem ordinaryPhysicalVertexTrial_injective {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) :
    Injective (U.ordinaryPhysicalVertexTrial S k hk l b p) := by
  intro i j h
  have he := (actualPairRankPosition S (U.endpointPair l) k r b).symm.injective h
  have hf := congrArg Prod.snd he
  exact ((Equiv.cast (congrArg PairChildSpec.Digit (U.ordinary_childAt_plain k hk l b))).symm).injective hf

theorem ordinaryPhysicalVertexTrial_parentSlot {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ) :
    (scheduleNode S r).parentSlot (U.ordinaryPhysicalVertexTrial S k hk l b p n) = p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k r b)]
  change ((actualPairRankPosition S (U.endpointPair l) k r b)
    ((actualPairRankPosition S (U.endpointPair l) k r b).symm _)).1=p
  simp

theorem ordinaryPhysicalVertexTrial_actualParent {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ)
    (P : ParentSpec r) (hP : parentSpec ((printedDiagramSpec S).shape r) = some P) :
    P.parent (U.ordinaryPhysicalVertexTrial S k hk l b p n) = (scheduleNode S r).physicalParentCode p := by
  rw [(printedDiagramAddressData S).nodeParent] at hP
  change (scheduleNode S r).parent=some P at hP
  rw [←NodeChart.parentSlot_isParent (scheduleNode S r) hP,
    U.ordinaryPhysicalVertexTrial_parentSlot S k hk l b]

abbrev OrdinaryVertexSlot {r : Rank a} (F : OrdinaryVertexPattern r) :=
  (F.lower ⊕ F.upper) ⊕ F.path.toFinset

def ordinaryTrialSite {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) : OrdinaryVertexSlot F → ActualMasterSite U S k
  | .inl (.inl i) => .bit i.1.1.1 r i.1.1.2
      (Quot.mk _ (l,b,U.ordinaryPhysicalVertexTrial S k hk l b p n,i.1.2))
  | .inl (.inr i) => .bit r i.1.1.1 i.1.1.2
      (Quot.mk _ (l,b,i.1.2,U.ordinaryPhysicalVertexTrial S k hk l b p n))
  | .inr j => .path r j.1.1.down
      (Quot.mk _ (l,b,U.ordinaryPhysicalVertexTrial S k hk l b p n))

theorem ordinaryTrialSite_no_aliases {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) :
    Injective (fun z : ℕ × OrdinaryVertexSlot F=>U.ordinaryTrialSite S k hk l b p F z.1 z.2) := by
  let t := U.ordinaryPhysicalVertexTrial S k hk l b p
  have ht := U.ordinaryPhysicalVertexTrial_injective S k hk l b p
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  rcases x with (i|i)|i <;> rcases y with (j|j)|j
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
    have e' := U.ordinary_physical_bit_reflect S k _ _ i.1.1.2
      (ordinary_lower_after_split k hk i.1.1) hk.ne' l b _ _ _ _ zz
    have eV : i=j := Subtype.ext (Prod.ext he (congrArg (fun z : ℕ×ℕ=>z.2) e'))
    exact Prod.ext (ht (congrArg Prod.fst e')) (by rw [eV])
  · have eq := (ActualMasterSite.bit.inj e).1
    exact ((lt_add_one i.1.1.1.1).ne' (i.1.1.2.trans (congrArg Subtype.val eq.symm))).elim
  · cases e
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
    have hgt : k.1+2 < i.1.1.1.1 := hk.trans ((lt_add_one r.1).trans_eq i.1.1.2)
    have e' := U.ordinary_physical_bit_reflect S k _ _ i.1.1.2
      (ordinary_rank_after_split k hk) hgt.ne' l b _ _ _ _ zz
    have eV : i=j := Subtype.ext (Prod.ext he (congrArg Prod.fst e'))
    exact Prod.ext (ht (congrArg Prod.snd e')) (by rw [eV])
  · cases e
  · cases e
  · cases e
  · have eb := eq_of_heq (ActualMasterSite.path.inj e).2
    have eV : i=j := by
      apply Subtype.ext
      apply Option.some.inj
      exact (Option.mem_toFinset.mp i.2).symm.trans (Option.mem_toFinset.mp j.2)
    exact Prod.ext (ht (U.ordinary_physical_path_reflect S k _ (ordinary_rank_after_split k hk) l b _ _ eb))
      (by rw [eV])

def ordinaryTrialOpen {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : OrdinaryVertexSlot F) :
    Set ((U.ordinaryTrialSite S k hk l b p F n x).Fibre) :=
  match x with
  | .inl (.inl i) => {F.lowerValue i}
  | .inl (.inr i) => {F.upperValue i}
  | .inr j => U.actualSitePathWarp S k r j.1.1.down
      (l,b,U.ordinaryPhysicalVertexTrial S k hk l b p n) ⁻¹' ordinaryPathCylinder j.1.2

theorem ordinaryTrialOpen_isOpen {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : OrdinaryVertexSlot F) : IsOpen (U.ordinaryTrialOpen S k hk l b p F n x) := by
  rcases x with (i|j)|v
  · change IsOpen ({F.lowerValue i} : Set Bool)
    exact isOpen_discrete _
  · change IsOpen ({F.upperValue j} : Set Bool)
    exact isOpen_discrete _
  · exact (ordinaryPathCylinder_open _).preimage (Homeomorph.continuous _)

theorem ordinaryTrialOpen_nonempty {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (x : OrdinaryVertexSlot F) : (U.ordinaryTrialOpen S k hk l b p F n x).Nonempty := by
  rcases x with (i|j)|v
  · exact singleton_nonempty _
  · exact singleton_nonempty _
  · obtain ⟨d,hd⟩ := ordinaryPathCylinder_nonempty v.1.2
    let W := U.actualSitePathWarp S k r v.1.1.down (l,b,U.ordinaryPhysicalVertexTrial S k hk l b p n)
    refine ⟨W.symm d,?_⟩
    change W (W.symm d) ∈ ordinaryPathCylinder v.1.2
    rwa [W.apply_symm_apply]
/-- A literal mixed request read on one actual raw leg: incoming
bits, outgoing bits, and a raw limit branch prefix on the same vertex. -/
def OrdinaryVertexRealizes {r : Rank a} (A : ActualMasterBank U S k) (l b : Bool)
    (F : OrdinaryVertexPattern r) (i : ℕ) : Prop :=
  (∀ j : F.lower, A.readFields.bits.atSite j.1.1.1 r j.1.1.2 (l,b,i,j.1.2)=F.lowerValue j) ∧
  (∀ j : F.upper, A.readFields.bits.atSite r j.1.1.1 j.1.1.2 (l,b,j.1.2,i)=F.upperValue j) ∧
  (∀ j : F.path.toFinset, A.readFields.rawPath r j.1.1.down l b i∈ordinaryPathCylinder j.1.2)

theorem ordinaryTrial_matches_actual_pattern {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
    (n : ℕ) (A : ActualMasterBank U S k) :
    (∀ j, A (U.ordinaryTrialSite S k hk l b p F n j)∈U.ordinaryTrialOpen S k hk l b p F n j) ↔
    U.OrdinaryVertexRealizes S k A l b F (U.ordinaryPhysicalVertexTrial S k hk l b p n) := by
  have hp (j : F.path.toFinset) :
      A (U.ordinaryTrialSite S k hk l b p F n (.inr j))∈U.ordinaryTrialOpen S k hk l b p F n (.inr j) ↔
        A.readFields.rawPath r j.1.1.down l b (U.ordinaryPhysicalVertexTrial S k hk l b p n)∈
          ordinaryPathCylinder j.1.2 := by
    let i := U.ordinaryPhysicalVertexTrial S k hk l b p n
    let W := U.actualSitePathWarp S k r j.1.1.down (l,b,i)
    change W (A (.path r j.1.1.down (Quot.mk _ (l,b,i))))∈ordinaryPathCylinder j.1.2 ↔ _
    have hw : W (A (.path r j.1.1.down (Quot.mk _ (l,b,i)))) =
        A.readFields.rawPath r j.1.1.down l b i := by
      cases l <;> cases b <;> rfl
    rw [hw]
  constructor
  · exact fun H=>⟨fun j=>H (.inl (.inl j)),fun j=>H (.inl (.inr j)),fun j=>(hp j).1 (H (.inr j))⟩
  · rintro ⟨hl,hu,hp'⟩ ((j|j)|j)
    · exact hl j
    · exact hu j
    · exact (hp j).2 (hp' j)

/-- Arbitrarily late successful fresh physical vertices in each
ordinary roster above the exceptional window. Fixed compatible
parents, both entire finite bit lobes, and the actual warped
path prefix are all imposed on the same vertex. -/
theorem ordinary_actual_vertex_trial_residual {r : Rank a} (hk : k.1+2<r.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ) :
    {A : ActualMasterBank U S k | ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
      (U.ordinaryPhysicalVertexTrial S k hk l b p n)} ∈ residual _ := by
  let q := U.ordinaryTrialSite S k hk l b p F
  have hI := U.ordinaryTrialSite_no_aliases S k hk l b p F
  let idx (x : ActualMasterSite U S k) : ℕ :=
    if hx : ∃ z : ℕ×OrdinaryVertexSlot F,q z.1 z.2=x then hx.choose.1 else 0
  have hi (n : ℕ) (j : OrdinaryVertexSlot F) : idx (q n j)=n := by
    have e : ∃ z : ℕ×OrdinaryVertexSlot F,q z.1 z.2=q n j := ⟨(n,j),rfl⟩
    change (if hx : ∃ z : ℕ×OrdinaryVertexSlot F,q z.1 z.2=q n j then hx.choose.1 else 0)=n
    rw [dite_eq_left e]
    exact congrArg Prod.fst (@hI e.choose (n,j) e.choose_spec)
  have h := printedMixedFreshTrial_residual ActualMasterSite.Fibre q
    (U.ordinaryTrialOpen S k hk l b p F) (U.ordinaryTrialOpen_isOpen S k hk l b p F)
    (U.ordinaryTrialOpen_nonempty S k hk l b p F)
    (fun n j i he=>congrArg Prod.snd (@hI (n,j) (n,i) he)) idx hi N
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∃ n≥N,∀ j,A (q n j)∈U.ordinaryTrialOpen S k hk l b p F n j := h
  exact H.mono fun A ⟨n,hn,hj⟩ =>
    ⟨n,hn,(U.ordinaryTrial_matches_actual_pattern S k hk l b p F n A).1 hj⟩

/-- An actual single master bank generically works for each ordinary
vertex test in both actual adjacent pair legs. In particular, using
a master bank in a larger residual intersection preserves this result. -/
theorem all_ordinary_actual_vertex_trials_residual [Countable (Rank a)] :
    {A : ActualMasterBank U S k | ∀ (r : Rank a) (hk : k.1+2<r.1) (l b : Bool)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
        (U.ordinaryPhysicalVertexTrial S k hk l b p n)} ∈ residual _ := by
  let (r : Rank a) : Countable (scheduleNode S r).physicalParent :=
    (scheduleNode S r).physicalParentCode.injective.countable
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∀ (r : {r : Rank a // k.1+2<r.1}) (l b : Bool)
        (p : (scheduleNode S r.1).physicalParent) (F : OrdinaryVertexPattern r.1) (N : ℕ),
        ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
          (U.ordinaryPhysicalVertexTrial S k r.2 l b p n) := by
    refine eventually_countable_forall.mpr fun r=>eventually_countable_forall.mpr fun l=>
      eventually_countable_forall.mpr fun b=>eventually_countable_forall.mpr fun p=>
      eventually_countable_forall.mpr fun F=>eventually_countable_forall.mpr fun N=>?_
    exact U.ordinary_actual_vertex_trial_residual S k r.2 l b p F N
  exact H.mono fun A h r hk l b p F N=>h ⟨r,hk⟩ l b p F N
/-- Read the same bit directly in the certified physical adjacent chart. -/
theorem ordinaryActualAdjacentChart_bit (A : ActualMasterBank U S k) (l b : Bool)
    (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) :
    actualAmalgamAdjacent A.readFields.actualAmalgam l ((U.endpointPair l).chartKey S k (.bit b q r h i j)) =
      A.readFields.bits.atSite q r h (l,b,i,j) := by
  obtain ⟨par,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [A.readFields.adjacent_chart_from_fields,(U.endpointPair l).chartFromCompatible_at S k _
    (A.readFields.compatibleLeg l),occurrenceReadRaw_bit _ S k _ b r ⟨q,hq⟩ h i j par e,
    A.readFields.cast_rawDiagram l b r i (.successor ⟨q,hq⟩ h par) e]
  rfl

/-- Read the same raw branch directly in the physical adjacent chart. -/
theorem ordinaryActualAdjacentChart_path (A : ActualMasterBank U S k) (l b : Bool)
    (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ) :
    actualAmalgamAdjacent A.readFields.actualAmalgam l ((U.endpointPair l).chartKey S k (.path b r h i)) =
      A.readFields.rawPath r h l b i := by
  let e := scheduleShape_limit S r h
  rw [A.readFields.adjacent_chart_from_fields,(U.endpointPair l).chartFromCompatible_at S k _
    (A.readFields.compatibleLeg l),occurrenceReadRaw_path _ S k _ b r h i _ _ e,
    A.readFields.cast_rawDiagram l b r i _ e]
  rfl

/-- The same ordinary trial conclusion, indexed by an arbitrary finite
forbidden set of vertices and read in the actual adjacent chart. -/
theorem ordinary_vertex_trial_actual_chart_avoiding {r : Rank a} (hk : k.1+2<r.1)
    (A : ActualMasterBank U S k) (l b : Bool) (p : (scheduleNode S r).physicalParent)
    (F : OrdinaryVertexPattern r) (D : Finset ℕ)
    (H : ∀ N,∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
      (U.ordinaryPhysicalVertexTrial S k hk l b p n)) :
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
  let f := U.ordinaryPhysicalVertexTrial S k hk l b p
  have hf := U.ordinaryPhysicalVertexTrial_injective S k hk l b p
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (D.preimage f hf.injOn)
  obtain ⟨n,hn,hl,hu,hp⟩ := H N
  refine ⟨f n,?_,U.ordinaryPhysicalVertexTrial_parentSlot S k hk l b p n,?_,?_,?_⟩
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
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ordinaryPhysicalVertexTrial_actualParent
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ordinaryTrialSite_no_aliases
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ordinary_actual_vertex_trial_residual
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_ordinary_actual_vertex_trials_residual
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ordinary_vertex_trial_actual_chart_avoiding
