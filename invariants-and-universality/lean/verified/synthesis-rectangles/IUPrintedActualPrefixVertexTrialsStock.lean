import IUPrintedActualOrdinaryVertexTrialsStock
import IUPrintedActualMixedSplitWithOwnersStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
variable (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)

def prefixPhysicalVertexTrial {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ) : ℕ :=
  (actualPairRankPosition S (U.endpointPair l) k r b).symm
    (p,Eq.mpr (congrArg PairChildSpec.Digit ((U.endpointPair l).childAt_belowSplit k r b hk)) n)

theorem prefixPhysicalVertexTrial_injective {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) :
    Injective (U.prefixPhysicalVertexTrial S k hk l b p) := by
  intro i j h
  have he := (actualPairRankPosition S (U.endpointPair l) k r b).symm.injective h
  have hf := congrArg Prod.snd he
  exact ((Equiv.cast (congrArg PairChildSpec.Digit ((U.endpointPair l).childAt_belowSplit k r b hk))).symm).injective hf

theorem prefixPhysicalVertexTrial_parentSlot {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ) :
    (scheduleNode S r).parentSlot (U.prefixPhysicalVertexTrial S k hk l b p n) = p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k r b)]
  change ((actualPairRankPosition S (U.endpointPair l) k r b)
    ((actualPairRankPosition S (U.endpointPair l) k r b).symm _)).1=p
  simp

theorem prefixPhysicalVertexTrial_actualParent {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (n : ℕ)
    (P : ParentSpec r) (hP : parentSpec ((printedDiagramSpec S).shape r) = some P) :
    P.parent (U.prefixPhysicalVertexTrial S k hk l b p n) = (scheduleNode S r).physicalParentCode p := by
  rw [(printedDiagramAddressData S).nodeParent] at hP
  change (scheduleNode S r).parent=some P at hP
  rw [←NodeChart.parentSlot_isParent (scheduleNode S r) hP,
    U.prefixPhysicalVertexTrial_parentSlot S k hk l b]

/-- Reads of the common-prefix vertex coordinates are injective on a
fixed physical leg, including the shared actual vertex owners. -/
theorem prefix_vertex_reflect (r : Rank a) (l b : Bool) (i j : ℕ)
    (e : Quot.mk (U.vertexSiteStep S k r) (l,b,i)=Quot.mk (U.vertexSiteStep S k r) (l,b,j)) :
    i=j := (U.endpointPair l).vertexOwner_injectiveOnSide S k r b
      (U.vertexQuotient_reflectsLocalOwners S k r l b b i j e)

/-- A fresh lower vertex immediately before k has its own column
against every distinct actual split vertex, including shared split
vertices. This does not identify the two independent endpoint rosters. -/
theorem prefix_physical_bit_reflect (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (h : q.1+1=r.1) (hr : r.1≤k.1)
    (l b : Bool) (i j x y : ℕ)
    (e : Quot.mk (U.bitSiteStep S k q r h) (l,b,i,j)=Quot.mk (U.bitSiteStep S k q r h) (l,b,x,y)) :
    (i,j)=(x,y) := by
  rcases lt_or_eq_of_le hr with he | he
  · exact congrArg (U.commonPhysicalBitEquiv S k q r h he) e
  · have er : r=k := Subtype.ext he
    subst r
    have E := congrArg (U.incomingPhysicalNameOnQuotient S gap k q h) e
    have H : PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k (l,b,i)) j =
        .incoming (U.splitPhysicalName S k (l,b,x)) y := E
    obtain ⟨hin,hjn⟩ := PrintedExtendedJunctionBit.incoming.inj H
    have hv : Quot.mk (U.vertexSiteStep S k k) (l,b,i)=Quot.mk (U.vertexSiteStep S k k) (l,b,x) :=
      U.splitVertexQuotientName_injective S gap k hin
    exact Prod.ext (U.prefix_vertex_reflect S k k l b i x hv) hjn

abbrev PrefixPayloadWord (r : Rank a) := PLift (r.1=0) × List Bool

/-- The upper owner, rather than a chosen raw representative, is
the exact name of a column request from a shared prefix vertex. -/
def prefixOutgoingRead (q t : Rank a) (h : q.1+1=t.1)
    (hq : q.1<k.1) (ht : t.1≤k.1) :
    U.BitQuotient S k q t h → U.VertexQuotient S k t × ℕ :=
  Quot.lift (fun s : BitSite=>(Quot.mk _ (s.1,s.2.1,s.2.2.1),s.2.2.2)) (by
    intro s v e
    rcases e with he | ⟨i,j,rfl,rfl⟩
    · rcases s with ⟨l,b,i,j⟩
      rcases v with ⟨l',b',i',j'⟩
      have el : l=l' := congrArg Prod.fst he
      subst l'
      have H := congrArg Prod.snd he
      change (U.endpointPair l).bitOwner S k q t (printedPairEdgeMode k q t h) b i j =
          (U.endpointPair l).bitOwner S k q t (printedPairEdgeMode k q t h) b' i' j' at H
      rw [printedPairEdgeMode_beforeSplit ht] at H
      simp only [PairWindowSpec.bitOwner] at H
      obtain ⟨ha,hb⟩ := PrintedPairBitOwner.ordinary.inj H
      exact Prod.ext (U.vertexQuotient_shared S k t l b b' i i' ha)
        (PrintedVertexOwner.prefix.inj (by simpa only [PairWindowSpec.vertexOwner,hq,ite_true] using hb))
    · exact Prod.ext (U.vertexQuotient_middle S k t i)
        (congrArg (fun f : ℕ≃ℕ=>f j) (U.switchWholeTower_perm_belowSplit S k q hq)).symm)

def prefixOutgoingSite (q t : Rank a) (h : q.1+1=t.1)
    (hq : q.1<k.1) (ht : t.1≤k.1) (j : ℕ) :
    U.VertexQuotient S k t → U.BitQuotient S k q t h :=
  Quot.lift (fun s : VertexSite=>Quot.mk _ (s.1,s.2.1,s.2.2,j)) (by
    intro s v e
    apply Quot.sound
    rcases e with he | ⟨i,rfl,rfl⟩
    · rcases s with ⟨l,b,i⟩
      rcases v with ⟨l',b',i'⟩
      have el : l=l' := congrArg Prod.fst he
      subst l'
      have H := congrArg Prod.snd he
      left
      change (l,(U.endpointPair l).bitOwner S k q t (printedPairEdgeMode k q t h) b i j) =
          (l,(U.endpointPair l).bitOwner S k q t (printedPairEdgeMode k q t h) b' i' j)
      rw [printedPairEdgeMode_beforeSplit ht]
      simp only [PairWindowSpec.bitOwner,PairWindowSpec.vertexOwner,hq,ite_true]
      exact congrArg (fun z=> (l, PrintedPairBitOwner.ordinary z (.prefix j))) H
    · right
      refine ⟨i,j,rfl,?_⟩
      change (true,false,(U.switchWholeTower S k).perm t i,j)=_
      rw [U.switchWholeTower_perm_belowSplit S k q hq]
      rfl)

theorem prefixOutgoingRead_site (q t : Rank a) (h : q.1+1=t.1)
    (hq : q.1<k.1) (ht : t.1≤k.1) (j : ℕ) (z : U.VertexQuotient S k t) :
    U.prefixOutgoingRead S k q t h hq ht (U.prefixOutgoingSite S k q t h hq ht j z)=(z,j) := by
  refine Quot.inductionOn z fun s=>?_
  rcases s with ⟨l,b,i⟩
  rfl

theorem prefixOutgoingSite_raw (q t : Rank a) (h : q.1+1=t.1)
    (hq : q.1<k.1) (ht : t.1≤k.1) (j : ℕ) (l b : Bool) (i : ℕ) :
    U.prefixOutgoingSite S k q t h hq ht j (Quot.mk _ (l,b,i)) =
      Quot.mk _ (l,b,i,j) := rfl

abbrev PrefixOutgoingPort (r : Rank a) :=
  Σ t : OrdinaryOutgoing r, U.VertexQuotient S k t.1

structure PrefixVertexPattern (r : Rank a) where
  lower : Finset (OrdinaryIncoming r × ℕ)
  lowerValue : lower → Bool
  upper : Finset (U.PrefixOutgoingPort S k r)
  upperValue : upper → Bool
  path : Option (OrdinaryPathWord r)
  payload : Option (PrefixPayloadWord r)

instance prefixVertexPattern_countable [Countable (Rank a)] (r : Rank a) :
    Countable (U.PrefixVertexPattern S k r) := by
  let (t : OrdinaryOutgoing r) : Countable (U.VertexQuotient S k t.1) :=
    U.countableActualVertexOwners S k t.1
  let f (p : U.PrefixVertexPattern S k r) :
      (Σ s : Finset (OrdinaryIncoming r × ℕ),s→Bool) ×
      (Σ s : Finset (U.PrefixOutgoingPort S k r),s→Bool) ×
      Option (OrdinaryPathWord r) × Option (PrefixPayloadWord r) :=
    (⟨p.lower,p.lowerValue⟩,⟨p.upper,p.upperValue⟩,p.path,p.payload)
  exact Function.Injective.countable (f:=f) (by
    rintro ⟨l,lv,u,uv,p,v⟩ ⟨l',lv',u',uv',p',v'⟩ h
    have h1 : (Sigma.mk l lv : Σ s : Finset (OrdinaryIncoming r × ℕ),s→Bool) = ⟨l',lv'⟩ := congrArg Prod.fst h
    have h2 : (Sigma.mk u uv : Σ s : Finset (U.PrefixOutgoingPort S k r),s→Bool) = ⟨u',uv'⟩ :=
      congrArg (Prod.fst ∘ Prod.snd) h
    have h3 : p=p' := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
    have h4 : v=v' := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h
    cases h1
    cases h2
    cases h3
    cases h4
    rfl)

def prefixPayloadCylinder (w : List Bool) : Set PrintedCantor :=
  {x | ∀ i : Fin w.length, x i = w[i]}

theorem prefixPayloadCylinder_open (w : List Bool) : IsOpen (prefixPayloadCylinder w) := by
  have he : prefixPayloadCylinder w = ⋂ i : Fin w.length, (fun x : PrintedCantor=>x i) ⁻¹' {w[i]} := by
    ext x
    simp [prefixPayloadCylinder]
  rw [he]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.val)

theorem prefixPayloadCylinder_nonempty (w : List Bool) : (prefixPayloadCylinder w).Nonempty := by
  exact ⟨fun n=>if hn : n<w.length then w[n] else false,fun i=>dite_eq_left i.isLt⟩
abbrev PrefixVertexSlot {U' : CommonMiddleWindow} {S' : PrintedSchedule L a}
    {k' r : Rank a} (F : U'.PrefixVertexPattern S' k' r) :=
  ((F.lower ⊕ F.upper) ⊕ F.path.toFinset) ⊕ F.payload.toFinset

def prefixTrialSite {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r)
    (n : ℕ) : PrefixVertexSlot F → ActualMasterSite U S k
  | .inl (.inl (.inl i)) => .bit i.1.1.1 r i.1.1.2
      (Quot.mk _ (l,b,U.prefixPhysicalVertexTrial S k hk l b p n,i.1.2))
  | .inl (.inl (.inr i)) => .bit r i.1.1.1 i.1.1.2
      (U.prefixOutgoingSite S k _ _ i.1.1.2 hk (i.1.1.2 ▸ add_one_le_iff.2 hk)
        (U.prefixPhysicalVertexTrial S k hk l b p n) i.1.2)
  | .inl (.inr j) => .path r j.1.1.down
      (Quot.mk _ (l,b,U.prefixPhysicalVertexTrial S k hk l b p n))
  | .inr j => .payload r j.1.1.down
      (Quot.mk _ (l,b,U.prefixPhysicalVertexTrial S k hk l b p n))

theorem prefixTrialSite_no_aliases (gap : PrintedWidthTwo (L:=L) a)
    {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r) :
    Injective (fun z : ℕ × PrefixVertexSlot F=>U.prefixTrialSite S k hk l b p F z.1 z.2) := by
  let t := U.prefixPhysicalVertexTrial S k hk l b p
  have ht := U.prefixPhysicalVertexTrial_injective S k hk l b p
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  rcases x with ((i|i)|i)|i <;> rcases y with ((j|j)|j)|j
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
    have e' := U.prefix_physical_bit_reflect S k gap _ _ i.1.1.2 hk.le l b _ _ _ _ zz
    exact Prod.ext (ht (congrArg Prod.fst e'))
      (by rw [show i=j from Subtype.ext (Prod.ext he (congrArg (fun z : ℕ×ℕ=>z.2) e'))])
  · have eq := (ActualMasterSite.bit.inj e).1
    exact ((lt_add_one i.1.1.1.1).ne' (i.1.1.2.trans (congrArg Subtype.val eq.symm))).elim
  · cases e
  · cases e
  · have eq := (ActualMasterSite.bit.inj e).1
    exact ((lt_add_one j.1.1.1.1).ne' (j.1.1.2.trans (congrArg Subtype.val eq))).elim
  · obtain ⟨_,eq,eb⟩ := ActualMasterSite.bit.inj e
    have he : i.1.1 = j.1.1 := Subtype.ext eq
    have ee (v w : U.PrefixOutgoingPort S k r) (hv : v.1=w.1)
        (H : HEq
          (U.prefixOutgoingSite S k _ _ v.1.2 hk (v.1.2 ▸ add_one_le_iff.2 hk) (t n) v.2)
          (U.prefixOutgoingSite S k _ _ w.1.2 hk (w.1.2 ▸ add_one_le_iff.2 hk) (t m) w.2)) :
        v=w ∧ t n=t m := by
      rcases v with ⟨v,d⟩
      rcases w with ⟨w,f⟩
      dsimp only at hv
      subst w
      have hx := congrArg (U.prefixOutgoingRead S k _ _ v.2 hk (v.2 ▸ add_one_le_iff.2 hk)) (eq_of_heq H)
      rw [U.prefixOutgoingRead_site,U.prefixOutgoingRead_site] at hx
      exact ⟨congrArg (fun y=>Sigma.mk v y) (congrArg Prod.fst hx),congrArg Prod.snd hx⟩
    obtain ⟨hij,hnm⟩ := ee i.1 j.1 he eb
    exact Prod.ext (ht hnm) (by rw [show i=j from Subtype.ext hij])
  · cases e
  · cases e
  · cases e
  · cases e
  · have eb := eq_of_heq (ActualMasterSite.path.inj e).2
    have eV : i=j := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp i.2).symm.trans (Option.mem_toFinset.mp j.2)))
    exact Prod.ext (ht (U.prefix_vertex_reflect S k _ l b _ _ eb)) (by rw [eV])
  · cases e
  · cases e
  · cases e
  · cases e
  · have eb := eq_of_heq (ActualMasterSite.payload.inj e).2
    have eV : i=j := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp i.2).symm.trans (Option.mem_toFinset.mp j.2)))
    exact Prod.ext (ht (U.prefix_vertex_reflect S k _ l b _ _ eb)) (by rw [eV])

def prefixTrialOpen {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r)
    (n : ℕ) (x : PrefixVertexSlot F) :
    Set ((U.prefixTrialSite S k hk l b p F n x).Fibre) :=
  match x with
  | .inl (.inl (.inl i)) => {F.lowerValue i}
  | .inl (.inl (.inr i)) => {F.upperValue i}
  | .inl (.inr j) => U.actualSitePathWarp S k r j.1.1.down
       (l,b,U.prefixPhysicalVertexTrial S k hk l b p n) ⁻¹' ordinaryPathCylinder j.1.2
  | .inr j => prefixPayloadCylinder j.1.2

theorem prefixTrialOpen_isOpen {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r)
    (n : ℕ) (x : PrefixVertexSlot F) : IsOpen (U.prefixTrialOpen S k hk l b p F n x) := by
  rcases x with ((i|j)|v)|w
  · change IsOpen ({F.lowerValue i} : Set Bool)
    exact isOpen_discrete _
  · change IsOpen ({F.upperValue j} : Set Bool)
    exact isOpen_discrete _
  · exact (ordinaryPathCylinder_open _).preimage (Homeomorph.continuous _)
  · exact prefixPayloadCylinder_open _

theorem prefixTrialOpen_nonempty {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r)
    (n : ℕ) (x : PrefixVertexSlot F) : (U.prefixTrialOpen S k hk l b p F n x).Nonempty := by
  rcases x with ((i|j)|v)|w
  · exact singleton_nonempty _
  · exact singleton_nonempty _
  · obtain ⟨d,hd⟩ := ordinaryPathCylinder_nonempty v.1.2
    let W := U.actualSitePathWarp S k r v.1.1.down (l,b,U.prefixPhysicalVertexTrial S k hk l b p n)
    refine ⟨W.symm d,?_⟩
    change W (W.symm d) ∈ ordinaryPathCylinder v.1.2
    rwa [W.apply_symm_apply]
  · exact prefixPayloadCylinder_nonempty _
/-- Joint actual requests at a shared prefix vertex. Upper ports
are real owners across all the views; at the split the two private
endpoint names need not agree. -/
def PrefixVertexRealizes {r : Rank a} (hk : r.1<k.1) (A : ActualMasterBank U S k) (l b : Bool)
    (F : U.PrefixVertexPattern S k r) (i : ℕ) : Prop :=
  (∀ j : F.lower, A.readFields.bits.atSite j.1.1.1 r j.1.1.2 (l,b,i,j.1.2)=F.lowerValue j) ∧
  (∀ j : F.upper, A.readFields.bits r j.1.1.1 j.1.1.2
    (U.prefixOutgoingSite S k _ _ j.1.1.2 hk (j.1.1.2 ▸ add_one_le_iff.2 hk) i j.1.2)=F.upperValue j) ∧
  (∀ j : F.path.toFinset, A.readFields.rawPath r j.1.1.down l b i∈ordinaryPathCylinder j.1.2) ∧
  (∀ j : F.payload.toFinset, A.readFields.payload r j.1.1.down (Quot.mk _ (l,b,i))∈prefixPayloadCylinder j.1.2)

theorem prefixTrial_matches_actual_pattern {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r)
    (n : ℕ) (A : ActualMasterBank U S k) :
    (∀ j, A (U.prefixTrialSite S k hk l b p F n j)∈U.prefixTrialOpen S k hk l b p F n j) ↔
    U.PrefixVertexRealizes S k hk A l b F (U.prefixPhysicalVertexTrial S k hk l b p n) := by
  have hp (j : F.path.toFinset) :
      A (U.prefixTrialSite S k hk l b p F n (.inl (.inr j)))∈
        U.prefixTrialOpen S k hk l b p F n (.inl (.inr j)) ↔
        A.readFields.rawPath r j.1.1.down l b (U.prefixPhysicalVertexTrial S k hk l b p n)∈
          ordinaryPathCylinder j.1.2 := by
    let i := U.prefixPhysicalVertexTrial S k hk l b p n
    let W := U.actualSitePathWarp S k r j.1.1.down (l,b,i)
    change W (A (.path r j.1.1.down (Quot.mk _ (l,b,i))))∈ordinaryPathCylinder j.1.2 ↔ _
    have hw : W (A (.path r j.1.1.down (Quot.mk _ (l,b,i)))) =
        A.readFields.rawPath r j.1.1.down l b i := by
      cases l <;> cases b <;> rfl
    rw [hw]
  constructor
  · exact fun H=>⟨fun j=>H (.inl (.inl (.inl j))),fun j=>H (.inl (.inl (.inr j))),
      fun j=>(hp j).1 (H (.inl (.inr j))),fun j=>H (.inr j)⟩
  · rintro ⟨hl,hu,hp',hb⟩ (((j|j)|j)|j)
    · exact hl j
    · exact hu j
    · exact (hp j).2 (hp' j)
    · exact hb j

theorem prefix_actual_vertex_trial_residual (gap : PrintedWidthTwo (L:=L) a) {r : Rank a} (hk : r.1<k.1) (l b : Bool)
    (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r) (N : ℕ) :
    {A : ActualMasterBank U S k | ∃ n≥N, U.PrefixVertexRealizes S k hk A l b F
      (U.prefixPhysicalVertexTrial S k hk l b p n)} ∈ residual _ := by
  let q := U.prefixTrialSite S k hk l b p F
  have hI := U.prefixTrialSite_no_aliases S k gap hk l b p F
  let idx (x : ActualMasterSite U S k) : ℕ :=
    if hx : ∃ z : ℕ×PrefixVertexSlot F,q z.1 z.2=x then hx.choose.1 else 0
  have hi (n : ℕ) (j : PrefixVertexSlot F) : idx (q n j)=n := by
    have e : ∃ z : ℕ×PrefixVertexSlot F,q z.1 z.2=q n j := ⟨(n,j),rfl⟩
    change (if hx : ∃ z : ℕ×PrefixVertexSlot F,q z.1 z.2=q n j then hx.choose.1 else 0)=n
    rw [dite_eq_left e]
    exact congrArg Prod.fst (@hI e.choose (n,j) e.choose_spec)
  have h := printedMixedFreshTrial_residual ActualMasterSite.Fibre q
    (U.prefixTrialOpen S k hk l b p F) (U.prefixTrialOpen_isOpen S k hk l b p F)
    (U.prefixTrialOpen_nonempty S k hk l b p F)
    (fun n j i he=>congrArg Prod.snd (@hI (n,j) (n,i) he)) idx hi N
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∃ n≥N,∀ j,A (q n j)∈U.prefixTrialOpen S k hk l b p F n j := h
  exact H.mono fun A ⟨n,hn,hj⟩ =>
    ⟨n,hn,(U.prefixTrial_matches_actual_pattern S k hk l b p F n A).1 hj⟩

/-- An actual single master bank generically works for each ordinary
vertex test in both actual adjacent pair legs. In particular, using
a master bank in a larger residual intersection preserves this result. -/
theorem all_prefix_actual_vertex_trials_residual [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (r : Rank a) (hk : r.1<k.1) (l b : Bool)
      (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r) (N : ℕ),
      ∃ n≥N, U.PrefixVertexRealizes S k hk A l b F
        (U.prefixPhysicalVertexTrial S k hk l b p n)} ∈ residual _ := by
  let (r : Rank a) : Countable (scheduleNode S r).physicalParent :=
    (scheduleNode S r).physicalParentCode.injective.countable
  have H : ∀ᶠ A : ActualMasterBank U S k in residual _,
      ∀ (r : {r : Rank a // r.1<k.1}) (l b : Bool)
        (p : (scheduleNode S r.1).physicalParent) (F : U.PrefixVertexPattern S k r.1) (N : ℕ),
        ∃ n≥N, U.PrefixVertexRealizes S k r.2 A l b F
          (U.prefixPhysicalVertexTrial S k r.2 l b p n) := by
    refine eventually_countable_forall.mpr fun r=>eventually_countable_forall.mpr fun l=>
      eventually_countable_forall.mpr fun b=>eventually_countable_forall.mpr fun p=>
      eventually_countable_forall.mpr fun F=>eventually_countable_forall.mpr fun N=>?_
    exact U.prefix_actual_vertex_trial_residual S k gap r.2 l b p F N
  exact H.mono fun A h r hk l b p F N=>h ⟨r,hk⟩ l b p F N
/-- Raw prefix vertex i is literally the same physical owner in
all adjacent legs; the common-prefix column read is therefore one
choice, not four compatible choices selected afterwards. -/
theorem prefixVertexQuotient_allLegs {r : Rank a} (hk : r.1<k.1) (l b : Bool) (i : ℕ) :
    Quot.mk (U.vertexSiteStep S k r) (l,b,i)=Quot.mk (U.vertexSiteStep S k r) (false,false,i) := by
  have h₁ : Quot.mk (U.vertexSiteStep S k r) (false,true,i)=
      Quot.mk (U.vertexSiteStep S k r) (false,false,i) :=
    U.vertexQuotient_shared S k r false true false i i (by simp [PairWindowSpec.vertexOwner,hk])
  have h₂ : Quot.mk (U.vertexSiteStep S k r) (true,false,i)=
      Quot.mk (U.vertexSiteStep S k r) (false,true,i) := by
    have h := U.vertexQuotient_middle S k r i
    rw [U.switchWholeTower_perm_belowSplit S k r hk] at h
    exact h.symm
  have h₃ : Quot.mk (U.vertexSiteStep S k r) (true,true,i)=
      Quot.mk (U.vertexSiteStep S k r) (true,false,i) :=
    U.vertexQuotient_shared S k r true true false i i (by simp [PairWindowSpec.vertexOwner,hk])
  cases l <;> cases b
  · rfl
  · exact h₁
  · exact h₂.trans h₁
  · exact h₃.trans (h₂.trans h₁)

theorem prefixActualAdjacentChart_payload (A : ActualMasterBank U S k) (l b : Bool)
    (r : Rank a) (h : r.1=0) (i : ℕ) :
    actualAmalgamAdjacent A.readFields.actualAmalgam l ((U.endpointPair l).chartKey S k (.base b r h i)) =
      A.readFields.payload r h (Quot.mk _ (l,b,i)) := by
  let e := shape_at_base ((printedDiagramSpec S).shape r) h
  rw [A.readFields.adjacent_chart_from_fields,(U.endpointPair l).chartFromCompatible_at S k _
    (A.readFields.compatibleLeg l),occurrenceReadRaw_base _ S k _ b r h i e,
    A.readFields.cast_rawDiagram l b r i _ e]
  rfl

/-- Finite consistent raw probes descend to the prescribed finite
pattern on physical owners, without changing any requested value. -/
theorem finite_prefix_outgoing_requests_descend {r : Rank a} {J : Type*} [Finite J]
    (own : J → U.PrefixOutgoingPort S k r) (v : J → Bool)
    (H : ∀ x y, own x=own y → v x=v y) :
    ∃ (F : Finset (U.PrefixOutgoingPort S k r)) (b : F→Bool),
      ∀ j : J, ∃ hj : own j∈F, b ⟨own j,hj⟩=v j := by
  let _ : Fintype J := Fintype.ofFinite J
  let F := (Finset.univ : Finset J).image own
  have orig (x : F) : ∃ j : J,own j=x.1 := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp x.2
    exact ⟨j,hj⟩
  refine ⟨F,fun x=>v (orig x).choose,fun j=>?_⟩
  have hj : own j∈F := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact ⟨hj,H _ _ (orig ⟨own j,hj⟩).choose_spec⟩

/-- Exact finite-avoidance readout in the actual charts. The one
candidate is shared; its outgoing probe can be requested in all
views, even when the upper rank is the split itself. -/
theorem prefix_vertex_trial_actual_chart_avoiding {r : Rank a} (hk : r.1<k.1)
    (A : ActualMasterBank U S k) (l b : Bool) (p : (scheduleNode S r).physicalParent)
    (F : U.PrefixVertexPattern S k r) (D : Finset ℕ)
    (H : ∀ N,∃ n≥N, U.PrefixVertexRealizes S k hk A l b F
      (U.prefixPhysicalVertexTrial S k hk l b p n)) :
    ∃ i, i∉D ∧ (scheduleNode S r).parentSlot i=p ∧
      (∀ j : F.lower,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.bit b j.1.1.1 r j.1.1.2 i j.1.2))=F.lowerValue j) ∧
      (∀ (j : F.upper) (l' b' : Bool) (y : ℕ),
        j.1.2=Quot.mk (U.vertexSiteStep S k j.1.1.1) (l',b',y) →
        actualAmalgamAdjacent A.readFields.actualAmalgam l'
          ((U.endpointPair l').chartKey S k (.bit b' r j.1.1.1 j.1.1.2 y i))=F.upperValue j) ∧
      (∀ j : F.path.toFinset,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.path b r j.1.1.down i))∈ordinaryPathCylinder j.1.2) ∧
      (∀ j : F.payload.toFinset,
        actualAmalgamAdjacent A.readFields.actualAmalgam l
          ((U.endpointPair l).chartKey S k (.base b r j.1.1.down i))∈prefixPayloadCylinder j.1.2) := by
  let f := U.prefixPhysicalVertexTrial S k hk l b p
  have hf := U.prefixPhysicalVertexTrial_injective S k hk l b p
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (D.preimage f hf.injOn)
  obtain ⟨n,hn,hl,hu,hp,hb⟩ := H N
  refine ⟨f n,?_,U.prefixPhysicalVertexTrial_parentSlot S k hk l b p n,?_,?_,?_,?_⟩
  · intro H
    exact (not_lt_of_ge hn) (Finset.mem_range.mp (hN (Finset.mem_preimage.mpr H)))
  · intro j
    rw [U.ordinaryActualAdjacentChart_bit]
    exact hl j
  · intro j l' b' y e
    rw [U.ordinaryActualAdjacentChart_bit]
    have H := hu j
    rw [e,U.prefixOutgoingSite_raw] at H
    exact H
  · intro j
    rw [U.ordinaryActualAdjacentChart_path]
    exact hp j
  · intro j
    rw [U.prefixActualAdjacentChart_payload]
    exact hb j
end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.prefixOutgoingRead_site
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.prefixTrialSite_no_aliases
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_prefix_actual_vertex_trials_residual
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.finite_prefix_outgoing_requests_descend
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.prefix_vertex_trial_actual_chart_avoiding
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.prefixVertexQuotient_allLegs
