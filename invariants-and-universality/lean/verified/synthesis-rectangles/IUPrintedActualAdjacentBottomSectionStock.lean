import IUPrintedActualAdjacentNonbitBridgeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {U : CommonMiddleWindow} {gap : PrintedWidthTwo (L:=L) a}
    {T : U.ThreeViewBottomTests S k}

def adjacentBaseAt (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l b : Bool) (i : ℕ) : U.adjacentBottomOwners S k l :=
  ⟨(U.endpointPair l).chartKey S k (.base b (actualBottomRank k) rfl i),
    ⟨(U.endpointPair l).vertexOwner S k (actualBottomRank k) b i,rfl⟩⟩

theorem adjacentBaseAt_fibre (l b : Bool) (i : ℕ)
    (c : (U.endpointPair l).ExactPairChart S k) :
    U.adjacentBottomFibre S k l (U.adjacentBaseAt S k l b i)
      (c (U.adjacentBaseAt S k l b i).val) =
        c ((U.endpointPair l).chartKey S k (.base b (actualBottomRank k) rfl i)) := by
  apply (U.adjacentBottomFibre S k l (U.adjacentBaseAt S k l b i)).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply eq_of_heq
  exact (ownerBaseFibreHomeo_symm_heq _ _ _ _ _).symm

theorem masterAdjacent_payloadAt (A : ActualMasterBank U S k)
    (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (l b : Bool) (i : ℕ) :
    occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l)
      (.base b (actualBottomRank k) rfl i)=B.bottom (U.actualVertexOwnerAt S k (actualBottomRank k) (l,b,i)) := by
  let r := actualBottomRank k
  let e := shape_at_base ((printedDiagramSpec S).shape r) rfl
  rw [occurrenceReadRaw_base _ _ _ _ _ _ _ _ e]
  change Eq.mp (congrArg Shape.Entry e) ((U.endpointPair l).exactChartDiagram S k b
      (actualAmalgamAdjacent A.readFields.actualAmalgam l) r i)=_
  rw [hAB]
  unfold ActualNonbitBank.amalgam
  rw [GlobalDiagramFields.actualAmalgam_readField,GlobalDiagramFields.cast_rawDiagram _ l b r i _ e]
  rfl

theorem masterAdjacent_movedPayloadAt (A : ActualMasterBank U S k)
    (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (l b : Bool) (i : ℕ) (F : (U.endpointPair l).PhysicalPairMotion S k) :
    let z := fun b=>(F.side b).map (A.adjacentDiagram l b)
    occurrenceReadRaw (U.endpointPair l) S k z (.base b (actualBottomRank k) rfl i)=
      B.bottom (U.actualVertexOwnerAt S k (actualBottomRank k)
        (l,b,((F.side b).perm (actualBottomRank k)).symm i)) := by
  dsimp only
  let r := actualBottomRank k
  let j := ((F.side b).perm r).symm i
  have e := (U.endpointPair l).normalizedOccurrenceRead_reindex S k (A.adjacentDiagram l) F.side
    (.base b r rfl j)
  have H : occurrenceReadRaw (U.endpointPair l) S k
      (fun b=>(F.side b).map (A.adjacentDiagram l b)) (.base b r rfl ((F.side b).perm r j)) =
        occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l) (.base b r rfl j) :=
    congrArg (fun p : PrintedPairFibre=>p.1) e
  have hi : (F.side b).perm r j=i := Equiv.apply_symm_apply _ _
  rw [hi] at H
  exact H.trans (masterAdjacent_payloadAt A B hAB l b j)

theorem masterAdjacent_finiteBottomSection
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (l : Bool) (hR : T.adjacentReshuffles U S k l B.bottom) (n : ℕ)
    (D : TypedPairFinitePackets a) (R : Finset (PrintedRawPairSource (a:=a))) :
    let P := U.endpointPair l
    let x := A.adjacentDiagram l
    Dense ((fun q=>(P.selectedPayloadSplit S k R).symm
      (((P.selectedPayloadSplit S k R) (PrintedActualOldPathSeed.temporaryChart (B:=D) (z:=x))).1,q))
        ⁻¹' T.adjacent l n) := by
  let P := U.endpointPair l
  let x := A.adjacentDiagram l
  let c := PrintedActualOldPathSeed.temporaryChart (P:=P) (k:=k) (B:=D) (z:=x)
  let F := D.installedMotion P S gap k
  let z := fun b=>(F.side b).map (x b)
  have hx : P.PhysicalPairCompatible S k x :=
    P.rawPairCompatible_of_chart S k (actualAmalgamAdjacent A.readFields.actualAmalgam l)
  have hZ : P.PhysicalPairCompatible S k z := F.keeps_chart x hx
  have hC (b : Bool) (i : ℕ) :
      c (U.adjacentBaseAt S k l b i).val = occurrenceReadRaw P S k z
        (.base b (actualBottomRank k) rfl i) := P.chartFromCompatible_at S k z hZ _
  have sub : P.selectedPayloadOwners S k R⊆U.adjacentBottomOwners S k l := by
    rintro d ⟨r,_,hr,e⟩
    have hr' : r.rank=actualBottomRank k := Subtype.ext hr
    subst d
    exact ⟨P.vertexOwner S k r.rank r.side r.index,by
      change PrintedPairOwner.base r.rank (P.vertexOwner S k r.rank r.side r.index)=_
      rw [← hr']⟩
  let K := (P.selectedPayloadOwners_finite S k R).toFinset
  let G : Finset (U.adjacentBottomOwners S k l) := K.attach.image
    (fun j=>⟨j.1,sub ((P.selectedPayloadOwners_finite S k R).mem_toFinset.mp j.2)⟩)
  have EQ : printedBottomSelected (U.adjacentBottomOwners S k l) G=P.selectedPayloadOwners S k R := by
    ext d
    constructor
    · rintro ⟨p,_,rfl⟩
      obtain ⟨j,_,h⟩ := Finset.mem_image.mp ‹p∈G›
      exact (congrArg Subtype.val h) ▸ (P.selectedPayloadOwners_finite S k R).mem_toFinset.mp j.2
    · intro hd
      let d' : ↥K := ⟨d,(P.selectedPayloadOwners_finite S k R).mem_toFinset.mpr hd⟩
      exact ⟨⟨d,sub hd⟩,Finset.mem_image.mpr ⟨d',Finset.mem_attach _ _,rfl⟩,rfl⟩
  let Q := printedBottomSelected (U.adjacentBottomOwners S k l) G
  have H (d : Q) : ∃ b i, (U.adjacentBaseAt S k l b i).val=d.1 := by
    have hb := sub (by simpa only [Q,EQ] using d.2)
    obtain ⟨p,hp⟩ := U.adjacentBottom_existsSite S k l ⟨d.1,hb⟩
    exact ⟨p.1,p.2,hp⟩
  let coord (d : Q) : U.adjacentBottomOwners S k l := ⟨d.1,sub (EQ ▸ d.2)⟩
  let v (d : Q) := U.adjacentBottomFibre S k l (coord d) (c d.1)
  have readV (d : Q) (b : Bool) (i : ℕ) (h : (U.adjacentBaseAt S k l b i).val=d.1) :
      v d=occurrenceReadRaw P S k z (.base b (actualBottomRank k) rfl i) := by
    have E : HEq (U.adjacentBottomFibre S k l (coord d) (c d.1))
        (U.adjacentBottomFibre S k l (U.adjacentBaseAt S k l b i)
          (c (U.adjacentBaseAt S k l b i).val)) := by
      have e : coord d=U.adjacentBaseAt S k l b i := Subtype.ext h.symm
      exact heq_of_eq (congrArg (fun j : U.adjacentBottomOwners S k l=>
        U.adjacentBottomFibre S k l j (c j.val)) e)
    exact (eq_of_heq E).trans ((adjacentBaseAt_fibre l b i c).trans (hC b i))
  have hI : Injective v := by
    intro i j e
    obtain ⟨b,p,hi⟩ := H i
    obtain ⟨b',p',hj⟩ := H j
    have e' := (readV i b p hi).symm.trans (e.trans (readV j b' p' hj))
    let r := actualBottomRank k
    let h := shape_at_base ((printedDiagramSpec S).shape r) rfl
    rw [occurrenceReadRaw_base _ _ _ _ _ _ _ _ h,occurrenceReadRaw_base _ _ _ _ _ _ _ _ h] at e'
    have hD := F.keeps_pointOwnersDistinct x (masterAdjacent_pointOwnersDistinct A B hAB l)
    have hO := hD r (Or.inl rfl) b b' (Or.inr zero_le) p p' ((Equiv.cast (congrArg Shape.Entry h)).injective e')
    exact Subtype.ext (hi.symm.trans ((Subtype.ext (congrArg (PrintedPairOwner.base r) hO)).trans hj))
  have hV (i : Q) : v i∈range B.bottom := by
    obtain ⟨b,p,hp⟩ := H i
    rw [readV i b p hp,masterAdjacent_movedPayloadAt A B hAB l b p F]
    exact mem_range_self _
  obtain ⟨e,hE⟩ := printedReshuffledBottomRestriction_of_actualPayloads
    (A:=fun j : U.AdjacentExactCoordinate S k l=>j.val.Fibre) (U.adjacentBottomFibre S k l) G B.bottom v hI hV
  have hD := (hR G e n).2
  have hP : printedReshuffledBottomRestriction (A:=fun j : U.AdjacentExactCoordinate S k l=>j.val.Fibre)
      (U.adjacentBottomFibre S k l) G e B.bottom =
      (fun j : Q=>c j.val) := by
    funext j
    exact (U.adjacentBottomFibre S k l (coord j)).injective (hE j).2
  rw [hP] at hD
  change Dense {y | (payloadSplit (fun j : U.AdjacentExactCoordinate S k l=>j.val.Fibre) Q).symm
    ((fun j : Q=>c j.val),y)∈T.adjacent l n} at hD
  change Dense {y | (payloadSplit (fun j : U.AdjacentExactCoordinate S k l=>j.val.Fibre)
    (P.selectedPayloadOwners S k R)).symm
    ((fun j : P.selectedPayloadOwners S k R=>c j.val),y)∈T.adjacent l n}
  rwa [← EQ]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.masterAdjacent_finiteBottomSection
