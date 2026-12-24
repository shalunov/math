import IUPrintedPairedChronologicalBlueprintStock
import IUPrintedJointBottomPreparationsStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 100000

private theorem homeomorph_changeOnlyFixedPart
    {X A B Y : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y]
    (H : X≃ₜ A×Y) (K : A≃ₜ B) (x : X) (y : Y) :
    (H.trans (K.prodCongr (Homeomorph.refl Y))).symm
        (((H.trans (K.prodCongr (Homeomorph.refl Y))) x).1,y) =
      H.symm ((H x).1,y) := by
  change H.symm (K.symm (K (H x).1),y)=H.symm ((H x).1,y)
  rw [K.symm_apply_apply]

/-- Re-enumerating the fixed coordinates by Fin does not change the
literal unfixed-coordinate section. -/
theorem printedFinitePiPayloadSplit_section_map
    {J : Type v} {D : J→Type w} [∀ j,TopologicalSpace (D j)]
    {n : ℕ} (e : Fin n↪J) (h : ∀ q,D (e q)≃ₜPrintedCantor) (x : ∀ j,D j)
    (y : ∀ j : {j // j∉range e},D j.1) :
    (printedFinitePiPayloadSplit e h).symm ((printedFinitePiPayloadSplit e h x).1,y) =
      (Homeomorph.piEquivPiSubtypeProd (fun j=>j∈range e) D).symm
        (((Homeomorph.piEquivPiSubtypeProd (fun j=>j∈range e) D) x).1,y) := by
  unfold printedFinitePiPayloadSplit
  apply homeomorph_changeOnlyFixedPart

theorem printedFinitePiPayloadSplit_dense_section
    {J : Type v} {D : J→Type w} [∀ j,TopologicalSpace (D j)]
    {n : ℕ} (e : Fin n↪J) (h : ∀ q,D (e q)≃ₜPrintedCantor) (x : ∀ j,D j)
    (U : Set (∀ j,D j))
    (ht : Dense ((fun y=>(printedFinitePiPayloadSplit e h).symm
      ((printedFinitePiPayloadSplit e h x).1,y)) ⁻¹' U)) :
    ∀ X : Set J,range e=X →
      Dense ((fun y=>(Homeomorph.piEquivPiSubtypeProd (fun j=>j∈X) D).symm
        (((Homeomorph.piEquivPiSubtypeProd (fun j=>j∈X) D) x).1,y)) ⁻¹' U) := by
  intro X hX
  subst X
  have hf := funext (printedFinitePiPayloadSplit_section_map e h x)
  rw [hf] at ht
  have instEq : (fun j : J=>Fintype.decidableMemRangeFintype (⇑e) j) =
      (fun j=>Classical.propDecidable (j∈range e)) := Subsingleton.elim _ _
  have hH := congrArg (fun p : DecidablePred (fun j : J=>j∈range e)=>
    @Homeomorph.piEquivPiSubtypeProd J (fun j=>j∈range e) D _ p) instEq
  rw [hH] at ht
  exact ht

private theorem finite_set_enumeration {J : Type v} (X : Set J) (hFin : X.Finite) :
    ∃ n, ∃ e : Fin n↪J, range e=X := by
  let _ : Fintype X := hFin.fintype
  let d := (Fintype.equivFin X).symm
  let e : Fin (Fintype.card X)↪J := d.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨_,e,?_⟩
  ext j
  constructor
  · rintro ⟨p,rfl⟩
    exact (d p).2
  · intro hj
    exact ⟨d.symm ⟨j,hj⟩,congrArg Subtype.val (d.apply_symm_apply ⟨j,hj⟩)⟩

namespace PrintedPairOpenFamily

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

private theorem support_on_enumerated_bottom
    (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a)) (Q : PrintedBottomWordCode)
    (hSupp : (F.payloadRequest hc).Supports Q) (ν : F.index) {n : ℕ}
    (e : Fin n ↪ ↥(range ((F.pattern ν).occurrenceOwner S (F.split ν))))
    (hB : ∀ i,(e i).1.IsBottom) (m N : Fin n→ℕ) (w : ∀ q,Fin (N q)→PrintedCantor)
    (hI : Injective (fun q=>Q.encode (m q) (N q) (w q))) :
    Dense ((fun y=>((F.pattern ν).bottomPayloadSplit S (F.split ν) e hB).symm
      ((fun q=>Q.encode (m q) (N q) (w q)),y)) ⁻¹' F.test ν) :=
  (hSupp (⟨ν,n,⟨e,hB⟩⟩ : F.BottomAssignments) m N w hI).2

private theorem chartFromCompatible_bottomHomeo_read
    (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (b : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ)
    (j : range (P.occurrenceOwner S k)) (hj : j.1.IsBottom)
    (he : j=P.chartKey S k (.base b r hr i)) :
    j.1.bottomHomeo hj (P.chartFromCompatible S k z j)=
      occurrenceReadRaw P S k z (.base b r hr i) := by
  subst j
  exact P.chartFromCompatible_at S k z hz _

private theorem physicalBottomTuple_injective_and_coded
    (P : PairWindowSpec) (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S))
    (hz : P.PhysicalPairCompatible S k z) (hDistinct : P.PointOwnersDistinct S k z)
    (Q : PrintedBottomWordCode)
    (hCode : ∀ b (r : Rank a) (hr : r.1=0) j, ∃ m n, ∃ w : Fin n→PrintedCantor,
        occurrenceReadRaw P S k z (.base b r hr j)=Q.encode m n w)
    {n : ℕ} (e : Fin n ↪ ↥(range (P.occurrenceOwner S k)))
    (hBottom : ∀ i,(e i).1.IsBottom)
    (hBase : ∀ i,∃ (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ),
      e i=P.chartKey S k (.base b r hr j)) :
    let v := (P.bottomPayloadSplit S k e hBottom (P.chartFromCompatible S k z)).1
    Injective v ∧ (∀ i,∃ m n,∃ w : Fin n→PrintedCantor,v i=Q.encode m n w) := by
  let c := P.chartFromCompatible S k z
  let M := P.bottomPayloadSplit S k e hBottom
  let v := (M c).1
  have hRead (i : Fin n) (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ)
      (h : e i=P.chartKey S k (.base b r hr j)) :
      v i=occurrenceReadRaw P S k z (.base b r hr j) :=
    (P.bottomPayloadSplit_reads S k e hBottom c i).trans
      (chartFromCompatible_bottomHomeo_read P k z hz b r hr j (e i) (hBottom i) h)
  have hRange (i : Fin n) : ∃ m n, ∃ w : Fin n→PrintedCantor,v i=Q.encode m n w := by
    obtain ⟨b,r,hr,j,h⟩ := hBase i
    rw [hRead i b r hr j h]
    exact hCode b r hr j
  have hInj : Injective v := by
    intro i j h
    obtain ⟨b,r,hr,x,hx⟩ := hBase i
    obtain ⟨s,q,hq,y,hy⟩ := hBase j
    have er : q=r := Subtype.ext (hq.trans hr.symm)
    subst q
    have he := (hRead i b r hr x hx).symm.trans (h.trans (hRead j s r hr y hy))
    let shape := shape_at_base ((printedDiagramSpec S).shape r) hr
    rw [occurrenceReadRaw_base P S k z b r hr x shape,
      occurrenceReadRaw_base P S k z s r hr y shape] at he
    have hVal := (Equiv.cast (congrArg Shape.Entry shape)).injective he
    have hk : r.1≤k.1 := by rw [hr]; exact zero_le
    have hOwn := hDistinct r (Or.inl hr) b s (Or.inr hk) x y hVal
    apply e.injective
    rw [hx,hy]
    exact Subtype.ext (congrArg (PrintedPairOwner.base r) hOwn)
  exact ⟨hInj,hRange⟩

private theorem selectedPayloadDense_of_enumerated
    (P : PairWindowSpec) (k : Rank a) (A : Finset (PrintedRawPairSource (a:=a)))
    {n : ℕ} (e : Fin n ↪ ↥(range (P.occurrenceOwner S k)))
    (hB : ∀ i,(e i).1.IsBottom) (hX : range e=P.selectedPayloadOwners S k A)
    (c : P.ExactPairChart S k) (U : Set (P.ExactPairChart S k))
    (hD : Dense ((fun y=>(P.bottomPayloadSplit S k e hB).symm
      (((P.bottomPayloadSplit S k e hB) c).1,y)) ⁻¹' U)) :
    Dense ((fun y=>(P.selectedPayloadSplit S k A).symm
      (((P.selectedPayloadSplit S k A) c).1,y)) ⁻¹' U) := by
  unfold PairWindowSpec.bottomPayloadSplit at hD
  unfold PairWindowSpec.selectedPayloadSplit
  exact printedFinitePiPayloadSplit_dense_section
    (J:=↥(range (P.occurrenceOwner S k))) (D:=fun j=>j.1.Fibre) (n:=n)
    e (fun i=>(e i).1.bottomHomeo (hB i)) c U hD (P.selectedPayloadOwners S k A) hX

/-- Exact old-payload section from the common corpus code. The selected
coordinates are the physical bottom owners, not raw occurrences, so the
payload tuple is literally injective even in the shared part. -/
theorem dense_selectedPayloadSection_of_support
    (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a)) (Q : PrintedBottomWordCode)
    (hSupp : (F.payloadRequest hc).Supports Q) (ν : F.index)
    (z : Bool→Diagram (printedDiagramSpec S))
    (hz : (F.pattern ν).PhysicalPairCompatible S (F.split ν) z)
    (hDistinct : (F.pattern ν).PointOwnersDistinct S (F.split ν) z)
    (hCode : ∀ b (r : Rank a) (hr : r.1=0) j, ∃ m n, ∃ w : Fin n→PrintedCantor,
        occurrenceReadRaw (F.pattern ν) S (F.split ν) z (.base b r hr j)=Q.encode m n w)
    (A : Finset (PrintedRawPairSource (a:=a))) :
    let P := F.pattern ν
    let k := F.split ν
    let c := P.chartFromCompatible S k z
    Dense ((fun y=>(P.selectedPayloadSplit S k A).symm
      (((P.selectedPayloadSplit S k A) c).1,y)) ⁻¹' F.test ν) := by
  let P := F.pattern ν
  let k := F.split ν
  let c := P.chartFromCompatible S k z
  let J := range (P.occurrenceOwner S k)
  let X := P.selectedPayloadOwners S k A
  obtain ⟨n,e,hX⟩ := finite_set_enumeration X (P.selectedPayloadOwners_finite S k A)
  have hBase (i : Fin n) :
      ∃ (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ), e i=P.chartKey S k (.base b r hr j) := by
    obtain ⟨s,_,h,hs⟩ := (show e i∈X from hX ▸ mem_range_self i)
    exact ⟨s.side,s.rank,h,s.index,hs⟩
  have hBottom (i : Fin n) : (e i).1.IsBottom := by
    obtain ⟨b,r,hr,j,h⟩ := hBase i
    rw [h]
    trivial
  let M := P.bottomPayloadSplit S k e hBottom
  let v := (M c).1
  have hTuple := physicalBottomTuple_injective_and_coded P k z hz hDistinct Q hCode e hBottom hBase
  have hInj : Injective v := hTuple.1
  have hRange : ∀ i,∃ m n,∃ w : Fin n→PrintedCantor,v i=Q.encode m n w := hTuple.2
  choose m N w hw using hRange
  have hv : v=(fun q=>Q.encode (m q) (N q) (w q)) := funext hw
  have hInj' : Injective (fun q=>Q.encode (m q) (N q) (w q)) := hv ▸ hInj
  have hD := F.support_on_enumerated_bottom hc Q hSupp ν e hBottom m N w hInj'
  let G : (Fin n→PrintedCantor) → Prop := fun v₀=>
    Dense ((fun y=>M.symm (v₀,y)) ⁻¹' F.test ν)
  have hdV : G v := (congrArg G hv).mpr hD
  exact selectedPayloadDense_of_enumerated P k A e hBottom hX c (F.test ν) hdV

end PrintedPairOpenFamily

/-- Raw reindexing only moves a bottom payload to its reindexed slot. -/
theorem printedOccurrenceBase_reindexed
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S)) (x : Bool→Diagram (printedDiagramSpec S))
    (b : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ) :
    occurrenceReadRaw P S k (fun s=>(F s).map (x s)) (.base b r hr ((F b).perm r i))=
      occurrenceReadRaw P S k x (.base b r hr i) := by
  let h := shape_at_base ((printedDiagramSpec S).shape r) hr
  rw [occurrenceReadRaw_base P S k _ b r hr _ h,occurrenceReadRaw_base P S k x b r hr i h,
    (F b).cast_map_entry r _ h]
  rfl

namespace PrintedPairOpenFamily

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem dense_temporaryPayloadSection_of_support
    (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a)) (Q : PrintedBottomWordCode)
    (hSupp : (F.payloadRequest hc).Supports Q) (ν : F.index)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hX : (F.pattern ν).PhysicalPairCompatible S (F.split ν) x)
    (hPoints : (F.pattern ν).PointOwnersDistinct S (F.split ν) x)
    (hCode : ∀ b (r : Rank a) (hr : r.1=0) j, ∃ m n, ∃ w : Fin n→PrintedCantor,
        occurrenceReadRaw (F.pattern ν) S (F.split ν) x (.base b r hr j)=Q.encode m n w)
    (gap : PrintedWidthTwo (L:=L) a) (B : TypedPairFinitePackets a)
    (A : Finset (PrintedRawPairSource (a:=a))) :
    let P := F.pattern ν
    let k := F.split ν
    Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
      (((P.selectedPayloadSplit S k A)
        (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q)) ⁻¹' F.test ν) := by
  let P := F.pattern ν
  let k := F.split ν
  let M := B.installedMotion P S gap k
  let z := fun b=>(M.side b).map (x b)
  have hZ := M.keeps_chart x hX
  have hZP := M.keeps_pointOwnersDistinct x hPoints
  have hCZ (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ) :
      ∃ m n, ∃ w : Fin n→PrintedCantor,
        occurrenceReadRaw P S k z (.base b r hr j)=Q.encode m n w := by
    let i := ((M.side b).perm r).symm j
    have hm : (M.side b).perm r i=j := ((M.side b).perm r).apply_symm_apply j
    have he := printedOccurrenceBase_reindexed S P k M.side x b r hr i
    rw [hm] at he
    rw [he]
    exact hCode b r hr i
  exact F.dense_selectedPayloadSection_of_support hc Q hSupp ν z hZ hZP hCZ A

/-- The literal paired section requirement for the concrete corpus after
its actual pair normalization and a second provisional installed packet.
The same code used to construct C, not arbitrary dense payloads, supplies
all finite distinct owner assignments to the open test. -/
theorem concreteCorpus_temporaryPayloadSection
    (F : PrintedPairOpenFamily.{u,v} S) (hc : Countable (Rank a))
    (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hSupp : (F.payloadRequest hc).Supports Q) (ν : F.index)
    (source : Bool→Diagram (printedDiagramSpec S))
    (N : Bool→RawReindexing (printedDiagramSpec S))
    (gap : PrintedWidthTwo (L:=L) a) (B : TypedPairFinitePackets a) :
    let C := fun b=>printedConcreteMasterCorpus S hc tag E Q T (source b)
    let x := fun b=>(N b).map (C b)
    let P := F.pattern ν
    let k := F.split ν
    P.PhysicalPairCompatible S k x → P.PointOwnersDistinct S k x →
    ∀ A : Finset (PrintedRawPairSource (a:=a)),
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A)
          (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q)) ⁻¹' F.test ν) := by
  let C := fun b=>printedConcreteMasterCorpus S hc tag E Q T (source b)
  let x := fun b=>(N b).map (C b)
  let P := F.pattern ν
  let k := F.split ν
  change P.PhysicalPairCompatible S k x → P.PointOwnersDistinct S k x →
    ∀ A : Finset (PrintedRawPairSource (a:=a)),
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A)
          (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q)) ⁻¹' F.test ν)
  intro hX hPoints A
  refine F.dense_temporaryPayloadSection_of_support hc Q hSupp ν x hX hPoints ?_ gap B A
  intro b r hr j
  let i := ((N b).perm r).symm j
  have hm : (N b).perm r i=j := ((N b).perm r).apply_symm_apply j
  have he := printedOccurrenceBase_reindexed S P k N C b r hr i
  rw [hm] at he
  let base := shape_at_base ((printedDiagramSpec S).shape r) hr
  rw [he,occurrenceReadRaw_base P S k C b r hr i base,
    printedConcreteMasterCorpus_base_read S hc tag E Q T r hr base (source b) i]
  unfold printedCorpusBottom printedBottomBodyReal
  exact ⟨_,_,_,rfl⟩

end PrintedPairOpenFamily

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairOpenFamily.concreteCorpus_temporaryPayloadSection
