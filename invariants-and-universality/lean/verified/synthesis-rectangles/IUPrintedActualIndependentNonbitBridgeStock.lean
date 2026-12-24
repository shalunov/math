
import IUPrintedActualIndependentAllRankTrialsStock
import IUPrintedIndependentRawSeedInterfaces
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
open CommonMiddleWindow
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {gap : PrintedWidthTwo (L:=L) a} {T : U.ThreeViewBottomTests S k}

theorem masterIndependent_WholeTreePathsDistinct
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits) :
    WholeTreePathsDistinct (actualIndependent A) := by
  intro s t r h i j _ hne
  unfold readPath
  rw [masterIndependent_rawPath,masterIndependent_rawPath,←GlobalDiagramFields.actualAmalgam_readPath,
    ←GlobalDiagramFields.actualAmalgam_readPath,hAB]
  exact B.actual_path_at_sitesDistinct A.readFields.bits r h s s t t i j
    (fun e=>hne (rawIndependentVertex_key_of_owner gap r s t i j e))

def independentSiteAt (s : Bool) (r : Rank a) (i : ℕ) : PrintedIndependentSite (a:=a) k.1 :=
  if h : r.1<k.1 then .inl (⟨r,h⟩,i) else .inr (s,⟨r,h⟩,i)

@[simp] theorem independentSiteAt_rank (s : Bool) (r : Rank a) (i : ℕ) :
    (independentSiteAt (k:=k) s r i).rank k.1=r := by
  unfold independentSiteAt; split <;> rfl

@[simp] theorem independentSiteAt_slot (s : Bool) (r : Rank a) (i : ℕ) :
    (independentSiteAt (k:=k) s r i).slot k.1=i := by
  unfold independentSiteAt; split <;> rfl

theorem independentSiteAt_side (s : Bool) (r : Rank a) (i : ℕ) :
    (independentSiteAt (k:=k) s r i).side k.1=if r.1<k.1 then false else s := by
  unfold independentSiteAt; split <;> simp_all [PrintedIndependentSite.side]

def moveIndependentSite (C : Space (printedDiagramSpec S) k.1) :
    PrintedIndependentSite (a:=a) k.1≃PrintedIndependentSite (a:=a) k.1 where
  toFun
    | .inl (r,i)=>.inl (r,(read C false).perm r i)
    | .inr (s,r,i)=>.inr (s,r,(read C s).perm r i)
  invFun
    | .inl (r,i)=>.inl (r,((read C false).perm r).symm i)
    | .inr (s,r,i)=>.inr (s,r,((read C s).perm r).symm i)
  left_inv x := by rcases x with ⟨r,i⟩|⟨s,r,i⟩ <;> simp
  right_inv x := by rcases x with ⟨r,i⟩|⟨s,r,i⟩ <;> simp

@[simp] theorem moveIndependentSite_rank (C : Space (printedDiagramSpec S) k.1)
    (x : PrintedIndependentSite (a:=a) k.1) : (moveIndependentSite C x).rank k.1=x.rank k.1 := by
  rcases x with ⟨r,i⟩|⟨s,r,i⟩ <;> rfl

theorem moveIndependentSite_apply_at (C : Space (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (i : ℕ) :
    moveIndependentSite C (independentSiteAt (k:=k) s r i) =
      independentSiteAt (k:=k) s r ((read C s).perm r i) := by
  unfold independentSiteAt
  split
  · rename_i h
    cases s
    · rfl
    · dsimp [moveIndependentSite]
      rw [read_agreesBelow C r h]
  · rfl

def moveIndependentBottom (C : Space (printedDiagramSpec S) k.1) :
    independentBottomOwners k ≃ independentBottomOwners k :=
  (moveIndependentSite C).subtypeEquiv fun x=>by simp only [independentBottomOwners,mem_ofPred_eq,moveIndependentSite_rank]

def independentBottomAt (s : Bool) (r : Rank a) (h : r.1=0) (i : ℕ) :
    independentBottomOwners k :=
  ⟨independentSiteAt (k:=k) s r i, (independentSiteAt_rank s r i).trans (Subtype.ext h)⟩

theorem moveIndependentBottom_apply_at (C : Space (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : r.1=0) (i : ℕ) :
    moveIndependentBottom C (independentBottomAt (k:=k) s r h i) =
      independentBottomAt (k:=k) s r h ((read C s).perm r i) :=
  Subtype.ext (moveIndependentSite_apply_at C s r i)

theorem independentBottomAt_reads (d : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : r.1=0) (i : ℕ) :
    let j := independentBottomAt (k:=k) s r h i
    independentBottomFibre S k j (printedIndependentFields (printedDiagramSpec S) k.1 d j.val) =
      readPayload d s r h i := by
  have hp := shape_at_base ((printedDiagramSpec S).shape r) h
  have E (t : Bool) : HEq (readSide d t r i) (readPayload d t r h i) := by
    change HEq (readSide d t r i) (Eq.mp (congrArg Shape.Entry hp) (readSide d t r i))
    exact (cast_heq _ _).symm
  apply (independentBottomFibre S k (independentBottomAt (k:=k) s r h i)).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply eq_of_heq
  refine HEq.trans ?_ (shapeBaseFibreHomeo_symm_heq _ _ _).symm
  change HEq (printedIndependentFields _ _ d (independentSiteAt (k:=k) s r i)) (readPayload d s r h i)
  by_cases hk : r.1<k.1
  · have hShare : readSide d false r i=readSide d s r i := by
      cases s
      · rfl
      · exact congrFun (d.prefix_same r hk) i
    have R : HEq (printedIndependentFields (printedDiagramSpec S) k.1 d (.inl (⟨r,hk⟩,i)))
        (readSide d false r i) :=
      heq_of_eq (printedIndependentFields_read_side (printedDiagramSpec S) k.1 d (.inl (⟨r,hk⟩,i)))
    have Esite : independentSiteAt (k:=k) s r i = .inl (⟨r,hk⟩,i) := by
      unfold independentSiteAt
      split
      · rfl
      · rename_i hno
        exact (hno hk).elim
    rw [Esite]
    exact R.trans ((heq_of_eq hShare).trans (E s))
  · have R : HEq (printedIndependentFields (printedDiagramSpec S) k.1 d (.inr (s,⟨r,hk⟩,i)))
        (readSide d s r i) :=
      heq_of_eq (printedIndependentFields_read_side (printedDiagramSpec S) k.1 d (.inr (s,⟨r,hk⟩,i)))
    have Esite : independentSiteAt (k:=k) s r i = .inr (s,⟨r,hk⟩,i) := by
      unfold independentSiteAt
      split
      · rename_i hy
        exact (hk hy).elim
      · rfl
    rw [Esite]
    exact R.trans (E s)

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.IndependentMatching.masterIndependent_WholeTreePathsDistinct

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
open CommonMiddleWindow
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {gap : PrintedWidthTwo (L:=L) a} {T : U.ThreeViewBottomTests S k}

theorem readPayload_act_at_image (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (s : Bool)
    (r : Rank a) (h : r.1=0) (i : ℕ) :
    readPayload (act p C) s r h ((read C s).perm r i)=readPayload p s r h i := by
  funext n
  let R : PrintedRawFiniteRead L S := .base r h i ((read C s).perm r i) n (readPayload p s r h i n)
  have hr := R.forces_target (readSide p s) (fun r i j=>(read C s).perm r i=j)
    rfl rfl (read C s) (fun _ _ _ h=>h)
  rw [←readSide_act p C s] at hr
  exact hr

theorem masterIndependent_FiniteBottomSectionsFor
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (hResh : T.independentReshuffles U S k B.bottom) (n : ℕ) :
    FiniteBottomSectionsFor (actualIndependent A) (T.endpoint n) := by
  let p := actualIndependent A
  intro F C O hO hNO
  let J := {z : F.slots // z.1.rank.1=0}
  let : Fintype J := Fintype.ofFinite _
  let src (x : J) := independentBottomAt (k:=k) x.1.1.side x.1.1.rank x.2 x.1.1.index
  let tgt (x : J) := moveIndependentBottom C (src x)
  let K := Finset.univ.image tgt
  let Q := printedBottomSelected (independentBottomOwners k) K
  let lift (j : Q) : independentBottomOwners k := ⟨j.1,by
    obtain ⟨x,_,e⟩ := j.2
    exact e ▸ x.2⟩
  let e : Q↪U.VertexQuotient S k (actualBottomRank k) :=
    ⟨fun j=>U.independentBottomEmbedding S k gap ((moveIndependentBottom C).symm (lift j)),by
      intro x y h
      exact Subtype.ext (congrArg (fun z : independentBottomOwners k=>z.val) ((moveIndependentBottom C).symm.injective
        ((U.independentBottomEmbedding S k gap).injective h)))⟩
  let H := printedIndependentFields (printedDiagramSpec S) k.1
  let X := fun s : PrintedIndependentSite (a:=a) k.1=>s.Fibre (printedDiagramSpec S) k.1
  let L := payloadSplit X Q
  let v := printedReshuffledBottomRestriction (independentBottomFibre S k) K e B.bottom
  have mem (x : J) : (tgt x).val∈Q :=
    ⟨tgt x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,rfl⟩
  have HV (x : J) :
      independentBottomFibre S k (tgt x) (v ⟨(tgt x).val,mem x⟩) =
      readPayload p x.1.1.side x.1.1.rank x.2 x.1.1.index := by
    have ee : e ⟨(tgt x).val,mem x⟩ = U.independentBottomEmbedding S k gap (src x) :=
      congrArg (U.independentBottomEmbedding S k gap) ((moveIndependentBottom C).symm_apply_apply (src x))
    have hx := (B.fields U S k gap A.readFields.bits).independent_bottom_actual gap (src x)
    change H (independentEndpointView (B.amalgam U S k gap A.readFields.bits)) (src x).val =
      (independentBottomFibre S k (src x)).symm (B.bottom (U.independentBottomEmbedding S k gap (src x))) at hx
    rw [←hAB] at hx
    change H p (src x).val = _ at hx
    have hRead := independentBottomAt_reads p x.1.1.side x.1.1.rank x.2 x.1.1.index
    change independentBottomFibre S k (src x) (H p (src x).val)=_ at hRead
    rw [hx,Homeomorph.apply_symm_apply] at hRead
    change independentBottomFibre S k (tgt x)
      ((independentBottomFibre S k (tgt x)).symm (B.bottom (e ⟨(tgt x).val,mem x⟩)))=_
    rw [Homeomorph.apply_symm_apply,ee]
    exact hRead
  have eqPart (d : IndependentPairData (printedDiagramSpec S) k.1) (x : J) :
      H d (tgt x).val=v ⟨(tgt x).val,mem x⟩ ↔
        readPayload d x.1.1.side x.1.1.rank x.2 ((read C x.1.1.side).perm x.1.1.rank x.1.1.index) =
        readPayload (act p C) x.1.1.side x.1.1.rank x.2
          ((read C x.1.1.side).perm x.1.1.rank x.1.1.index) := by
    rw [readPayload_act_at_image]
    have E : independentBottomFibre S k (tgt x) (H d (tgt x).val) =
      readPayload d x.1.1.side x.1.1.rank x.2 ((read C x.1.1.side).perm x.1.1.rank x.1.1.index) := by
      have h := moveIndependentBottom_apply_at C x.1.1.side x.1.1.rank x.2 x.1.1.index
      change tgt x=_ at h
      rw [h]
      exact independentBottomAt_reads d _ _ _ _
    exact ⟨fun h=>E.symm.trans ((congrArg (independentBottomFibre S k (tgt x)) h).trans (HV x)),
      fun h=>(independentBottomFibre S k (tgt x)).injective (E.trans (h.trans (HV x).symm))⟩
  have hSection (d : IndependentPairData (printedDiagramSpec S) k.1) :
      d∈F.BottomSection p C ↔ (L (H d)).1=v := by
    constructor
    · intro hd
      funext j
      obtain ⟨z,hz,e'⟩ := j.2
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
      have ej : (⟨(tgt x).val,mem x⟩ : Q)=j := Subtype.ext
        ((congrArg Subtype.val hx).trans e')
      rw [←ej]
      exact (eqPart d x).2 (hd _ x.1.2 x.2)
    · intro hd x hx hr
      let j : J := ⟨⟨x,hx⟩,hr⟩
      exact (eqPart d j).1 (congrFun hd ⟨(tgt j).val,mem j⟩)
  let Y := fun y : remainingPayloads X Q=>H.symm (L.symm (v,y))
  have hOY : IsOpen (Y ⁻¹' O) :=
    hO.preimage (H.symm.continuous.comp (L.symm.continuous.comp (continuous_const.prodMk continuous_id)))
  have hYS (y : remainingPayloads X Q) : Y y∈F.BottomSection p C := by
    apply (hSection _).2
    change (L (H (H.symm (L.symm (v,y))))).1=v
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  have hNY : (Y ⁻¹' O).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := hNO
    have hZ := (hSection z).mp hz'
    have hZ' : (v,(L (H z)).2)=L (H z) := Prod.ext hZ.symm rfl
    refine ⟨(L (H z)).2,?_⟩
    change H.symm (L.symm (v,(L (H z)).2))∈O
    rw [hZ',Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact hz
  have hD : Dense (Y ⁻¹' T.endpoint n) := (hResh K e n).2
  obtain ⟨y,hy,hY⟩ := hD.exists_mem_open hOY hNY
  exact ⟨Y y,hY,hYS y,hy⟩

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.IndependentMatching.masterIndependent_FiniteBottomSectionsFor
