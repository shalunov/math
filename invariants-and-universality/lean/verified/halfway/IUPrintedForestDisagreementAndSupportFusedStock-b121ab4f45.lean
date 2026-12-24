import IUPrintedForestCutDecisionFusedStock
import IUPrintedForestNativeProductFusedStock
import IUPrintedActualMasterOuterJoinStock
import IUAnalyticBairePullback
universe u v w s t
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

structure ViewLift (F : PrintedForestDiagramSpec.{u,v} M) (m : M) (p : F.ViewType m) where
  Space : Type (u+1)
  topology : TopologicalSpace Space
  polish : @PolishSpace Space topology
  Move : Type (u+1)
  act : Move→@Homeomorph Space Space topology topology
  cover : Space→(F.viewChart m p).Space
  openCover : @IsOpenQuotientMap Space _ topology inferInstance cover
  transitive : ∀ U V : Set Space, @IsOpen Space topology U → @IsOpen Space topology V →
    U.Nonempty → V.Nonempty → ∃ f,∃ x∈U,act f x∈V
  preserves : ∀ f x b,Interval.Prefix (F.diagram m) (F.height m)
    (F.viewRead m p (cover x) b) (F.viewRead m p (cover (act f x)) b)

theorem exact_view_lift (m : M) (gap : PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (p : F.ViewType m) : Nonempty (F.ViewLift m p) := by
  let _ : Countable (Rank (F.height m)) := F.count m
  let S := F.schedule m
  let D := F.diagram m
  cases p with
  | none =>
    let _ : PolishSpace (RawPrefix D (F.height m)) := rawPrefixPolish _ _
    let _ : PolishSpace (RawSuffix D (F.height m)) := rawSuffixPolish _ _
    let X := IndependentPairData D (F.height m)
    let _ : PolishSpace X := inferInstanceAs (PolishSpace (RawPrefix _ _ × RawSuffix _ _ × RawSuffix _ _))
    let E := printedSingleCurry D
    let cover (q : X) := E q.left
    refine ⟨⟨X,inferInstance,inferInstance,RawReindexing D,
      fun f=>IndependentPairData.reindex f (F.height m),cover,?_,?_,?_⟩⟩
    · exact E.isOpenQuotientMap.comp (IndependentPairData.left_openQuotientMap _ _)
    · exact IndependentPairData.topologicallyTransitive (F.count m) S (F.height m)
    · intro f x b
      have he (x : X) : F.viewRead m none (cover x) b=x.left := E.symm_apply_apply _
      rw [he,he,IndependentPairData.reindex_left]
      exact f.prefixRelated _ _
  | some q =>
    obtain ⟨k,P⟩ := q
    let X := P.OwnedPairChart S k
    let _ : PolishSpace X := P.ownedPairChart_polish S k
    let action := P.ownedMotion S gap k
    refine ⟨⟨X,inferInstance,inferInstance,ULift.{u+1} (ℕ≃ℕ),
      fun f=>action.act f.down,P.exactChartRead S k,P.exactChartRead_openQuotientMap S k,?_,?_⟩⟩
    · intro U V hU hV hUn hVn
      obtain ⟨f,d,hd,hd'⟩ := action.topologicallyTransitive U V hU hV hUn hVn
      exact ⟨⟨f⟩,d,hd,hd'⟩
    · intro f x b
      change Interval.Prefix D (F.height m)
        (P.exactChartDiagram S k b (P.exactChartRead S k x))
        (P.exactChartDiagram S k b (P.exactChartRead S k (action.act f.down x)))
      rw [P.exactChart_readDiagram,P.exactChart_readDiagram,P.chartDiagram_move S gap k b f.down x]
      exact (P.rootReindex S k b f.down).prefixRelated _ _

theorem finite_view_agreement_dichotomy {I : Type s} [Finite I] (idx : I→M)
    (p : ∀ i,F.ViewType (idx i)) (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (E : (∀ i,Diagram (F.diagram (idx i)))→(∀ i,Diagram (F.diagram (idx i)))→Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y},(∀ i,Interval.Prefix (F.diagram (idx i)) (F.height (idx i)) (x i) (y i))→E x y)
    (hBP : BaireMeasurableSet {d : (F.viewProduct idx p).Space |
      E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)}) :
    {d : (F.viewProduct idx p).Space |
      E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)}∈residual _ ∨
    {d : (F.viewProduct idx p).Space |
      ¬E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)}∈residual _ := by
  let V (i : I) := Classical.choice (F.exact_view_lift (idx i) (gap (idx i)) (p i))
  let X (i : I) := (V i).Space
  let _ (i : I) : TopologicalSpace (X i) := (V i).topology
  let _ (i : I) : PolishSpace (X i) := (V i).polish
  let G (i : I) := (V i).Move
  let C (i : I) := F.viewChart (idx i) (p i)
  let H := PhysicalPayloadChart.product_split C
  let f (x : ∀ i,X i) := H (fun i=>(V i).cover (x i))
  have hF : IsOpenQuotientMap f := H.isOpenQuotientMap.comp (IsOpenQuotientMap.piMap fun i=>(V i).openCover)
  let A := {d : (F.viewProduct idx p).Space |
    E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)}
  have hA : BaireMeasurableSet A := hBP
  have hF' : BaireMeasurableSet (f ⁻¹' A) := hA.preimage hF.continuous hF.isOpenMap
  let act (g : ∀ i,G i) : (∀ i,X i)≃ₜ (∀ i,X i) :=
    Homeomorph.piCongrRight (fun i=>(V i).act (g i))
  have red (x : ∀ i,X i) (i : I) (b : Bool) :
      F.viewProductRead idx p (f x) i b=F.viewRead (idx i) (p i) ((V i).cover (x i)) b :=
    congrArg (fun y : ∀ i,(C i).Space=>F.viewRead (idx i) (p i) (y i) b) (H.symm_apply_apply _)
  have h₀ : (f ⁻¹' A)∈residual _ ∨ (f ⁻¹' A)ᶜ∈residual _ := by
    apply residualDichotomy_of_transitive _ hF' (range act)
    · rintro _ ⟨g,rfl⟩ x
      have h b : ∀ i,Interval.Prefix (F.diagram (idx i)) (F.height (idx i))
          (F.viewProductRead idx p (f x) i b) (F.viewProductRead idx p (f (act g x)) i b) := by
        intro i
        rw [red,red]
        exact (V i).preserves (g i) (x i) b
      have l := hExt (h false)
      have r := hExt (h true)
      exact ⟨fun e=>hE.trans l (hE.trans e (hE.symm r)),
        fun e=>hE.trans (hE.symm l) (hE.trans e r)⟩
    · intro U W hu hw nu nw
      obtain ⟨x,hx⟩ := nu
      obtain ⟨y,hy⟩ := nw
      obtain ⟨U',hu',hsub⟩ := isOpen_pi_iff'.mp hu x hx
      obtain ⟨W',hw',hsub'⟩ := isOpen_pi_iff'.mp hw y hy
      have pick (i : I) := (V i).transitive (U' i) (W' i) (hu' i).1 (hw' i).1
        ⟨x i,(hu' i).2⟩ ⟨y i,(hw' i).2⟩
      choose f x hx hx' using pick
      exact ⟨act f,mem_range_self f,x,hsub (fun i _=>hx i),hsub' (fun i _=>hx' i)⟩
  exact h₀.imp (residual_of_preimage_of_openQuotientMap hF hA)
    (residual_of_preimage_of_openQuotientMap hF hA.compl)

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.finite_view_agreement_dichotomy

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

def wholeSingleContext {I : Type s} [Countable I] (idx : I→M) :
    (∀ i,Diagram (F.diagram (idx i))) ≃ₜ (F.viewProduct idx (fun _=>none)).Space :=
  (Homeomorph.piCongrRight (fun i=>printedSingleCurry (F.diagram (idx i)))).trans
    (PhysicalPayloadChart.product_split (fun i=>F.viewChart (idx i) none))

theorem wholeSingleContext_read {I : Type s} [Countable I] (idx : I→M)
    (d : (F.viewProduct idx (fun _=>none)).Space) (i : I) (b : Bool) :
    F.viewProductRead idx (fun _=>none) d i b = (F.wholeSingleContext idx).symm d i := rfl

namespace CorpusCoding
variable (C : F.CorpusCoding)

/-- One mixed context and the independently tested repeat of its
outside endpoint, using the same records after two separate motions. -/
theorem actual_context_repeat {I : Type s} [Finite I] (idx : I↪M)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x y : F.Space) (p : ∀ i,F.ViewType (idx i)) (hp : ∀ i,C.Fits (idx i) x y (p i)) (side : Bool)
    (A : Set (F.viewProduct idx p).Space) (B : Set (∀ i,Diagram (F.diagram (idx i))))
    (hA : A∈residual _) (hB : B∈residual _) :
    ∃ d∈A,∃ w∈B,∀ i,Interval.Prefix (F.diagram (idx i)) (F.height (idx i))
      (F.viewProductRead idx p d i side) (w i) := by
  let _ (i : I) : Countable (Rank (F.height (idx i))) := F.count (idx i)
  let _ (i : I) : PolishSpace (Diagram (F.diagram (idx i))) := diagramPolish _
  let E := F.wholeSingleContext idx
  have hB' : E.symm ⁻¹' B∈residual _ :=
    (tendsto_residual_of_isOpenMap E.symm.continuous E.symm.isOpenMap).eventually hB
  obtain ⟨A',ha,da,fa⟩ := residual_contains_denseOpen_tests hA
  obtain ⟨B',hb,db,fb⟩ := residual_contains_denseOpen_tests hB'
  let J := ℕ ⊕ ℕ
  let W : J→PhysicalPayloadChart.{max s (u+1),0}
    | .inl _ => F.viewProduct idx p
    | .inr _ => F.viewProduct idx (fun _=>none)
  let U : ∀ j : J, Set (Unit×(W j).Space)
    | .inl n => Prod.snd ⁻¹' A' n
    | .inr n => Prod.snd ⁻¹' B' n
  have op (j : J) : IsOpen (U j) := by
    cases j with
    | inl n => exact (ha n).preimage continuous_snd
    | inr n => exact (hb n).preimage continuous_snd
  have dn (j : J) : Dense (U j) := by
    cases j with
    | inl n => exact isOpenQuotientMap_snd.dense_preimage_iff.mpr (da n)
    | inr n => exact isOpenQuotientMap_snd.dense_preimage_iff.mpr (db n)
  obtain ⟨Q,P,hP,_,hPool,hTests⟩ := PhysicalPayloadChart.parametric_joint_dictionary W U op dn
    (fun m=>printedLookupPool (Nat.unpair (Nat.unpair m).2).1) (fun m=>printedLookupPool_open_nonempty _)
  obtain ⟨z,hz⟩ := hP.nonempty
  obtain ⟨d,hd,hRead⟩ := C.actual_product_comparison_hit idx Q hPool gap x y p hp z
    (fun n=>U (.inl n)) (fun n=>op (.inl n)) (fun n=>hTests z hz (.inl n))
  let x' := if side then y else x
  have hNone (i : I) : C.Fits (idx i) x' x' none :=
    (prefixEquivalence (F.ladder (idx i)) (F.count (idx i)) (F.diagram (idx i)) (F.height (idx i))).refl _
  obtain ⟨w,hw,hwRead⟩ := C.actual_product_comparison_hit idx Q hPool gap x' x'
    (fun _=>none) hNone z (fun n=>U (.inr n)) (fun n=>op (.inr n)) (fun n=>hTests z hz (.inr n))
  refine ⟨d,fa d hd,E.symm w,fb w hw,?_⟩
  intro i
  let R := prefixEquivalence (F.ladder (idx i)) (F.count (idx i)) (F.diagram (idx i)) (F.height (idx i))
  have hs : Interval.Prefix (F.diagram (idx i)) (F.height (idx i)) (C.source Q x' (idx i)) (E.symm w i) :=
    hwRead i false
  exact R.trans (R.symm (hRead i side)) hs

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_context_repeat

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

namespace CommonMiddleWindow

theorem physical_adjacent_rendezvous
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (J : CommonMiddleWindow) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (A : Set (J.leftPair.ExactPairChart S k)) (B : Set (J.rightPair.ExactPairChart S k))
    (C : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (ha : A∈residual _) (hb : B∈residual _) (hc : C∈residual _) :
    ∃ d∈A,∃ f∈B,∃ h∈C,
      Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k false d) h.left ∧
      Prefix (printedDiagramSpec S) a (J.rightPair.exactChartDiagram S k true f) h.right ∧
      Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k true d)
        (J.rightPair.exactChartDiagram S k false f) := by
  obtain ⟨p,d,hd,f,hf,h,hh,l,r,e,hL,hR,he0,he1⟩ :=
    reindexesAllResidualTests_actualMaster (U:=J) (S:=S) (k:=k) gap A B C ha hb hc
  let rel := prefixEquivalence L (inferInstance : Countable (Rank a)) (printedDiagramSpec S) a
  have hl (b : Bool) : Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k b p.1.1)
      (J.leftPair.exactChartDiagram S k b d) :=
    (hL b) ▸ (l b).prefixRelated _ _
  have hr (b : Bool) : Prefix (printedDiagramSpec S) a (J.rightPair.exactChartDiagram S k b p.1.2)
      (J.rightPair.exactChartDiagram S k b f) :=
    (hR b) ▸ (r b).prefixRelated _ _
  have hLe : Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k false p.1.1) h.left := by
    have h0 := (e false).prefixRelated (IndependentPairData.left (independentEndpointView p)) a
    rw [he0,(independentEndpointView_reads p).1] at h0
    exact h0
  have hRe : Prefix (printedDiagramSpec S) a (J.rightPair.exactChartDiagram S k true p.1.2) h.right := by
    have h1 := (e true).prefixRelated (IndependentPairData.right (independentEndpointView p)) a
    rw [he1,(independentEndpointView_reads p).2] at h1
    exact h1
  have hm : Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k true p.1.1)
      (J.rightPair.exactChartDiagram S k false p.1.2) := by
    have hp := J.switchWholeTower_samePrefix S k (J.leftPair.exactChartDiagram S k true p.1.1)
    change Prefix (printedDiagramSpec S) a (J.leftPair.exactChartDiagram S k true p.1.1)
      ((J.switchWholeTower S k).map (J.leftPair.exactChartDiagram S k true p.1.1)) at hp
    rwa [p.2] at hp
  exact ⟨d,hd,f,hf,h,hh,rel.trans (rel.symm (hl false)) hLe,rel.trans (rel.symm (hr true)) hRe,
    rel.trans (rel.symm (hl true)) (rel.trans hm (hr false))⟩

end CommonMiddleWindow

theorem PairWindowSpec.oriented_critical_rendezvous
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (b : Bool) (hp : P.privatePart (!b)=true)
    (A B : Set (P.ExactPairChart S k)) (C : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (ha : A∈residual _) (hb : B∈residual _) (hc : C∈residual _) :
    ∃ d∈A,∃ f∈B,∃ h∈C,
      Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k b d) h.left ∧
      Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k b f) h.right ∧
      Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k (!b) d)
        (P.exactChartDiagram S k (!b) f) := by
  let W := P.reverseSidesChart S gap k
  have moved (d : P.ExactPairChart S k) (s : Bool) :
      Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k (!s) d)
        (P.reverseSides.exactChartDiagram S k s (W d)) := by
    rw [show P.reverseSides.exactChartDiagram S k s (W d)=
      (P.reverseSidesReindex S k (!s)).map (P.exactChartDiagram S k (!s) d) from
      P.reverseSidesChart_read S gap k d s]
    exact (P.reverseSidesReindex S k (!s)).prefixRelated _ _
  have pull (D : Set (P.ExactPairChart S k)) (hD : D∈residual _) :
      W.symm ⁻¹' D∈residual _ :=
    (tendsto_residual_of_isOpenMap W.symm.continuous W.symm.isOpenMap).eventually hD
  let rel := prefixEquivalence L (inferInstance : Countable (Rank a)) (printedDiagramSpec S) a
  cases b with
  | false =>
    let J : CommonMiddleWindow := ⟨P,P.reverseSides,hp,hp⟩
    obtain ⟨d,hd,f,hf,h,hh,hL,hR,hM⟩ :=
      J.physical_adjacent_rendezvous S gap k A (W.symm ⁻¹' B) C ha (pull B hb) hc
    have hp' (s : Bool) : Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k (!s) (W.symm f))
        (P.reverseSides.exactChartDiagram S k s f) := by
      have h := moved (W.symm f) s
      rwa [W.apply_symm_apply] at h
    exact ⟨d,hd,W.symm f,hf,h,hh,hL,rel.trans (hp' true) hR,rel.trans hM (rel.symm (hp' false))⟩
  | true =>
    let J : CommonMiddleWindow := ⟨P.reverseSides,P,hp,hp⟩
    obtain ⟨d,hd,f,hf,h,hh,hL,hR,hM⟩ :=
      J.physical_adjacent_rendezvous S gap k (W.symm ⁻¹' A) B C (pull A ha) hb hc
    have hp' (s : Bool) : Prefix (printedDiagramSpec S) a (P.exactChartDiagram S k (!s) (W.symm d))
        (P.reverseSides.exactChartDiagram S k s d) := by
      have h := moved (W.symm d) s
      rwa [W.apply_symm_apply] at h
    exact ⟨W.symm d,hd,f,hf,h,hh,rel.trans (hp' false) hL,hR,rel.trans (hp' true) hM⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.oriented_critical_rendezvous

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

/-- The fixed-orientation outer contradiction on one critical factor
and an arbitrary context. Both uses of the contextual pair are the same
point; its outside singleton can be selected only after taking sections. -/
theorem contextual_three_view_conflict
    {X : Type u} {Y : Type v} {A : Type w} {B : Type s} {D : Type t}
    [TopologicalSpace A] [PolishSpace A] [TopologicalSpace B] [PolishSpace B]
    [TopologicalSpace D] [PolishSpace D] [TopologicalSpace Y] [PolishSpace Y]
    (L : Bool→A→X) (R : Bool→B→Y) (dL dR : D→X) (b : Bool)
    (EX : X→X→Prop) (EY : Y→Y→Prop) (ey : Equivalence EY)
    (E : (X×Y)→(X×Y)→Prop) (hE : Equivalence E)
    (he : ∀ {u v : X×Y},EX u.1 v.1 → EY u.2 v.2 → E u v)
    (hAgree : {p : A×B | E (L false p.1,R false p.2) (L true p.1,R true p.2)}∈residual _)
    (hDisagree : {p : D×Y | ¬E (dL p.1,p.2) (dR p.1,p.2)}∈residual _)
    (hContext : ∀ B' : Set B,∀ Y' : Set Y,B'∈residual _→Y'∈residual _→
      ∃ c∈B',∃ y∈Y',EY (R b c) y)
    (hCritical : ∀ A₀ A₁ : Set A,∀ D' : Set D,A₀∈residual _→A₁∈residual _→D'∈residual _→
      ∃ a∈A₀,∃ a'∈A₁,∃ d∈D',EX (L b a) (dL d) ∧
        EX (L b a') (dR d) ∧ EX (L (!b) a) (L (!b) a')) :
    False := by
  have hAcross : ∀ᵇ c : B,∀ᵇ a : A,E (L false a,R false c) (L true a,R true c) :=
    eventually_comeager_sections ((tendsto_residual_of_isOpenMap
      (Homeomorph.prodComm B A).continuous (Homeomorph.prodComm B A).isOpenMap).eventually hAgree)
  have hAgainst : ∀ᵇ y : Y,∀ᵇ d : D,¬E (dL d,y) (dR d,y) :=
    eventually_comeager_sections ((tendsto_residual_of_isOpenMap
      (Homeomorph.prodComm Y D).continuous (Homeomorph.prodComm Y D).isOpenMap).eventually hDisagree)
  obtain ⟨c,hc,y,hy,e⟩ := hContext _ _ hAcross hAgainst
  obtain ⟨a,ha,a',ha',d,hd,hl,hr,hm⟩ := hCritical _ _ _ hc hc hy
  have ea : E (L b a,R b c) (L (!b) a,R (!b) c) := by
    cases b
    · exact ha
    · exact hE.symm ha
  have ea' : E (L b a',R b c) (L (!b) a',R (!b) c) := by
    cases b
    · exact ha'
    · exact hE.symm ha'
  have hm' : E (L (!b) a,R (!b) c) (L (!b) a',R (!b) c) := he hm (ey.refl _)
  exact hd (hE.trans (hE.symm (he hl e))
    (hE.trans ea (hE.trans hm' (hE.trans (hE.symm ea') (he hr e)))))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.contextual_three_view_conflict

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

/-- Isolate one actual factor of a dependent product. -/
def printedPiAt {I : Type v} (X : I→Type u) [∀ i,TopologicalSpace (X i)] (m : I) :
    (∀ i,X i) ≃ₜ X m×(∀ i : {i : I // i≠m},X i.1) where
  toFun x := (x m,fun i=>x i.1)
  invFun p i := if h : i=m then h.symm ▸ p.1 else p.2 ⟨i,h⟩
  left_inv x := by
    funext i
    by_cases h : i=m
    · subst i
      exact dite_eq_left rfl
    · exact dite_eq_right h
  right_inv p := by
    apply Prod.ext
    · exact dite_eq_left rfl
    · funext i
      exact dite_eq_right i.2
  continuous_toFun := (continuous_apply m).prodMk (continuous_pi fun i=>continuous_apply i.1)
  continuous_invFun := by
    apply continuous_pi
    intro i
    by_cases h : i=m
    · subst i
      convert continuous_fst using 1
      funext p
      exact dite_eq_left rfl
    · convert (continuous_apply (⟨i,h⟩ : {i : I // i≠m})).comp continuous_snd using 1
      funext p
      exact dite_eq_right h

theorem printedPiAt_symm_root {I : Type v} (X : I→Type u) [∀ i,TopologicalSpace (X i)] (m : I)
    (q : X m×(∀ i : {i : I // i≠m},X i.1)) : (printedPiAt X m).symm q m=q.1 := by
  classical
  change (if h : m=m then Eq.ndrec (motive:=X) q.1 h.symm else q.2 ⟨m,h⟩)=q.1
  exact dite_eq_left rfl

theorem printedPiAt_symm_other {I : Type v} (X : I→Type u) [∀ i,TopologicalSpace (X i)] (m : I)
    (q : X m×(∀ i : {i : I // i≠m},X i.1)) (i : {i : I // i≠m}) :
    (printedPiAt X m).symm q i.1=q.2 i := by
  classical
  change (if h : i.1=m then Eq.ndrec (motive:=X) q.1 h.symm else q.2 ⟨i.1,h⟩)=q.2 i
  exact dite_eq_right i.2

def IndependentPairData.fullHomeo {a : Ordinal.{u}} (D : DiagramSpec a) :
    IndependentPairData D a ≃ₜ Diagram D where
  toFun := IndependentPairData.left
  invFun z := ((rawPrefixSuffix D a z).1,(rawPrefixSuffix D a z).2,(rawPrefixSuffix D a z).2)
  left_inv q := by
    change ((rawPrefixSuffix D a ((rawPrefixSuffix D a).symm (q.1,q.2.1))).1,
      (rawPrefixSuffix D a ((rawPrefixSuffix D a).symm (q.1,q.2.1))).2,
      (rawPrefixSuffix D a ((rawPrefixSuffix D a).symm (q.1,q.2.1))).2)=q
    rw [Homeomorph.apply_symm_apply]
    have h : q.2.1=q.2.2 := funext fun i=>False.elim (i.2 i.1.2)
    exact congrArg (fun s => (q.1,q.2.1,s)) h
  right_inv z := by
    change (rawPrefixSuffix D a).symm ((rawPrefixSuffix D a z).1,(rawPrefixSuffix D a z).2)=z
    simpa only [Prod.eta] using (rawPrefixSuffix D a).symm_apply_apply z
  continuous_toFun := IndependentPairData.left_continuous _ _
  continuous_invFun := (rawPrefixSuffix D a).continuous.fst.prodMk
    ((rawPrefixSuffix D a).continuous.snd.prodMk (rawPrefixSuffix D a).continuous.snd)

theorem IndependentPairData.fullHomeo_read_right {a : Ordinal.{u}} {D : DiagramSpec a}
    (p : IndependentPairData D a) : IndependentPairData.fullHomeo D p=p.right := by
  funext r
  exact p.prefix_same r r.2

def IndependentPairData.castCut {a : Ordinal.{u}} (D : DiagramSpec a) {k l : Ordinal.{u}}
    (e : k=l) : IndependentPairData D k ≃ₜ IndependentPairData D l := e ▸ Homeomorph.refl _

theorem IndependentPairData.castCut_read {a : Ordinal.{u}} (D : DiagramSpec a) {k l : Ordinal.{u}}
    (e : k=l) (x : IndependentPairData D k) :
    (IndependentPairData.castCut D e x).left=x.left ∧
      (IndependentPairData.castCut D e x).right=x.right := by
  cases e
  exact ⟨rfl,rfl⟩

namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def subfamily {I : Type v} (idx : I→M) : PrintedForestDiagramSpec.{u,v} I where
  height i := F.height (idx i)
  ladder i := F.ladder (idx i)
  schedule i := F.schedule (idx i)
  count i := F.count (idx i)
  positive i := F.positive (idx i)

def criticalCut (m : M) (k : Ordinal.{u}) : F.Cut := fun i=>if i=m then k else F.height i

def independentCriticalHomeo (m : M) (k : Ordinal.{u}) :
    F.Independent (F.criticalCut m k) ≃ₜ
      IndependentPairData (F.diagram m) k × (∀ i : {i : M // i≠m},Diagram (F.diagram i.1)) := by
  let X (i : M) := IndependentPairData (F.diagram i) (F.criticalCut m k i)
  let e0 := IndependentPairData.castCut (F.diagram m)
    (show F.criticalCut m k m=k from ite_eq_left rfl)
  let e1 (i : {i : M // i≠m}) :=
    (IndependentPairData.castCut (F.diagram i.1)
      (show F.criticalCut m k i.1=F.height i.1 from ite_eq_right i.2)).trans
      (IndependentPairData.fullHomeo (F.diagram i.1))
  exact (printedPiAt X m).trans (e0.prodCongr (Homeomorph.piCongrRight e1))

theorem independentCriticalHomeo_read (m : M) (k : Ordinal.{u})
    (q : F.Independent (F.criticalCut m k)) :
    let h := F.independentCriticalHomeo m k q
    printedPiAt (fun i=>Diagram (F.diagram i)) m (F.left _ q)=(h.1.left,h.2) ∧
    printedPiAt (fun i=>Diagram (F.diagram i)) m (F.right _ q)=(h.1.right,h.2) := by
  classical
  let g := F.independentCriticalHomeo m k
  have h1 : (F.left _ q) m=(g q).1.left ∧ (F.right _ q) m=(g q).1.right := by
    let he : F.criticalCut m k m=k := ite_eq_left rfl
    change (q m).left=(IndependentPairData.castCut (F.diagram m) he (q m)).left ∧
      (q m).right=(IndependentPairData.castCut (F.diagram m) he (q m)).right
    exact ⟨(IndependentPairData.castCut_read _ he _).1.symm,(IndependentPairData.castCut_read _ he _).2.symm⟩
  have h2 (i : {i : M // i≠m}) :
      (F.left _ q) i.1=(g q).2 i ∧ (F.right _ q) i.1=(g q).2 i := by
    let he : F.criticalCut m k i.1=F.height i.1 := ite_eq_right i.2
    let p := IndependentPairData.castCut (F.diagram i.1) he (q i.1)
    change (q i.1).left=IndependentPairData.fullHomeo _ p ∧
      (q i.1).right=IndependentPairData.fullHomeo _ p
    exact ⟨(IndependentPairData.castCut_read _ he _).1.symm,
      (IndependentPairData.castCut_read _ he _).2.symm.trans
        (IndependentPairData.fullHomeo_read_right p).symm⟩
  exact ⟨Prod.ext h1.1 (funext fun i=>(h2 i).1),Prod.ext h1.2 (funext fun i=>(h2 i).2)⟩

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.independentCriticalHomeo_read

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 6200000
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

def viewToPair (m : M) (k : Rank (F.height m)) (P : PairWindowSpec)
    (p : F.ViewType m) (h : p=some (k,P)) :
    (F.viewChart m p).Space ≃ₜ P.ExactPairChart (F.schedule m) k := by
  subst p
  exact Homeomorph.refl _

theorem viewToPair_read (m : M) (k : Rank (F.height m)) (P : PairWindowSpec)
    (p : F.ViewType m) (h : p=some (k,P)) (d : (F.viewChart m p).Space) (b : Bool) :
    P.exactChartDiagram (F.schedule m) k b (F.viewToPair m k P p h d) = F.viewRead m p d b := by
  subst p
  rfl

namespace CorpusCoding
variable (C : F.CorpusCoding)

/-- If a realized mixed view fails already in one coordinate with all
other coordinates held fully, its entire agreement event is meager.
The contexts of the two adjacent tests are literally shared. -/
theorem finite_realized_view_disagreement {I : Type v} [Finite I] (idx : I↪M)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x y : F.Space) (p : ∀ i,F.ViewType (idx i)) (hp : ∀ i,C.Fits (idx i) x y (p i))
    (m : I) (k : Rank (F.height (idx m))) (P : PairWindowSpec) (hm : p m=some (k,P))
    (E : (F.subfamily idx).Space→(F.subfamily idx).Space→Prop) (hE : Equivalence E)
    (hExt : ∀ {x y},(F.subfamily idx).Prefix (F.subfamily idx).height x y→E x y)
    (hAna : AnalyticSet {p : (F.subfamily idx).Space×(F.subfamily idx).Space | E p.1 p.2})
    (hFail : ¬(F.subfamily idx).GenericCut E ((F.subfamily idx).criticalCut m k.1)) :
    {d : (F.viewProduct idx p).Space |
      ¬E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)}∈residual _ := by
  let A := F.subfamily idx
  let _ (i : I) : Countable (Rank (F.height (idx i))) := F.count (idx i)
  let _ (i : I) : PolishSpace (Diagram (F.diagram (idx i))) := diagramPolish _
  let I' := {i : I // i≠m}
  let ix : I'↪M := (⟨Subtype.val,Subtype.val_injective⟩ : I'↪I).trans idx
  let pp (i : I') := p i.1
  let X := Diagram (printedDiagramSpec (F.schedule (idx m)))
  let Y := ∀ i : I',Diagram (F.diagram (ix i))
  let _ (i : I') : Countable (Rank (F.height (ix i))) := F.count (ix i)
  let _ (i : I') : PolishSpace (Diagram (F.diagram (ix i))) := diagramPolish _
  let _ : PolishSpace Y := inferInstanceAs (PolishSpace (∀ i : I',Diagram (F.diagram (ix i))))
  let D := IndependentPairData (printedDiagramSpec (F.schedule (idx m))) k.1
  let _ : PolishSpace (RawPrefix (printedDiagramSpec (F.schedule (idx m))) k.1) := rawPrefixPolish _ _
  let _ : PolishSpace (RawSuffix (printedDiagramSpec (F.schedule (idx m))) k.1) := rawSuffixPolish _ _
  let _ : PolishSpace D := inferInstanceAs (PolishSpace (RawPrefix _ _ × RawSuffix _ _ × RawSuffix _ _))
  let V := P.ExactPairChart (F.schedule (idx m)) k
  let _ : PolishSpace V := P.exactPairChart_polish _ _
  let W := (F.viewProduct ix pp).Space
  let H : A.Space≃ₜ X×Y := printedPiAt (fun i=>Diagram (F.diagram (idx i))) m
  let E' (x y : X×Y) := E (H.symm x) (H.symm y)
  have eE : Equivalence E' := ⟨fun _=>hE.refl _,fun a=>hE.symm a,fun a b=>hE.trans a b⟩
  let EX := Interval.Prefix (F.diagram (idx m)) (F.height (idx m))
  let EY (x y : Y) := ∀ i,Interval.Prefix (F.diagram (ix i)) (F.height (ix i)) (x i) (y i)
  have eY : Equivalence EY := ⟨fun _ i=>(prefixEquivalence (F.ladder (ix i)) (F.count (ix i)) _ _).refl _,
    fun e i=>(prefixEquivalence (F.ladder (ix i)) (F.count (ix i)) _ _).symm (e i),
    fun e f i=>(prefixEquivalence (F.ladder (ix i)) (F.count (ix i)) _ _).trans (e i) (f i)⟩
  have atRoot (q : X×Y) : H.symm q m=q.1 :=
    printedPiAt_symm_root (fun i=>Diagram (F.diagram (idx i))) m q
  have atOther (q : X×Y) (i : I') : H.symm q i.1=q.2 i :=
    printedPiAt_symm_other (fun i=>Diagram (F.diagram (idx i))) m q i
  have hext {a b : X×Y} (h₁ : EX a.1 b.1) (h₂ : EY a.2 b.2) : E' a b := by
    apply hExt
    intro i
    by_cases e : i=m
    · subst i
      exact (atRoot a).symm ▸ (atRoot b).symm ▸ h₁
    · exact (atOther a ⟨i,e⟩).symm ▸ (atOther b ⟨i,e⟩).symm ▸ h₂ ⟨i,e⟩
  let J := A.criticalCut m k.1
  let _ : PolishSpace (A.Independent J) := A.independent_polish J
  have hIndBP : BaireMeasurableSet {q : A.Independent J | E (A.left J q) (A.right J q)} := by
    have hc := ((A.left_openQuotientMap J).continuous.prodMk (A.right_openQuotientMap J).continuous)
    exact AnalyticBaire.analytic_baire (hAna.preimage hc)
  have hIndNeg : {q : A.Independent J | ¬E (A.left J q) (A.right J q)}∈residual _ := by
    rcases A.independent_agreement_dichotomy J E hE hExt hIndBP with h|h
    · exact False.elim (hFail ((A.independentAgreement_iff_genericCut J E hE hExt).mp h))
    · exact h
  let hD : A.Independent J≃ₜ D×Y := A.independentCriticalHomeo m k.1
  have h0 : {p : D×Y | ¬E' (p.1.left,p.2) (p.1.right,p.2)}∈residual _ := by
    have he := (tendsto_residual_of_isOpenMap hD.symm.continuous hD.symm.isOpenMap).eventually hIndNeg
    apply he.mono
    intro p hp
    have legs := A.independentCriticalHomeo_read m k.1 (hD.symm p)
    change H (A.left J (hD.symm p))=((hD (hD.symm p)).1.left,(hD (hD.symm p)).2) ∧
      H (A.right J (hD.symm p))=((hD (hD.symm p)).1.right,(hD (hD.symm p)).2) at legs
    rw [hD.apply_symm_apply] at legs
    intro eq
    change E (H.symm (p.1.left,p.2)) (H.symm (p.1.right,p.2)) at eq
    rw [←legs.1,←legs.2,H.symm_apply_apply,H.symm_apply_apply] at eq
    exact hp eq
  let Ct (i : I) := F.viewChart (idx i) (p i)
  let H₀ := PhysicalPayloadChart.product_split Ct
  let H₁ := PhysicalPayloadChart.product_split (fun i=>F.viewChart (ix i) (pp i))
  let q0 := F.viewToPair (idx m) k P (p m) hm
  let Hc : (F.viewProduct idx p).Space≃ₜ V×W :=
    H₀.symm.trans ((printedPiAt (fun i=>(Ct i).Space) m).trans (q0.prodCongr H₁))
  have read (d : (F.viewProduct idx p).Space) (b : Bool) :
      H (fun i=>F.viewProductRead idx p d i b)=
      (P.exactChartDiagram (F.schedule (idx m)) k b (Hc d).1,
        fun i=>F.viewProductRead ix pp (Hc d).2 i b) := by
    apply Prod.ext
    · exact (F.viewToPair_read (idx m) k P (p m) hm ((H₀.symm d) m) b).symm
    · funext i
      have hh : H₁.symm (Hc d).2=(fun i : I'=> (H₀.symm d) i.1) := H₁.symm_apply_apply _
      exact congrArg (fun q : (i : I')→(Ct i.1).Space=>F.viewRead (ix i) (pp i) (q i) b) hh.symm
  have hBP : BaireMeasurableSet {d : (F.viewProduct idx p).Space |
      E (fun i=>F.viewProductRead idx p d i false) (fun i=>F.viewProductRead idx p d i true)} :=
    AnalyticBaire.analytic_baire (hAna.preimage
      ((continuous_pi fun i=>F.viewProductRead_continuous idx p i false).prodMk
        (continuous_pi fun i=>F.viewProductRead_continuous idx p i true)))
  rcases F.finite_view_agreement_dichotomy idx p gap E hE hExt hBP with hA|hBad
  · exfalso
    have hA' : {f : V×W | E'
        (P.exactChartDiagram (F.schedule (idx m)) k false f.1,fun i=>F.viewProductRead ix pp f.2 i false)
        (P.exactChartDiagram (F.schedule (idx m)) k true f.1,fun i=>F.viewProductRead ix pp f.2 i true)}∈residual _ := by
      have he := (tendsto_residual_of_isOpenMap Hc.symm.continuous Hc.symm.isOpenMap).eventually hA
      apply he.mono
      intro q hq
      have hl := read (Hc.symm q) false
      have hr := read (Hc.symm q) true
      rw [Hc.apply_symm_apply] at hl hr
      have hl' := (H.symm_apply_apply _).symm.trans (congrArg H.symm hl)
      have hr' := (H.symm_apply_apply _).symm.trans (congrArg H.symm hr)
      exact hl' ▸ hr' ▸ hq
    obtain ⟨b,hb⟩ : ∃ b : Bool,P.privatePart (!b)=true := by
      rcases P.distinct with h|h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    exact contextual_three_view_conflict
      (fun b d=>P.exactChartDiagram (F.schedule (idx m)) k b d)
      (fun b d i=>F.viewProductRead ix pp d i b) IndependentPairData.left IndependentPairData.right
      b EX EY eY E' eE (fun h₁ h₂=>hext h₁ h₂) hA' h0
      (fun B Z hB hZ=>C.actual_context_repeat ix gap x y pp (fun i=>hp i.1) b B Z hB hZ)
      (fun B B' D hB hB' hD=>P.oriented_critical_rendezvous (F.schedule (idx m))
        (gap (idx m)) k b hb B B' D hB hB' hD)
  · exact hBad

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.finite_realized_view_disagreement


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def restrictTo (S : Finset M) (x : F.Space) : (F.subfamily (Subtype.val : ↥S→M)).Space :=
  fun m=>x m.1

def extendFrom (S : Finset M) (x : (F.subfamily (Subtype.val : ↥S→M)).Space) : F.Space :=
  fun m=> if h : m∈S then x ⟨m,h⟩ else (fun r=>distinctEntry ((F.diagram m).shape r))

theorem restrictTo_read (S : Finset M) (x : F.Space) (m : ↥S) :
    F.restrictTo S x m=x m.1 := rfl

theorem extendFrom_read (S : Finset M) (x : (F.subfamily (Subtype.val : ↥S→M)).Space) (m : ↥S) :
    F.extendFrom S x m.1=x m := by
  unfold extendFrom
  exact dite_eq_left m.2

theorem extendFrom_continuous (S : Finset M) : Continuous (F.extendFrom S) := by
  apply continuous_pi
  intro m
  by_cases hm : m∈S
  · have e : (fun x=>(F.extendFrom S x) m)=(fun x=>x ⟨m,hm⟩) :=
      funext fun x=>F.extendFrom_read S x ⟨m,hm⟩
    rw [e]
    exact continuous_apply _
  · have e : (fun x=>(F.extendFrom S x) m)=
        (fun _=>fun r=>distinctEntry ((F.diagram m).shape r)) := funext fun _=>dite_eq_right hm
    rw [e]
    exact continuous_const

theorem restrictTo_openQuotient (S : Finset M) : IsOpenQuotientMap (F.restrictTo S) := by
  let H := payloadSplit (fun m=>Diagram (F.diagram m)) (↑S : Set M)
  let _ : Nonempty (remainingPayloads (fun m=>Diagram (F.diagram m)) (↑S : Set M)) :=
    ⟨fun m r=>distinctEntry ((F.diagram m.1).shape r)⟩
  exact isOpenQuotientMap_fst.comp H.isOpenQuotientMap

def supportedRelation (S : Finset M) (E : F.Space→F.Space→Prop) :
    (F.subfamily (Subtype.val : ↥S→M)).Space→(F.subfamily (Subtype.val : ↥S→M)).Space→Prop :=
  fun x y=>E (F.extendFrom S x) (F.extendFrom S y)

theorem supportedRelation_exact (S : Finset M) (E : F.Space→F.Space→Prop)
    (hE : Equivalence E) (hS : F.Supports (↑S : Set M) E) (x y : F.Space) :
    F.supportedRelation S E (F.restrictTo S x) (F.restrictTo S y) ↔ E x y := by
  have hx (x : F.Space) : E x (F.extendFrom S (F.restrictTo S x)) := by
    apply hS
    intro m hm
    rw [F.extendFrom_read S (F.restrictTo S x) ⟨m,hm⟩]
    exact (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (F.height m)).refl _
  exact ⟨fun h=>hE.trans (hx x) (hE.trans h (hE.symm (hx y))),
    fun h=>hE.trans (hE.symm (hx x)) (hE.trans h (hx y))⟩

theorem supportedRelation_extends (S : Finset M) (E : F.Space→F.Space→Prop)
    (hS : F.Supports (↑S : Set M) E) {x y : (F.subfamily (Subtype.val : ↥S→M)).Space}
    (h : (F.subfamily (Subtype.val : ↥S→M)).Prefix (F.subfamily (Subtype.val : ↥S→M)).height x y) :
    F.supportedRelation S E x y := by
  apply hS
  intro m hm
  rw [F.extendFrom_read S x ⟨m,hm⟩,F.extendFrom_read S y ⟨m,hm⟩]
  exact h ⟨m,hm⟩

theorem supportedRelation_genericCut_lift (S : Finset M) (E : F.Space→F.Space→Prop)
    (hE : Equivalence E) (hS : F.Supports (↑S : Set M) E) (k : F.Cut)
    (h : (F.subfamily (Subtype.val : ↥S→M)).GenericCut (F.supportedRelation S E) (fun m=>k m.1)) :
    F.GenericCut E k := by
  obtain ⟨R,hR,hCut⟩ := h
  let q := F.restrictTo S
  let hQ := F.restrictTo_openQuotient S
  exact ⟨q ⁻¹' R,(tendsto_residual_of_isOpenMap hQ.continuous hQ.isOpenMap).eventually hR,
    fun x hx y hy hxy=>(F.supportedRelation_exact S E hE hS x y).mp
      (hCut (q x) hx (q y) hy (fun i=>hxy i.1))⟩

theorem prefix_first_failure (m : M) (x y : Diagram (F.diagram m))
    (h : ¬Interval.Prefix (F.diagram m) (F.height m) x y) :
    ∃ k : Rank (F.height m),Interval.Prefix (F.diagram m) k.1 x y ∧
      ¬rosterEq (F.diagram m) x y k := by
  let bad : Set Ordinal.{u} := {k | ∃ r : Rank (F.height m),r.1=k ∧ ¬rosterEq (F.diagram m) x y r}
  have hn : bad.Nonempty := by
    by_contra e
    apply h
    intro r hr
    by_contra e'
    exact e ⟨r.1,r,rfl,e'⟩
  obtain ⟨j,⟨k,rfl,hbad⟩,hmin⟩ := (wellFounded_lt (α:=Ordinal.{u})).has_min bad hn
  exact ⟨k,fun r hr=>by
    by_contra e
    exact (hmin r.1 ⟨r,rfl,e⟩ hr),hbad⟩

def viewCut {m : M} : F.ViewType m→Ordinal.{u}
  | none => F.height m
  | some (k,_)=>k.1

namespace CorpusCoding
variable {F} (C : F.CorpusCoding)

theorem realized_views {I : Type v} (idx : I→M) (Q : PrintedBottomWordCode)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x y : F.Space) :
    ∃ p : ∀ i,F.ViewType (idx i),∀ i,C.Fits (idx i) x y (p i) := by
  have hh (m : M) : ∃ p : F.ViewType m,C.Fits m x y p := by
    by_cases hf : Interval.Prefix (F.diagram m) (F.height m) (x m) (y m)
    · exact ⟨none,hf⟩
    · obtain ⟨k,h1,h2⟩ := F.prefix_first_failure m (x m) (y m) hf
      obtain ⟨P,_,_,hT⟩ := printedConcreteCorpus_pair_typed_at_any_split (F.schedule m) (F.count m)
        (C.tag m) (C.alphabet m) (C.wordCode Q m) (C.table m) (C.distinguishes m) (gap m) k (x m) (y m) h1 h2
      exact ⟨some (k,P),h1,h2,hT⟩
  choose p h using hh
  exact ⟨fun i=>p (idx i),fun i=>h (idx i)⟩

theorem fits_prefix_le (m : M) {x y : F.Space} {p : F.ViewType m}
    (h : C.Fits m x y p) {j : Ordinal.{u}} (hj : j≤F.viewCut p) :
    Interval.Prefix (F.diagram m) j (x m) (y m) := by
  have h' : Interval.Prefix (F.diagram m) (F.viewCut p) (x m) (y m) := by
    cases p with
    | none => exact h
    | some r => exact h.1
  exact fun r hr=>h' r (hr.trans_le hj)

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.supportedRelation_genericCut_lift
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.realized_views

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
variable {Z : Type w} [TopologicalSpace Z]

/-- The whole single forest, in precisely the same record interface
as every one of its finite mixed comparisons. -/
def sameWholeChart : PhysicalPayloadChart.{max v (u+1),0} where
  Site := F.RecordSlot
  Fibre := F.RecordFibre
  topologies p := inferInstanceAs (TopologicalSpace (F.RecordFibre p))
  polish p := shapeEntryPolish _
  countable := by
    let _ (m : M) : Countable (Rank (F.height m)) := F.count m
    infer_instance
  bottom := {p | p.2.1.1=0}
  homeo p hp := by
    change ((F.diagram p.1).shape p.2.1).Entry ≃ₜ PrintedCantor
    let e : ((F.diagram p.1).shape p.2.1)=.base hp := shape_at_base _ hp
    exact e.symm ▸ Homeomorph.refl PrintedCantor

def sameWholeParam : Z×F.Space ≃ₜ Z×F.sameWholeChart.Space :=
  (Homeomorph.refl Z).prodCongr F.recordSpace

def wholeBottom : F.BottomSlot ↪ F.sameWholeChart.BottomSite :=
  ⟨fun p=>⟨F.bottomToSlot p,rfl⟩,fun _ _ h=>F.bottomToSlot.injective (congrArg Subtype.val h)⟩

theorem sameWhole_native_supports (Q : PrintedBottomWordCode) (O : ℕ→Set (Z×F.Space)) (z : Z)
    (h : ∀ n,F.sameWholeChart.SupportsAt (F.sameWholeParam.symm ⁻¹' O n) Q z) :
    F.ParameterTestSupports O Q z := by
  intro j n e m l w hi
  let f : Fin n↪F.sameWholeChart.BottomSite := e.trans F.wholeBottom
  have H := h j n f m l w hi
  exact H

variable [PolishSpace Z] [Nonempty Z]
theorem shared_single_and_mixed_dictionary {I : Type v} [Countable I]
    (C : I→PhysicalPayloadChart.{max v (u+1),0}) (U : ∀ i,Set (Z×(C i).Space))
    (hU : ∀ i,IsOpen (U i) ∧ Dense (U i))
    (O : ℕ→Set (Z×F.Space)) (hO : ∀ n,IsOpen (O n) ∧ Dense (O n)) :
    ∃ (Q : PrintedBottomWordCode) (B : Set Z), Dense B ∧ IsGδ B ∧
      (∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1) ∧
      ∀ z∈B,F.ParameterTestSupports O Q z ∧ ∀ i,(C i).SupportsAt (U i) Q z := by
  let G : ℕ ⊕ I→PhysicalPayloadChart.{max v (u+1),0}
    | .inl _ => F.sameWholeChart
    | .inr i => C i
  let T : ∀ i,Set (Z×(G i).Space)
    | .inl n => F.sameWholeParam.symm ⁻¹' O n
    | .inr i => U i
  have hT (i) : IsOpen (T i) ∧ Dense (T i) := by
    cases i with
    | inl n => exact ⟨(hO n).1.preimage F.sameWholeParam.continuous_symm,
        F.sameWholeParam.symm.isOpenQuotientMap.dense_preimage_iff.mpr (hO n).2⟩
    | inr i => exact hU i
  obtain ⟨Q,B,hB,hG,hQ,hBoth⟩ := PhysicalPayloadChart.parametric_joint_dictionary G T
    (fun i=>(hT i).1) (fun i=>(hT i).2) (fun m=>printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (fun m=>printedLookupPool_open_nonempty _)
  exact ⟨Q,B,hB,hG,hQ,fun z hz=>⟨F.sameWhole_native_supports Q O z (fun n=>hBoth z hz (.inl n)),
    fun i=>hBoth z hz (.inr i)⟩⟩

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.shared_single_and_mixed_dictionary
