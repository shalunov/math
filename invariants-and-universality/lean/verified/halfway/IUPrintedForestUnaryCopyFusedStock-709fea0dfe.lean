import IUPrintedForestNativeProductFusedStock
import Mathlib.Topology.InductiveDimension.Classes

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

abbrev ForestReindexing (F : PrintedForestDiagramSpec.{u,v} M) := ∀ m,RawReindexing (F.diagram m)
abbrev ForestSingleGraph (F : PrintedForestDiagramSpec.{u,v} M) :=
  ∀ m,PrintedFiniteSingleGraph (F.schedule m)
abbrev ForestSingleCertificate (F : PrintedForestDiagramSpec.{u,v} M) :=
  ∀ m,PrintedSingleCertificate (F.schedule m)

def FamilyTargetTest (I : Finset M) (cert : F.ForestSingleCertificate) : Set F.Space :=
  (↑I : Set M).pi fun m=>(cert m).targetTest

def FamilyMap (R : F.ForestReindexing) (x : F.Space) : F.Space := fun m=>(R m).map (x m)

namespace CorpusCoding

variable (C : F.CorpusCoding) {Z : Type w} [TopologicalSpace Z]
set_option maxHeartbeats 4200000 in
/-- One genuinely joint open test after retaining every old finite
slot and every prior reserve decision. The new parameter neighborhood
works for all resulting legal completions, not just the chosen point. -/
theorem actual_joint_finite_continuation
    (Q : PrintedBottomWordCode)
    (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x : F.Space) (z : Z) (O : ℕ→Set (Z×F.Space)) (hQ : F.ParameterTestSupports O Q z)
    (n : ℕ) (hOn : IsOpen (O n))
    (I : Finset M) (G : F.ForestSingleGraph)
    (hFin : ∀ m∈I,(G m).GlobalFinite) (hEmpty : ∀ m∉I,G m=PrintedFiniteSingleGraph.empty) :
    ∃ (J : Finset M) (cert : F.ForestSingleCertificate) (W : Set Z),
      I⊆J ∧ IsOpen W ∧ z∈W ∧ W ×ˢ FamilyTargetTest J cert⊆O n ∧
      (∀ m, (cert m).packet.1.Contains (G m) ∧ (C.source Q x) m∈(cert m).sourceTest) ∧
      (∀ m∉J,(cert m).packet.1=PrintedFiniteSingleGraph.empty) ∧
      (∀ m r i j,(cert m).packet.1.graph r i j → r.1=0 →
        (G m).graph r i j ∨
        (printedWordBodyRoster (F.diagram m) (F.ladder m) (F.count m)
          ((C.alphabet m).read r) Unit (x m) i).2.2≠[]) := by
  let source := C.source Q x
  let old : F.Space := fun m=>(G m).complete.map (source m)
  let re (p : F.BottomSlot) : F.BottomSlot :=
    (p.1,((G p.1).complete.perm (F.bottom p.1)).symm p.2)
  have hr (p : F.BottomSlot) : F.readBottom old p=F.readBottom source (re p) :=
    printedRawBase_transport (G p.1).complete (source p.1) (F.bottom p.1) rfl _ _
      (Equiv.apply_symm_apply _ _)
  have hinj : Injective re := by
    rintro ⟨m,i⟩ ⟨l,j⟩ h
    have e : m=l := congrArg Prod.fst h
    subst l
    exact congrArg (Prod.mk m) (((G m).complete.perm (F.bottom m)).symm.injective
      (congrArg Prod.snd h))
  have thisCode (p : F.BottomSlot) : ∃ d n w,F.readBottom old p=Q.encode d n w := by
    obtain ⟨d,n,w,hw⟩ := C.source_bottom_coded Q x (re p)
    exact ⟨_,n,w,(hr p).trans hw⟩
  have thisInjective : Injective (F.readBottom old) := by
    intro a b h
    exact hinj (C.source_bottom_injective Q x ((hr a).symm.trans (h.trans (hr b))))
  have hLocal (m : M) (hm : m∈I) :=
    printedActualCorpus_single_frozen_continuation
      (S:=F.schedule m) (F.count m) (C.tag m) (C.alphabet m) (C.wordCode Q m)
      (C.truth m) (C.legal m) (C.wordCode_pool Q hPool m) (C.distinguishes m)
      (x m) (gap m) (F.bottom m) (G m) (hFin m hm)
  choose V hV hmV hRef using hLocal
  let V' (m : M) := if h : m∈I then V m h else univ
  let region := (↑I : Set M).pi V'
  have hRegion : IsOpen region := isOpen_set_pi I.finite_toSet fun m hm=>by
    rw [show V' m=V m hm from dite_eq_left hm]
    exact (hV m hm).2
  have hOld : old∈region := by
    intro m hm
    rw [show V' m=V m hm from dite_eq_left hm]
    exact hmV m hm
  let fixed : Finset F.BottomSlot := I.biUnion fun m=>
    ((G m).finite (F.bottom m)).toFinset.image (fun ij=>(m,ij.2))
  have fixed_mem (m : M) (hm : m∈I) {i j : ℕ} (h : (G m).graph (F.bottom m) i j) :
      (m,j)∈fixed :=
    Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_image.mpr ⟨(i,j),
      ((G m).finite (F.bottom m)).mem_toFinset.mpr h,rfl⟩⟩
  obtain ⟨y,hy,hyO,hFreeze⟩ := F.jointly_hit_with_frozen_bottom Q z O hQ n old fixed region
    hRegion hOld (fun p _=>thisCode p) thisInjective.injOn
  obtain ⟨W,U,hW,hU,hz,hyU,hWU⟩ := isOpen_prod_iff.mp hOn z y hyO
  obtain ⟨J₀,patch,hPatch,hSub⟩ := isOpen_pi_iff.mp hU y hyU
  let J := I∪J₀
  let need (m : M) : Set (Diagram (F.diagram m)) := if m∈J₀ then patch m else univ
  have needOK (m : M) : IsOpen (need m) ∧ y m∈need m := by
    by_cases hm:m∈J₀
    · rw [show need m=patch m from ite_eq_left hm]
      exact hPatch m hm
    · rw [show need m=univ from ite_eq_right hm]
      exact ⟨isOpen_univ,mem_univ _⟩
  have localCert (m : M) : ∃ cert : PrintedSingleCertificate (F.schedule m),
      (cert.packet.1.Contains (G m) ∧ source m∈cert.sourceTest) ∧
      (m∉J→cert.packet.1=PrintedFiniteSingleGraph.empty) ∧
      (m∈J₀→cert.targetTest⊆patch m) ∧
      (∀ r i j,cert.packet.1.graph r i j → r.1=0 →
        (G m).graph r i j ∨
        (printedWordBodyRoster (F.diagram m) (F.ladder m) (F.count m)
          ((C.alphabet m).read r) Unit (x m) i).2.2≠[]) := by
    have convert {cert : PrintedSingleCertificate (F.schedule m)} (h : cert.targetTest⊆need m)
        (hm : m∈J₀) : cert.targetTest⊆patch m :=
      (show need m=patch m from ite_eq_left hm) ▸ h
    by_cases hJ : m∈J
    · by_cases hm : m∈I
      · have hyy : y m∈V m hm := by
          have hh := hy m hm
          rwa [show V' m=V m hm from dite_eq_left hm] at hh
        have hBottom (r : Rank (F.height m)) (i j : ℕ) (h : (G m).graph r i j) (h0 : r.1=0) :
            printedRawBase (F.schedule m) (y m) r h0 j=
              printedRawBase (F.schedule m) (old m) r h0 j := by
          have e : r=F.bottom m := Subtype.ext h0
          subst r
          exact hFreeze (m,j) (fixed_mem m hm h)
        obtain ⟨cert,h1,h2,h3,h4⟩ := hRef m hm (y m) hyy hBottom (need m) (needOK m).1 (needOK m).2
        exact ⟨cert,⟨h1,h2⟩,fun h=>False.elim (h hJ),fun hh=>convert h3 hh,h4⟩
      · obtain ⟨cert,h1,h2,h3⟩ := printedActualCorpus_single_first_certificate
          (S:=F.schedule m) (F.count m) (C.tag m) (C.alphabet m) (C.wordCode Q m)
          (C.truth m) (C.legal m) (C.wordCode_pool Q hPool m) (x m) (need m)
          (needOK m).1 ⟨y m,(needOK m).2⟩
        refine ⟨cert,⟨?_,h1⟩,fun h=>False.elim (h hJ),fun hh=>convert h2 hh,?_⟩
        · rw [hEmpty m hm]
          exact fun _ _ _ h=>False.elim h
        · intro r i j h hr'
          exact Or.inr (h3 r i j h hr')
    · have hm : m∉I := fun h=>hJ (Finset.mem_union_left _ h)
      let cert : PrintedSingleCertificate (F.schedule m) :=
        ⟨⟨PrintedFiniteSingleGraph.empty,PrintedFiniteSingleGraph.empty_globalFinite⟩,[],by simp⟩
      refine ⟨cert,⟨?_,fun _ h=>False.elim (List.not_mem_nil h)⟩,fun _=>rfl,?_,
        fun _ _ _ h _=>False.elim h⟩
      · rw [hEmpty m hm]
        exact fun _ _ _ h=>False.elim h
      · intro hh
        exact False.elim (hJ (Finset.mem_union_right _ hh))
  choose cert certOld certEmpty certSub certSafe using localCert
  refine ⟨J,cert,W,Finset.subset_union_left,hW,hz,?_,certOld,certEmpty,certSafe⟩
  rintro ⟨p,u⟩ ⟨hp,hu⟩
  exact hWU ⟨hp,hSub fun m hm=>certSub m hm (hu m (Finset.mem_union_right _ hm))⟩

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_joint_finite_continuation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- Grow one physical packet through its two scheduled raw slots and
one reserved bit, before choosing any joint open product test. -/
theorem printedActualCorpus_single_slots_before_joint_test
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : r.1=0)
    (n : ℕ) (b : Bool) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (hFin : G.GlobalFinite)
    (hValid : G.ReserveProgress r (printedReservedIndex hc E x r) n) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧ H.Covers tgt ∧
      (printedSourceRequestedAllowed hc E x r src (2*(n+1)) →
        ∃ j,H.graph src.1 src.2 j) ∧
      H.ReserveProgress r (printedReservedIndex hc E x r) (n+1) ∧
      H.ReserveOrder r (printedReservedIndex hc E x r) n b := by
  let res := printedReservedIndex hc E x r
  let allowed (p : PrintedRawSlot a) := printedAllowedReservedIndex hc E x r p.2 (2*(n+1))
  let safe (G H : PrintedFiniteSingleGraph S) := ∀ t i j, H.graph t i j → (t.1=0) →
    G.graph t i j ∨ (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read t) Unit x i).2.2≠[]
  have hSafe (G H : PrintedFiniteSingleGraph S) (hc' : H.Contains G) (hSafe' : safe G H)
      (hG : G.ReserveProgress r res (n+1)) : H.ReserveProgress r res (n+1) := by
    apply PrintedFiniteSingleGraph.reserveProgress_of_extension hc' hG
    intro m j h
    refine (hSafe' r _ _ h hr).imp id (fun h=>?_ )
    exact False.elim (((printedReservedIndex_word_nonempty hc E x r hr _).mp h) m rfl)
  obtain ⟨G₁,h1f,h1c,h1v,h1o⟩ := G.reserveAdvance hFin r hr res
    (printedReservedIndex_injective hc E x r) n b hValid
  have hs : ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G₁ ∧
      H.ReserveProgress r res (n+1) ∧
      (printedSourceRequestedAllowed hc E x r src (2*(n+1)) → ∃ j,H.graph src.1 src.2 j) := by
    by_cases h : printedSourceRequestedAllowed hc E x r src (2*(n+1))
    · obtain ⟨H,hf,hc',hh,hE⟩ := G₁.cover_source_with_parent h1f src allowed h
      refine ⟨H,hf,hc',PrintedFiniteSingleGraph.reserveProgress_of_extension hc' h1v ?_,fun _=>hh⟩
      intro m j h
      exact (hE r (res m) j h hr).imp id (fun h=>h m rfl)
    · exact ⟨G₁,h1f,fun _ _ _ h=>h,h1v,fun h'=>False.elim (h h')⟩
  obtain ⟨G₂,h2f,h2c,h2v,h2s⟩ := hs
  obtain ⟨G₃,h3f,h3c,h3t,h3safe⟩ := printedActualCorpus_single_cover_target
    hc tag E Q A hA hPool x G₂ h2f tgt
  refine ⟨G₃,h3f,(h1c.trans h2c).trans h3c,h3t,?_,hSafe G₂ G₃ h3c h3safe h2v,
    h1o.mono (h2c.trans h3c)⟩
  intro h
  obtain ⟨j,hj⟩ := h2s h
  exact ⟨j,h3c _ _ _ hj⟩

theorem printedActualCorpus_single_slots_unrestricted
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (x : Diagram (printedDiagramSpec S)) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (hFin : G.GlobalFinite) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧ H.Covers tgt ∧
      ∃ j,H.graph src.1 src.2 j := by
  obtain ⟨G₁,h1f,h1c,⟨j,h1s⟩,_⟩ := G.cover_source_with_parent hFin src (fun _=>True) (Or.inr trivial)
  obtain ⟨G₂,h2f,h2c,h2t,_⟩ := printedActualCorpus_single_cover_target hc tag E Q A hA hPool x G₁ h1f tgt
  exact ⟨G₂,h2f,h1c.trans h2c,h2t,j,h2c _ _ _ h1s⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_slots_before_joint_test
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_slots_unrestricted

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

structure ForestStage (F : PrintedForestDiagramSpec.{u,v} M) where
  live : Finset M
  cert : F.ForestSingleCertificate
  off : ∀ m∉live,(cert m).packet.1=PrintedFiniteSingleGraph.empty

namespace ForestStage

def graph (S : F.ForestStage) : F.ForestSingleGraph := fun m=>(S.cert m).packet.1

theorem finite (S : F.ForestStage) (m : M) : (S.graph m).GlobalFinite := (S.cert m).packet.2

def Contains (T S : F.ForestStage) : Prop := ∀ m,(T.graph m).Contains (S.graph m)

def Accepts (S : F.ForestStage) (x : F.Space) : Prop := ∀ m∈S.live,x m∈(S.cert m).sourceTest

def Target (S : F.ForestStage) := FamilyTargetTest S.live S.cert

def Allowed (C : F.CorpusCoding) (root : M) (x : F.Space) (n : ℕ)
    (p : Σ m,PrintedRawSlot (F.height m)) : Prop :=
  ∀ h : p.1=root, printedSourceRequestedAllowed (S:=F.schedule root)
    (F.count root) (C.alphabet root) (x root) (F.bottom root)
    (h ▸ p.2) (2*(n+1))

def Progress (S : F.ForestStage) (C : F.CorpusCoding) (root : M) (x : F.Space) (n : ℕ) : Prop :=
  (S.graph root).ReserveProgress (F.bottom root)
    (printedReservedIndex (F.count root) (C.alphabet root) (x root) (F.bottom root)) n

def Order (S : F.ForestStage) (C : F.CorpusCoding) (root : M) (x : F.Space) (n : ℕ) (b : Bool) : Prop :=
  (S.graph root).ReserveOrder (F.bottom root)
    (printedReservedIndex (F.count root) (C.alphabet root) (x root) (F.bottom root)) n b

end ForestStage

namespace CorpusCoding
variable (C : F.CorpusCoding)
variable (Q : PrintedBottomWordCode)
variable (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)

def emptySingleCert (m : M) : PrintedSingleCertificate (F.schedule m) :=
  ⟨⟨PrintedFiniteSingleGraph.empty,PrintedFiniteSingleGraph.empty_globalFinite⟩,[],by simp⟩

include hPool in
theorem actual_forest_initial (root : M) (x : F.Space) (V : Set F.Space) (hV : IsOpen V) (hN : V.Nonempty) :
    ∃ S : F.ForestStage, S.Accepts (C.source Q x) ∧ S.Target⊆V ∧ S.Progress C root x 0 := by
  obtain ⟨y,hy⟩ := hN
  obtain ⟨I,U,hU,hSub⟩ := isOpen_pi_iff.mp hV y hy
  have hh (m : M) : ∃ cert : PrintedSingleCertificate (F.schedule m),
      (m∈I → (C.source Q x) m∈cert.sourceTest ∧ cert.targetTest⊆U m) ∧
      (m∉I → cert.packet.1=PrintedFiniteSingleGraph.empty) ∧
      (∀ r i j,cert.packet.1.graph r i j → r.1=0→
        (printedWordBodyRoster (F.diagram m) (F.ladder m) (F.count m)
          ((C.alphabet m).read r) Unit (x m) i).2.2≠[]) := by
    by_cases hm : m∈I
    · obtain ⟨cert,h1,h2,h3⟩ := printedActualCorpus_single_first_certificate
        (S:=F.schedule m) (F.count m) (C.tag m) (C.alphabet m) (C.wordCode Q m) (C.truth m)
        (C.legal m) (C.wordCode_pool Q hPool m) (x m) (U m)
        (hU m hm).1 ⟨y m,(hU m hm).2⟩
      exact ⟨cert,fun _=>⟨h1,h2⟩,fun h=>False.elim (h hm),h3⟩
    · refine ⟨emptySingleCert (F:=F) m,fun h=>False.elim (hm h),fun _=>rfl,?_⟩
      intro _ _ _ h _
      exact False.elim h
  choose cert hcert hoff hsafe using hh
  let S : F.ForestStage := ⟨I,cert,hoff⟩
  refine ⟨S,fun m hm=>(hcert m hm).1,fun y hy=>hSub (fun m hm=>(hcert m hm).2 (hy m hm)),?_⟩
  intro n
  constructor
  · rintro ⟨j,hj⟩
    exact False.elim (((printedReservedIndex_word_nonempty (F.count root) (C.alphabet root) (x root)
      (F.bottom root) rfl _).mp (hsafe root _ _ _ hj rfl)) n rfl)
  · intro h
    omega

variable {Z : Type w} [TopologicalSpace Z]

include hPool in
set_option maxHeartbeats 4000000 in
theorem actual_forest_scheduled_step (root : M)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (x : F.Space) (z : Z) (O : ℕ→Set (Z×F.Space)) (hQ : F.ParameterTestSupports O Q z)
    (n : ℕ) (hn : IsOpen (O n)) (b : Bool)
    (p : Σ m,PrintedRawSlot (F.height m)) (S : F.ForestStage)
    (hS : S.Progress C root x n) :
    ∃ (T : F.ForestStage) (W : Set Z), T.Contains S ∧ T.Accepts (C.source Q x) ∧
      IsOpen W ∧ z∈W ∧ W ×ˢ T.Target⊆O n ∧
      (T.graph p.1).Covers p.2 ∧
      (ForestStage.Allowed C root x n p → ∃ j,(T.graph p.1).graph p.2.1 p.2.2 j) ∧
      T.Progress C root x (n+1) ∧ T.Order C root x n b := by
  let I := insert root (insert p.1 S.live)
  let rootSlot : PrintedRawSlot (F.height root) := if h : p.1=root then h ▸ p.2 else (F.bottom root,0)
  let reserve := printedReservedIndex (F.count root) (C.alphabet root) (x root) (F.bottom root)
  have localGrowth (m : M) : ∃ H : PrintedFiniteSingleGraph (F.schedule m),
      H.GlobalFinite ∧ H.Contains (S.graph m) ∧
      (m∉I → H=PrintedFiniteSingleGraph.empty) ∧
      (∀ hm : m=p.1,H.Covers (hm.symm ▸ p.2) ∧
        (ForestStage.Allowed C root x n p → ∃ j,H.graph (hm.symm ▸ p.2.1) p.2.2 j)) ∧
      (∀ hm : m=root, (hm ▸ H).ReserveProgress (F.bottom root) reserve (n+1) ∧
        (hm ▸ H).ReserveOrder (F.bottom root) reserve n b) := by
    by_cases hR : m=root
    · subst m
      obtain ⟨H,hf,hc,ht,hs,hprog,hord⟩ := printedActualCorpus_single_slots_before_joint_test
        (S:=F.schedule root) (F.count root) (C.tag root) (C.alphabet root) (C.wordCode Q root)
        (C.truth root) (C.legal root) (C.wordCode_pool Q hPool root) (x root)
        (F.bottom root) rfl n b rootSlot rootSlot (S.graph root) (S.finite root) hS
      refine ⟨H,hf,hc,fun h=>False.elim (h (Finset.mem_insert_self _ _)),?_,fun _=>⟨hprog,hord⟩⟩
      intro hm
      have e : rootSlot=hm.symm ▸ p.2 := dite_eq_left hm.symm
      refine ⟨e ▸ ht,fun hp=>?_⟩
      obtain ⟨j,hj⟩ := hs (e.symm ▸ hp hm.symm)
      exact ⟨j,by cases p; cases hm; simpa only [rootSlot,dite_eq_left rfl] using hj⟩
    · by_cases hP : m=p.1
      · subst m
        obtain ⟨H,hf,hc,ht,j,hj⟩ := printedActualCorpus_single_slots_unrestricted
          (S:=F.schedule p.1) (F.count p.1) (C.tag p.1) (C.alphabet p.1) (C.wordCode Q p.1)
          (C.truth p.1) (C.legal p.1) (C.wordCode_pool Q hPool p.1) (x p.1)
          p.2 p.2 (S.graph p.1) (S.finite p.1)
        refine ⟨H,hf,hc,fun h=>False.elim (h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
          fun _=>⟨ht,fun _=>⟨j,hj⟩⟩,fun h=>False.elim (hR h)⟩
      · refine ⟨S.graph m,S.finite m,fun _ _ _ h=>h,?_,fun h=>False.elim (hP h),
          fun h=>False.elim (hR h)⟩
        exact fun h=>S.off m (fun hz=>h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)))
  choose G hG hC hOff hSlot hReserve using localGrowth
  obtain ⟨J,cert,W,hJ,hW,hz,hSub,h1,h2,hSafe⟩ := C.actual_joint_finite_continuation Q hPool gap
    x z O hQ n hn I G (fun m _=>hG m) hOff
  let T : F.ForestStage := ⟨J,cert,h2⟩
  have hContains (m : M) : (T.graph m).Contains (G m) := (h1 m).1
  have hprog : (G root).ReserveProgress (F.bottom root) reserve (n+1) := (hReserve root rfl).1
  have hord : (G root).ReserveOrder (F.bottom root) reserve n b := (hReserve root rfl).2
  refine ⟨T,W,fun m=>(hC m).trans (hContains m),fun m _=>(h1 m).2,hW,hz,hSub,
    (hContains p.1).covers (hSlot p.1 rfl).1,?_,?_,hord.mono (hContains root)⟩
  · intro h
    obtain ⟨j,hj⟩ := (hSlot p.1 rfl).2 h
    exact ⟨j,hContains p.1 _ _ _ hj⟩
  · apply PrintedFiniteSingleGraph.reserveProgress_of_extension (hContains root) hprog
    intro m j h
    refine (hSafe root _ _ _ h rfl).imp id (fun h'=>?_ )
    exact False.elim (((printedReservedIndex_word_nonempty (F.count root) (C.alphabet root) (x root)
      (F.bottom root) rfl _).mp h') m rfl)

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_forest_initial
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_forest_scheduled_step

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

theorem PrintedRegularTest.pull_continuous {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {K : Set Y} {G : Set X} {p : Y→Prop} {f : X→Y}
    (hp : PrintedRegularTest K p) (hf : Continuous f) (hm : Measurable f) (hG : MapsTo f G K) :
    PrintedRegularTest G (fun x=>p (f x)) := by
  let g : G→K := fun x=>⟨f x.1,hG x.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  exact ⟨hp.1.preimage hm,hp.2.preimage hg⟩

theorem PrintedRegularTest.finiteAll {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {K : Set X} {I : Type v} [Finite I] {p : I→X→Prop}
    (h : ∀ i,PrintedRegularTest K (p i)) :
    PrintedRegularTest K (fun x=>∀ i,p i x) := by
  have eq : {x | ∀ i,p i x} = ⋂ i,{x | p i x} := by ext x; simp
  have eq' : {x : K | ∀ i,p i x.1} = ⋂ i,{x : K | p i x.1} := by ext x; simp
  exact ⟨by rw [eq]; exact MeasurableSet.iInter fun i=>(h i).1,
    by rw [eq']; exact isClopen_iInter_of_finite fun i=>(h i).2⟩

theorem exists_seq_clopen_basis (Z : Type w) [TopologicalSpace Z]
    [SecondCountableTopology Z] [ZeroDimensionalSpace Z] :
    ∃ V : ℕ→Set Z,(∀ n,IsClopen (V n)) ∧ IsTopologicalBasis (range V) := by
  obtain ⟨B,hB,hC,hBasis⟩ := (isTopologicalBasis_isClopen (X:=Z)).exists_countable
  by_cases hN : B.Nonempty
  · obtain ⟨V,rfl⟩ := hC.exists_eq_range hN
    exact ⟨V,fun n=>hB (mem_range_self n),hBasis⟩
  · have e := not_nonempty_iff_eq_empty.mp hN
    rw [e] at hBasis
    have hEmpty : IsEmpty Z := ⟨fun x=>by
      have h := hBasis.sUnion_eq
      have z : x∈⋃₀ (∅ : Set (Set Z)) := by rw [h]; exact mem_univ x
      simp only [sUnion_empty,mem_empty_iff_false] at z⟩
    refine ⟨fun _=>∅,fun _=>isClopen_empty,?_⟩
    have eq : range (fun _ : ℕ=>(∅ : Set Z)) = {∅} := by simp
    rw [eq]
    exact isTopologicalBasis_of_isOpen_of_nhds (fun s hs=>by
      have e : s=∅ := mem_singleton_iff.mp hs
      rw [e]
      exact isOpen_empty) (fun x=>False.elim (hEmpty.false x))

namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}

namespace ForestStage

theorem cert_empty_iff (m : M) (cert : PrintedSingleCertificate (F.schedule m))
    (h : cert.packet.1=PrintedFiniteSingleGraph.empty) : cert=CorpusCoding.emptySingleCert (F:=F) m := by
  have hr : cert.reads=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have he := cert.valid d hd
    rw [h] at he
    cases d with
    | base => exact he
    | bit => exact he.1
    | path => exact he.1
  cases cert
  simp_all only [CorpusCoding.emptySingleCert]
  congr
  exact Subtype.ext h

theorem countable [Countable M] : Countable F.ForestStage := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (m : M) : Countable (PrintedSingleCertificate (F.schedule m)) := PrintedSingleCertificate.countable
  let Y := Σ I : Finset M, ∀ m : ↥I, PrintedSingleCertificate (F.schedule m.1)
  let code (S : F.ForestStage) : Y := ⟨S.live,fun m=>S.cert m.1⟩
  apply Function.Injective.countable (f:=code)
  rintro ⟨I,c,hc⟩ ⟨J,d,hd⟩ h
  change (⟨I,fun m=>c m.1⟩ : Y)=⟨J,fun m=>d m.1⟩ at h
  have e : I=J := congrArg (fun p : Y=>p.1) h
  subst J
  have e₁ : (fun m : ↥I=>c m.1)=(fun m : ↥I=>d m.1) := eq_of_heq (Sigma.mk.inj h).2
  have e₂ : c=d := by
    funext m
    by_cases hm : m∈I
    · exact congrFun e₁ (⟨m,hm⟩ : ↥I)
    · exact (cert_empty_iff m (c m) (hc m hm)).trans (cert_empty_iff m (d m) (hd m hm)).symm
  subst d
  rfl

end ForestStage

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.exists_seq_clopen_basis
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.ForestStage.countable

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z]

abbrev ForestInput (F : PrintedForestDiagramSpec.{u,v} M) (Z : Type w) := Z×F.Space×PrintedCantor
def ForestGenericInput (F : PrintedForestDiagramSpec.{u,v} M) (Z : Type w) : Set (F.ForestInput Z) :=
  {p | p.2.1∈F.genericSpace}

namespace ForestStage
variable (S : F.ForestStage) (C : F.CorpusCoding) (Q : PrintedBottomWordCode) (root : M)

theorem regular_accepts :
    PrintedRegularTest (F.ForestGenericInput Z) (fun p=>S.Accepts (C.source Q p.2.1)) := by
  have h (m : M) : PrintedRegularTest (F.ForestGenericInput Z)
      (fun p=>(C.source Q p.2.1) m∈(S.cert m).sourceTest) := by
    let f : F.ForestInput Z→Diagram (F.diagram m) := fun p=>p.2.1 m
    exact (printedConcreteCorpus_compactTests (F.count m) (C.tag m) (C.alphabet m)
      (C.wordCode Q m) (C.truth m) (S.cert m)).pull_continuous (G:=F.ForestGenericInput Z) (f:=f)
      ((continuous_apply m).comp (continuous_fst.comp continuous_snd))
      ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd))
      (fun _ hp=>hp m)
  apply (PrintedRegularTest.finiteAll (I:=↥S.live) (fun m=>h m.1)).equiv
  exact fun _=>Subtype.forall

theorem regular_progress (n : ℕ) :
    PrintedRegularTest (F.ForestGenericInput Z) (fun p=>S.Progress C root p.2.1 n) := by
  let f : F.ForestInput Z→Diagram (F.diagram root) := fun p=>p.2.1 root
  exact (PrintedRegularTest.from_read
    (PrintedFiniteSingleGraph.ReserveProgress.read (S.graph root) (F.count root)
      (C.alphabet root) (F.bottom root) n)).pull_continuous (G:=F.ForestGenericInput Z) (f:=f)
      ((continuous_apply root).comp (continuous_fst.comp continuous_snd))
      ((measurable_pi_apply root).comp (measurable_fst.comp measurable_snd))
      (fun _ hp=>hp root)

theorem regular_order (n : ℕ) (b : Bool) :
    PrintedRegularTest (F.ForestGenericInput Z) (fun p=>S.Order C root p.2.1 n b) := by
  let f : F.ForestInput Z→Diagram (F.diagram root) := fun p=>p.2.1 root
  exact (PrintedRegularTest.from_read
    (PrintedFiniteSingleGraph.ReserveOrder.read (S.graph root) (F.count root)
      (C.alphabet root) (F.bottom root) n b)).pull_continuous (G:=F.ForestGenericInput Z) (f:=f)
      ((continuous_apply root).comp (continuous_fst.comp continuous_snd))
      ((measurable_pi_apply root).comp (measurable_fst.comp measurable_snd))
      (fun _ hp=>hp root)

theorem regular_allowed (n : ℕ) (q : Σ m,PrintedRawSlot (F.height m)) :
    PrintedRegularTest (F.ForestGenericInput Z) (fun p=>Allowed C root p.2.1 n q) := by
  rcases q with ⟨m,q⟩
  by_cases h : m=root
  · subst m
    let f : F.ForestInput Z→Diagram (F.diagram root) := fun p=>p.2.1 root
    have hq : PrintedRegularTest (printedGenericDiagrams (F.diagram root))
        (fun x=>printedSourceRequestedAllowed (F.count root) (C.alphabet root) x
          (F.bottom root) q (2*(n+1))) := by
      by_cases ht : q.1.1=0
      · exact (PrintedRegularTest.from_read
          (printedAllowedReservedIndex_read (F.count root) (C.alphabet root) (F.bottom root) q.2 (2*(n+1)))).equiv
          (fun x=>by simp [printedSourceRequestedAllowed,ht])
      · exact (PrintedRegularTest.fixed _ True).equiv (fun x=>by simp [printedSourceRequestedAllowed,ht])
    exact (hq.pull_continuous (G:=F.ForestGenericInput Z) (f:=f)
      ((continuous_apply root).comp (continuous_fst.comp continuous_snd))
      ((measurable_pi_apply root).comp (measurable_fst.comp measurable_snd))
      (fun _ hp=>hp root)).equiv fun p=>⟨fun e _=>e,fun e=>e rfl⟩
  · exact (PrintedRegularTest.fixed _ True).equiv (fun p=>by simp [Allowed,h])

theorem regular_coded_order (n : ℕ) (c : F.ForestInput Z→PrintedCantor)
    (hc : Continuous c) (hcm : Measurable c) :
    PrintedRegularTest (F.ForestGenericInput Z) (fun p=>S.Order C root p.2.1 n (c p n)) := by
  let b (p : F.ForestInput Z) := c p n
  have h := PrintedRegularTest.selectBool
    (K:=F.ForestGenericInput Z) (P:=fun p=>S.Order C root p.2.1 n false)
    (Q:=fun p=>S.Order C root p.2.1 n true) b
    ((continuous_apply n).comp hc) ((measurable_pi_apply n).comp hcm)
    (fun t=>by cases t <;> exact S.regular_order C root n _)
  exact h.equiv (fun p=>by cases e : c p n <;> simp [b,e])

end ForestStage
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.ForestStage.regular_accepts
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.ForestStage.regular_allowed
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.ForestStage.regular_coded_order

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z]

namespace CorpusCoding

structure ExecutedTrace (C : F.CorpusCoding) (Q : PrintedBottomWordCode) (root : M)
    (V : Set F.Space) (O : ℕ→Set (Z×F.Space)) (c : F.ForestInput Z→PrintedCantor) where
  site : ℕ→Σ m, PrintedRawSlot (F.height m)
  coversSites : Surjective site
  stage : ℕ→F.ForestInput Z→F.ForestStage
  regular : ∀ (n : ℕ) (U : Set F.ForestStage), PrintedRegularTest (F.ForestGenericInput Z) (fun p=>stage n p∈U)
  accepts : ∀ n p,(stage n p).Accepts (C.source Q p.2.1)
  extendsStage : ∀ n p,(stage (n+1) p).Contains (stage n p)
  progress : ∀ n p,(stage n p).Progress C root p.2.1 n
  order : ∀ n p,(stage (n+1) p).Order C root p.2.1 n (c p n)
  initialTarget : ∀ p,(stage 0 p).Target⊆V
  target : ∀ n p y,y∈(stage (n+1) p).Target→(p.1,y)∈O n
  targetCovered : ∀ n p,((stage (n+1) p).graph (site n).1).Covers (site n).2
  sourceCovered : ∀ n p,ForestStage.Allowed C root p.2.1 n (site n)→
    ∃ j,((stage (n+1) p).graph (site n).1).graph (site n).2.1 (site n).2.2 j

set_option maxHeartbeats 4600000 in
theorem execute_trace [Countable M] [SecondCountableTopology Z] [ZeroDimensionalSpace Z] [OpensMeasurableSpace Z]
    (C : F.CorpusCoding) (Q : PrintedBottomWordCode) (root : M)
    (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (V : Set F.Space) (hV : IsOpen V) (hN : V.Nonempty)
    (O : ℕ→Set (Z×F.Space)) (hO : ∀ n,IsOpen (O n))
    (hQ : ∀ z,F.ParameterTestSupports O Q z)
    (c : F.ForestInput Z→PrintedCantor) (hc : Continuous c) (hcm : Measurable c) :
    Nonempty (C.ExecutedTrace Q root V O c) := by
  let _ : Countable F.ForestStage := ForestStage.countable
  let _ : Nonempty F.ForestStage := ⟨⟨∅,CorpusCoding.emptySingleCert,fun _ _=>rfl⟩⟩
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let Site := Σ m,PrintedRawSlot (F.height m)
  let _ : Nonempty Site := ⟨⟨root,F.bottom root,0⟩⟩
  obtain ⟨site,hSite⟩ := exists_surjective_nat Site
  obtain ⟨W,hW,hBasis⟩ := exists_seq_clopen_basis Z
  obtain ⟨en,hEn⟩ := exists_surjective_nat (F.ForestStage×ℕ)
  let Pkt (i : ℕ) := (en i).1
  let Patch (i : ℕ) := W (en i).2
  let X := F.ForestInput Z
  let K := F.ForestGenericInput Z
  let Init (i : ℕ) : Set X := {p | (Pkt i).Accepts (C.source Q p.2.1) ∧
      (Pkt i).Target⊆V ∧ (Pkt i).Progress C root p.2.1 0}
  let Gate (n i j : ℕ) : Set X := {p | (Pkt j).Contains (Pkt i) ∧ (Pkt j).Accepts (C.source Q p.2.1) ∧
    p.1∈Patch j ∧ Patch j ×ˢ (Pkt j).Target⊆O n ∧
    ((Pkt j).graph (site n).1).Covers (site n).2 ∧
    (ForestStage.Allowed C root p.2.1 n (site n) →
      ∃ l,((Pkt j).graph (site n).1).graph (site n).2.1 (site n).2.2 l) ∧
    (Pkt j).Progress C root p.2.1 (n+1) ∧ (Pkt j).Order C root p.2.1 n (c p n)}
  let Valid (n : ℕ) (p : X) (j : ℕ) := (Pkt j).Progress C root p.2.1 n
  have hIni (i : ℕ) : PrintedRegularTest K (fun p=>p∈Init i) :=
    ((Pkt i).regular_accepts C Q).conj
      ((PrintedRegularTest.fixed K ((Pkt i).Target⊆V)).conj ((Pkt i).regular_progress C root 0))
  have hGate (n i j : ℕ) : PrintedRegularTest K (fun p=>p∈Gate n i j) := by
    have hWp : IsClopen (Patch j) := hW _
    have H : PrintedRegularTest K (fun p=>p.1∈Patch j) :=
      ⟨hWp.2.measurableSet.preimage measurable_fst,
        hWp.preimage (continuous_fst.comp continuous_subtype_val)⟩
    exact (PrintedRegularTest.fixed K ((Pkt j).Contains (Pkt i))).conj
      (((Pkt j).regular_accepts C Q).conj
        (H.conj
          ((PrintedRegularTest.fixed K (Patch j ×ˢ (Pkt j).Target⊆O n)).conj
            ((PrintedRegularTest.fixed K (((Pkt j).graph (site n).1).Covers (site n).2)).conj
              (((ForestStage.regular_allowed C root n (site n)).impFixed _).conj
                (((Pkt j).regular_progress C root (n+1)).conj ((Pkt j).regular_coded_order C root n c hc hcm)))))))
  have hInit (p : X) : ∃ i,p∈Init i := by
    obtain ⟨S,h1,h2,h3⟩ := C.actual_forest_initial Q hPool root p.2.1 V hV hN
    obtain ⟨i,hi⟩ := hEn (S,0)
    have e : Pkt i=S := congrArg Prod.fst hi
    exact ⟨i,by simpa only [Init,e,mem_ofPred_eq] using And.intro h1 (And.intro h2 h3)⟩
  have hStep (n : ℕ) (p : X) (i : ℕ) (hi : Valid n p i) : ∃ j,p∈Gate n i j := by
    obtain ⟨S,U,hS,hA,ho,hz,ht,hT,hs,hp,hr⟩ := C.actual_forest_scheduled_step Q hPool root gap
      p.2.1 p.1 O (hQ p.1) n (hO n) (c p n) (site n) (Pkt i) hi
    obtain ⟨_,⟨k,rfl⟩,hk,hsub⟩ := hBasis.exists_subset_of_mem_open hz ho
    obtain ⟨j,hj⟩ := hEn (S,k)
    have e : Pkt j=S := congrArg Prod.fst hj
    have ep : Patch j=W k := congrArg (W∘Prod.snd) hj
    have ht' : W k ×ˢ S.Target⊆O n := (Set.prod_mono hsub Subset.rfl).trans ht
    refine ⟨j,?_⟩
    simp only [Gate,e,ep,mem_ofPred_eq]
    exact ⟨hS,hA,hk,ht',hT,hs,hp,hr⟩
  obtain ⟨u,hu,hValid,hFirst,hTrans⟩ := printedLeastCertificateTrace K Init Gate Valid
    (fun i=>(hIni i).1) (fun i=>(hIni i).2) (fun n i j=>(hGate n i j).1)
    (fun n i j=>(hGate n i j).2) hInit (fun p i h=> (show p∈Init i from h).2.2)
    hStep (fun n p i j _ h=>(show p∈Gate n i j from h).2.2.2.2.2.2.1)
  let stage (n : ℕ) (p : X) := Pkt (u n p)
  have hStage (n : ℕ) (U : Set F.ForestStage) :
      PrintedRegularTest K (fun p=>stage n p∈U) := by
    let B : Set ℕ := Pkt ⁻¹' U
    exact ⟨(hu n).1 ((Set.to_countable B).measurableSet),
      (isClopen_discrete B).preimage (continuousOn_iff_continuous_domRestrict.mp (hu n).2)⟩
  refine ⟨⟨site,hSite,stage,hStage,?_,fun n p=>(hTrans n p).1,hValid,
    fun n p=>(hTrans n p).2.2.2.2.2.2.2,fun p=>(hFirst p).2.1,?_ ,
    fun n p=>(hTrans n p).2.2.2.2.1,fun n p=>(hTrans n p).2.2.2.2.2.1⟩⟩
  · intro n p
    cases n with
    | zero => exact (hFirst p).1
    | succ n => exact (hTrans n p).2.1
  · intro n p y hy
    exact (hTrans n p).2.2.2.1 ⟨(hTrans n p).2.2.1,hy⟩

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.execute_trace

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec

variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z]

namespace CorpusCoding
namespace ExecutedTrace
variable {C : F.CorpusCoding} {Q : PrintedBottomWordCode} {root : M}
variable {V : Set F.Space} {O : ℕ→Set (Z×F.Space)} {c : F.ForestInput Z→PrintedCantor}
variable (T : C.ExecutedTrace Q root V O c)

theorem source_slot (p : F.ForestInput Z) (m : M) (r : Rank (F.height m)) (i : ℕ) :
    ∃ n j,((T.stage n p).graph m).graph r i j := by
  obtain ⟨n,e⟩ := T.coversSites (⟨m,r,i⟩ : Σ m,PrintedRawSlot (F.height m))
  by_cases ha : ForestStage.Allowed C root p.2.1 n ⟨m,r,i⟩
  · have h := T.sourceCovered n p
    rw [e] at h
    obtain ⟨j,hj⟩ := h ha
    exact ⟨n+1,j,hj⟩
  · have h : m=root := by
      by_contra h
      exact ha (fun e=>False.elim (h e))
    subst m
    have hr : r.1=0 := by
      by_contra h
      exact ha (fun _=>Or.inl h)
    have er : r=F.bottom root := Subtype.ext hr
    subst r
    let res := printedReservedIndex (F.count root) (C.alphabet root) (p.2.1 root) (F.bottom root)
    have bad : ¬∀ k, i=res k→k<2*(n+1) := fun h=>ha (fun _=>Or.inr h)
    push Not at bad
    obtain ⟨k,he,_⟩ := bad
    obtain ⟨j,hj⟩ := (T.progress (k+1) p k).mpr (by omega)
    exact ⟨k+1,j,he.symm ▸ hj⟩

theorem target_slot (p : F.ForestInput Z) (m : M) (r : Rank (F.height m)) (j : ℕ) :
    ∃ n i,((T.stage n p).graph m).graph r i j := by
  obtain ⟨n,e⟩ := T.coversSites (⟨m,r,j⟩ : Σ m,PrintedRawSlot (F.height m))
  have h := T.targetCovered n p
  rw [e] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨n+1,i,hi⟩

def chain (p : F.ForestInput Z) (m : M) : RawMatchingChain (F.diagram m) where
  matched n r i j := ((T.stage n p).graph m).graph r i j
  mono := by
    intro n k h r i j h₁
    induction h with
    | refl => exact h₁
    | @step k _ ih => exact T.extendsStage k p m _ _ _ ih
  completion n := ⟨((T.stage n p).graph m).complete,((T.stage n p).graph m).complete_matches⟩
  sourceCovered := T.source_slot p m
  targetCovered := T.target_slot p m

def output (p : F.ForestInput Z) : F.Space :=
  FamilyMap (fun m=>(T.chain p m).finish) (C.source Q p.2.1)

theorem output_generic (p : F.ForestInput Z) : T.output p∈F.genericSpace := fun m=>
  (T.chain p m).finish.preserves_printedGenericDiagrams _ ((C.source_generic_prefix Q p.2.1 p.2.1 m).1)

theorem output_prefix (p q : F.ForestInput Z) (m : M) (j : Ordinal.{u}) :
    Interval.Prefix (F.diagram m) j (T.output p m) (T.output q m) ↔
      Interval.Prefix (F.diagram m) j (p.2.1 m) (q.2.1 m) := by
  let E := prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) j
  have hp := (T.chain p m).finish.prefixRelated ((C.source Q p.2.1) m) j
  have hq := (T.chain q m).finish.prefixRelated ((C.source Q q.2.1) m) j
  exact (show Interval.Prefix (F.diagram m) j (T.output p m) (T.output q m) ↔
      Interval.Prefix (F.diagram m) j ((C.source Q p.2.1) m) ((C.source Q q.2.1) m) from
    ⟨fun h=>E.trans hp (E.trans h (E.symm hq)),fun h=>E.trans (E.symm hp) (E.trans h hq)⟩).trans
    ((C.source_generic_prefix Q p.2.1 q.2.1 m).2 j)

theorem output_target (n : ℕ) (p : F.ForestInput Z) : T.output p∈(T.stage n p).Target := by
  intro m hm
  exact ((T.stage n p).cert m).forces_target _ (T.accepts n p m hm) ((T.chain p m).finish)
    (fun _ _ _ h=>(T.chain p m).finish_matches (n:=n) h)

theorem output_regular : Measurable T.output ∧ ContinuousOn T.output (F.ForestGenericInput Z) := by
  let K := F.ForestGenericInput Z
  have reg (m : M) (n : ℕ) (r : Rank (F.height m)) (i j : ℕ) :
      PrintedRegularTest K (fun p=>((T.stage n p).graph m).graph r i j) :=
    T.regular n {S | (S.graph m).graph r i j}
  constructor
  · apply measurable_pi_iff.mpr
    intro m
    exact RawMatchingChain.family_measurable (fun p=>T.chain p m) (fun p=>(C.source Q p.2.1) m)
      ((printedConcreteCorpus_measurable (F.count m) (C.tag m) (C.alphabet m)
        (C.wordCode Q m) (C.truth m)).comp ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)))
      (fun n r i j=>(reg m n r i j).1)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_pi
    intro m
    refine RawMatchingChain.family_continuous (fun p : K=>T.chain p.1 m) (fun p=>(C.source Q p.1.2.1) m) ?_
      (fun n r i j=>(reg m n r i j).2.2)
    let f : K→printedGenericDiagrams (F.diagram m) := fun p=>⟨p.1.2.1 m,p.2 m⟩
    have hf : Continuous f := ((continuous_apply m).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp
      (printedConcreteCorpus_continuous_on (F.count m) (C.tag m) (C.alphabet m)
        (C.wordCode Q m) (C.truth m))).comp hf

set_option maxHeartbeats 950000 in
theorem output_injective (hc : Injective c) : Injective T.output := by
  let r := F.bottom root
  let res (p : F.ForestInput Z) m := printedReservedIndex (F.count root) (C.alphabet root) (p.2.1 root) r m
  let R (p : F.ForestInput Z) := (T.chain p root).finish
  let idx (p : F.ForestInput Z) m := (R p).perm r (res p m)
  have code (p : F.ForestInput Z) m :
      printedRawBase (F.schedule root) (T.output p root) r rfl (idx p m)=
        (C.wordCode Q root).encode m 0 (fun i=>Fin.elim0 i) := by
    exact (printedRawBase_transport (R p) (C.source Q p.2.1 root) r rfl (res p m) (idx p m) rfl).trans
      (printedActualCorpus_reserved_payload (F.count root) (C.tag root) (C.alphabet root)
        (C.wordCode Q root) (C.table root) (p.2.1 root) r rfl m)
  have orders (p : F.ForestInput Z) n : idx p (2*n) < idx p (2*n+1) ↔ c p n=true := by
    obtain ⟨i,j,hi,hj,hb⟩ := T.order n p
    have hi' : idx p (2*n)=i := (T.chain p root).finish_matches (n:=n+1) hi
    have hj' : idx p (2*n+1)=j := (T.chain p root).finish_matches (n:=n+1) hj
    rwa [hi',hj']
  intro p q he
  have hi (m : ℕ) : idx p m=idx q m := by
    apply T.output_generic q root r
    apply (Equiv.cast (congrArg Shape.Entry (shape_at_base ((F.diagram root).shape r) rfl))).injective
    exact ((congrArg (fun y : F.Space=>printedRawBase (F.schedule root) (y root) r rfl (idx p m)) he).symm.trans
      (code p m)).trans (code q m).symm
  apply hc
  funext n
  have h := orders p n
  rw [hi (2*n),hi (2*n+1)] at h
  have eq : c p n=true↔c q n=true := h.symm.trans (orders q n)
  by_cases hu : c p n=true
  · exact hu.trans (eq.mp hu).symm
  · exact (Bool.eq_false_of_not_eq_true hu).trans
      (Bool.eq_false_of_not_eq_true (fun hv=>hu (eq.mpr hv))).symm

end ExecutedTrace
end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.ExecutedTrace.output_generic
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.ExecutedTrace.output_prefix
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.ExecutedTrace.output_regular
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.ExecutedTrace.output_injective

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z]

set_option maxHeartbeats 1300000 in
theorem input_cantor_code [Countable M] [T0Space Z] [SecondCountableTopology Z]
    [ZeroDimensionalSpace Z] [OpensMeasurableSpace Z] :
    ∃ c : F.ForestInput Z→PrintedCantor, Continuous c ∧ Measurable c ∧ Injective c := by
  obtain ⟨A,hA,hBA⟩ := exists_seq_clopen_basis Z
  let b (z : Z) (i : ℕ) := (A i).boolIndicator z
  have hb (i : ℕ) : Continuous (fun z=>b z i) := (continuous_boolIndicator_iff_isClopen _).mpr (hA i)
  have hbi : Injective b := by
    intro x y h
    apply hBA.eq_iff.mpr
    rintro U ⟨i,rfl⟩
    have eq := congrFun h i
    have hm (a : Z) : b a i=true ↔ a∈A i :=
      Iff.of_eq (congrArg (fun U : Set Z=>a∈U) (preimage_boolIndicator_true (A i)))
    exact (hm x).symm.trans ((Iff.of_eq (congrArg (·=true) eq)).trans (hm y))
  choose enc hc hi using fun m=>printedRawDiagramCantorCode (F.diagram m) (F.count m)
  let S := ℕ ⊕ ((M×ℕ) ⊕ ℕ)
  let _ : Nonempty S := ⟨.inl 0⟩
  obtain ⟨slot,hSlot⟩ := exists_surjective_nat S
  let read (p : F.ForestInput Z) : S→Bool
    | .inl i => b p.1 i
    | .inr (.inl (m,i)) => enc m (p.2.1 m,p.2.2) i
    | .inr (.inr i) => p.2.2 i
  have reg (s : S) : Continuous (fun p=>read p s) ∧ Measurable (fun p=>read p s) := by
    rcases s with i|⟨m,i⟩|i
    · exact ⟨(hb i).comp continuous_fst,(hb i).measurable.comp measurable_fst⟩
    · let _ := printedDiagram_hasBorel (F.diagram m) (F.count m)
      have hT : Continuous (fun p : F.ForestInput Z=>(p.2.1 m,p.2.2)) :=
        ((continuous_apply m).comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)
      have hM : Measurable (fun p : F.ForestInput Z=>(p.2.1 m,p.2.2)) :=
        ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      exact ⟨(continuous_apply i).comp ((hc m).comp hT),
        (measurable_pi_apply i).comp ((hc m).measurable.comp hM)⟩
    · exact ⟨(continuous_apply i).comp (continuous_snd.comp continuous_snd),
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)⟩
  let c (p : F.ForestInput Z) (i : ℕ) := read p (slot i)
  refine ⟨c,continuous_pi fun i=>(reg (slot i)).1,measurable_pi_iff.mpr fun i=>(reg (slot i)).2,?_⟩
  intro p q e
  have eq (s : S) : read p s=read q s := by
    obtain ⟨i,rfl⟩ := hSlot s
    exact congrFun e i
  have first : p.1=q.1 := hbi (funext fun i=>eq (.inl i))
  have second : p.2.1=q.2.1 := by
    funext m
    exact congrArg Prod.fst (hi m (funext fun i=> eq (.inr (.inl (m,i)))))
  have third : p.2.2=q.2.2 := funext fun i=>eq (.inr (.inr i))
  exact Prod.ext first (Prod.ext second third)

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.input_cantor_code

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z]

/-- The completed unary readout of an actual countable raw forest. The
same fixed corpus and each actual reindexing remain visible for paired
tests; there is no abstract order-isomorphic replacement of the space. -/
theorem CorpusCoding.actual_countable_forest_unary_copy
    [Countable M] [T0Space Z] [SecondCountableTopology Z] [ZeroDimensionalSpace Z] [OpensMeasurableSpace Z]
    (C : F.CorpusCoding) (Q : PrintedBottomWordCode) (root : M)
    (hPool : ∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (V : Set F.Space) (hV : IsOpen V) (hN : V.Nonempty)
    (O : ℕ→Set (Z×F.Space)) (hO : ∀ n,IsOpen (O n))
    (hQ : ∀ z,F.ParameterTestSupports O Q z) :
    ∃ R : F.ForestInput Z→F.ForestReindexing,
      let h (p : F.ForestInput Z) := FamilyMap (R p) (C.source Q p.2.1)
      Measurable h ∧ ContinuousOn h (F.ForestGenericInput Z) ∧ Injective h ∧
      (∀ p,h p∈V ∩ F.genericSpace ∧ ∀ n,(p.1,h p)∈O n) ∧
      ∀ p q m j,Interval.Prefix (F.diagram m) j (h p m) (h q m) ↔
        Interval.Prefix (F.diagram m) j (p.2.1 m) (q.2.1 m) := by
  obtain ⟨c,hc,hcm,hi⟩ := F.input_cantor_code (Z:=Z)
  obtain ⟨T⟩ := C.execute_trace Q root hPool gap V hV hN O hO hQ c hc hcm
  exact ⟨fun p m=>(T.chain p m).finish,T.output_regular.1,T.output_regular.2,T.output_injective hi,
    fun p=>⟨⟨T.initialTarget p (T.output_target 0 p),T.output_generic p⟩,
      fun n=>T.target n p _ (T.output_target (n+1) p)⟩,T.output_prefix⟩

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.actual_countable_forest_unary_copy
