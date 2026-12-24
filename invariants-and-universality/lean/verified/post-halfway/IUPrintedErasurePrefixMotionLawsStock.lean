import IUPrintedErasurePrefixMotionStock
import IUPrintedErasureSaturatedPrefixStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal Topology TopologicalSpace MeasureTheory Filter
open scoped Classical Topology ErasureNames
noncomputable section
set_option maxHeartbeats 2600000
variable {b : Ordinal.{u}} {r : Rank b}
open InvariantsUniversality.PolishPermutation

def inversePositions (g : PrefixMotion r) (q : Rank b) : ℕ→ℕ := (fullPrefixMotion r g q).symm

theorem rewriteRecord_eventually {q : Rank b} (P : PlacementRecord q) (g : PrefixMotion r) :
    ∀ᶠ h in 𝓝 g,rewriteRecord (inversePositions h) P=rewriteRecord (inversePositions g) P := by
  have each (p : PlacementReference q) :
      ∀ᶠ h in 𝓝 g,inversePositions h p.1.1 p.2=inversePositions g p.1.1 p.2 := by
    by_cases he : p.1.1.1<r.1
    · change ∀ᶠ h in 𝓝 g,
        (fullPrefixMotion r h p.1.1).symm p.2=(fullPrefixMotion r g p.1.1).symm p.2
      simp only [fullPrefixMotion,dite_eq_left he]
      let f (h : PrefixMotion r) := (h (⟨p.1.1,he⟩ : Before r)).symm p.2
      have hf : Continuous f := (continuous_perm_symm_apply p.2).comp (continuous_apply (⟨p.1.1,he⟩ : Before r))
      exact hf.continuousAt (x:=g) ((isOpen_discrete ({f g} : Set ℕ)).mem_nhds (mem_singleton _))
    · simp [inversePositions,fullPrefixMotion,he]
  have fin : ∀ᶠ h in 𝓝 g,∀ p∈P.2.toFinset,
      inversePositions h p.1.1 p.2=inversePositions g p.1.1 p.2 :=
    (P.2.toFinset.eventually_all).mpr fun p _=>each p
  filter_upwards [fin] with h hh
  exact Prod.ext rfl (List.map_congr_left fun p hp=>Prod.ext rfl (hh p (List.mem_toFinset.mpr hp)))

theorem pushPrefix_continuous (r : Rank b) :
    Continuous (fun z : PrefixMotion r×ShortRaw r=>pushPrefix z.1 z.2) := by
  refine continuous_pi fun q=>continuous_pi fun i=>continuous_pi fun P=>?_ 
  rw [continuous_iff_continuousAt]
  intro z
  have h1 := continuous_fst.continuousAt.preimage_mem_nhds (rewriteRecord_eventually P z.1)
  have h2 : ∀ᶠ y : PrefixMotion r×ShortRaw r in 𝓝 z,
      (y.1 q).symm i=(z.1 q).symm i :=
    by
      let f (y : PrefixMotion r×ShortRaw r) := (y.1 q).symm i
      have hf : Continuous f := ((continuous_perm_symm_apply i).comp
        (continuous_apply q : Continuous (fun g : PrefixMotion r=>g q))).comp continuous_fst
      exact hf.continuousAt (x:=z) ((isOpen_discrete ({f z} : Set ℕ)).mem_nhds (mem_singleton _))
  have he : (fun y : PrefixMotion r×ShortRaw r=>pushPrefix y.1 y.2 q i P) =ᶠ[𝓝 z]
      (fun y=>y.2 q ((z.1 q).symm i) (rewriteRecord (inversePositions z.1) P)) := by
    filter_upwards [h1,h2] with y hy hq
    change rewriteRecord (inversePositions y.1) P = rewriteRecord (inversePositions z.1) P at hy
    simp only [pushPrefix,cutRaw,rewriteRaw,padRaw,dite_eq_left q.2,fullPrefixMotion,hq]
    exact congrArg (fun Q=>y.2 q ((z.1 q).symm i) Q) hy
  exact ((continuous_apply _).comp ((continuous_apply _).comp ((continuous_apply q).comp
    continuous_snd))).continuousAt.congr he.symm

theorem rewriteRecord_comp (f g : ∀ _q : Rank b,ℕ→ℕ) {q : Rank b} (P : PlacementRecord q) :
    rewriteRecord f (rewriteRecord g P)=rewriteRecord (fun q i=>f q (g q i)) P := by
  rcases P with ⟨i,l⟩
  simp [rewriteRecord,List.map_map, Function.comp_def]

theorem inversePositions_rightSubst (π g : PrefixMotion r) (q : Rank b) (i : ℕ) :
    inversePositions (rightSubst π g) q i=inversePositions π q (inversePositions g q i) := by
  by_cases h : q.1<r.1 <;> simp [inversePositions,fullPrefixMotion,h,rightSubst]

theorem pushPrefix_after (π g : PrefixMotion r) (p : ShortRaw r) :
    pushPrefix g (pushPrefix π p)=pushPrefix (rightSubst π g) p := by
  simp only [pushPrefix,show (fun q=>(fullPrefixMotion r g q).symm : ∀ _q : Rank b,ℕ→ℕ) =
      inversePositions g from rfl,
    show (fun q=>(fullPrefixMotion r π q).symm : ∀ _q : Rank b,ℕ→ℕ) =
      inversePositions π from rfl]
  have e : (fun q i=>inversePositions π q (inversePositions g q i)) =
      inversePositions (rightSubst π g) := by
    funext q i
    exact (inversePositions_rightSubst π g q i).symm
  rw [show padRaw r (cutRaw r (rewriteRaw (inversePositions π) (padRaw r p))) =
      rewriteRaw (inversePositions π) (padRaw r p) from pad_pushPrefix π p]
  congr 1
  funext q i P
  simp only [rewriteRaw,rewriteRecord_comp,e]
  exact congrArg (fun j=>padRaw r p q j (rewriteRecord (inversePositions (rightSubst π g)) P))
    (inversePositions_rightSubst π g q i).symm

theorem push_saturatedPrefix_of_match (π : PrefixMotion r) (x y : RawPlacementPresentation b)
    (hπ : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i)) :
    pushPrefix π (cutRaw r (saturatedRaw x))=cutRaw r (saturatedRaw y) := by
  funext q i P
  have hi := hπ q ((π q).symm i)
  rw [Equiv.apply_symm_apply] at hi
  let f := inversePositions π
  have hMatch : PlacementRecord.Match (fun t=>placementLetterEq x y t.1)
      (rewriteRecord f P) P := by
    refine ⟨rfl,?_⟩
    change List.Forall₂ _ (P.2.map _) P.2
    rw [List.forall₂_map_left_iff]
    apply lists_rel_refl
    intro p
    let t : Before r := ⟨p.1.1,p.1.2.trans q.2⟩
    have ht := hπ t ((π t).symm p.2)
    rw [Equiv.apply_symm_apply] at ht
    exact ⟨rfl,by simpa [f,inversePositions,fullPrefixMotion,t,p.1.2.trans q.2] using ht⟩
  have h := normalizedMember_transport x y q.1 ((π q).symm i) i hi hMatch
  rw [Bool.eq_iff_iff]
  simp only [pushPrefix,cutRaw,rewriteRaw,padRaw,q.2,dite_true,fullPrefixMotion,saturatedRaw,decide_eq_true_eq]
  exact h

theorem readRecord_onto {p : ShortRaw r} {x : RawPlacementPresentation b}
    (h : isPrefixRoster p x) (Q : PlacementRecord r) :
    ∃ P,PlacementRecord.Match (fun t=>placementLetterEq (padRaw r p) x t.1) P Q := by
  have H (l : List (PlacementReference r)) :
      ∃ m,List.Forall₂ (PlacementReference.Match (fun t=>placementLetterEq (padRaw r p) x t.1)) m l := by
    induction l with
    | nil => exact ⟨[],List.Forall₂.nil⟩
    | cons v l ih =>
      obtain ⟨m,hM⟩ := ih
      obtain ⟨i,hi⟩ := (h v.1).2 v.2
      exact ⟨(v.1,i)::m,List.Forall₂.cons ⟨rfl,letterEq_flip _ _ _ _ _ hi⟩ hM⟩
  obtain ⟨m,hm⟩ := H Q.2
  exact ⟨(Q.1,m),rfl,hm⟩

theorem readLetterOn_eq_iff_of_prefix {p : ShortRaw r} {x y : RawPlacementPresentation b}
    (hx : isPrefixRoster p x) (hy : isPrefixRoster p y) (i j : ℕ) :
    readLetterOn p x i=readLetterOn p y j ↔ placementLetterEq x y r i j := by
  refine ⟨fun h=>?_,fun h=>readLetterOn_eq_of_letterEq p x y i j h⟩
  rw [placementLetterEq_unfold]
  constructor
  · intro P hP
    obtain ⟨Q,hQ⟩ := readRecord_onto hx P
    have hT : readLetterOn p x i Q=true := decide_eq_true ⟨P,hP,hQ⟩
    rw [h] at hT
    obtain ⟨R,hR,hQR⟩ := of_decide_eq_true hT
    exact ⟨R,hR,recordMatch_trans (fun t i j k=>letterEq_trans _ _ _ t.1 i j k)
      (recordMatch_flip (fun t i j=>letterEq_flip _ _ t.1 i j) hQ) hQR⟩
  · intro R hR
    obtain ⟨Q,hQ⟩ := readRecord_onto hy R
    have hT : readLetterOn p y j Q=true := decide_eq_true ⟨R,hR,hQ⟩
    rw [← h] at hT
    obtain ⟨P,hP,hQP⟩ := of_decide_eq_true hT
    exact ⟨P,hP,recordMatch_trans (fun t i j k=>letterEq_trans _ _ _ t.1 i j k)
      (recordMatch_flip (fun t i j=>letterEq_flip _ _ t.1 i j) hQP) hQ⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.pushPrefix_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.push_saturatedPrefix_of_match
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.readLetterOn_eq_iff_of_prefix
