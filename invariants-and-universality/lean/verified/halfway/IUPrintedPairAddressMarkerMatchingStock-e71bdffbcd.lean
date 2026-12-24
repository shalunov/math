import IUPrintedPairAddressForkSemanticStepStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

def printedPairAddressMarkerStemRaw (r : Rank a) (p : PrintedPairFiniteWord)
    (n : ℕ) (hn : n<p.1+1) : ℕ :=
  S.words r n (fun i=>p.2 ⟨i.1,(Nat.lt_succ_iff.mp i.2).trans_lt hn⟩)

def printedPairLimitMarkerSlot (p : PrintedPairFiniteWord) : ℕ :=
  printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm p)

theorem printedPairAddressMarkerStemRaw_read (r : Rank a) (hr : IsSuccLimit r.1)
    (p : PrintedPairFiniteWord) (n : ℕ) (hn : n<p.1+1) :
    prefixRead n (S.words r n) (printedPairAddressMarkerPath p)=
      printedPairAllOldSlot S (scheduleLadder L r hr n).1
        (printedPairAddressMarkerStemRaw S r p n hn) :=
  printedPairAddressMarkerSlot_before_fork S r hr n p hn

/-- Two populated finite-prefix marker paths of the same depth
match exactly when their original finite records match at every
retained rung. The infinite continuation adds no equality test. -/
theorem printedPairAddressMarker_sameDepth_iff
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (p q : PrintedPairFiniteWord) (hDepth : p.1=q.1)
    (hOld : ∀ (t : Rank a) (i j : ℕ),
      vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
        (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)) t
        (printedPairAllOldSlot S t i) (printedPairAllOldSlot S t j) ↔ vertexEq D x y t i j)
    (hCtrl : ∀ t : Rank a,
      vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
        (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)) t
        (printedPairAllControlSlot S t 1) (printedPairAllControlSlot S t 1)) :
    vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
      (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w))
      r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔
      ∀ n (hn : n<p.1+1),
        vertexEq D x y (scheduleLadder L r hr n).1
          (printedPairAddressMarkerStemRaw S r p n hn)
          (printedPairAddressMarkerStemRaw S r q n (by simpa only [hDepth] using hn)) := by
  let X := printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z)
  let Y := printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)
  let t n := (scheduleLadder L r hr n).1
  let F (n : ℕ) : Prop := vertexEq D X Y (t n)
    (prefixRead n (S.words r n) (printedPairAddressMarkerPath p))
    (prefixRead n (S.words r n) (printedPairAddressMarkerPath q))
  have before (n : ℕ) (hn : n<p.1+1) :
      F n ↔ vertexEq D x y (t n) (printedPairAddressMarkerStemRaw S r p n hn)
        (printedPairAddressMarkerStemRaw S r q n (by simpa only [hDepth] using hn)) := by
    have hq : n<q.1+1 := by simpa only [hDepth] using hn
    unfold F t
    rw [printedPairAddressMarkerStemRaw_read S r hr p n hn,
      printedPairAddressMarkerStemRaw_read S r hr q n hq]
    exact hOld _ _ _
  have whole : vertexEq D X Y r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔ ∀ n,F n := by
    rw [vertexEq_unfold]
    have e := scheduleShape_limit S r hr
    have cast (c : Shape r) (hc : c=.limit hr (scheduleLadder L r hr) (S.words r)) (f g : c.Entry) :
        shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔
          ∀ n,vertexEq D X Y (t n) (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) f))
            (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) g)) := by
      subst c
      rfl
    rw [cast _ e]
    have hp := printedPairAllRankPopulation_marker_limit S x (printedPairAddressForkAuxiliary S z) r hr p
    have hq := printedPairAllRankPopulation_marker_limit S y (printedPairAddressForkAuxiliary S w) r hr q
    change Eq.mp (congrArg Shape.Entry e) (X r (printedPairLimitMarkerSlot p))=_ at hp
    change Eq.mp (congrArg Shape.Entry e) (Y r (printedPairLimitMarkerSlot q))=_ at hq
    rw [hp,hq]
  refine whole.trans ⟨fun h n hn=>(before n hn).mp (h n),?_⟩
  intro h n
  induction n with
  | zero => exact (before 0 (Nat.zero_lt_succ _)).mpr (h 0 _)
  | succ n ih =>
    by_cases hn : n+1<p.1+1
    · exact (before _ hn).mpr (h _ hn)
    · have hp : p.1+1≤n+1 := le_of_not_gt hn
      have hq : q.1+1≤n+1 := hDepth ▸ hp
      exact (printedPairAddressForkValue_previous_rung S x y z w r hr n p q hp hq hCtrl).mpr ih

theorem printedPairAddressOriginalValue_previous_rung
    (x y : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) (p q : ℕ→ℕ)
    (h : vertexEq D x y (scheduleLadder L r hr (n+1)).1
      (prefixRead (n+1) (S.words r (n+1)) p) (prefixRead (n+1) (S.words r (n+1)) q)) :
    vertexEq D x y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) p) (prefixRead n (S.words r n) q) := by
  let t := (scheduleLadder L r hr (n+1)).1
  let b := (scheduleLadder L r hr n).1
  obtain ⟨hLt,eNode⟩ := scheduleNode_limitLater S r hr n
  let k : ParentSpec t :=
    ⟨⟨b,hLt⟩,fun i=>S.words r n (Fin.init ((S.words r (n+1)).symm i))⟩
  have hk : (scheduleNode S t).parent=some k := by
    rw [eNode]
    rfl
  obtain ⟨u,hu⟩ := S.successors r hr (n+1)
  have hu' : u+1=t.1 := hu
  have ht : u<t.1 := by rw [←hu']; exact lt_add_one _
  let s : Rank a := ⟨u,ht.trans t.2⟩
  have hs' : s.1+1=t.1 := hu'
  obtain ⟨pa,hlt,he⟩ := shape_at_successor hs' ((printedDiagramSpec S).shape t)
  have ha : pa=some k := by
    have e := (printedDiagramAddressData S).nodeParent t
    change parentSpec ((printedDiagramSpec S).shape t)=(scheduleNode S t).parent at e
    rw [he,hk] at e
    exact e
  subst pa
  set i := prefixRead (n+1) (S.words r (n+1)) p
  set j := prefixRead (n+1) (S.words r (n+1)) q
  have F (u : ℕ→ℕ) :
      k.parent (prefixRead (n+1) (S.words r (n+1)) u)=prefixRead n (S.words r n) u := by
    change S.words r n (Fin.init ((S.words r (n+1)).symm
      (S.words r (n+1) (fun i=>u i.1))))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have G (cs : Shape t) (e : cs=.successor ⟨s,hlt⟩ hs' (some k)) (f g : cs.Entry) :
      shapeEq cs (fun t=>vertexEq D x y t.1) f g i j →
        vertexEq D x y b (k.parent i) (k.parent j) := by
    subst cs
    exact And.right
  have h' := G _ he _ _ ((vertexEq_unfold D x y t i j).mp h)
  change vertexEq D x y b (k.parent (prefixRead (n+1) (S.words r (n+1)) p))
    (k.parent (prefixRead (n+1) (S.words r (n+1)) q)) at h'
  rw [F,F] at h'
  exact h'

theorem printedPairAddressOriginalValue_at_earlier_rung
    (x y : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1) (N : ℕ) (p q : ℕ→ℕ)
    (h : vertexEq D x y (scheduleLadder L r hr N).1
      (prefixRead N (S.words r N) p) (prefixRead N (S.words r N) q)) :
    ∀ n≤N,vertexEq D x y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) p) (prefixRead n (S.words r n) q) := by
  induction N with
  | zero =>
    intro n hn
    have eq : n=0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact h
  | succ N ih =>
    intro n hn
    rcases lt_or_eq_of_le hn with hl|rfl
    · exact ih (printedPairAddressOriginalValue_previous_rung S x y r hr N p q h)
        n (Nat.le_of_lt_succ hl)
    · exact h

def printedPairExtendFiniteWord (p : PrintedPairFiniteWord) (i : ℕ) : ℕ :=
  if h : i<p.1+1 then p.2 ⟨i,h⟩ else 0

theorem printedPairAddressMarkerStemRaw_extend (r : Rank a) (p : PrintedPairFiniteWord)
    (n : ℕ) (hn : n<p.1+1) :
    prefixRead n (S.words r n) (printedPairExtendFiniteWord p)=printedPairAddressMarkerStemRaw S r p n hn := by
  apply congrArg (S.words r n)
  funext i
  exact dite_eq_left ((Nat.lt_succ_iff.mp i.2).trans_lt hn)

/-- If the whole original strict prefix agrees, the actual populated
marker bank at a limit has a mate for every finite old prefix. A
single genuine full node mate supplies all earlier rung matches by
the real parent, even when raw input vertices repeat. -/
theorem printedPairAddressMarker_has_mate_of_prefix
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (hPrefix : Prefix D r.1 x y) (p : PrintedPairFiniteWord)
    (hOld : ∀ (t : Rank a) (i j : ℕ),
      vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
        (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)) t
        (printedPairAllOldSlot S t i) (printedPairAllOldSlot S t j) ↔ vertexEq D x y t i j)
    (hCtrl : ∀ t : Rank a,
      vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
        (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)) t
        (printedPairAllControlSlot S t 1) (printedPairAllControlSlot S t 1)) :
    ∃ q : PrintedPairFiniteWord,q.1=p.1 ∧
      vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
        (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w))
        r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) := by
  let N := p.1
  let s := scheduleLadder L r hr N
  let i := prefixRead N (S.words r N) (printedPairExtendFiniteWord p)
  obtain ⟨j,hj⟩ := (hPrefix s.1 s.2).1 i
  let q : PrintedPairFiniteWord := ⟨N,(S.words r N).symm j⟩
  refine ⟨q,rfl,(printedPairAddressMarker_sameDepth_iff S x y z w r hr p q rfl hOld hCtrl).mpr ?_⟩
  have hj' : j=prefixRead N (S.words r N) (printedPairExtendFiniteWord q) := by
    rw [printedPairAddressMarkerStemRaw_extend S r q N (Nat.lt_succ_self _)]
    change j=S.words r N (fun i=>((S.words r N).symm j) ⟨i.1,_⟩)
    rw [show (fun i : Fin (N+1)=>((S.words r N).symm j) ⟨i.1,i.2⟩) = (S.words r N).symm j from rfl,
      Equiv.apply_symm_apply]
  rw [hj'] at hj
  intro n hn
  rw [←printedPairAddressMarkerStemRaw_extend S r p n hn,
    ←printedPairAddressMarkerStemRaw_extend S r q n hn]
  exact printedPairAddressOriginalValue_at_earlier_rung S x y r hr N _ _ hj n (Nat.lt_succ_iff.mp hn)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressMarker_sameDepth_iff

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressMarker_has_mate_of_prefix
