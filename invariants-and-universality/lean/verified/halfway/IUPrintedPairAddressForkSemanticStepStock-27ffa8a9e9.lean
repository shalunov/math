import IUPrintedPairAddressForkPopulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

private theorem fork_singleton_neighbors_iff (E : ℕ→ℕ→Prop) (c : ℕ) :
    neighborEq E (fun j=>decide (j=c)) (fun j=>decide (j=c)) ↔ E c c := by
  have q (i : ℕ) : decide (i=c)=true ↔ i=c := Iff.of_eq decide_eq_true_eq
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := h.1 c ((q c).mpr rfl)
    exact (q _).mp hm ▸ he
  · intro h
    exact ⟨fun j hj=>⟨c,(q c).mpr rfl,((q j).mp hj).symm ▸ h⟩,
      fun j hj=>⟨c,(q c).mpr rfl,((q j).mp hj).symm ▸ h⟩⟩

/-- The fork entries being explicitly populated, semantic equality
after the fork reduces to the actual addressed-parent equality
whenever the one prior fixed control is common. -/
theorem printedPairForkValue_eq_iff_parent
    (x y z w : Diagram D) (r : Rank a) (p : Before r) (hs : p.1.1+1=r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor p hs pa)
    (i j : ℕ) (hi : printedPairAfterZeroFork S r i) (hj : printedPairAfterZeroFork S r j)
    (hCtrl : vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
      (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w))
      p.1 (printedPairAllControlSlot S p.1 1) (printedPairAllControlSlot S p.1 1)) :
    let X := printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z)
    let Y := printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)
    vertexEq D X Y r i j ↔ parentEq (fun t=>vertexEq D X Y t.1) pa i j := by
  dsimp only
  let X := printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z)
  let Y := printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)
  have aux (c : Shape r) (ec : c=.successor p hs pa) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) f g i j ↔
      neighborEq (vertexEq D X Y p.1) (Eq.mp (congrArg Shape.Entry ec) f)
        (Eq.mp (congrArg Shape.Entry ec) g) ∧ parentEq (fun t=>vertexEq D X Y t.1) pa i j := by
    subst c
    rfl
  rw [vertexEq_unfold,aux _ e]
  change (neighborEq (vertexEq D X Y p.1) (Eq.mp (congrArg Shape.Entry e) (X r i))
    (Eq.mp (congrArg Shape.Entry e) (Y r j)) ∧ _) ↔ _
  have eqX := printedPairPopulation_forkSuccessor S x z r p hs pa e i hi
  have eqY := printedPairPopulation_forkSuccessor S y w r p hs pa e j hj
  change Eq.mp (congrArg Shape.Entry e) (X r i)=_ at eqX
  change Eq.mp (congrArg Shape.Entry e) (Y r j)=_ at eqY
  rw [eqX,eqY,fork_singleton_neighbors_iff,and_iff_right hCtrl]

/-- Exact addressed rung successor comparison: after the zero fork
the two marker children match precisely when the marked paths
matched at the preceding rung of the same physical tree. -/
theorem printedPairAddressForkValue_previous_rung
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ)
    (p q : PrintedPairFiniteWord) (hp : p.1+1≤n+1) (hq : q.1+1≤n+1)
    (hCtrl : ∀ t : Rank a,vertexEq D (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z))
      (printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w))
      t (printedPairAllControlSlot S t 1) (printedPairAllControlSlot S t 1)) :
    let X := printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z)
    let Y := printedPairAllRankPopulation S y (printedPairAddressForkAuxiliary S w)
    vertexEq D X Y (scheduleLadder L r hr (n+1)).1
      (prefixRead (n+1) (S.words r (n+1)) (printedPairAddressMarkerPath p))
      (prefixRead (n+1) (S.words r (n+1)) (printedPairAddressMarkerPath q)) ↔
    vertexEq D X Y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath p))
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath q)) := by
  dsimp only
  let t := (scheduleLadder L r hr (n+1)).1
  let b := (scheduleLadder L r hr n).1
  obtain ⟨h,hs⟩ := scheduleNode_limitLater S r hr n
  let k : ParentSpec t :=
    ⟨⟨b,h⟩,fun i=>S.words r n (Fin.init ((S.words r (n+1)).symm i))⟩
  have hk : (scheduleNode S t).parent=some k := by
    rw [hs]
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
  have F (v : PrintedPairFiniteWord) :
      k.parent (prefixRead (n+1) (S.words r (n+1)) (printedPairAddressMarkerPath v))=
      prefixRead n (S.words r n) (printedPairAddressMarkerPath v) := by
    change S.words r n (Fin.init ((S.words r (n+1)).symm
      (S.words r (n+1) (fun i=>printedPairAddressMarkerPath v i.1))))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have H := printedPairForkValue_eq_iff_parent S x y z w t ⟨s,hlt⟩ hs' (some k) he _ _
    (printedPairAfterZeroFork_on_marker_rung S r hr _ p hp)
    (printedPairAfterZeroFork_on_marker_rung S r hr _ q hq) (hCtrl s)
  dsimp only at H
  rw [parentEq,F,F] at H
  exact H

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairForkValue_eq_iff_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressForkValue_previous_rung
