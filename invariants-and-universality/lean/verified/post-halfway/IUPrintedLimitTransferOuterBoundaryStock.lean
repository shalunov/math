import IUPrintedLimitTransferLocationsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable {H : Set (RawPlacementPresentation b)} [Countable (Rank b)] [Countable (Rank c)]
variable [Nonempty (NameFlagDescription b)]
variable (e : S ≃o Rank c) (D : ErasureReaders H S)

def TransferWindowBoundary (x y : RawPlacementPresentation b) (r : Rank b) : Prop :=
  (∃ t : Rank c, (e.symm t).1≤r ∧
    (∀ q : Rank c,q<t→(e.symm q).1<r) ∧ DecorationBoundary (nameDecoration e D) x y t) ∨
  ∃ (t : Rank c) (a : NameFlagDescription b),t.1=0 ∧
    (nameDecoration e D).sign x a []≠(nameDecoration e D).sign y a []

theorem transferWindowBoundary_flip {x y : RawPlacementPresentation b} {r : Rank b}
    (h : TransferWindowBoundary e D x y r) : TransferWindowBoundary e D y x r := by
  rcases h with ⟨t,ht,hq,hB⟩|⟨t,a,ht,hB⟩
  · exact Or.inl ⟨t,ht,hq,hB.flip⟩
  · exact Or.inr ⟨t,a,ht,Ne.symm hB⟩

theorem transferWindowBoundary_omitted {x y : RawPlacementPresentation b}
    (hx : x∈H) (hy : y∈H) {r : Rank b} (hr : r∉S) (hc : 0<c)
    (hPre : HasSameRosterBelow x y r) (hNeg : ¬PlacementRosterLe x y r) :
    TransferWindowBoundary e D x y r := by
  obtain ⟨d,l,_,hLegal,hYes,hNo⟩ := expandedFlag_distinguishes D hx hr hPre hNeg
  by_cases hNil : l=[]
  · subst l
    refine Or.inr ⟨⟨0,hc⟩,d,rfl,?_⟩
    change decide (expandedNameOccurs D x d [])≠decide (expandedNameOccurs D y d [])
    rw [decide_eq_true hYes,decide_eq_false (hNo [] List.Forall₂.nil)]
    decide
  · obtain ⟨z,hz,hm⟩ := rawSlot_list_has_max hNil
    have hs := hLegal z hz
    let t := e ⟨z.1,hs.1⟩
    have ht : (e.symm t).1<r := by simpa [t] using hs.2
    have earlier (q : Rank c) (hq : q≤t) : (e.symm q).1<r :=
      (show (e.symm q).1≤(e.symm t).1 from e.symm.monotone hq).trans_lt ht
    obtain ⟨L,hL⟩ := sourceSlots_have_decorationLeaves e t l (fun p hp=>
      ⟨(hLegal p hp).1,e.monotone (hm p hp)⟩)
    obtain ⟨M,hM⟩ := matchingDecorationTuple (nameDecoration e D) x y t
      (fun q hq=>(compressed_both_before e D hx hy hPre q (earlier q hq)).1) L
    have hRaw := compareNameDecoration_leaves e D hx hy t (fun q hq=>hPre.down (earlier q hq).le) hM
    rw [hL] at hRaw
    exact Or.inl ⟨t,ht.le,fun q hq=>earlier q hq.le,
      flagCreatesBoundary e D hx hy t d L M
        (fun q hq=>compressed_both_before e D hx hy hPre q (earlier q hq.le)) hM
        (hL.symm ▸ hYes) (hNo _ hRaw)⟩

theorem transferWindowBoundary_exists {x y : RawPlacementPresentation b}
    (hx : x∈H) (hy : y∈H) {r : Rank b} (hF : PlacementFirstDifference x y r)
    (hSelected : r∈S→¬PlacementRosterLe x y r ∧ ¬PlacementRosterLe y x r) (hc : 0<c) :
    TransferWindowBoundary e D x y r := by
  have hPre := HasSameRosterBelow.of_first hF
  by_cases hr : r∈S
  · let t := e ⟨r,hr⟩
    have hs : (e.symm t).1=r := congrArg Subtype.val (e.symm_apply_apply ⟨r,hr⟩)
    have hPre' : HasSameRosterBelow x y (e.symm t).1 := hs.symm ▸ hPre
    have hB1 := compressedRosterLe_iff e D t hx hy hPre'
    have hB2 := compressedRosterLe_iff e D t hy hx hPre'.flip
    rw [hs] at hB1 hB2
    have earlier (q : Rank c) (hq : q<t) : (e.symm q).1<r := by
      rw [←hs]
      exact e.symm.strictMono hq
    exact Or.inl ⟨t,hs.le,earlier,fun q hq=>compressed_both_before e D hx hy hPre q (earlier q hq),
      fun h=>(hSelected hr).1 (hB1.mp (decoratedRosterLe_forces_base _ _ _ _ h)),
      fun h=>(hSelected hr).2 (hB2.mp (decoratedRosterLe_forces_base _ _ _ _ h))⟩
  · by_cases hl : PlacementRosterLe x y r
    · exact transferWindowBoundary_flip e D (transferWindowBoundary_omitted e D hy hx hr hc
        hPre.flip (fun h=>hF.2 ⟨hl,h⟩))
    · exact transferWindowBoundary_omitted e D hx hy hr hc hPre hl

structure TransferRosterSeams (F : RawPlacementPresentation b→RawPlacementPresentation c) : Prop where
  reflect : ∀ x∈H,∀ y∈H,∀ t : Rank c,HasSameRosterBelow x y (e.symm t).1 →
    PlacementRosterLe (F x) (F y) t→
    PlacementRosterLe (decoratedRaw (nameDecoration e D) x) (decoratedRaw (nameDecoration e D) y) t
  lift : ∀ x∈H,∀ y∈H,∀ t : Rank c,HasSameRosterBelow x y (e.symm t).1 →
    (∀ r : Rank b,r≤(e.symm t).1→PlacementRosterLe x y r)→
    PlacementRosterLe (decoratedRaw (nameDecoration e D) x) (decoratedRaw (nameDecoration e D) y) t →
    PlacementRosterLe (F x) (F y) t
  empty : ∀ x∈H,∀ y∈H,∀ (t : Rank c) (a : NameFlagDescription b),t.1=0 →
    (nameDecoration e D).sign x a []≠(nameDecoration e D).sign y a []→
    ¬PlacementRosterLe (F x) (F y) t ∧ ¬PlacementRosterLe (F y) (F x) t

theorem transferRosterSeams_reduces (hc : 0<c) (hPattern : ComparableDifferencePattern H S)
    {F : RawPlacementPresentation b→RawPlacementPresentation c} (hS : TransferRosterSeams e D F) :
    (∀ x∈H,∀ y∈H,PlacementEq x y ↔ PlacementEq (F x) (F y)) ∧
    (∀ x∈H,∀ y∈H,∀ t : Rank c,PlacementFirstDifference (F x) (F y) t →
      ¬PlacementRosterLe (F x) (F y) t ∧ ¬PlacementRosterLe (F y) (F x) t) := by
  have preserves {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H) (he : PlacementEq x y) :
      PlacementEq (F x) (F y) := by
    have hh := nameDecoration_preserves e D hx hy he
    have pre := HasSameRosterBelow.of_equivalence he
    intro t
    exact ⟨hS.lift x hx y hy t (pre (e.symm t).1) (fun r _=>(he r).1) (hh t).1,
      hS.lift y hy x hx t (pre (e.symm t).1).flip (fun r _=>(he r).2) (hh t).2⟩
  have boundary {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H) (hn : ¬PlacementEq x y) :
      ∃ t : Rank c,(¬PlacementRosterLe (F x) (F y) t ∧ ¬PlacementRosterLe (F y) (F x) t) ∧
        ∀ q : Rank c,q<t→(PlacementRosterLe (F x) (F y) q ↔ PlacementRosterLe (F y) (F x) q) := by
    obtain ⟨r,hr⟩ := placementFirstDifference_exists hn
    have pre := HasSameRosterBelow.of_first hr
    rcases transferWindowBoundary_exists e D hx hy hr (hPattern x hx y hy r hr).1 hc with
        ⟨t,ht,hPrev,hB⟩|⟨t,a,ht,hB⟩
    · refine ⟨t,⟨fun h=>hB.2.1 (hS.reflect x hx y hy t (pre.down ht) h),
        fun h=>hB.2.2 (hS.reflect y hy x hx t (pre.down ht).flip h)⟩,?_⟩
      intro q hq
      have hR := (hPrev q hq)
      constructor
      · intro h
        have h0 := hS.reflect x hx y hy q (pre.down hR.le) h
        have h1 := decoratedLe_symmetry_over_common_base (nameDecoration e D) x y q
          (nameDecoration_stable e D hy q) (fun s hs=>(hB.1 s (hs.trans_lt hq)).2) h0
        exact hS.lift y hy x hx q (pre.down hR.le).flip (fun s hs=>(hr.1 s (hs.trans_lt hR)).2) h1
      · intro h
        have h0 := hS.reflect y hy x hx q (pre.down hR.le).flip h
        have h1 := decoratedLe_symmetry_over_common_base (nameDecoration e D) y x q
          (nameDecoration_stable e D hx q) (fun s hs=>(hB.1 s (hs.trans_lt hq)).1) h0
        exact hS.lift x hx y hy q (pre.down hR.le) (fun s hs=>(hr.1 s (hs.trans_lt hR)).1) h1
    · exact ⟨t,hS.empty x hx y hy t a ht hB,fun q hq=>False.elim (not_lt_zero (ht ▸ (show q.1<t.1 from hq)))⟩
  constructor
  · intro x hx y hy
    refine ⟨preserves hx hy,fun he=>?_⟩
    by_contra hn
    obtain ⟨t,ht,_⟩ := boundary hx hy hn
    exact ht.1 (he t).1
  · intro x hx y hy q hq
    have hn : ¬PlacementEq x y := fun h=>hq.2 (preserves hx hy h q)
    obtain ⟨t,ht,hP⟩ := boundary hx hy hn
    have hQt : q≤t := not_lt.mp (fun h=>ht.1 (hq.1 t h).1)
    rcases hQt.eq_or_lt with h|h
    · exact h.symm ▸ ht
    · exact ⟨fun L=>hq.2 ⟨L,(hP q h).mp L⟩,fun L=>hq.2 ⟨(hP q h).mpr L,L⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferRosterSeams_reduces
