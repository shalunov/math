import IUPrintedErasureCompressedComparisonStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable {H : Set (RawPlacementPresentation b)}

def PlacementEq (x y : RawPlacementPresentation b) : Prop :=
  ∀ q : Rank b,PlacementRosterLe x y q ∧ PlacementRosterLe y x q

theorem placementFirstDifference_exists {x y : RawPlacementPresentation b}
    (h : ¬PlacementEq x y) : ∃ r,PlacementFirstDifference x y r := by
  let A : Set (Rank b) := {q | ¬ (PlacementRosterLe x y q ∧ PlacementRosterLe y x q)}
  have hA : A.Nonempty := by
    by_contra hn
    exact h fun q=>not_not.mp (fun e=>hn ⟨q,e⟩)
  obtain ⟨r,hr,hmin⟩ := (placementRankWF b).has_min A hA
  exact ⟨r,fun q hq=>not_not.mp (fun e=>hmin q e hq),hr⟩

def retainedOrderType (S : Set (Rank b)) : Ordinal.{u+1} := Ordinal.type ((· < ·) : S → S → Prop)

def retainedRankIso (S : Set (Rank b)) : S ≃o Rank (retainedOrderType S) :=
  OrderIso.ofRelIsoLT (Ordinal.enum ((·<·) : S→S→Prop)).symm

theorem retainedRankIso_cut (s : S) :
    (retainedRankIso S s).1=Ordinal.type ((· < ·) : Iio s → Iio s → Prop) := by
  change ((Ordinal.enum ((·<·) : S→S→Prop)).symm s).1=Ordinal.type ((· < ·) : Iio s → Iio s → Prop)
  rw [Ordinal.enum_symm_apply_coe, Ordinal.type_Iio_lt]

variable [Countable (Rank b)]
variable (e : S ≃o Rank c) (D : ErasureReaders H S)

theorem compressed_firstDifference {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    {r : Rank b} (hr : r∈S) (h : PlacementFirstDifference x y r) :
    let t := e ⟨r,hr⟩
    PlacementFirstDifference (compressedRaw e D x) (compressedRaw e D y) t ∧
      (PlacementRosterLe (compressedRaw e D x) (compressedRaw e D y) t ↔ PlacementRosterLe x y r) ∧
        (PlacementRosterLe (compressedRaw e D y) (compressedRaw e D x) t ↔ PlacementRosterLe y x r) := by
  dsimp only
  let t := e ⟨r,hr⟩
  have key : (e.symm t).1=r := congrArg Subtype.val (e.symm_apply_apply ⟨r,hr⟩)
  have hPre : HasSameRosterBelow x y r := fun q=>⟨
    (repeated_rosterLe _ _ _).mpr (h.1 q.1 q.2).1,
    (repeated_rosterLe _ _ _).mpr (h.1 q.1 q.2).2⟩
  have clock : HasSameRosterBelow x y (e.symm t).1 := key.symm ▸ hPre
  have a := compressedRosterLe_iff e D t hx hy clock
  have b := compressedRosterLe_iff e D t hy hx clock.flip
  rw [key] at a b
  refine ⟨⟨?_,fun h'=>h.2 ⟨a.mp h'.1,b.mp h'.2⟩⟩,a,b⟩
  intro q hq
  have hq' : (e.symm q).1.1<r.1 := by
    rw [← key]
    exact e.symm.strictMono hq
  have cover := hPre.down hq'.le
  exact ⟨(compressedRosterLe_iff e D q hx hy cover).mpr (h.1 _ hq').1,
    (compressedRosterLe_iff e D q hy hx cover.flip).mpr (h.1 _ hq').2⟩

theorem compressed_equivalence {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    (hS : ∀ (r : Rank b), PlacementFirstDifference x y r → (r ∈ S)) :
    PlacementEq x y ↔ PlacementEq (compressedRaw e D x) (compressedRaw e D y) := by
  constructor
  · intro h t
    have hp : HasSameRosterBelow x y (e.symm t).1 := fun q=>
      ⟨(repeated_rosterLe _ _ _).mpr (h q.1).1,(repeated_rosterLe _ _ _).mpr (h q.1).2⟩
    exact ⟨(compressedRosterLe_iff e D t hx hy hp).mpr (h _).1,
      (compressedRosterLe_iff e D t hy hx hp.flip).mpr (h _).2⟩
  · intro h
    by_contra hn
    obtain ⟨r,hr⟩ := placementFirstDifference_exists hn
    exact (compressed_firstDifference e D hx hy (hS r hr) hr).1.2 (h _)

theorem erasureReaders_exists (hH : AnalyticSet H)
    (hS : ∀ x∈H,∀ y∈H,∀ (r : Rank b), PlacementFirstDifference x y r → (r ∈ S)) :
    Nonempty (ErasureReaders H S) :=
  ⟨fun q hq=>(omitted_has_reader hH q (fun x hx y hy h=>hq (hS x hx y hy q h))).some⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.compressed_firstDifference
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.compressed_equivalence
