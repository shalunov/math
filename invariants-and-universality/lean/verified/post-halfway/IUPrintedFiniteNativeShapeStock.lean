import IUPrintedPairCanonicalTypeBorelStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Every rank below a finite ordinal is a literal natural index. -/
def printedFiniteRank (n : ℕ) (p : Fin n) : Rank (n : Ordinal.{u}) :=
  ⟨(p.1 : Ordinal.{u}),by
    change (p.1 : Ordinal.{u})<(n : Ordinal.{u})
    exact Nat.cast_lt.mpr p.2⟩

private theorem printedFiniteRank_injective (n : ℕ) :
    Injective (printedFiniteRank.{u} n) := by
  intro i j h
  exact Fin.ext (Nat.cast_inj.mp (congrArg Subtype.val h))

private theorem printedFiniteRank_surjective (n : ℕ) :
    Surjective (printedFiniteRank.{u} n) := by
  intro r
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp (r.2.trans (Ordinal.natCast_lt_omega0 n))
  have h : (k : Ordinal.{u}) < (n : Ordinal.{u}) := hk ▸ r.2
  exact ⟨⟨k,Nat.cast_lt.mp h⟩,Subtype.ext hk.symm⟩

def printedFiniteRankOrderIso (n : ℕ) : Fin n ≃o Rank (n : Ordinal.{u}) where
  toEquiv := Equiv.ofBijective (printedFiniteRank n)
    ⟨printedFiniteRank_injective n,printedFiniteRank_surjective n⟩
  map_rel_iff' := by
    intro p q
    change (p.1 : Ordinal.{u})≤(q.1 : Ordinal.{u}) ↔ p.1≤q.1
    exact Nat.cast_le

theorem printedFiniteRankOrderIso_apply (n : ℕ) (p : Fin n) :
    printedFiniteRankOrderIso n p=printedFiniteRank n p := rfl

theorem printed_no_finite_limit {n : ℕ} (r : Rank (n : Ordinal.{u})) :
    ¬IsSuccLimit r.1 := fun h=>
  (r.2.trans (Ordinal.natCast_lt_omega0 n)).not_ge (Ordinal.omega0_le_of_isSuccLimit h)

theorem printed_finite_node_plain {n : ℕ} {L : LadderSystem.{u}}
    (S : PrintedSchedule L (n : Ordinal.{u})) (r : Rank (n : Ordinal.{u})) :
    scheduleNode S r=.plain := by
  have hn : ¬Nonempty (Occurrence L r) := by
    rintro ⟨⟨t,ht,_,_⟩⟩
    exact printed_no_finite_limit t ht
  exact dite_eq_right hn

theorem printed_finite_parent_none {n : ℕ} {L : LadderSystem.{u}}
    (S : PrintedSchedule L (n : Ordinal.{u})) (r : Rank (n : Ordinal.{u})) :
    parentSpec ((printedDiagramSpec S).shape r)=none := by
  rw [(printedDiagramAddressData S).nodeParent r]
  change (scheduleNode S r).parent=none
  rw [printed_finite_node_plain]
  rfl

private def printedFiniteShapeBits {n : ℕ} {r : Rank (n : Ordinal.{u})} (s : Shape r) :
    s.Entry ≃ (ℕ→Bool) := by
  cases s with
  | base => exact Equiv.refl _
  | successor => exact Equiv.refl _
  | limit h => exact (printed_no_finite_limit r h).elim

def printedFiniteBits {n : ℕ} {L : LadderSystem.{u}} (S : PrintedSchedule L (n : Ordinal.{u}))
    (r : Rank (n : Ordinal.{u})) : ((printedDiagramSpec S).shape r).Entry ≃ (ℕ→Bool) :=
  printedFiniteShapeBits ((printedDiagramSpec S).shape r)

theorem printedFiniteBits_measurable {n : ℕ} {L : LadderSystem.{u}} (S : PrintedSchedule L (n : Ordinal.{u}))
    (r : Rank (n : Ordinal.{u})) : Measurable (printedFiniteBits S r) := by
  have H (s : Shape r) : Measurable (printedFiniteShapeBits s) := by
    cases s with
    | base => exact measurable_id
    | successor => exact measurable_id
    | limit h => exact (printed_no_finite_limit r h).elim
  exact H _

theorem printedFiniteBits_symm_measurable {n : ℕ} {L : LadderSystem.{u}} (S : PrintedSchedule L (n : Ordinal.{u}))
    (r : Rank (n : Ordinal.{u})) : Measurable (printedFiniteBits S r).symm := by
  have H (s : Shape r) : Measurable (printedFiniteShapeBits s).symm := by
    cases s with
    | base => exact measurable_id
    | successor => exact measurable_id
    | limit h => exact (printed_no_finite_limit r h).elim
  exact H _

theorem printedFiniteVertex_base {n : ℕ} {L : LadderSystem.{u}} (S : PrintedSchedule L (n : Ordinal.{u}))
    (r : Rank (n : Ordinal.{u})) (hr : r.1=0)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    vertexEq (printedDiagramSpec S) x y r i j ↔
      printedFiniteBits S r (x r i)=printedFiniteBits S r (y r j) := by
  let D := printedDiagramSpec S
  have H (sh : Shape r) (u v : sh.Entry) :
      shapeEq sh (fun q=>vertexEq D x y q.1) u v i j ↔
        printedFiniteShapeBits sh u=printedFiniteShapeBits sh v := by
    cases sh with
    | base => rfl
    | successor p e pa =>
      exact ((lt_add_one p.1.1).trans_eq (e.trans hr) |>.not_ge zero_le).elim
    | limit h => exact (printed_no_finite_limit r h).elim
  exact (vertexEq_unfold D x y r i j).trans (H _ _ _)

theorem printedFiniteVertex_succ {n : ℕ} {L : LadderSystem.{u}} (S : PrintedSchedule L (n : Ordinal.{u}))
    (r s : Rank (n : Ordinal.{u})) (hs : s.1+1=r.1)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    vertexEq (printedDiagramSpec S) x y r i j ↔
      neighborEq (vertexEq (printedDiagramSpec S) x y s)
        (printedFiniteBits S r (x r i)) (printedFiniteBits S r (y r j)) := by
  let D := printedDiagramSpec S
  obtain ⟨pa,hlt,e⟩ := shape_at_successor hs (D.shape r)
  have ep : pa=none := (congrArg parentSpec e).symm.trans (printed_finite_parent_none S r)
  subst pa
  have H (sh : Shape r) (es : sh=.successor ⟨s,hlt⟩ hs none) (u v : sh.Entry) :
      shapeEq sh (fun q=>vertexEq D x y q.1) u v i j ↔
        neighborEq (vertexEq D x y s) (printedFiniteShapeBits sh u) (printedFiniteShapeBits sh v) := by
    subst sh
    exact and_iff_left trivial
  exact (vertexEq_unfold D x y r i j).trans (H _ e _ _)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedFiniteVertex_succ
