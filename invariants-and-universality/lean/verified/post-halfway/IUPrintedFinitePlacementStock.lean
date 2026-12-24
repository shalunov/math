import IUPrintedFiniteNativeShapeStock
import IUPrintedFinitePlacementClockStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Order Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

variable {m n : ℕ} {L K : LadderSystem.{u}}
    (S : PrintedSchedule L (m : Ordinal.{u})) (T : PrintedSchedule K (n : Ordinal.{u}))
    (put : Fin m→Fin n)
local notation "D" => printedDiagramSpec S
local notation "E" => printedDiagramSpec T

def printedSingletonRow (i : ℕ) : ℕ→Bool := fun k=>decide (k=i)

theorem printedSingletonRow_eq (i j : ℕ) : printedSingletonRow i=printedSingletonRow j↔i=j := by
  constructor
  · intro h
    have H := congrFun h i
    simpa [printedSingletonRow] using H.symm
  · rintro rfl
    rfl

theorem printedSingletonRow_neighbor (R : ℕ→ℕ→Prop) (i j : ℕ) :
    neighborEq R (printedSingletonRow i) (printedSingletonRow j) ↔ R i j := by
  constructor
  · intro h
    obtain ⟨k,hk,hr⟩ := h.1 i (by simp [printedSingletonRow])
    have he : k=j := of_decide_eq_true hk
    exact he ▸ hr
  · intro h
    constructor
    · intro k hk
      have e : k=i := of_decide_eq_true hk
      exact ⟨j,by simp [printedSingletonRow],e.symm ▸ h⟩
    · intro k hk
      have e : k=j := of_decide_eq_true hk
      exact ⟨i,by simp [printedSingletonRow],e.symm ▸ h⟩

private theorem printedNeighborEq_eq (x y : ℕ→Bool) :
    neighborEq Eq x y ↔ x=y := by
  constructor
  · intro h
    funext k
    have e₁ (hx : x k=true) : y k=true := by
      obtain ⟨j,hj,e⟩ := h.1 k hx
      exact e.symm ▸ hj
    have e₂ (hy : y k=true) : x k=true := by
      obtain ⟨i,hi,e⟩ := h.2 k hy
      exact e ▸ hi
    cases hx : x k <;> cases hy : y k <;> simp_all
  · rintro rfl
    exact ⟨fun i hi=>⟨i,hi,rfl⟩,fun i hi=>⟨i,hi,rfl⟩⟩

private theorem printedNeighbor_congr {R Q : ℕ→ℕ→Prop} (h : ∀ i j,R i j↔Q i j)
    (x y : ℕ→Bool) : neighborEq R x y↔neighborEq Q x y :=
  and_congr
    (forall_congr' fun i=>imp_congr_right fun _=>exists_congr fun j=>and_congr Iff.rfl (h i j))
    (forall_congr' fun j=>imp_congr_right fun _=>exists_congr fun i=>and_congr Iff.rfl (h i j))

def printedFinitePlacementWord (x : Diagram D) (r i : ℕ) : ℕ→Bool :=
  match printedSelectedAt put r with
  | none => printedSingletonRow i
  | some q => printedFiniteBits S (printedFiniteRank m q) (x (printedFiniteRank m q) i)

def printedFinitePlacement (x : Diagram D) : Diagram E :=
  fun r i=>(printedFiniteBits T r).symm
    (printedFinitePlacementWord S put x ((printedFiniteRankOrderIso n).symm r).1 i)

theorem printedFinitePlacement_measurable : Measurable (printedFinitePlacement S T put) := by
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro i
  apply (printedFiniteBits_symm_measurable T r).comp
  let j := (printedFiniteRankOrderIso n).symm r
  change Measurable (fun x=>printedFinitePlacementWord S put x j.1 i)
  unfold printedFinitePlacementWord
  cases printedSelectedAt put j.1 with
  | none => exact measurable_const
  | some q =>
    exact (printedFiniteBits_measurable S _).comp ((measurable_pi_apply i).comp (measurable_pi_apply _))

theorem printedFinitePlacement_read (x : Diagram D) (r : Fin n) (i : ℕ) :
    printedFiniteBits T (printedFiniteRank n r) (printedFinitePlacement S T put x (printedFiniteRank n r) i)=
      printedFinitePlacementWord S put x r.1 i := by
  unfold printedFinitePlacement
  rw [Equiv.apply_symm_apply,←printedFiniteRankOrderIso_apply,OrderIso.symm_apply_apply]

def printedFinitePlacementMeaning (x y : Diagram D) (r i j : ℕ) : Prop :=
  match printedLastLive put r with
  | none => i=j
  | some q => vertexEq D x y (printedFiniteRank m q) i j

/-- At each used output rank the latest selected guest layer is read
verbatim; gap positions copy the preceding layer by pointers. -/
theorem printedFinitePlacement_vertex (hi : StrictMono put) (x y : Diagram D)
    (r : Fin n) (i j : ℕ) :
    vertexEq E (printedFinitePlacement S T put x) (printedFinitePlacement S T put y)
      (printedFiniteRank n r) i j ↔ printedFinitePlacementMeaning S put x y r.1 i j := by
  have Law (r : ℕ) : ∀ hr : r<n,∀ i j,
      vertexEq E (printedFinitePlacement S T put x) (printedFinitePlacement S T put y)
        (printedFiniteRank n ⟨r,hr⟩) i j ↔ printedFinitePlacementMeaning S put x y r i j := by
    induction r with
    | zero =>
      intro hr i j
      rw [printedFiniteVertex_base T _ (by rfl),printedFinitePlacement_read,printedFinitePlacement_read]
      unfold printedFinitePlacementWord printedFinitePlacementMeaning
      cases h : printedSelectedAt put 0 with
      | none =>
        rw [printedLastLive_zero_gap put h]
        exact printedSingletonRow_eq i j
      | some q =>
        have hq := (printedSelectedAt_some put hi.injective _ _).mp h
        have h0 := printedSelectedAt_zero_index put hi q hq
        have e : printedLastLive put 0=some q := hq ▸ printedLastLive_at_selected put hi q
        rw [e]
        exact (printedFiniteVertex_base S _ (by change (q.1 : Ordinal.{u})=0; simp [h0]) x y i j).symm
    | succ r ih =>
      intro hr i j
      let p : Fin n := ⟨r,lt_of_le_of_lt (Nat.le_succ r) hr⟩
      let s : Fin n := ⟨r+1,hr⟩
      have hSucc : (printedFiniteRank n p).1+1=(printedFiniteRank n s).1 := by
        change (r : Ordinal.{u})+1=(r+1 : ℕ)
        simp
      rw [printedFiniteVertex_succ T _ _ hSucc,printedFinitePlacement_read,printedFinitePlacement_read]
      apply (printedNeighbor_congr (ih p.2) _ _).trans
      change neighborEq (printedFinitePlacementMeaning S put x y r)
        (printedFinitePlacementWord S put x (r+1) i) (printedFinitePlacementWord S put y (r+1) j) ↔ _
      unfold printedFinitePlacementWord
      cases h : printedSelectedAt put (r+1) with
      | none =>
        apply (printedSingletonRow_neighbor _ _ _).trans
        unfold printedFinitePlacementMeaning
        rw [printedLastLive_repeats_at_gap put r h]
      | some q =>
        have hq := (printedSelectedAt_some put hi.injective _ _).mp h
        have e : printedLastLive put (r+1)=some q := hq ▸ printedLastLive_at_selected put hi q
        unfold printedFinitePlacementMeaning
        rw [e]
        by_cases h0 : q.1=0
        · rw [printedLastLive_before_first put hi q r hq h0]
          exact (printedNeighborEq_eq _ _).trans
            ((printedFiniteVertex_base S _ (by change (q.1 : Ordinal.{u})=0; simp [h0]) x y i j).symm)
        · have hpos : 0<q.1 := Nat.pos_of_ne_zero h0
          rw [printedLastLive_before_later put hi q r hq hpos]
          have hqSucc : (printedFiniteRank m ⟨q.1-1,by have h := q.2; omega⟩).1+1=(printedFiniteRank m q).1 := by
            change ((q.1-1 : ℕ) : Ordinal.{u})+1=(q.1 : Ordinal.{u})
            have e : q.1-1+1=q.1 := by omega
            simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun k : ℕ=>(k : Ordinal.{u})) e
          exact (printedFiniteVertex_succ S _ _ hqSucc x y i j).symm
  exact Law r.1 r.2 i j

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedFinitePlacement_vertex
