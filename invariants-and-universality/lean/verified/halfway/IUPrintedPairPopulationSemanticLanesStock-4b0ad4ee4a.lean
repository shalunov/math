import IUPrintedPairAllRankPopulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

def printedPairPopOldNeighbors (r : Rank a) (q : ℕ→Bool) : ℕ→Bool :=
  Function.extend (printedPairAllOldEmbedding S r) q
    (fun j=>decide (j=printedPairAllControlSlot S r 0))

def printedPairPopControlNeighbors (r : Rank a) (i : ℕ) : ℕ→Bool :=
  fun j=>decide (j=printedPairAllControlSlot S r (i+2))

theorem printedPairPopOldNeighbors_support (r : Rank a) (q : ℕ→Bool) (j : ℕ) :
    printedPairPopOldNeighbors S r q j=true ↔
      (∃ i,j=printedPairAllOldSlot S r i ∧ q i=true) ∨ j=printedPairAllControlSlot S r 0 := by
  by_cases h : ∃ i,printedPairAllOldEmbedding S r i=j
  · obtain ⟨i,rfl⟩ := h
    rw [printedPairPopOldNeighbors,(printedPairAllOldEmbedding S r).injective.extend_apply]
    constructor
    · exact fun e=>Or.inl ⟨i,rfl,e⟩
    · rintro (⟨v,hv,ev⟩ | hC)
      · have he := printedPairAllOldSlot_injective S r hv
        exact he.symm ▸ ev
      · exact (printedPairAllOldSlot_ne_control S r i 0 hC).elim
  · rw [printedPairPopOldNeighbors,Function.extend_apply' _ _ _ h,decide_eq_true_eq]
    exact Iff.symm (or_iff_right (fun ⟨i,hi,_⟩=>h ⟨i,hi.symm⟩))

theorem printedPairPopControlNeighbors_support (r : Rank a) (i j : ℕ) :
    printedPairPopControlNeighbors S r i j=true ↔ j=printedPairAllControlSlot S r (i+2) :=
  Iff.of_eq decide_eq_true_eq

/-- Exact semantic neighbor comparison for the populated old and
fixed-control lanes; no condition on remaining successor rows. -/
theorem printedPairPopNeighborReads (r : Rank a) (E R : ℕ→ℕ→Prop)
    (oo : ∀ i j,E (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j)↔R i j)
    (cc : ∀ i j,E (printedPairAllControlSlot S r i) (printedPairAllControlSlot S r j)↔i=j)
    (oc : ∀ i j,¬E (printedPairAllOldSlot S r i) (printedPairAllControlSlot S r j))
    (co : ∀ i j,¬E (printedPairAllControlSlot S r i) (printedPairAllOldSlot S r j)) :
    (∀ q q',neighborEq E (printedPairPopOldNeighbors S r q) (printedPairPopOldNeighbors S r q') ↔ neighborEq R q q') ∧
    (∀ i j,neighborEq E (printedPairPopControlNeighbors S r i) (printedPairPopControlNeighbors S r j) ↔ i=j) ∧
    (∀ q i,¬neighborEq E (printedPairPopOldNeighbors S r q) (printedPairPopControlNeighbors S r i)) ∧
    ∀ i q,¬neighborEq E (printedPairPopControlNeighbors S r i) (printedPairPopOldNeighbors S r q) := by
  let o := printedPairAllOldSlot S r
  let c := printedPairAllControlSlot S r
  have old (q j) := printedPairPopOldNeighbors_support S r q j
  have ctrl (i j) := printedPairPopControlNeighbors_support S r i j
  refine ⟨?_,?_,?_,?_⟩
  · intro q q'
    constructor
    · intro H
      constructor
      · intro i hi
        obtain ⟨u,hu,he⟩ := H.1 (o i) ((old q _).mpr (Or.inl ⟨i,rfl,hi⟩))
        rcases (old q' u).mp hu with ⟨j,rfl,hj⟩|rfl
        · exact ⟨j,hj,(oo _ _).mp he⟩
        · exact (oc _ _ he).elim
      · intro j hj
        obtain ⟨u,hu,he⟩ := H.2 (o j) ((old q' _).mpr (Or.inl ⟨j,rfl,hj⟩))
        rcases (old q u).mp hu with ⟨i,rfl,hi⟩|rfl
        · exact ⟨i,hi,(oo _ _).mp he⟩
        · exact (co _ _ he).elim
    · intro H
      constructor
      · intro u hu
        rcases (old q u).mp hu with ⟨i,rfl,hi⟩|rfl
        · obtain ⟨j,hj,he⟩ := H.1 i hi
          exact ⟨o j,(old q' _).mpr (Or.inl ⟨j,rfl,hj⟩),(oo _ _).mpr he⟩
        · exact ⟨c 0,(old q' _).mpr (Or.inr rfl),(cc _ _).mpr rfl⟩
      · intro u hu
        rcases (old q' u).mp hu with ⟨j,rfl,hj⟩|rfl
        · obtain ⟨i,hi,he⟩ := H.2 j hj
          exact ⟨o i,(old q _).mpr (Or.inl ⟨i,rfl,hi⟩),(oo _ _).mpr he⟩
        · exact ⟨c 0,(old q _).mpr (Or.inr rfl),(cc _ _).mpr rfl⟩
  · intro i j
    constructor
    · intro H
      obtain ⟨u,hu,he⟩ := H.1 (c (i+2)) ((ctrl i _).mpr rfl)
      have hU := (ctrl j u).mp hu
      rw [hU] at he
      exact Nat.add_right_cancel ((cc _ _).mp he)
    · rintro rfl
      constructor
      · intro u hu
        have h := (ctrl i u).mp hu
        exact ⟨u,hu,by rw [h]; exact (cc _ _).mpr rfl⟩
      · intro u hu
        have h := (ctrl i u).mp hu
        exact ⟨u,hu,by rw [h]; exact (cc _ _).mpr rfl⟩
  · intro q i H
    obtain ⟨u,hu,he⟩ := H.1 (c 0) ((old q _).mpr (Or.inr rfl))
    rw [(ctrl i _).mp hu] at he
    have h := (cc _ _).mp he
    omega
  · intro i q H
    obtain ⟨u,hu,he⟩ := H.2 (c 0) ((old q _).mpr (Or.inr rfl))
    rw [(ctrl i _).mp hu] at he
    have h := (cc _ _).mp he
    omega

section SemanticPopulation
set_option maxHeartbeats 1500000
set_option maxRecDepth 2500
variable (x y z w : Diagram (printedDiagramSpec S))

structure PrintedPairPopSemanticAt (r : Rank a) : Prop where
  old : ∀ i j,vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) r (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j) ↔ vertexEq (printedDiagramSpec S) x y r i j
  control : ∀ i j,vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) r (printedPairAllControlSlot S r i) (printedPairAllControlSlot S r j) ↔ i=j
  oldControl : ∀ i j,¬vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) r (printedPairAllOldSlot S r i) (printedPairAllControlSlot S r j)
  controlOld : ∀ i j,¬vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) r (printedPairAllControlSlot S r i) (printedPairAllOldSlot S r j)

private theorem printedPopVertex_case (r : Rank a) (sh : Shape r)
    (e : (printedDiagramSpec S).shape r=sh) (x' y' : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    vertexEq (printedDiagramSpec S) x' y' r i j ↔ shapeEq sh (fun t=>vertexEq (printedDiagramSpec S) x' y' t.1)
      (Eq.mp (congrArg Shape.Entry e) (x' r i))
      (Eq.mp (congrArg Shape.Entry e) (y' r j)) i j := by
  subst sh
  exact vertexEq_unfold (printedDiagramSpec S) x' y' r i j

private theorem printedPopOldBase_at (r : Rank a) (h0 : r.1=0)
    (e : (printedDiagramSpec S).shape r=.base h0) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) ((printedPairAllRankPopulation S x z) r (printedPairAllOldSlot S r i)) =
      printedPairPopulationOldBase (Eq.mp (congrArg Shape.Entry e) (x r i)) := by
  rw [printedPairAllRankPopulation_old]
  have h (sh : Shape r) (e' : sh=.base h0) (f : sh.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S sh f)=
        printedPairPopulationOldBase (Eq.mp (congrArg Shape.Entry e') f) := by
    subst sh
    rfl
  exact h _ e _

private theorem printedPopCtrlBase_at (r : Rank a) (h0 : r.1=0)
    (e : (printedDiagramSpec S).shape r=.base h0) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) ((printedPairAllRankPopulation S x z) r (printedPairAllControlSlot S r i))=printedPairPopulationControlBase i := by
  rw [printedPairAllRankPopulation_control]
  have h (sh : Shape r) (e' : sh=.base h0) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationControlEntry S sh i)=printedPairPopulationControlBase i := by
    subst sh
    rfl
  exact h _ e

private theorem printedPopOldSuccessor_at (r : Rank a) (p : Before r) (hp : p.1.1+1=r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor p hp pa) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) ((printedPairAllRankPopulation S x z) r (printedPairAllOldSlot S r i)) =
      printedPairPopOldNeighbors S p.1 (Eq.mp (congrArg Shape.Entry e) (x r i)) := by
  rw [printedPairAllRankPopulation_old]
  have h (sh : Shape r) (e' : sh=.successor p hp pa) (f : sh.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S sh f)=
        printedPairPopOldNeighbors S p.1 (Eq.mp (congrArg Shape.Entry e') f) := by
    subst sh
    rfl
  exact h _ e _

private theorem printedPopRelationAtBase (r : Rank a) (_h0 : r.1=0) :
    PrintedPairPopSemanticAt S x y z w r := by
  have e : (printedDiagramSpec S).shape r=.base _h0 := by
    change scheduleShape S r=.base _h0
    rw [scheduleShape,dite_eq_left _h0]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),printedPopVertex_case S r _ e x y,
      shapeEq,shapeEq,printedPopOldBase_at S x z r _ e i,printedPopOldBase_at S y w r _ e j]
    exact ⟨fun h=>funext fun n=>congrFun h (n+1),congrArg printedPairPopulationOldBase⟩
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPopCtrlBase_at S x z r _ e i,printedPopCtrlBase_at S y w r _ e j]
    constructor
    · intro h
      have q := congrFun h (i+2)
      change decide (i=i)=decide (i=j) at q
      simpa using q.symm
    · rintro rfl
      rfl
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPopOldBase_at S x z r _ e i,printedPopCtrlBase_at S y w r _ e j]
    intro h
    exact Bool.false_ne_true (congrFun h 0)
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPopCtrlBase_at S x z r _ e i,printedPopOldBase_at S y w r _ e j]
    intro h
    exact Bool.false_ne_true (congrFun h.symm 0)

private theorem printedPopRelationAtLimit {r : Rank a} (hr : IsSuccLimit r.1)
    (ind : ∀ t : Rank a,t.1<r.1 →
      PrintedPairPopSemanticAt S x y z w t) :
    PrintedPairPopSemanticAt S x y z w r := by
  let s := scheduleLadder L r hr
  have e := scheduleShape_limit S r hr
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),printedPopVertex_case S r _ e x y,
      shapeEq,shapeEq,printedPairAllRankPopulation_old_limit S x z r hr i,printedPairAllRankPopulation_old_limit S y w r hr j]
    exact forall_congr' (fun n=>by
      rw [printedPairAllOldSlot_path S r hr,printedPairAllOldSlot_path S r hr]
      exact (ind (s n).1 (s n).2).old _ _)
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,
      printedPairAllRankPopulation_control_limit S x z r hr i,printedPairAllRankPopulation_control_limit S y w r hr j]
    constructor
    · intro h
      have H := h 0
      rw [printedPairAllControlSlot_path S r hr,printedPairAllControlSlot_path S r hr] at H
      exact ((ind (s 0).1 (s 0).2).control _ _).mp H
    · intro h n
      rw [printedPairAllControlSlot_path S r hr,printedPairAllControlSlot_path S r hr]
      exact ((ind (s n).1 (s n).2).control _ _).mpr h
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,
      printedPairAllRankPopulation_old_limit S x z r hr i,printedPairAllRankPopulation_control_limit S y w r hr j]
    intro h
    have H := h 0
    rw [printedPairAllOldSlot_path S r hr,printedPairAllControlSlot_path S r hr] at H
    exact (ind (s 0).1 (s 0).2).oldControl _ _ H
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,
      printedPairAllRankPopulation_control_limit S x z r hr i,printedPairAllRankPopulation_old_limit S y w r hr j]
    intro h
    have H := h 0
    rw [printedPairAllOldSlot_path S r hr,printedPairAllControlSlot_path S r hr] at H
    exact (ind (s 0).1 (s 0).2).controlOld _ _ H

private theorem printedPopRelationAtSuccessor {r : Rank a} (p : Before r)
    (hp : p.1.1+1=r.1) (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor p hp pa)
    (ind : ∀ t : Rank a,t.1<r.1 →
      PrintedPairPopSemanticAt S x y z w t) :
    PrintedPairPopSemanticAt S x y z w r := by
  obtain ⟨OO,CC,OC,CO⟩ := ind p.1 p.2
  obtain ⟨No,Nc,Noc,Nco⟩ := printedPairPopNeighborReads S p.1 _ _ OO CC OC CO
  have hPar : (scheduleNode S r).parent=pa := by
    have e' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at e'
    rw [e] at e'
    exact e'.symm
  have po (i j : ℕ) : parentEq (fun t=>vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) t.1) pa (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j) ↔
      parentEq (fun t=>vertexEq (printedDiagramSpec S) x y t.1) pa i j := by
    cases pa with
    | none => rfl
    | some k =>
      dsimp only [parentEq]
      rw [printedPairAllOldSlot_parent S r k hPar,printedPairAllOldSlot_parent S r k hPar]
      exact (ind k.rank.1 k.rank.2).old _ _
  have pc (i : ℕ) : parentEq (fun t=>vertexEq (printedDiagramSpec S) (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w) t.1) pa (printedPairAllControlSlot S r i) (printedPairAllControlSlot S r i) := by
    cases pa with
    | none => trivial
    | some k =>
      dsimp only [parentEq]
      rw [printedPairAllControlSlot_parent S r k hPar]
      exact ((ind k.rank.1 k.rank.2).control _ _).mpr rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),printedPopVertex_case S r _ e x y,shapeEq,shapeEq,
      printedPopOldSuccessor_at S x z r p hp pa e i,printedPopOldSuccessor_at S y w r p hp pa e j,No,po]
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPairAllRankPopulation_control_successor S x z r p hp pa e i,
      printedPairAllRankPopulation_control_successor S y w r p hp pa e j]
    change (neighborEq _ (printedPairPopControlNeighbors S p.1 i) (printedPairPopControlNeighbors S p.1 j) ∧ _) ↔ _
    refine ⟨fun h=>(Nc _ _).mp h.1,fun h=>⟨(Nc _ _).mpr h,?_⟩⟩
    subst j
    exact pc i
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPopOldSuccessor_at S x z r p hp pa e i,
      printedPairAllRankPopulation_control_successor S y w r p hp pa e j]
    exact fun h=>Noc _ _ h.1
  · intro i j
    rw [printedPopVertex_case S r _ e (printedPairAllRankPopulation S x z) (printedPairAllRankPopulation S y w),shapeEq,printedPopOldSuccessor_at S y w r p hp pa e j,
      printedPairAllRankPopulation_control_successor S x z r p hp pa e i]
    exact fun h=>Nco _ _ h.1

/-- At all ranks including addressed successors and limits, the actual
populated old records preserve and reflect vertex values, fixed controls
are semantically common exactly by their countable index, and the
two lanes never coincide. Auxiliaries can differ arbitrarily. -/
theorem printedPairAllRankPopulation_value_lanes (r : Rank a) :
    PrintedPairPopSemanticAt S x y z w r := by
  let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ind =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hl
    · exact printedPopRelationAtBase S x y z w r h0
    · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
      have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
      let v : Rank a := ⟨q,hlt.trans r.2⟩
      obtain ⟨pa,hLt,e⟩ := shape_at_successor (show v.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
      exact printedPopRelationAtSuccessor S x y z w ⟨v,hLt⟩ hq' pa e ind
    · exact printedPopRelationAtLimit S x y z w hl ind

end SemanticPopulation

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairPopNeighborReads

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllRankPopulation_value_lanes
