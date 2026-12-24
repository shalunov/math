import IUPrintedTraceTagCodeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Ordinal
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2250000

variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
local notation "D" => printedDiagramSpec M.schedule

private theorem traceTaggedRoster_measurable {X : Type*} [MeasurableSpace X]
    (f : X→TraceTape) (mf : Measurable f) : Measurable (fun x=>traceTaggedRoster (f x)) := by
  apply measurable_pi_iff.mpr
  intro n
  unfold traceTaggedRoster
  cases Equiv.natSumNatEquivNat.symm n with
  | inl j => exact measurable_const
  | inr j => exact (cantorTags.measurable 0).comp ((measurable_pi_apply j).comp mf)

private theorem traceTaggedRow_measurable {X : Type*} [MeasurableSpace X]
    (f : X→TraceTape) (mf : Measurable f) (p : X→ℕ) (mp : Measurable p)
    (q : X→ℕ→Bool) (mq : Measurable q) :
    Measurable (fun x=>traceTaggedRow (f x) (p x) (q x)) := by
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n =>
    cases n with
    | zero => exact (measurable_of_countable (fun i=>traceOldTag (i+1))).comp mp
    | succ n =>
      have m : MeasurableSet {x | q x n=true} :=
        (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp mq)
      exact ((cantorTags.measurable 0).comp ((measurable_pi_apply n).comp mf)).ite m measurable_const

private theorem printedTraceClass_parent_measurable (hc : Countable (Rank a))
    (s r : Rank a) (x₀ : ActualDiagram M) (pa : Option (ParentSpec r))
    (hp : ∀ q : ParentSpec r,pa=some q→q.rank.1.1<s.1) :
    ∃ p : PrefixClass D s.1 x₀→ℕ→ℕ,Measurable p ∧
      ∀ x y i j,p x i=p y j ↔ parentEq (fun t=>vertexEq D x.1 y.1 t.1) pa i j := by
  cases pa with
  | none => exact ⟨fun _ _=>0,measurable_const,fun _ _ _ _=>by simp [parentEq]⟩
  | some q =>
    obtain ⟨d,md,hd⟩ := readsOldDictionary M.L hc D x₀ q.rank.1 (hp q rfl)
    let p (x : PrefixClass D s.1 x₀) (i : ℕ) := d (x,q.parent i)
    exact ⟨p,measurable_pi_iff.mpr (fun i=>md.comp (measurable_id.prodMk measurable_const)),
      fun x y i j=>(hd (x,q.parent i) (y,q.parent j)).symm⟩

private theorem printedTraceClass_neighborEquality
    (s : Rank a) (x₀ : ActualDiagram M) (w : PrefixClass D s.1 x₀→TraceTape)
    (wEq : ∀ x y i j,vertexEq D x.1 y.1 s i j ↔ w x i=w y j)
    (x y : PrefixClass D s.1 x₀) (b c : ℕ→Bool) :
    neighborEq (vertexEq D x.1 y.1 s) b c ↔ traceNeighborSet (w x) b=traceNeighborSet (w y) c := by
  constructor
  · rintro ⟨H,K⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩
      obtain ⟨j,hj,e⟩ := H i hi
      exact ⟨j,hj,((wEq x y i j).mp e).symm⟩
    · rintro _ ⟨j,hj,rfl⟩
      obtain ⟨i,hi,e⟩ := K j hj
      exact ⟨i,hi,(wEq x y i j).mp e⟩
  · intro H
    constructor
    · intro i hi
      obtain ⟨j,hj,e⟩ : w x i∈traceNeighborSet (w y) c := H ▸ ⟨i,hi,rfl⟩
      exact ⟨j,hj,(wEq x y i j).mpr e.symm⟩
    · intro j hj
      obtain ⟨i,hi,e⟩ : w y j∈traceNeighborSet (w x) b := H.symm ▸ ⟨j,hj,rfl⟩
      exact ⟨i,hi,(wEq x y i j).mpr e⟩

private theorem printedTraceClass_successor_vertex {r s : Rank a}
    {hs : s.1+1=r.1} {hlt : s.1<r.1} {pa : Option (ParentSpec r)}
    (e : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x y : ActualDiagram M) (i j : ℕ) :
    vertexEq D x y r i j ↔ neighborEq (vertexEq D x y s) (Eq.mp (congrArg Shape.Entry e) (x r i))
      (Eq.mp (congrArg Shape.Entry e) (y r j)) ∧ parentEq (fun t=>vertexEq D x y t.1) pa i j := by
  have H (se : Shape r) (eq : se=.successor ⟨s,hlt⟩ hs pa) (f g : se.Entry) :
      shapeEq se (fun t=>vertexEq D x y t.1) f g i j ↔
        neighborEq (vertexEq D x y s) (Eq.mp (congrArg Shape.Entry eq) f)
          (Eq.mp (congrArg Shape.Entry eq) g) ∧ parentEq (fun t=>vertexEq D x y t.1) pa i j := by
    subst se
    rfl
  exact (vertexEq_unfold D x y r i j).trans (H _ e _ _)

/-- Exact real tags for the actual fixed-prefix trace, including the
parent retained by the printed trace. Both layers are Borel jointly. -/
theorem printedTraceClass_readout (hc : Countable (Rank a))
    (s r : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hlt⟩ hs pa)
    (hEarlier : ∀ q : ParentSpec r,pa=some q→q.rank.1.1<s.1)
    (x₀ : ActualDiagram M) :
    ∃ (F : PrefixClass D s.1 x₀→TraceTape) (G : PrefixClass D s.1 x₀→ℕ→TraceTape),
      Measurable F ∧ Measurable G ∧
      (∀ x y,range (F x)⊆range (F y) ↔ ∀ i,∃ j,vertexEq D x.1 y.1 s i j) ∧
      (∀ x y i j,range (G x i)=range (G y j) ↔ vertexEq D x.1 y.1 r i j) ∧
      (∀ x i,range (G x i)⊆range (F x)) ∧
      ∀ x y i j,(∀ l,∃ k,vertexEq D x.1 y.1 s l k) →
        (range (G x i)=range (G y j)∩range (F x) ↔
          PrintedRawSuccessorTrace D r s hs hlt pa e x.1 y.1 i j) := by
  let C := PrefixClass D s.1 x₀
  obtain ⟨p,mp,hp⟩ := printedTraceClass_parent_measurable M hc s r x₀ pa hEarlier
  have R := readsClassVertex M.L hc D x₀ s le_rfl
  rw [Ordinal.sub_self,fs_zero] at R
  obtain ⟨v,mv,heq⟩ := R
  let w (x : C) (i : ℕ) := v (x,i)
  have mw : Measurable w := measurable_pi_iff.mpr (fun i=>mv.comp (measurable_id.prodMk measurable_const))
  have H (x y : C) (i j : ℕ) : vertexEq D x.1 y.1 s i j ↔ w x i=w y j := heq (x,i) (y,j)
  let f (x : C) := traceTaggedRoster (w x)
  let bits (x : C) (i : ℕ) := Eq.mp (congrArg Shape.Entry e) (x.1 r i)
  have hCast {u v : Shape r} (E : u=v) : Measurable (Eq.mp (congrArg Shape.Entry E)) := by
    subst v
    exact measurable_id
  have mBits (i : ℕ) : Measurable (fun x=>bits x i) :=
    (hCast e).comp ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_subtype_coe))
  let g (x : C) (i : ℕ) := traceTaggedRow (w x) (p x i) (bits x i)
  have mG : Measurable g := measurable_pi_iff.mpr fun i=>
    traceTaggedRow_measurable w mw (fun x=>p x i) ((measurable_pi_apply i).comp mp)
      (fun x=>bits x i) (mBits i)
  refine ⟨f,g,traceTaggedRoster_measurable w mw,mG,?_,?_,fun x i=>traceTaggedRow_subset _ _ _,?_⟩
  · intro x y
    change range (traceTaggedRoster (w x))⊆range (traceTaggedRoster (w y)) ↔ _
    rw [traceTaggedRoster_subset_iff]
    constructor
    · intro h i
      obtain ⟨j,hj⟩ := h (mem_range_self i)
      exact ⟨j,(H x y i j).mpr hj.symm⟩
    · intro h
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := h i
      exact ⟨j,((H x y i j).mp hj).symm⟩
  · intro x y i j
    change range (traceTaggedRow (w x) (p x i) (bits x i)) =
      range (traceTaggedRow (w y) (p y j) (bits y j)) ↔ _
    rw [traceTaggedRow_equal_iff,printedTraceClass_successor_vertex M e x.1 y.1]
    exact (and_comm.trans (and_congr
      (printedTraceClass_neighborEquality M s x₀ w H x y (bits x i) (bits y j)).symm (hp x y i j)))
  · intro x y i j includeL
    change range (traceTaggedRow (w x) (p x i) (bits x i)) =
      range (traceTaggedRow (w y) (p y j) (bits y j))∩range (traceTaggedRoster (w x)) ↔ _
    rw [traceTaggedRow_trace_iff]
    let B := traceNeighborSet (w x) (bits x i)
    let T := traceNeighborSet (w y) (bits y j)
    have hL (l : ℕ) : w x l∈B ↔ ∃ n,bits x i n=true ∧ vertexEq D x.1 x.1 s n l :=
      exists_congr fun n=>and_congr Iff.rfl (H x x n l).symm
    have hR (l : ℕ) : w y l∈T ↔ ∃ n,bits y j n=true ∧ vertexEq D y.1 y.1 s n l :=
      exists_congr fun n=>and_congr Iff.rfl (H y y n l).symm
    change p x i=p y j ∧ B=T∩range (w x) ↔
      parentEq (fun t=>vertexEq D x.1 y.1 t.1) pa i j ∧
      ∀ l k,vertexEq D x.1 y.1 s l k →
        ((∃ n,bits x i n=true ∧ vertexEq D x.1 x.1 s n l) ↔
          (∃ n,bits y j n=true ∧ vertexEq D y.1 y.1 s n k))
    refine and_congr (hp x y i j) ?_
    constructor
    · intro h l k eq
      rw [←hL,←hR,(H x y l k).mp eq] 
      have z : w x l∈B ↔ w x l∈T := by rw [h]; exact and_iff_left (mem_range_self l)
      simpa only [(H x y l k).mp eq] using z
    · intro h
      ext v₀
      constructor
      · rintro ⟨l,hl,rfl⟩
        obtain ⟨k,hk⟩ := includeL l
        have hMem : w x l∈B := ⟨l,hl,rfl⟩
        have hR' := (hR k).mpr ((h l k hk).mp ((hL l).mp hMem))
        have hw := (H x y l k).mp hk
        exact ⟨hw.symm ▸ hR',mem_range_self _⟩
      · rintro ⟨⟨k,hk,hv⟩,⟨l,hl⟩⟩
        have hlk := (H x y l k).mpr (hl.trans hv.symm)
        have hT : w y k∈T := ⟨k,hk,rfl⟩
        have hB := (hL l).mpr ((h l k hlk).mpr ((hR k).mp hT))
        exact hl ▸ hB

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedTraceClass_readout
