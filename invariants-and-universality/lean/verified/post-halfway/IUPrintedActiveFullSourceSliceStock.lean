import IUChapter4HeadlineFiberTests

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- Equality of source values entails equality of all rosters of the
actual anchored completion, including past the end of the source code. -/
theorem anchoredDiagrams_global_equivalence {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀)
    {x y : (FS L source).carrier} (hFS : (FS L source).rel x y) :
    Prefix D a (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) := by
  have forth (x y : (FS L source).carrier) (hFS : (FS L source).rel x y) :
      ∀ (r : Rank a) i,∃ j,
        vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j := by
    let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
    intro r
    induction r using wf.induction with
    | h r ih =>
      intro i
      rcases lt_or_ge r.1 γ with hlt | hge
      · exact ⟨i,(anchoredVertex_old L D At F x₀ G x y r hlt i i).mpr
          ((readsFullVertex L hc D r).equivalence.refl (x₀,i))⟩
      · have hn := (anchoredVertexNormalForm L D At F hc x₀ G x y r hge).1
        obtain ⟨t,ht⟩ := (symbolRoster_eq_bankRoster.mpr (bankRosterOfFS (r:=r.1-γ) hFS)).1
          (symbolEquiv.symm (At.slot r i))
        cases E : parentSpec (D.shape r) with
        | none =>
          refine ⟨At.canon r (symbolEquiv t), (hn _ _).2 ⟨?_,?_⟩⟩
          · rw [At.readCanon,Equiv.symm_apply_apply]
            exact ht
          · unfold ParentAgreement
            rw [At.canonicalParent,E]
            unfold parentRef
            rw [E]
            trivial
        | some p =>
          obtain ⟨j₀,hj₀⟩ := ih p.rank.1 p.rank.2 (p.parent i)
          obtain ⟨j,hj,hp⟩ := At.under r p E j₀ (symbolEquiv t)
          refine ⟨j,(hn _ _).2 ⟨?_,?_⟩⟩
          · rw [hj,Equiv.symm_apply_apply]
            exact ht
          · unfold ParentAgreement
            rw [hp]
            unfold parentRef
            rw [E]
            exact ⟨rfl,hj₀⟩
  intro r _
  refine ⟨forth x y hFS r,fun j=>?_⟩
  obtain ⟨i,hi⟩ := forth y x ((FS L source).equiv.symm hFS) r j
  change VertexComparison D id r (anchoredDiagrams L D At F x₀ G y,j)
    (anchoredDiagrams L D At F x₀ G x,i) at hi
  exact ⟨i,(readsFullVertex L hc D r).equivalence.symm hi⟩

theorem anchoredDiagrams_successor_good {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x : (FS L source).carrier) :
    goodAnchoring D (γ+1) (anchoredDiagrams L D At F x₀ G x) := by
  intro r hr
  let s : Rank a := ⟨γ,(lt_add_one γ).trans_eq hr.symm |>.trans r.2⟩
  cases E : D.shape r with
  | base hz => exact (not_lt_zero ((lt_add_one γ).trans_eq (hr.symm.trans hz))).elim
  | limit hL _ _ =>
    have bad := hL.succ_lt ((lt_add_one γ).trans_eq hr.symm)
    rw [Order.succ_eq_add_one,←hr] at bad
    exact (lt_irrefl _ bad).elim
  | successor p hp _ =>
    have hps : p.1=s := by
      apply Subtype.ext
      apply Order.succ_injective
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,hp,hr]
    let pick (i : ℕ) := At.canon s (symbolEquiv (marker i))
    refine ⟨pick,fun i j=>?_⟩
    have h := (anchoredVertexNormalForm L D At F hc x₀ G x x s le_rfl).2 (marker i) (marker j)
    rw [hps]
    refine h.trans ?_
    constructor
    · intro H
      have H' := tagEquiv.injective H.1
      exact Sum.inl.inj H'
    · rintro rfl
      exact ⟨rfl,(FS L (s.1-γ)).equiv.refl _⟩

theorem printedActiveLiteralFullSourceSlice {b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (hc : Countable (Rank b))
    (s : Ordinal.{u}) (hs : s<b) :
    ∃ p : (ℕ→ℕ→Bool)→ActualDiagram M,Measurable p ∧
      (∀ x y,ActualPrefix M s (p x) (p y)) ∧
      (∀ x y,range x=range y ↔ ActualPrefix M (s+1) (p x) (p y)) ∧
      (∀ x y,range x=range y ↔ ActualPrefix M b (p x) (p y)) ∧
      (∀ x,goodAnchoring (printedDiagramSpec M.schedule) (s+1) (p x)) := by
  let D := printedDiagramSpec M.schedule
  let L := shiftedLadders M.L b s hc
  let F := printedTailLayout M.L hc M.schedule (γ:=s)
  let A := (printedDiagramAddressData M.schedule).atlas
  let x₀ := globallyDistinctDiagram D
  have H : goodAnchoring D s x₀ :=
    goodAnchoring_of_distinctRawPrefix M.L hc D x₀ (fun r _=>distinctEntry_injective (D.shape r))
  have e : FS L 1=Jump Cantor := by rw [←zero_add (1 : Ordinal.{u}),fs_add_one,fs_zero]
  let T (x : ℕ→ℕ→Bool) := transportCode e.symm x
  let p (x : ℕ→ℕ→Bool) : ActualDiagram M := anchoredDiagrams L D A F x₀ H (T x)
  have mp' : Measurable p :=
    (anchoredDiagrams_measurable L D A F x₀ H).comp (transportCode_measurable e.symm)
  have hF (x y : ℕ→ℕ→Bool) : (FS L 1).rel (T x) (T y) ↔ range x=range y := by
    apply (transportCode_eq e.symm x y).trans
    change ((∀ i,∃ j,x i=y j) ∧ (∀ j,∃ i,x i=y j)) ↔ _
    constructor
    · rintro ⟨hx,hy⟩
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨i,rfl⟩
        obtain ⟨j,he⟩ := hx i
        exact ⟨j,he.symm⟩
      · rintro _ ⟨j,rfl⟩
        exact hy j
    · intro h
      exact ⟨fun i=>by
        obtain ⟨j,e₀⟩ : x i∈range y := h ▸ mem_range_self i
        exact ⟨j,e₀.symm⟩,fun j=>(show y j∈range x from h.symm ▸ mem_range_self j)⟩
  have hsb : s+1≤b := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt hs
  have step (x y : ℕ→ℕ→Bool) :
      range x=range y ↔ ActualPrefix M (s+1) (p x) (p y) := by
    have h₀ : (s+1)-s≤(1:Ordinal) := by rw [Ordinal.add_sub_cancel]
    have h := anchoredPreservesCut L D A F hc x₀ H (lt_add_one s).le hsb h₀ (T x) (T y)
    rw [Ordinal.add_sub_cancel,bankPrefix_top zero_lt_one] at h
    exact (hF x y).symm.trans h
  have base (x y : ℕ→ℕ→Bool) : ActualPrefix M s (p x) (p y) := by
    have eh := prefixEquivalence M.L hc D s
    exact eh.trans (anchoredDiagrams_prefix L D A F hc x₀ H (T x))
      (eh.symm (anchoredDiagrams_prefix L D A F hc x₀ H (T y)))
  refine ⟨p,mp',base,step,fun x y=>⟨fun h=>anchoredDiagrams_global_equivalence L D A F hc x₀ H
    ((hF x y).mpr h),fun h=>(step x y).mpr ((actualPrefixChain M).decreasing hsb le_rfl h)⟩,?_⟩
  exact fun x=>anchoredDiagrams_successor_good L D A F hc x₀ H (T x)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedActiveLiteralFullSourceSlice
