import IUPrintedFirstVirtualComparabilityStock

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology MeasureTheory
open VirtualBaire
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

private abbrev q₁ := JumpTree.step .real
private abbrev q₂ := q₁.step

private theorem firstName_range_iff (x y : PrintedCantorTapes) :
    q₁.small.rel x y ↔ range x=range y := by
  change ((∀ i,∃ j,x i=y j) ∧ (∀ j,∃ i,x i=y j)) ↔ _
  constructor
  · rintro ⟨h,h'⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,e⟩ := h i
      exact ⟨j,e.symm⟩
    · rintro _ ⟨j,rfl⟩
      exact h' j
  · intro h
    exact ⟨fun i=>by
      obtain ⟨j,e⟩ : x i∈range y := h ▸ mem_range_self i
      exact ⟨j,e.symm⟩,fun j=>(show y j∈range x from h.symm ▸ mem_range_self j)⟩

private theorem firstName_range_iff₂ (x y : ℕ→PrintedCantorTapes) :
    q₂.small.rel x y ↔
      (∀ i,∃ j,range (x i)=range (y j)) ∧ (∀ j,∃ i,range (x i)=range (y j)) :=
  and_congr
    (forall_congr' fun _=>exists_congr fun _=>firstName_range_iff _ _)
    (forall_congr' fun _=>exists_congr fun _=>firstName_range_iff _ _)

private theorem fullTagReal_countable {C : Set NameAlphabet} (hc : C.Countable) :
    (firstNameTagReals C).Countable := hc.preimage firstNameRealTag_injective

private theorem cantors_not_countable : ¬(univ : Set (ℕ→Bool)).Countable := by
  intro h
  obtain ⟨e,he⟩ := h.exists_eq_range univ_nonempty
  let x : ℕ→Bool := fun i=>!(e i i)
  obtain ⟨n,en⟩ : x∈range e := he ▸ mem_univ _
  exact (Bool.not_eq_self (e n n)).mp (congrFun en.symm n)

private def tagRow (w : q₁.full) : NameAlphabet := ⟨q₁,w⟩
private def tag0 : NameAlphabet := firstNameRealTag JumpTree.real.default

private theorem nameTwoLayer_support (V : q₁.full) (W : q₂.full)
    (F : NameTape→PrintedCantorTapes) (G : NameTape→ℕ→PrintedCantorTapes)
    (inc : ∀ p i,range (G p i)⊆range (F p))
    (h : ∀ᶠ p : NameTape×NameTape in residual _,
       range (F p.1)=range (q₁.name V p.2) ∧ q₂.small.rel (G p.1) (q₂.name W p.2)) :
    ∀ w∈W.1,w.1⊆V.1 := by
  intro w hw v hv
  let A : Set NameTape := {p | p 0=tagRow w}
  let B : Set NameTape := {p | p 1=firstNameRealTag v}
  have oA : IsOpen A := by
    change IsOpen ((fun p : NameTape=>p 0) ⁻¹' {tagRow w})
    exact (isOpen_discrete _).preimage (continuous_apply 0)
  have oB : IsOpen B := by
    change IsOpen ((fun p : NameTape=>p 1) ⁻¹' {firstNameRealTag v})
    exact (isOpen_discrete _).preimage (continuous_apply 1)
  have nAB : (A∩B).Nonempty := by
    refine ⟨fun i=>if i=0 then tagRow w else firstNameRealTag v,?_⟩
    refine ⟨?_,?_⟩
    · change (if (0:ℕ)=0 then tagRow w else firstNameRealTag v)=tagRow w
      exact ite_eq_left rfl
    · change (if (1:ℕ)=0 then tagRow w else firstNameRealTag v)=firstNameRealTag v
      exact ite_eq_right one_ne_zero
  obtain ⟨⟨x,y⟩,hm,hr⟩ := (dense_of_mem_residual h).inter_open_nonempty _
    (isOpen_univ.prod (oA.inter oB)) (univ_nonempty.prod nAB)
  obtain ⟨i,hi⟩ := (firstName_range_iff₂ _ _).mp hr.2 |>.2 0
  have zy : q₂.name W y 0 1=v := by
    change JumpTree.real.chooseTag (q₁.chooseTag W (y 0)) (y 1)=v
    have a : y 0=tagRow w := hm.2.1
    have b : y 1=firstNameRealTag v := hm.2.2
    rw [a,b]
    rw [show q₁.chooseTag W (tagRow w)=w from JumpTree.chooseTag_exact q₁ W hw]
    exact JumpTree.chooseTag_exact .real w hv
  have hG : v∈range (G x i) := hi.symm ▸ ⟨1,zy⟩
  obtain ⟨j,hj⟩ : v∈range (q₁.name V y) := hr.1 ▸ inc x i hG
  exact hj ▸ JumpTree.chooseTag_mem .real V (y j)

private def nameTwoLayerDefaultOp (W : q₂.full) (_ : ℕ) (l : List NameAlphabet) : NameAlphabet :=
  match l with
  | [] => tag0
  | a::_ => firstNameRealTag ((q₁.chooseTag W a).2.choose)

private structure PrintedTwoLayerView (V : q₁.full) (W : q₂.full)
    (F : PrintedCantorTapes→PrintedCantorTapes) (G : PrintedCantorTapes→ℕ→PrintedCantorTapes)
    (C : Set NameAlphabet) where
  input : PrintedCantorTapes
  names : NameTape
  inputRead : range input=firstNameTagReals C
  nameRead : range names=C
  firstRead : range (F input)=V.1∩firstNameTagReals C
  secondRead : q₂.small.rel (G input) (q₂.name W names)
  tagZero : tag0∈C
  secondary : ∀ a∈C,firstNameRealTag ((q₁.chooseTag W a).2.choose)∈C

private theorem nameTwoLayerView_row_read {V : q₁.full} {W : q₂.full}
    {F : PrintedCantorTapes→PrintedCantorTapes} {G : PrintedCantorTapes→ℕ→PrintedCantorTapes}
    {C : Set NameAlphabet} (D : PrintedTwoLayerView V W F G C) (j : ℕ) :
    range (q₂.name W D.names j)=(q₁.chooseTag W (D.names j)).1∩firstNameTagReals C :=
  firstName_range_exact _ _ _ D.nameRead D.tagZero (D.secondary _ (D.nameRead.le (mem_range_self j)))

/-- A simultaneous actual two-layer readout. The second layer ranges over
countable sets of first-layer labels. Each smaller row is the literal
restriction of an actual larger row to the smaller first roster. -/
theorem printed_firstName_actual_comparable_with_traces
    (F : PrintedCantorTapes→PrintedCantorTapes) (mF : Measurable F)
    (G : PrintedCantorTapes→ℕ→PrintedCantorTapes) (mG : Measurable G)
    (hF : ∀ x y,range (F x)=range (F y) ↔ range x=range y)
    (hG : ∀ x y,range x=range y→q₂.small.rel (G x) (G y))
    (inc : ∀ x i,range (G x i)⊆range (F x)) :
    ∃ x y,range (F x) ⊂ range (F y) ∧
      ∀ i,∃ j,range (G x i)=range (G y j)∩range (F x) := by
  let input : NameTape→PrintedCantorTapes := q₁.name firstNameAllReal
  let A := F ∘ input
  let B := G ∘ input
  have ma : Measurable A := mF.comp (JumpTree.name_measurable _ _)
  have mb : Measurable B := mG.comp (JumpTree.name_measurable _ _)
  have oneInput := (canonical_separation q₁).1 firstNameAllReal
  have sameA : NameMatch q₁ TapeWindow.whole TapeWindow.whole A A :=
    oneInput.forward (fun x _ y _ h=>(firstName_range_iff _ _).mpr
      ((hF _ _).mpr ((firstName_range_iff _ _).mp h)))
  have sameB : NameMatch q₂ TapeWindow.whole TapeWindow.whole B B :=
    oneInput.forward (fun x _ y _ h=>hG (input x) (input y) ((firstName_range_iff _ _).mp h))
  obtain ⟨V,hV,_⟩ := tree_name_pinning q₁ _ _ _ _ ma ma sameA
  obtain ⟨W,hW,_⟩ := tree_name_pinning q₂ _ _ _ _ mb mb sameB
  have h : ∀ᶠ p : NameTape×NameTape in residual _,
      range (A p.1)=range (q₁.name V p.2) ∧ q₂.small.rel (B p.1) (q₂.name W p.2) := by
    let R (x y : NameTape) := range (A x)=range (q₁.name V y) ∧ q₂.small.rel (B x) (q₂.name W y)
    have H : TapeWindow.whole.Holds TapeWindow.whole R :=
      (hV.and hW).forward (fun x _ y _ hh=>⟨(firstName_range_iff _ _).mp hh.1,hh.2⟩)
    unfold TapeWindow.Holds RectComeager at H
    rw [IsMeagre] at H
    change {p : NameTape×NameTape | R p.1 p.2}∈residual _
    convert H using 1
    ext p
    change R p.1 p.2 ↔ ¬((p.1∈univ ∧ p.2∈univ) ∧ ¬R p.1 p.2)
    simp
  have wSub := nameTwoLayer_support V W A B (fun p i=>inc (input p) i) h
  obtain ⟨U,oU,dU,ok⟩ := denseOpenTestsBelowResidual h
  have view (S : Set NameAlphabet) (cs : S.Countable) :
      ∃ C : Set NameAlphabet,C.Countable ∧ S⊆C ∧ Nonempty (PrintedTwoLayerView V W F G C) := by
    let a₁ := firstNameRealTag V.2.choose
    let a₂ := firstNameRealTag firstNameAllReal.2.choose
    obtain ⟨C,hC,hsub,close,tests⟩ := printedTape_countable_test_reflection tag0 (insert a₁ (insert a₂ S))
      ((cs.insert _).insert _) U oU dU (nameTwoLayerDefaultOp W)
    have t0 : tag0∈C := hsub (mem_insert _ _)
    have t1 : a₁∈C := hsub (mem_insert_of_mem _ (mem_insert _ _))
    have t2 : a₂∈C := hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
    obtain ⟨x,y,ex,ey,good⟩ := printedTapes_exhaust_reflected C hC ⟨tag0,t0⟩ U tests
    have hgood := ok (x,y) good
    have e := firstName_range_exact firstNameAllReal x C ex t0 t2
    change range (input x)=(univ : Set (ℕ→Bool))∩firstNameTagReals C at e
    rw [univ_inter] at e
    refine ⟨C,hC,fun s hs=>hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ hs))),
      ⟨⟨input x,y,e,ey,hgood.1.trans (firstName_range_exact V y C ey t0 t1),hgood.2,t0,?_⟩⟩⟩
    intro p hp
    exact close 0 [p] (by intro q hq; simpa only [List.mem_singleton.mp hq] using hp)
  have notSmall : ¬V.1.Countable := by
    intro small
    obtain ⟨C,hC,hsub,⟨D⟩⟩ := view (firstNameRealTag '' V.1) (small.image _)
    obtain ⟨v,hv⟩ : ∃ v,v∉firstNameTagReals C := by
      by_contra! H
      exact cantors_not_countable ((fullTagReal_countable hC).mono (fun t _=>H t))
    obtain ⟨C',_,sub',⟨D'⟩⟩ := view (insert (firstNameRealTag v) C) (hC.insert _)
    have one : V.1⊆firstNameTagReals C := fun t ht=>hsub ⟨t,ht,rfl⟩
    have two : V.1⊆firstNameTagReals C' := fun t ht=>sub' (mem_insert_of_mem _ (one ht))
    have eq : range (F D.input)=range (F D'.input) := by
      rw [D.firstRead,D'.firstRead,inter_eq_left.mpr one,inter_eq_left.mpr two]
    have ee := (hF _ _).mp eq
    rw [D.inputRead,D'.inputRead] at ee
    exact hv (ee.symm ▸ sub' (mem_insert _ _))
  obtain ⟨C,hC,_,⟨D⟩⟩ := view ∅ countable_empty
  obtain ⟨v,hv,hn⟩ : ∃ v∈V.1,v∉firstNameTagReals C := by
    by_contra! H
    exact notSmall ((fullTagReal_countable hC).mono H)
  obtain ⟨C',_,sub',⟨D'⟩⟩ := view (insert (firstNameRealTag v) C) (hC.insert _)
  have sub : C⊆C' := fun t ht=>sub' (mem_insert_of_mem _ ht)
  refine ⟨D.input,D'.input,?_,?_⟩
  · rw [D.firstRead,D'.firstRead]
    apply ssubset_iff_subset_ne.mpr
    exact ⟨fun t ht=>⟨ht.1,sub ht.2⟩,
      fun e=>hn ((e.symm ▸ (show v∈V.1∩firstNameTagReals C' from ⟨hv,sub' (mem_insert _ _)⟩)).2)⟩
  · intro i
    obtain ⟨r,hr⟩ := (firstName_range_iff₂ _ _).mp D.secondRead |>.1 i
    have ct : D.names r∈C := D.nameRead.le (mem_range_self r)
    obtain ⟨s,hs⟩ : D.names r∈range D'.names := by rw [D'.nameRead]; exact sub ct
    obtain ⟨j,hj⟩ := (firstName_range_iff₂ _ _).mp D'.secondRead |>.2 s
    have old := nameTwoLayerView_row_read D r
    have new := nameTwoLayerView_row_read D' s
    rw [hs] at new
    let w := q₁.chooseTag W (D.names r)
    refine ⟨j,?_⟩
    have A₁ : range (G D.input i)=w.1∩firstNameTagReals C := hr.trans old
    have A₂ : range (G D'.input j)=w.1∩firstNameTagReals C' := hj.trans new
    rw [A₁,A₂,D.firstRead]
    have wi : w.1⊆V.1 := wSub w (JumpTree.chooseTag_mem q₁ W (D.names r))
    ext t
    exact ⟨fun ht=>⟨⟨ht.1,sub ht.2⟩,wi ht.1,ht.2⟩,fun ht=>⟨ht.1.1,ht.2.2⟩⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_firstName_actual_comparable_with_traces
