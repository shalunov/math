import IUPrintedTapeExhaustionStock
import IUFSStrictnessVirtualBaire
import IUPrintedTheorem411Stock

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology MeasureTheory
open VirtualBaire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

abbrev FirstNameTapeValue := JumpTree.full (JumpTree.step .real)
abbrev PrintedCantorTapes := ℕ→ℕ→Bool

def firstNameRealTag (v : ℕ→Bool) : NameAlphabet := ⟨.real,v⟩

theorem firstNameRealTag_injective : Injective firstNameRealTag := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

def firstNameTagReals (C : Set NameAlphabet) : Set (ℕ→Bool) :=
  firstNameRealTag ⁻¹' C

private theorem firstNameTagReals_countable {C : Set NameAlphabet} (hC : C.Countable) :
    (firstNameTagReals C).Countable := hC.preimage firstNameRealTag_injective

private theorem firstNameTag_request_mem {C : Set NameAlphabet}
    (h₀ : firstNameRealTag JumpTree.real.default∈C) {a : NameAlphabet} (ha : a∈C) :
    firstNameRealTag (JumpTree.real.request a)∈C := by
  rcases a with ⟨q,v⟩
  change (⟨q,v⟩ : NameAlphabet)∈C at ha
  unfold JumpTree.request
  split
  next h =>
    change q=JumpTree.real at h
    subst q
    exact ha
  next => exact h₀

theorem firstName_range_exact (V : FirstNameTapeValue) (x : NameTape) (C : Set NameAlphabet)
    (e : range x=C) (h₀ : firstNameRealTag JumpTree.real.default∈C)
    (hV : firstNameRealTag V.2.choose∈C) :
    range (JumpTree.name (.step .real) V x)=V.1∩firstNameTagReals C := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨JumpTree.chooseTag_mem _ _ _,?_⟩
    change firstNameRealTag (JumpTree.real.chooseTag V (x i))∈C
    unfold JumpTree.chooseTag
    split
    · exact firstNameTag_request_mem h₀ (e ▸ mem_range_self i)
    · exact hV
  · rintro ⟨hv,hc⟩
    obtain ⟨i,hi⟩ : firstNameRealTag v∈range x := e.symm ▸ hc
    refine ⟨i,?_⟩
    change JumpTree.real.chooseTag V (x i)=v
    rw [hi]
    exact JumpTree.chooseTag_exact _ V hv

def firstNameAllReal : FirstNameTapeValue := ⟨univ,⟨JumpTree.real.default,mem_univ _⟩⟩

private theorem firstName_read_eq (x y : PrintedCantorTapes) :
    (JumpTree.step .real).small.rel x y ↔ range x=range y := by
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

private theorem firstName_total_not_countable : ¬ (univ : Set (ℕ→Bool)).Countable := by
  intro h
  obtain ⟨e,he⟩ := h.exists_eq_range univ_nonempty
  let x : ℕ→Bool := fun i=>!(e i i)
  obtain ⟨n,en⟩ : x∈range e := he ▸ mem_univ _
  exact (Bool.not_eq_self (e n n)).mp (congrFun en.symm n)

/-- A Borel classifier of equality of countable real sets into itself
has strictly nested output rosters. Ground virtual rosters are realized
by reflecting the fixed generic comparison bank to countable alphabets;
this argument uses no forcing or countable-model absoluteness premise. -/
theorem printed_firstName_actual_strictly_comparable
    (F : PrintedCantorTapes→PrintedCantorTapes) (mF : Measurable F)
    (hF : ∀ x y,range (F x)=range (F y) ↔ range x=range y) :
    ∃ x y,range (F x) ⊂ range (F y) := by
  let G : NameTape→PrintedCantorTapes := F ∘ JumpTree.name (.step .real) firstNameAllReal
  have mG : Measurable G := mF.comp (JumpTree.name_measurable _ _)
  have HH : NameMatch (.step .real) TapeWindow.whole TapeWindow.whole G G :=
    ((canonical_separation (.step .real)).1 firstNameAllReal).forward
      (fun x _ y _ h=>(firstName_read_eq _ _).mpr ((hF _ _).mpr ((firstName_read_eq _ _).mp h)))
  obtain ⟨V,hV,_⟩ := tree_name_pinning (.step .real) _ _ _ _ mG mG HH
  have hv : {p : NameTape×NameTape | range (G p.1)=range (JumpTree.name (.step .real) V p.2)}∈residual _ := by
    unfold NameMatch TapeWindow.Holds RectComeager at hV
    rw [IsMeagre] at hV
    convert hV using 1
    ext p
    change _ ↔ ¬((p.1∈univ ∧ p.2∈univ) ∧ ¬(JumpTree.step .real).small.rel (G p.1) (JumpTree.name _ V p.2))
    simp only [mem_univ, true_and,not_not]
    exact (firstName_read_eq _ _).symm
  obtain ⟨U,oU,dU,ok⟩ := denseOpenTestsBelowResidual hv
  have view (B : Set NameAlphabet) (cB : B.Countable) :
      ∃ (C : Set NameAlphabet) (x : PrintedCantorTapes),C.Countable ∧ B⊆C ∧
        range x=firstNameTagReals C ∧ range (F x)=V.1∩firstNameTagReals C := by
    let a₀ := firstNameRealTag JumpTree.real.default
    let a₁ := firstNameRealTag V.2.choose
    let a₂ := firstNameRealTag firstNameAllReal.2.choose
    obtain ⟨C,hC,sub,_,tests⟩ := printedTape_countable_test_reflection a₀ (insert a₁ (insert a₂ B))
      ((cB.insert _).insert _) U oU dU (fun _ _=>a₀)
    have d₀ : a₀∈C := sub (mem_insert _ _)
    have d₁ : a₁∈C := sub (mem_insert_of_mem _ (mem_insert _ _))
    obtain ⟨p,q,hp,hq,pass⟩ := printedTapes_exhaust_reflected C hC ⟨a₀,d₀⟩ U tests
    let x := JumpTree.name (.step .real) firstNameAllReal p
    have hD : a₂∈C := sub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
    have i := firstName_range_exact firstNameAllReal p C hp d₀ hD
    change range x=(univ : Set (ℕ→Bool)) ∩ firstNameTagReals C at i
    have v := firstName_range_exact V q C hq d₀ d₁
    have hMatch := ok (p,q) pass
    change range (F x)=range (JumpTree.name (.step .real) V q) at hMatch
    exact ⟨C,x,hC,fun a ha=>sub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ ha))),
      by rw [univ_inter] at i; exact i,hMatch.trans v⟩
  have notSmall : ¬V.1.Countable := by
    intro small
    obtain ⟨C,x,hC,hsub,hx,hFx⟩ := view (firstNameRealTag '' V.1) (small.image _)
    obtain ⟨v,hv⟩ : ∃ v,v∉firstNameTagReals C := by
      by_contra! h
      apply firstName_total_not_countable
      exact (firstNameTagReals_countable hC).mono (fun v _=>h v)
    obtain ⟨C',y,hC',sub',hy,hFy⟩ := view (insert (firstNameRealTag v) C) (hC.insert _)
    have rC : V.1⊆firstNameTagReals C := fun t ht=>hsub ⟨t,ht,rfl⟩
    have rC' : V.1⊆firstNameTagReals C' := fun t ht=>sub' (mem_insert_of_mem _ (rC ht))
    have e : range (F x)=range (F y) := by rw [hFx,hFy,inter_eq_left.mpr rC,inter_eq_left.mpr rC']
    have ee := (hF x y).mp e
    rw [hx,hy] at ee
    exact hv (ee.symm ▸ sub' (mem_insert _ _))
  obtain ⟨C,x,hC,_,hx,hFx⟩ := view ∅ countable_empty
  obtain ⟨v,hv,hn⟩ : ∃ v∈V.1,v∉firstNameTagReals C := by
    by_contra! h
    exact notSmall ((firstNameTagReals_countable hC).mono h)
  obtain ⟨C',y,_,sub',hy,hFy⟩ := view (insert (firstNameRealTag v) C) (hC.insert _)
  refine ⟨x,y,?_⟩
  rw [hFx,hFy]
  apply ssubset_iff_subset_ne.mpr
  exact ⟨fun t ht=>⟨ht.1,sub' (mem_insert_of_mem _ ht.2)⟩,
    fun e=>hn ((e.symm ▸ (show v∈V.1∩firstNameTagReals C' from ⟨hv,sub' (mem_insert _ _)⟩)).2)⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_firstName_actual_strictly_comparable
