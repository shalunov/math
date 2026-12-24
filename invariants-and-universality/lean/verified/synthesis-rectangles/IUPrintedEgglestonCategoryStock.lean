import IUPrintedEgglestonCategoryFusionStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def DistinctSquareCondition (K : Set Cantor) (P : Set (Cantor×Cantor)) : Prop :=
  ∀ ⦃x y : Cantor⦄, x∈K → y∈K → x≠y → (x,y)∈P

def SplittingSelfRectangle (G : Set (Cantor×Cantor)) (H : Set Cantor)
    (T : Set CantorNode) : Prop :=
  CantorSplittingTree T ∧ CantorTreeBody T⊆H ∧
    ∀ ⦃x y : Cantor⦄, x∈CantorTreeBody T → y∈H → x≠y → (x,y)∈G

theorem category_splitting_nonmeager_carriers {P : Set (Cantor×Cantor)}
    (hP : P∈residual (Cantor×Cantor)) (δP : IsGδ P) (hs : SwapInvariant P) :
    CompactRectangles.CompactCarriersNonmeagerOf
      (fun K=>CantorSplittingTree (cantorPrefixTree K) ∧ DistinctSquareCondition K P) := by
  intro B mB hB
  obtain ⟨C,oC,hEq⟩ := mB.baireMeasurableSet.residualEq_isOpen
  have nC : C.Nonempty := by
    by_contra h
    have h0 := Set.not_nonempty_iff_eq_empty.mp h
    subst C
    apply hB
    change Bᶜ∈residual Cantor
    exact (eventuallyEqSet_iff.mp hEq).mono fun x hx hBx=>hx.mp hBx
  obtain ⟨W,hW,dW,subW⟩ := eventually_residual.mp (eventuallyEqSet_iff.mp hEq)
  obtain ⟨U,oU,eU⟩ := isGδ_iff_eq_iInter_nat.mp hW
  obtain ⟨O,oO,eO⟩ := isGδ_iff_eq_iInter_nat.mp δP
  let A := W ∩ {a | {b | (a,b)∈P}∈residual Cantor}
  have hA : A∈residual Cantor :=
    inter_mem (residual_of_dense_Gδ hW dW) (Interval.eventually_comeager_sections hP)
  have aU (n : ℕ) : A⊆U n := fun a ha=>mem_iInter.mp (eU ▸ ha.1) n
  let V (n : ℕ) := ⋂ j ∈ Finset.range (n+1), O j
  have pV (n : ℕ) : P⊆V n := fun z hz =>
    mem_iInter.mpr fun j=>mem_iInter.mpr fun _=>mem_iInter.mp (eO ▸ hz) j
  obtain ⟨F,hL,hU,hV⟩ := category_anchor_fusion hA hP hs (fun _ h=>h.2)
    C oC nC U oU aU V (fun _=>isOpen_biInter_finset fun j _=>oO j) pV
  refine ⟨F.limit,F.limit_compact,?_,F.limit_prefixTree_splits hL,?_⟩
  · intro x hx
    have w (n : ℕ) := hU n (F.chooseAnchor hx n) (F.chooseAnchor_mem hx n)
      (F.mem_chooseAnchor_cylinder hx n)
    have hxW : x∈W := eU.symm ▸ mem_iInter.mpr (fun n=>(w n).1)
    exact (subW x hxW).mpr (w 0).2
  · intro x y hx hy hne
    have hdiff : ∃ j, x j≠y j := not_forall.mp (fun h => hne (funext h))
    obtain ⟨j,hj⟩ := hdiff
    rw [eO]
    refine mem_iInter.mpr fun i=>?_ 
    let n := max i (j+1)
    have hn : j<F.width n := (Nat.lt_succ_self j).trans_le ((le_max_right i _).trans (F.grows n))
    have hxy := F.chooseAnchor_ne_of_coordinate hx hy j hj hn
    have hM := hV n (F.chooseAnchor hx n) (F.chooseAnchor_mem hx n)
      (F.chooseAnchor hy n) (F.chooseAnchor_mem hy n) hxy
      (show (x,y)∈PiNat.cylinder (F.chooseAnchor hx n) (F.width n) ×ˢ
        PiNat.cylinder (F.chooseAnchor hy n) (F.width n) from
        ⟨F.mem_chooseAnchor_cylinder hx n,F.mem_chooseAnchor_cylinder hy n⟩)
    exact mem_iInter.mp (mem_iInter.mp hM i) (Finset.mem_range.mpr ((le_max_left i _).trans_lt (Nat.lt_succ_self _)))

set_option linter.style.haveILetI false in
theorem printed_splitting_self_rectangle_category {G : Set (Cantor×Cantor)}
    (hG : G∈residual (Cantor×Cantor)) :
    ∃ T : Set CantorNode, ∃ H : Set Cantor, IsGδ H ∧ Dense H ∧ SplittingSelfRectangle G H T := by
  letI : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨Q,hQG,dQ,hQ⟩ := mem_residual.mp hG
  let P : Set (Cantor×Cantor) := Q ∩ Prod.swap ⁻¹' Q
  have hδP : IsGδ P := dQ.inter (dQ.preimage continuous_swap)
  have hP : P∈residual (Cantor×Cantor) :=
    inter_mem (residual_of_dense_Gδ dQ hQ)
      ((tendsto_residual_of_isOpenMap continuous_swap
        (Homeomorph.prodComm Cantor Cantor).isOpenMap).eventually (residual_of_dense_Gδ dQ hQ))
  have hPs : SwapInvariant P := by
    intro p
    simp only [P,mem_inter_iff,mem_preimage,Prod.swap_swap,and_comm]
  let Good := fun K=>CantorSplittingTree (cantorPrefixTree K) ∧ DistinctSquareCondition K P
  have hRec : CompactRectangles.CompactRectanglePropertyOf.{0} Good :=
    (CompactRectangles.compactRectanglePropertyOf_iff_nonmeager Good).mpr
      (category_splitting_nonmeager_carriers hP hδP hPs)
  let Y := (univ : Set Cantor)
  let q : Cantor × Y → Cantor × Cantor := fun p=>(p.2.val,p.1)
  have oY : IsOpen Y := isOpen_univ
  have nY : Y.Nonempty := univ_nonempty
  letI : Nonempty Y := ⟨⟨nY.choose,nY.choose_spec⟩⟩
  letI : PolishSpace Y := oY.polishSpace
  have cq : Continuous q := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have oq : IsOpenMap q := ((oY.isOpenMap_subtype_val).prodMap IsOpenMap.id).comp
    (Homeomorph.prodComm Cantor Y).isOpenMap
  let D := q ⁻¹' P
  have dR : D∈residual (Cantor×Y) := (tendsto_residual_of_isOpenMap cq oq).eventually hP
  obtain ⟨K,cK,_,hGood,hK⟩ := hRec Cantor Y oY nY
    D (cq.measurable hδP.measurableSet) dR
  obtain ⟨B,dB,bB,hB⟩ := eventually_residual.mp hK
  let T := cantorPrefixTree K
  let H := K ∪ B
  have hbody : CantorTreeBody T=K := cantorPrefixTree_body cK.isClosed
  refine ⟨T,H,cK.isClosed.isGδ.union dB,bB.mono subset_union_right,hGood.1,?_⟩
  rw [hbody]
  refine ⟨subset_union_left,?_⟩
  intro x y hx hy hxy
  rcases hy with hy|hy
  · exact hQG (hGood.2 hx hy hxy).1
  · exact hQG (hB y hy ⟨x,mem_univ x⟩ hx).1

#print axioms category_splitting_nonmeager_carriers
#print axioms printed_splitting_self_rectangle_category

end
end InvariantsUniversality.Chapter4.Eggleston
