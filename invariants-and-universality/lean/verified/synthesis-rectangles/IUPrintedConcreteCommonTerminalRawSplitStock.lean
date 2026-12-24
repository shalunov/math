import IUPrintedConcreteNormalizedOrdinaryStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem printedActualCorpus_paired_common_terminal_bottom_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0) (hb : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S))
    (part : ℕ) (O : Set PrintedCantor)
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O)
    (F : Bool→Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    let z := fun b : Bool=>if b then y else x
    ∃ i : Bool→ℕ, (∀ b,i b∉F b) ∧ vertexEq D (C x) (C y) r (i false) (i true) ∧
      (∀ b,Eq.mp (congrArg Shape.Entry hb) (C (z b) r (i b))∈O) ∧
      (∀ b,(printedWordBodyRoster D L hc (E.read r) Unit (z b) (i b)).2.2≠[]) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let bdy := fun b=>printedWordBodyRoster D L hc (E.read r) Unit (z b)
  let M (b : Bool) := ((F b).image (fun i=>(bdy b i).2.1)).sup id
  let W (b : Bool) := printedCanonicalTestNumbers D L hc E (z b) [.dummy r]
  have hSpec (b : Bool) := printedCanonicalTestNumbers_spec D L hc E (z b) [PrintedAlphabetName.dummy r]
  have hW (b : Bool) := (hSpec b).1
  have hD : AlphabetNameEq D x y (.dummy r) (.dummy r) := by
    simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq]
  have hPair : List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) (W false) (W true) := by
    refine List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp ?_)
    exact printedForall₂_alphabet_rebase_words D L hc (List.Forall₂.cons hD .nil)
      (hSpec false).2 (hSpec true).2
  have hLen : 1≤(W false).length := by simp [W,printedCanonicalTestNumbers]
  obtain ⟨m,hm,hM,_⟩ := hA part [] (max (M false) (M true)+1) (by simp [PrintedTrialLegal])
  have hWLen (b : Bool) : (W b).length=(W false).length := by
    cases b
    · rfl
    · exact hPair.length_eq.symm
  have hN (b : Bool) : M b<m := by
    have h : M b≤max (M false) (M true) := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega
  have hex (b : Bool) := printedConcrete_wordBody_at_register S hc E r (z b) Unit () (W b)
    m (F b) (hW b) (hN b)
  choose i hFresh hI₀ using hex
  have hI (b : Bool) : bdy b (i b)=((),m,W b) := hI₀ b
  have hp' : List.Forall₂ (AlphabetNameEq D x y) ((W false).map (E.read r)) ((W true).map (E.read r)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr hPair)
  have hEq : vertexEq D (C x) (C y) r (i false) (i true) := by
    apply (vertexEq_shapeCast D _ _ r _ hb _ _).mpr
    change Eq.mp (congrArg Shape.Entry hb) (C x r (i false))=
      Eq.mp (congrArg Shape.Entry hb) (C y r (i true))
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb x _,
      printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb y _]
    unfold printedCorpusBottom
    apply (printedBottomBodyReal_complete S E Q r hr hb x y _ _).mpr
    change (bdy false (i false)).2.1=(bdy true (i true)).2.1 ∧ List.Forall₂ (AlphabetNameEq D x y)
      ((bdy false (i false)).2.2.map (E.read r)) ((bdy true (i true)).2.2.map (E.read r))
    rw [hI false,hI true]
    exact ⟨rfl,hp'⟩
  refine ⟨i,hFresh,hEq,?_,?_⟩
  · intro b
    change Eq.mp (congrArg Shape.Entry hb) (C (z b) r (i b))∈O
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb (z b) _]
    change printedBottomBodyReal S E Q r hr hb (z b) (bdy b (i b))∈O
    rw [hI b]
    exact hO m hm _ _
  · intro b
    change (bdy b (i b)).2.2≠[]
    rw [hI b]
    intro hh
    have eq : (W b).length=0 := by change W b=[] at hh; simp [hh]
    rw [hWLen b] at eq
    change 1≤(W false).length at hLen
    omega

private theorem concrete_terminal_limit_old_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a)
    (w : List ℕ) (n : Fin w.length) :
    renderedFinitePrefixNode w n (S.words r)=
      prefixRead n.1 (S.words r n.1) (fun j=>w[j]?.getD 0) := by
  unfold renderedFinitePrefixNode prefixRead
  apply congrArg (S.words r n.1)
  funext j
  exact (by simp [List.getElem?_eq_getElem (j.2.trans_le (Nat.succ_le_of_lt n.2))])


theorem printedActualCorpus_paired_common_terminal_limit_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hT : ∀ r ℓ (R S : PrintedRestrictionCode), R≠S →
      ∃ n, A (printedLookupKey tag r (n::ℓ) R)≠A (printedLookupKey tag r (n::ℓ) S))
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (old : Bool→List ℕ) (hLen : (old false).length=(old true).length)
    (hAgree : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
      ∀ n (h₀ : n<(old false).length) (h₁ : n<(old true).length),
        vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
          (renderedFinitePrefixNode (old false) ⟨n,h₀⟩ (S.words r))
          (renderedFinitePrefixNode (old true) ⟨n,h₁⟩ (S.words r)))
    (part : ℕ) (F : Bool→Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    let z := fun b : Bool=>if b then y else x
    ∃ i : Bool→ℕ, (∀ b,i b∉F b) ∧ vertexEq D (C x) (C y) r (i false) (i true) ∧
      (∀ b n (hn : n<(old b).length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C (z b) r (i b)) : ℕ→ℕ) n=(old b)[n]'hn) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let bdy := fun b=>printedWordBodyRoster D L hc (E.read r) (List ℕ) (z b)
  let M (b : Bool) := ((F b).image (fun i=>(bdy b i).2.1)).sup id
  have hRead (q : Rank a) (hq : q.1<r.1) :=
    (printedCorpusRankInterface_of_trials S hc tag E Q T hT q x y (fun j hj=>hP j (hj.trans hq))).readback
  let W (_b : Bool) : List ℕ := []
  have hPair : List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) (W false) (W true) := .nil
  have hW (b : Bool) : ∀ j∈W b, firstAlphabetOccurrence D L hc (E.read r) (z b) j=j := by simp [W]
  obtain ⟨m,_,hM,_⟩ := hA part [] (max (M false) (M true)+1) (by simp [PrintedTrialLegal])
  have hN (b : Bool) : M b<m := by
    have h : M b≤max (M false) (M true) := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega
  have hex (b : Bool) := printedConcrete_wordBody_at_register S hc E r (z b) (List ℕ) (old b) (W b)
    m (F b) (hW b) (hN b)
  choose i hFresh hI₀ using hex
  have hI (b : Bool) : bdy b (i b)=(old b,m,W b) := hI₀ b
  have hEq : vertexEq D (C x) (C y) r (i false) (i true) := by
    have hPrior := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT r.1 x y).mpr hP
    apply printedConcreteMasterCorpus_limit_reverse S hc tag E Q T r hr x y _ _
      (printedMasterCorpus_limit_earlier_reverse S hc tag E Q T r hr x y hP hPrior hRead)
    change (bdy false (i false)).1.length=(bdy true (i true)).1.length ∧
      (bdy false (i false)).2.1=(bdy true (i true)).2.1 ∧
      List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j))
        (bdy false (i false)).2.2 (bdy true (i true)).2.2 ∧
      ∀ (n : ℕ) (h₀ : n<(bdy false (i false)).1.length) (h₁ : n<(bdy true (i true)).1.length),
        vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) (fun l=>(bdy false (i false)).1[l]?.getD 0))
          (prefixRead n (S.words r n) (fun l=>(bdy true (i true)).1[l]?.getD 0))
    rw [hI false,hI true]
    refine ⟨hLen,rfl,hPair,?_⟩
    intro n h₀ h₁
    exact (concrete_terminal_limit_old_read S r (old false) ⟨n,h₀⟩) ▸
      ((concrete_terminal_limit_old_read S r (old true) ⟨n,h₁⟩) ▸ hAgree n h₀ h₁)
  refine ⟨i,hFresh,hEq,?_⟩
  · intro b n hn
    change (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C (z b) r (i b)) : ℕ→ℕ) n=_
    rw [printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr (z b) _]
    have hz : ∀ hn : n<(bdy b (i b)).1.length,
        printedDirectCorpusLimitPath S hc tag E r hr (z b) (i b) n=(bdy b (i b)).1[n]'hn :=
      fun hnt=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr (z b) (i b) n hnt
    rw [hI b] at hz
    exact hz hn

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_terminal_bottom_donor
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_terminal_limit_donor
