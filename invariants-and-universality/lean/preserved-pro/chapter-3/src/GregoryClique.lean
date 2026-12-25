import IUGregoryActualPrintedFirstJumpLiteralScope

namespace InvariantsUniversality.GregoryFragment.Clique
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open scoped Classical

universe u v
variable {Y : Type u} {Z : Type v} [MeasurableSpace Z]

/-- A countable roster of possible words is itself realized by a ground read.
To prove countability it suffices to realize each pair, including repeated
words, on some ground point. The ground point used for a pair may vary. -/
private theorem pin_of_pairwise_realization
    (E : Setoid Z) (a : Z → ValueList) (ma : Measurable a)
    (red : ∀ z w, E.r z w ↔ range (a z) = range (a w))
    (small : ∀ S : Set Cantor,
      (∀ r ∈ S, ∀ s ∈ S, ∃ z, r ∈ range (a z) ∧ s ∈ range (a z)) → S.Countable) :
    PrintedFirstJumpGroundPinned E := by
  intro C B Q _ _ _ P V _ coherent
  obtain ⟨L,read⟩ := exists_BorelReadBank (ma.comp C.backBorel)
  let W := L.onName V
  let X := totalRoster W
  have same : enumerationBooleanValue (pairedName P W W) pairedRangeTest = ⊤ := by
    apply force_pair_same_roster P V V L L
    have eq : {z | range (L.read (evenRead z)) = range (L.read (oddRead z))} =
        {z | E.r (C.back (evenRead z)) (C.back (oddRead z))} := by
      rw [read]
      exact Set.ext fun _ => (red _ _).symm
    rw [eq]
    exact coherent
  have cov : P.Covers X X := pairedRangeTest_covers P W W same
  have localWords (i : ℕ) : (⊤ : B) ≤ ⨆ r : X.possible, X.word i r.val :=
    P.row_locally_in_ground_support X X cov i
  have allWords (r) (hr : r ∈ X.possible) : X.hasWord r = ⊤ :=
    P.word_possible_forces_other X X cov hr
  let J := ↥(insert ({⊤} : Set B) (L.covers V))
  let _ : Countable J := ((L.covers_countable V).insert _).to_subtype
  let _ : Nonempty J := ⟨⟨{⊤},mem_insert _ _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let U (i : ℕ) := (e i).val
  have hU (i : ℕ) : sSup (U i) = ⊤ := by
    change sSup (e i).val = ⊤
    rcases mem_insert_iff.mp (e i).2 with h | h
    · rw [h,sSup_singleton]
    · exact L.covers_top V h
  have between (S : Set Cantor) (hS : S.Countable) (sub : S ⊆ X.possible) :
      ∃ z, S ⊆ range (a z) ∧ range (a z) ⊆ X.possible := by
    obtain ⟨R,lo,hi,hR⟩ := X.exists_read_between S hS sub localWords allWords U hU
    have respects : R.respects (L.covers V) := by
      intro T hT
      obtain ⟨i,hi⟩ := he ⟨T,mem_insert_of_mem _ hT⟩
      have eq : U i = T := congrArg Subtype.val hi
      exact eq ▸ hR i
    let z := C.back (booleanReadEnumeration R V)
    have exactRead : X.readRange R = range (a z) := by
      change (totalRoster W).readRange R = _
      rw [totalRoster_readRange,L.read_of_respects V R respects,read]
      rfl
    rw [exactRead] at lo hi
    exact ⟨z,lo,hi⟩
  have count : X.possible.Countable := by
    apply small
    intro r hr s hs
    obtain ⟨z,hz,_⟩ := between {r,s} ((countable_singleton s).insert r)
      (insert_subset hr (singleton_subset_iff.mpr hs))
    exact ⟨z,hz (mem_insert _ _),hz (mem_insert_of_mem _ (mem_singleton _))⟩
  obtain ⟨z,lo,hi⟩ := between X.possible count Subset.rfl
  have eq : range (a z) = X.possible := Subset.antisymm hi lo
  let S : Set ValueList := {q | range q = range (a z)}
  have test : ∀ q, (groundRangeTest (a z)).eval q ↔ q ∈ S := groundRangeTest_read (a z)
  have mS : MeasurableSet S := by
    have e : S = {q | (groundRangeTest (a z)).eval q} := Set.ext fun q => (test q).symm
    rw [e]
    exact (groundRangeTest (a z)).eval_borel
  have pin : ForcesBorel W S := (forcesBorel_code_value _ test).mpr
    (groundRangeTest_value_top W (a z) localWords allWords eq)
  refine ⟨z,mem_univ _,?_⟩
  have target : {q | E.r (C.back q) z} = L.read ⁻¹' S := by
    rw [read]
    exact Set.ext fun q => red _ _
  rw [target]
  exact (L.forces_iff V mS).mp pin

/-- All enumerations of infinite cliques, with repetitions allowed. -/
def enumerations (G : Y → Y → Prop) : Set (ℕ → Y) :=
  {x | (range x).Infinite ∧ (range x).Pairwise G}

/-- Enumerations listing each vertex exactly once. Injectivity ensures infinitude. -/
def injectiveEnumerations (G : Y → Y → Prop) : Set (ℕ → Y) :=
  {x | Injective x ∧ (range x).Pairwise G}

/-- The equivalence on the original sequences is equality of their sets of vertices. -/
def rangeEquivalence (D : Set (ℕ → Y)) : Setoid D where
  r x y := range x.val = range y.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

private theorem infinite_iff_fresh (x : ℕ → Y) :
    (range x).Infinite ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ k : Fin n, x m ≠ x k.val := by
  constructor
  · intro inf n
    by_contra! bad
    apply inf
    apply (finite_range (fun k : Fin n => x k.val)).subset
    rintro _ ⟨m,rfl⟩
    obtain ⟨k,hk⟩ := bad m
    exact ⟨k,hk.symm⟩
  · intro fresh fin
    let _ : Finite (range x) := fin.to_subtype
    have hit (y : range x) : ∃ k, x k = y.val := y.property
    choose index eq using hit
    obtain ⟨n,hn⟩ := (finite_range index).bddAbove
    obtain ⟨m,hm⟩ := fresh (n+1)
    let y : range x := ⟨x m,mem_range_self m⟩
    exact hm ⟨index y,Nat.lt_succ_of_le (hn (mem_range_self y))⟩ (eq y).symm

variable [MeasurableSpace Y] [StandardBorelSpace Y]

theorem infinite_range_borel : MeasurableSet {x : ℕ → Y | (range x).Infinite} := by
  have e : {x : ℕ → Y | (range x).Infinite} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : Fin n, {x : ℕ → Y | x m ≠ x k.val} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion,infinite_iff_fresh]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun k =>
      (measurableSet_eq_fun (measurable_pi_apply m) (measurable_pi_apply k.val)).compl

theorem clique_range_borel (G : Y → Y → Prop)
    (mG : MeasurableSet {p : Y × Y | G p.1 p.2}) :
    MeasurableSet {x : ℕ → Y | (range x).Pairwise G} := by
  have e : {x : ℕ → Y | (range x).Pairwise G} =
      ⋂ i : ℕ, ⋂ j : ℕ, {x : ℕ → Y | x i = x j ∨ G (x i) (x j)} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro pw i j
      exact or_iff_not_imp_left.mpr (pw (mem_range_self i) (mem_range_self j))
    · rintro h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact (h i j).resolve_left ne
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have m : Measurable (fun x : ℕ → Y => (x i,x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).union
    (mG.preimage m)

theorem enumerations_borel (G : Y → Y → Prop)
    (mG : MeasurableSet {p : Y × Y | G p.1 p.2}) : MeasurableSet (enumerations G) :=
  infinite_range_borel.inter (clique_range_borel G mG)

theorem injectiveEnumerations_borel (G : Y → Y → Prop)
    (mG : MeasurableSet {p : Y × Y | G p.1 p.2}) :
    MeasurableSet (injectiveEnumerations G) := by
  have inj : MeasurableSet {q : ℕ → Y | Injective q} := by
    have e : {q : ℕ → Y | Injective q} =
        ⋂ i : ℕ, ⋂ j : ℕ, {x : ℕ → Y | x i ≠ x j ∨ i = j} := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,Injective]
      exact ⟨fun h i j => or_iff_not_imp_left.mpr (fun hn => h (not_not.mp hn)),
        fun h i j he => (h i j).resolve_left (fun ne => ne he)⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
        (MeasurableSet.const (i = j))
  exact inj.inter (clique_range_borel G mG)

/-- Encode the vertices injectively to use the printed first-jump theorem.
Every pair of possible words is realized on a single original clique.
Their inverse images therefore form a clique in the original graph. -/
theorem pin_and_reduction_on_cliques (G : Y → Y → Prop)
    (small : ∀ s : Set Y, s.Pairwise G → s.Countable)
    (D : Set (ℕ → Y)) (cliques : ∀ x ∈ D, (range x).Pairwise G) :
    MeasurableSet {p : D × D | (rangeEquivalence D).r p.1 p.2} ∧
    PrintedInjectiveFirstJumpReduction (rangeEquivalence D) ∧
    PrintedFirstJumpGroundPinned (rangeEquivalence D) := by
  obtain ⟨f,mf,hf⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let a (x : D) : ValueList := f ∘ x.val
  have ma : Measurable a := measurable_pi_iff.mpr fun i =>
    mf.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  have red (z w : D) : (rangeEquivalence D).r z w ↔ range (a z) = range (a w) := by
    change range z.val = range w.val ↔ range (f ∘ z.val) = range (f ∘ w.val)
    rw [range_comp,range_comp]
    exact hf.image_injective.eq_iff.symm
  refine ⟨?_,⟨firstJumpEncode ∘ a,firstJumpEncode_measurable.comp ma,?_⟩,?_⟩
  · have e : {p : D × D | (rangeEquivalence D).r p.1 p.2} =
        (fun p : D × D => (a p.1,a p.2)) ⁻¹' {p : ValueList × ValueList | rawRangeSetoid.r p.1 p.2} :=
      Set.ext fun p => red p.1 p.2
    rw [e]
    exact measurable_rawRangeSetoid.preimage ((ma.comp measurable_fst).prodMk (ma.comp measurable_snd))
  · intro z w
    exact (red z w).trans (firstJumpEncode_exact (a z) (a w)).symm
  · apply pin_of_pairwise_realization _ a ma red
    intro S occurs
    have clique : (f ⁻¹' S).Pairwise G := by
      intro x hx y hy ne
      obtain ⟨z,⟨i,hi⟩,⟨j,hj⟩⟩ := occurs (f x) hx (f y) hy
      exact cliques z.val z.property ⟨i,hf hi⟩ ⟨j,hf hj⟩ ne
    apply ((small _ clique).image f).mono
    intro r hr
    obtain ⟨z,⟨i,hi⟩,_⟩ := occurs r hr r hr
    refine ⟨z.val i,?_,hi⟩
    change a z i ∈ S
    rw [hi]
    exact hr

private theorem arrow_on_cliques (G : Y → Y → Prop)
    (small : ∀ s : Set Y, s.Pairwise G → s.Countable)
    (D : Set (ℕ → Y)) (mD : MeasurableSet D) (cliques : ∀ x ∈ D, (range x).Pairwise G) :
    BorelHostArrow injectiveFirstJumpSetoid (rangeEquivalence D) := by
  let _ : StandardBorelSpace D := mD.standardBorel
  obtain ⟨mE,h⟩ := pin_and_reduction_on_cliques G small D cliques
  exact (printed_firstJump_equivalences_actual (rangeEquivalence D) mE).1.mpr h

/-- Corollary 3.4.3 (ar:clique), on the full space of infinite-clique
enumerations. In particular Y can be the reals or Cantor space. -/
theorem ar_clique (G : Y → Y → Prop)
    (mG : MeasurableSet {p : Y × Y | G p.1 p.2})
    (small : ∀ s : Set Y, s.Pairwise G → s.Countable) :
    BorelHostArrow injectiveFirstJumpSetoid (rangeEquivalence (enumerations G)) :=
  arrow_on_cliques G small _ (enumerations_borel G mG) (fun _ hx => hx.2)

/-- The injective presentation of the same clique relation. -/
theorem ar_clique_injective (G : Y → Y → Prop)
    (mG : MeasurableSet {p : Y × Y | G p.1 p.2})
    (small : ∀ s : Set Y, s.Pairwise G → s.Countable) :
    BorelHostArrow injectiveFirstJumpSetoid (rangeEquivalence (injectiveEnumerations G)) :=
  arrow_on_cliques G small _ (injectiveEnumerations_borel G mG) (fun _ hx => hx.2)

/-- The printed corollary specialized to a Borel graph on the reals. -/
theorem ar_clique_reals (G : ℝ → ℝ → Prop)
    (mG : MeasurableSet {p : ℝ × ℝ | G p.1 p.2})
    (small : ∀ s : Set ℝ, s.Pairwise G → s.Countable) :
    BorelHostArrow injectiveFirstJumpSetoid (rangeEquivalence (enumerations G)) :=
  ar_clique G mG small

end InvariantsUniversality.GregoryFragment.Clique

#print axioms InvariantsUniversality.GregoryFragment.Clique.pin_and_reduction_on_cliques
#print axioms InvariantsUniversality.GregoryFragment.Clique.ar_clique
#print axioms InvariantsUniversality.GregoryFragment.Clique.ar_clique_injective
#print axioms InvariantsUniversality.GregoryFragment.Clique.ar_clique_reals
