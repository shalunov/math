import IU1853SectionMatrices

open Set Function Filter
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Read each stage's colouring through representatives in its own
covering matrix. A limiting colour on a product of cones is realized
simultaneously on a submatrix of a single sufficiently late stage. -/
theorem sampled_compactness {ι : Type} [Finite ι] {a : ℕ → ℕ} (ha : StrictMono a)
    (M : ℕ → ι → Set BinNode) (hM : ∀ j, Covers a j (M j))
    (c : ℕ → (ι → BinNode) → Bool) :
    ∃ f : (ι → BinNode) → Bool, ∀ (r : ι → BinNode) (d : ℕ) (b : Bool),
      DominatingMatrix f r (a d) b → ∃ j ≥ max d 2, ∃ N : ι → Set BinNode,
        (∀ i, N i ⊆ M j i) ∧ CoversAbove a d r N ∧ ∀ z, InProduct N z → c j z = b := by
  classical
  have hrep (j : ℕ) (i : ι) (x : BinNode) :
      ∃ z ∈ M j i, x.length ≤ a j → x <+: z := by
    by_cases h : x.length ≤ a j
    · obtain ⟨z,hz,hp⟩ := hM j i _ (padLevel_length h)
      exact ⟨z,hz,fun _ => (padLevel_prefix _ _).trans hp⟩
    · obtain ⟨z,hz,_⟩ := hM j i (List.replicate (a j) false) (List.length_replicate ..)
      exact ⟨z,hz,fun h' => (h h').elim⟩
  choose rep hmem hext using hrep
  let g (j : ℕ) (x : ι → BinNode) := c j (fun i => rep j i (x i))
  obtain ⟨f,l,hl,hf⟩ := CompactSpace.tendsto_subseq g
  refine ⟨f,?_⟩
  rintro r d b ⟨X,hd,hc⟩
  let A (i : ι) := {y : Front (a d) // r i <+: y.val}
  have hcone (i : ι) (y : A i) : ∃ x ∈ X i, y.val.val <+: x :=
    hd i y.val.val y.val.property y.property
  choose p hp hpre using hcone
  have lengths : ∀ᶠ t in atTop, ∀ i, ∀ y : A i, (p i y).length ≤ a (l t) := by
    refine eventually_all.2 fun i => eventually_all.2 fun y => ?_
    exact (eventually_ge_atTop (p i y).length).mono fun t ht =>
      (ht.trans (hl.id_le t)).trans (ha.id_le _)
  have stable (x : ι → BinNode) : ∀ᶠ t in atTop, g (l t) x = f x :=
    (tendsto_pi_nhds.1 hf x).eventually_mem
      ((isOpen_discrete {f x}).mem_nhds (mem_singleton (f x)))
  have colours : ∀ᶠ t in atTop, ∀ y : ∀ i, A i,
      g (l t) (fun i => p i (y i)) = b := by
    refine eventually_all.2 fun y => ?_
    exact (stable (fun i => p i (y i))).mono fun _ ht =>
      ht.trans (hc _ (fun i => hp i (y i)))
  obtain ⟨t,ht,hLen,hCol⟩ :=
    ((eventually_ge_atTop (max d 2)).and (lengths.and colours)).exists
  let N (i : ι) := range (fun y : A i => rep (l t) i (p i y))
  refine ⟨l t,ht.trans (hl.id_le t),N,?_,?_,?_⟩
  · rintro i _ ⟨y,rfl⟩
    exact hmem _ _ _
  · intro i u hu hr
    let y : A i := ⟨⟨u,hu⟩,hr⟩
    exact ⟨_,mem_range_self y,(hpre i y).trans (hext _ _ _ (hLen i y))⟩
  · intro z hz
    have hread (i : ι) : ∃ y : A i, rep (l t) i (p i y) = z i := hz i
    choose y hy using hread
    rw [← funext hy]
    exact hCol y

#print axioms sampled_compactness

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
