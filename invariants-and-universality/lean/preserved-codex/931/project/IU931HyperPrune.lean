import AnalyticHull

/-! Simultaneous pruning for a countable family of analytic hypergraphs
with all finite arities at least two. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set MeasureTheory

universe u
variable {X : Type u}

def HyperIndependent (H : ∀ r : ℕ, Set (Fin (r+2) → X)) (A : Set X) : Prop :=
  ∀ r, ∀ v ∈ H r, ¬ ∀ i, v i ∈ A

def HyperCover [MeasurableSpace X] (H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X)) : Prop :=
  ∃ (A : ℕ → Set X) (m : ℕ → ℕ), (∀ j, MeasurableSet (A j)) ∧
    (∀ x, ∃ j, x ∈ A j) ∧ ∀ j, HyperIndependent (H (m j)) (A j)

variable [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Enlarge the coordinates of one arity one at a time. At each step
separate S from the possible values at the next coordinate of an edge
whose other vertices already satisfy the current constraints. -/
private theorem arity_hull {r : ℕ} {R : Set (Fin (r+2) → X)} (ana : AnalyticSet R)
    {S : Set X} (hs : AnalyticSet S) (ind : ∀ v ∈ R, ¬ ∀ i, v i ∈ S) :
    ∃ B : Set X, S ⊆ B ∧ MeasurableSet B ∧ ∀ v ∈ R, ¬ ∀ i, v i ∈ B := by
  have extend (F : Finset (Fin (r+2))) :
      ∃ B : Set X, S ⊆ B ∧ MeasurableSet B ∧ ∀ v ∈ R,
        (∀ i ∈ F, v i ∈ B) → (∀ i ∉ F, v i ∈ S) → False := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨univ, subset_univ _, MeasurableSet.univ, fun v hv _ h =>
        ind v hv fun i => h i (Finset.notMem_empty _)⟩
    | @insert i F hi ih =>
      obtain ⟨B, sb, mb, prev⟩ := ih
      let C (j : Fin (r+2)) := if j = i then univ else if j ∈ F then B else S
      have ac (j : Fin (r+2)) : AnalyticSet (C j) := by
        unfold C
        split
        · exact MeasurableSet.univ.analyticSet
        · split
          · exact mb.analyticSet
          · exact hs
      let T := R ∩ ⋂ j, (fun v : Fin (r+2) → X => v j) ⁻¹' C j
      have atT : AnalyticSet T := HKLColoring.analytic_inter ana
        (AnalyticSet.iInter fun j => (ac j).preimage (continuous_apply j))
      let bad := (fun v : Fin (r+2) → X => v i) '' T
      have ab : AnalyticSet bad := atT.image_of_continuous (continuous_apply i)
      have sep : Disjoint S bad := by
        refine disjoint_left.mpr ?_
        rintro _ hx ⟨v, ⟨hv, hc⟩, rfl⟩
        have ok (j) : v j ∈ C j := mem_iInter.mp hc j
        apply prev v hv
        · intro j hj
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          simpa only [C, ite_eq_right ne, ite_eq_left hj] using ok j
        · intro j hj
          by_cases e : j = i
          · exact e.symm ▸ hx
          · simpa only [C, ite_eq_right e, ite_eq_right hj] using ok j
      obtain ⟨D, sd, dis, md⟩ := hs.measurablySeparable ab sep
      refine ⟨B ∩ D, subset_inter sb sd, mb.inter md, ?_⟩
      intro v hv hB hS
      apply disjoint_left.mp dis _ (hB i (Finset.mem_insert_self _ _)).2
      refine ⟨v, ⟨hv, mem_iInter.mpr fun j => ?_⟩, rfl⟩
      change v j ∈ C j
      unfold C
      split
      · exact mem_univ _
      · rename_i ne
        split
        · rename_i hj
          exact (hB j (Finset.mem_insert_of_mem hj)).1
        · rename_i hj
          exact hS j (fun h => (Finset.mem_insert.mp h).elim ne hj)
  obtain ⟨B, sb, mb, h⟩ := extend Finset.univ
  exact ⟨B, sb, mb, fun v hv hb =>
    h v hv (fun i _ => hb i) (fun i hi => (hi (Finset.mem_univ i)).elim)⟩

private theorem hyper_hull {H : ∀ r : ℕ, Set (Fin (r+2) → X)} (ana : ∀ r, AnalyticSet (H r))
    {S : Set X} (hs : AnalyticSet S) (ind : HyperIndependent H S) :
    ∃ B : Set X, S ⊆ B ∧ MeasurableSet B ∧ HyperIndependent H B := by
  choose B sub mb keep using fun r => arity_hull (ana r) hs (ind r)
  exact ⟨⋂ r, B r, subset_iInter sub, MeasurableSet.iInter mb,
    fun r v hv h => keep r v hv fun j => mem_iInter.mp (h j) r⟩

/-- Remove a countable family of independent Borel sets witnessing
every possible failed test. A further independent cut preserves each
remaining test, by the choice of these witnesses. -/
theorem hyper_prune (H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X))
    (ana : ∀ m r, AnalyticSet (H m r)) (nc : ¬ HyperCover H)
    {A : Type} [Countable A] (L : A → Set X → Prop)
    (mono : ∀ a B C, B ⊆ C → L a B → L a C) :
    ∃ B : Set X, MeasurableSet B ∧ B.Nonempty ∧ ∀ a, L a B → ∀ i (S : Set X),
      AnalyticSet S → HyperIndependent (H i) S → L a (B \ S) := by
  classical
  let small (U : Set X) := MeasurableSet U ∧ ∃ i, HyperIndependent (H i) U
  let allowed (D : Set (Set X)) := D.Countable ∧ ∀ U ∈ D, small U
  let I := {a : A // ∃ D, allowed D ∧ ¬ L a (⋃₀ D)ᶜ}
  choose F adm bad using fun a : I => a.property
  let D := ⋃ a, F a
  have ok : allowed D := by
    refine ⟨countable_iUnion fun a => (adm a).1, ?_⟩
    intro U hU
    obtain ⟨a, ha⟩ := mem_iUnion.mp hU
    exact (adm a).2 U ha
  have ne : (⋃₀ D)ᶜ.Nonempty := by
    by_contra hn
    apply nc
    obtain ⟨V, eq⟩ := (ok.1.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
    have each (n : ℕ) : small (V n) := by
      have h : V n ∈ insert ∅ D := eq.symm ▸ mem_range_self n
      rcases mem_insert_iff.mp h with e | hv
      · rw [e]
        exact ⟨MeasurableSet.empty, 0, fun _ _ _ h => h 0⟩
      · exact ok.2 _ hv
    choose m ind using fun n => (each n).2
    refine ⟨V, m, fun n => (each n).1, ?_, ind⟩
    intro x
    have hx : x ∈ ⋃₀ D := by_contra fun h => hn ⟨x, h⟩
    obtain ⟨U, hU, hu⟩ := hx
    have hv : U ∈ range V := eq ▸ (show U ∈ insert ∅ D from mem_insert_of_mem _ hU)
    obtain ⟨n, rfl⟩ := hv
    exact ⟨n, hu⟩
  refine ⟨(⋃₀ D)ᶜ, (MeasurableSet.sUnion ok.1 fun U h => (ok.2 U h).1).compl, ne, ?_⟩
  intro a ha i S hs ind
  obtain ⟨K, sub, mk, ik⟩ := hyper_hull (ana i) hs ind
  have ad : allowed (insert K D) := by
    refine ⟨ok.1.insert _, fun U h => ?_⟩
    rcases mem_insert_iff.mp h with rfl | hu
    · exact ⟨mk, i, ik⟩
    · exact ok.2 _ hu
  have incl : (⋃₀ insert K D)ᶜ ⊆ (⋃₀ D)ᶜ \ S := by
    rw [sUnion_insert]
    exact fun _ h => ⟨fun hx => h (Or.inr hx), fun hx => h (Or.inl (sub hx))⟩
  apply mono a _ _ incl
  by_contra no
  let b : I := ⟨a, insert K D, ad, no⟩
  exact bad b (mono a _ _ (compl_subset_compl.mpr (sUnion_mono (subset_iUnion F b))) ha)

end InvariantsUniversality.ProductsAndOrbit931
