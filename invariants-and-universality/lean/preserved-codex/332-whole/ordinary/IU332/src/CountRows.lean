import CountDefs

/-! §3.3.2. Rows with an isolated blank and arbitrary repetitions. -/
namespace InvariantsUniversality.CountArity
open Set Topology
noncomputable section

/-- Code a blank by one isolated point, and the occupied entries by a full Cantor copy. -/
def tag : Option Cantor → Bool × Cantor
  | none => (false, fun _ => false)
  | some x => (true, x)

instance : TopologicalSpace (Option Cantor) := TopologicalSpace.induced tag inferInstance

theorem tag_closed_embedding : IsClosedEmbedding tag := by
  refine ⟨⟨⟨rfl⟩, ?_⟩, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp [tag]
  · have he : range tag = {tag none} ∪ (Prod.fst ⁻¹' {true}) := by
      ext p
      constructor
      · rintro ⟨_ | x, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hp | hp)
        · exact ⟨none, (show p = tag none from hp).symm⟩
        · exact ⟨some p.2, Prod.ext (show p.1 = true from hp).symm rfl⟩
    rw [he]
    exact isClosed_singleton.union (isClosed_singleton.preimage continuous_fst)

instance : PolishSpace (Option Cantor) := tag_closed_embedding.polishSpace
instance : MeasurableSpace (Option Cantor) := borel _
instance : BorelSpace (Option Cantor) := ⟨rfl⟩

theorem read_countable (a : Row) : (read a).Countable :=
  (countable_range a).preimage (Option.some_injective Cantor)

theorem exists_read {s : Set Cantor} (c : s.Countable) : ∃ a : Row, read a = s := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · exact ⟨fun _ => none, by ext x; simp [read]⟩
  obtain ⟨f, rfl⟩ := c.exists_eq_range hs
  exact ⟨fun i => some (f i), by ext x; simp [read]⟩

/-- Each occupied entry on the left must match some entry on the right.
The right index type can be a finite prefix or the whole row. -/
private theorem covered_borel {B : Type} [MeasurableSpace B] {ι : Type} [Countable ι]
    {a : B → Row} {b : B → ι → Option Cantor} (ma : Measurable a) (mb : Measurable b) :
    MeasurableSet {p | read (a p) ⊆ some ⁻¹' range (b p)} := by
  have he : {p | read (a p) ⊆ some ⁻¹' range (b p)} =
      ⋂ i, ({p | a p i = none} ∪ ⋃ j, {p | b p j = a p i}) := by
    ext p
    constructor
    · intro hp
      refine mem_iInter.mpr fun i => ?_
      cases h : a p i with
      | none => exact Or.inl h
      | some x =>
        obtain ⟨j, hj⟩ := hp (show x ∈ read (a p) from ⟨i, h⟩)
        exact Or.inr (mem_iUnion.mpr ⟨j, hj.trans h.symm⟩)
    · rintro hp x ⟨i, hi⟩
      rcases mem_iInter.mp hp i with h | h
      · exact False.elim (Option.some_ne_none x (hi.symm.trans h))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact ⟨j, Eq.trans hj hi⟩
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have mi := (measurable_pi_apply i).comp ma
  exact (measurableSet_eq_fun mi measurable_const).union
    (MeasurableSet.iUnion fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp mb) mi)

theorem subset_borel : MeasurableSet {p : Row × Row | read p.1 ⊆ read p.2} :=
  covered_borel measurable_fst measurable_snd

theorem eq_borel : MeasurableSet {p : Row × Row | read p.1 = read p.2} := by
  apply (subset_borel.inter (subset_borel.preimage measurable_swap)).congr
  ext p
  exact Set.Subset.antisymm_iff.symm

theorem comp_borel : MeasurableSet {p : Row × Row | Comp (read p.1) (read p.2)} :=
  eq_borel.compl.inter (subset_borel.union (subset_borel.preimage measurable_swap))

/-- Finiteness means that a finite initial segment already lists every occupied value. -/
theorem read_infinite : MeasurableSet {a : Row | (read a).Infinite} := by
  let pre (n : ℕ) (a : Row) (j : Fin (n+1)) := a j
  have he : {a : Row | (read a).Finite} =
      ⋃ n, {a | read a ⊆ some ⁻¹' range (pre n a)} := by
    ext a
    constructor
    · intro ha
      let _ : Finite (read a) := (show (read a).Finite from ha).to_subtype
      have hx (x : read a) : ∃ i, a i = some x.val := x.property
      choose f hf using hx
      obtain ⟨n, hn⟩ := (finite_range f).bddAbove
      refine mem_iUnion.mpr ⟨n, ?_⟩
      intro x hx
      let z : read a := ⟨x, hx⟩
      exact ⟨⟨f z, Nat.lt_succ_of_le (hn (mem_range_self z))⟩, hf z⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ((finite_range (pre n a)).preimage (Option.some_injective Cantor).injOn).subset hn
  change MeasurableSet {a : Row | (read a).Finite}ᶜ
  rw [he]
  apply MeasurableSet.compl
  refine MeasurableSet.iUnion fun n => covered_borel measurable_id ?_
  exact Measurable.of_eval fun j => measurable_pi_apply j.val

end
end InvariantsUniversality.CountArity

