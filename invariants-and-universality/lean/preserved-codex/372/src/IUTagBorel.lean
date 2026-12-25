import IUTagged

/-! Measurable structure of the one-point extension of the literal level. -/
open Set Function Topology
namespace InvariantsUniversality.ShaniFilter

private theorem sumBorel (A B : Type) [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [TopologicalSpace B] [BorelSpace A] [BorelSpace B] :
    BorelSpace (A ⊕ B) := by
  refine ⟨MeasurableSpace.ext fun s => ?_⟩
  rw [measurableSet_sum_iff]
  let : MeasurableSpace (A ⊕ B) := borel (A ⊕ B)
  have : BorelSpace (A ⊕ B) := ⟨rfl⟩
  have l : MeasurableEmbedding (@Sum.inl A B) := IsOpenEmbedding.inl.measurableEmbedding
  have r : MeasurableEmbedding (@Sum.inr A B) := IsOpenEmbedding.inr.measurableEmbedding
  refine ⟨fun ⟨hl,hr⟩ => ?_, fun hs => ⟨l.measurable hs,r.measurable hs⟩⟩
  have e : (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) = s := by
    ext x
    cases x <;> simp
  exact e ▸ (l.measurableSet_image' hl).union (r.measurableSet_image' hr)

theorem level_standard (n : ℕ) : StandardBorelSpace (Level n) := by
  have m : MeasurableSet {p : P n | OK n p} := by
    cases n with
    | zero => simp [OK]
    | succ n =>
      have hp : Measurable (fun p : P (n+1) => fun i : Fin n => p i.castSucc) :=
        .of_eval fun _ => measurable_pi_apply _
      exact (valid_borel hp (measurable_pi_apply (Fin.last n))).setOf
  exact m.standardBorel

theorem tagged_standard (n : ℕ) : StandardBorelSpace (Tagged n) := by
  obtain ⟨t,ht,hp⟩ := (level_standard n).polish
  have := sumBorel Unit (Level n)
  infer_instance

private theorem measurableInclusion {T : Type} [MeasurableSpace T] {n : ℕ}
    {u v : T → Level (n+1)} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun t => range (entries (u t)) ⊆ range (entries (v t))) := by
  have a := measurable_subtype_coe.comp hu
  have b := measurable_subtype_coe.comp hv
  simp_rw [range_subset_iff, mem_range]
  exact .forall fun i => .exists fun j =>
    lower_borel (n := n) (.of_eval fun _ => b.eval) (.of_eval fun _ => a.eval) b.eval a.eval j i

theorem level_borel (n : ℕ) : MeasurableSet {p : Level n × Level n | shRel p.1 p.2} := by
  cases n with
  | zero => simp [shRel,Rel]
  | succ n =>
    change MeasurableSet {p : Level (n+1) × Level (n+1) | range (entries p.1) = range (entries p.2)}
    simp_rw [Set.Subset.antisymm_iff]
    exact ((measurableInclusion measurable_fst measurable_snd).and
      (measurableInclusion measurable_snd measurable_fst)).setOf

theorem tagged_borel (n : ℕ) : MeasurableSet {z : Tagged n × Tagged n | taggedRel z.1 z.2} := by
  have r : MeasurableEmbedding (@Sum.inr Unit (Level n)) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ => MeasurableSet.inr_image⟩
  have eq : {z : Tagged n × Tagged n | taggedRel z.1 z.2} =
      (range Sum.inl ×ˢ range Sum.inl) ∪
      Prod.map Sum.inr Sum.inr '' {z : Level n × Level n | shRel z.1 z.2} := by
    ext ⟨_ | _, _ | _⟩ <;> simp [taggedRel, Set.mem_image]
  rw [eq]
  exact (measurableSet_range_inl.prod measurableSet_range_inl).union
    ((r.prodMap r).measurableSet_image' (level_borel n))

end InvariantsUniversality.ShaniFilter
