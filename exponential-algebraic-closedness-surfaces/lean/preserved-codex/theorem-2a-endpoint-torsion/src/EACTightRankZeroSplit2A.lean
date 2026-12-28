module
public import EACTightGraphSamples2A

/-!
# Theorem 2A. Splitting finite-rank samples into translated cases

A character admitting a fixed translate exists by transcendence rank.
If not every coordinate does, the addition of a single unshifted
coordinate raises rank by one over the mixed field. The translated
character and its matching argument therefore have joint rank at most
one for at most two pairs.
-/
@[expose] public section
noncomputable section
open Set Filter Cardinal EAC.ResultI
namespace EAC.Theorem2A
variable {ι K : Type} {m n k : ℕ} {U : Ultrafilter ι} {a : Vec n} {x : ι → Vec m}

theorem rank_tower_gain [Field K] [Algebra ℂ K] {L : IntermediateField ℂ K}
    {S T : Set K} {y : Fin k → K} (hT : T ⊆ (geom K).closure S)
    (hm : T ⊆ (L : Set K)) (hy : range y ⊆ (geom K).closure S)
    (hi : AlgebraicIndependent L y) : trank ℂ T + k ≤ trank ℂ S := by
  let M := geom K
  obtain ⟨B,hB⟩ := M.exists_isBasis T (by simp [M,geom])
  have hx : AlgebraicIndependent ℂ ((↑) : B → K) := hB.indep
  have hr : range ((↑) : B → K) ⊆ range (algebraMap L K) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hm (hB.subset i.property)⟩,rfl⟩
  have hd := hx.sumElim_of_tower hr hi
  have hI : M.Indep (range (Sum.elim y ((↑) : B → K))) := hd.to_subtype_range
  have h := hI.cardinalMk_le_cRk_of_subset (show _ ⊆ M.closure S from by
    rintro _ ⟨(i|j),rfl⟩
    · exact hy (mem_range_self i)
    exact hT (hB.subset j.property))
  rw [mk_range_eq _ hd.injective,mk_sum,lift_id,lift_id,mk_fin,add_comm,
    hB.cardinalMk_eq_cRk,M.cRk_closure] at h
  exact h

abbrev mixedC (U : Ultrafilter ι) : IntermediateField ℂ (Ultra U) :=
  (mixedField U).toSubfield.toIntermediateField (fun _ => mixed_constant _)

theorem InShift.mixed {z : Ultra U} (h : InShift a z) : z ∈ mixedC U := by
  obtain ⟨c,_,hc⟩ := h
  exact (div_mul_cancel₀ z (endpt_ne U c)) ▸
    (show z / endpt U c * endpt U c ∈ mixedC U from
      mul_mem (mixed_sample hc) (mixed_constant _))

theorem rowArgument_sum (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    rowArgument U x b = ∑ j, (b j : Ultra U) * arguments U x j := by
  unfold rowArgument lin
  rw [sample_sum U (fun j i => (b j : ℂ) * x i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : algebraMap ℂ (Ultra U) (b j) = (b j : Ultra U) := map_intCast _ _
  exact congrArg (fun v => v * arguments U x j) he

theorem rowArgument_closure (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    rowArgument U x b ∈ (geom _).closure (allValues U x) := by
  rw [rowArgument_sum]
  let L := IntermediateField.adjoin ℂ (allValues U x)
  apply adjoin_field_in_closure ℂ (allValues U x)
  exact L.sum_mem fun j _ => L.mul_mem (L.intCast_mem _)
    (IntermediateField.subset_adjoin _ _ (Or.inl (mem_range_self j)))

theorem rowSample_closure (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    rowSample U x b ∈ (geom _).closure (allValues U x) := by
  rw [rowSample_prod]
  let L := IntermediateField.adjoin ℂ (allValues U x)
  apply adjoin_field_in_closure ℂ (allValues U x)
  refine L.prod_mem fun j _ => ?_
  have hj : endpoints U x j ∈ L :=
    IntermediateField.subset_adjoin _ _ (Or.inr (mem_range_self j))
  exact (show (endpoints U x j) ^ b j ∈ L from
    (map_zpow₀ L.val (⟨_,hj⟩ : L) (b j)) ▸ (show L.val ((⟨_,hj⟩ : L) ^ b j) ∈ L from
      Subtype.property ((⟨_,hj⟩ : L) ^ b j)))

def SpanSamples (U : Ultrafilter ι) (a : Vec n) (x : ι → Vec m) :=
  ∀ᶠ i in (U : Filter ι), ∀ j, x i j ∈ Gamma a

theorem SpanSamples.row (hx : SpanSamples U a x) (b : Row m) :
    ∀ᶠ i in (U : Filter ι), lin b (x i) ∈ Gamma a :=
  hx.mono fun _ h => lin_combo_mem_Gamma h b

theorem single_rank [Field K] [Algebra ℂ K] {z : K} (hz : Transcendental ℂ z) :
    (1 : Cardinal) ≤ trank ℂ {z} := by
  have hi : AlgebraicIndependent ℂ (fun _ : Fin 1 => z) :=
    algebraicIndependent_unique_type_iff.mpr hz
  have hI : (geom K).Indep (range (fun _ : Fin 1 => z)) := hi.to_subtype_range
  have hl := hI.cardinalMk_le_cRk_of_subset (show range (fun _ : Fin 1 => z) ⊆ {z} from by
    rintro _ ⟨i,rfl⟩; exact mem_singleton z)
  rw [mk_range_eq _ hi.injective,mk_fin,Nat.cast_one] at hl
  exact hl

theorem SampleFold.exists_shift (h : SampleFold U x) (hx : SpanSamples U a x) (hm : 0 < m) :
    ∃ b : Row m, b ≠ 0 ∧ InShift a (rowSample U x b) := by
  by_contra! hn
  have hi : AlgebraicIndependent (mixedC U) (endpoints U x) :=
    sampled_exp_algebraic_independent hx hn
  let b : Row m := fun _ => 1
  have hb : b ≠ 0 := fun he => one_ne_zero (congrFun he ⟨0,hm⟩)
  have hs : {rowArgument U x b} ⊆ (geom _).closure (allValues U x) :=
    singleton_subset_iff.mpr (rowArgument_closure _ _ _)
  have hy : range (endpoints U x) ⊆ (geom _).closure (allValues U x) :=
    subset_union_right.trans ((geom _).subset_closure _ (by simp [geom]))
  have ht := rank_tower_gain hs (singleton_subset_iff.mpr (sample_span_mixed (hx.row b))) hy hi
  have he := (add_le_add (single_rank (h.add b hb)) le_rfl).trans (ht.trans h.bound)
  have : 1+m ≤ m := by exact_mod_cast he
  omega

theorem SampleFold.shift_row_bound (h : SampleFold U x) (hx : SpanSamples U a x)
    (hm : m ≤ 2) {j : Fin m} (hn : ¬ InShift a (endpoints U x j))
    {b : Row m} (hb : InShift a (rowSample U x b)) :
    trank ℂ {rowArgument U x b,rowSample U x b} ≤ 1 := by
  have hj : ∀ᶠ i in (U : Filter ι), x i j ∈ Gamma a := hx.mono fun _ h => h j
  have hi : AlgebraicIndependent (mixedC U) (fun _ : Fin 1 => endpoints U x j) :=
    algebraicIndependent_unique_type_iff.mpr (sampled_exp_transcendental hj hn)
  have hT : {rowArgument U x b,rowSample U x b} ⊆ (geom _).closure (allValues U x) :=
    insert_subset (rowArgument_closure _ _ _) (singleton_subset_iff.mpr (rowSample_closure _ _ _))
  have hy : range (fun _ : Fin 1 => endpoints U x j) ⊆ (geom _).closure (allValues U x) := by
    rintro _ ⟨i,rfl⟩
    exact (geom _).subset_closure _ (by simp [geom]) (Or.inr (mem_range_self j))
  have hm' : {rowArgument U x b,rowSample U x b} ⊆ (mixedC U : Set (Ultra U)) :=
    insert_subset (sample_span_mixed (hx.row b)) (singleton_subset_iff.mpr hb.mixed)
  have ht := (rank_tower_gain hT hm' hy hi).trans h.bound
  by_contra! he
  have hh : (1 : Cardinal) + 1 ≤ trank ℂ {rowArgument U x b,rowSample U x b} :=
    natCast_add_one_le_iff (n := 1) |>.mpr (by simpa using he) |>.trans' (by simp)
  have : 1+1+1 ≤ m := by exact_mod_cast (add_le_add hh le_rfl).trans ht
  omega

end EAC.Theorem2A
end
