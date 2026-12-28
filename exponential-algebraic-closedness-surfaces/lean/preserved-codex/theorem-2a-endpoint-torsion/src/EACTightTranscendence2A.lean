module
public import EACTightRanks2A
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Rank subtraction over a paired base

These statements concern arbitrary subsets of a field. They connect the
matroid ranks used in the ambient EAC proofs to the tower of fields in
the local numerical hypothesis and the generic fiber.
-/
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.Theorem2A

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Transcendence rank of a set in the fixed overfield. -/
abbrev trank (F : Type) [CommRing F] [Algebra F E] [FaithfulSMul F E] (S : Set E) :=
  (AlgebraicIndependent.matroid F E).cRk S

theorem trank_union_ring (F : Type) [Field F] [Algebra F E] (S T : Set E) :
    trank F (S ∪ T) = trank F S + trank (Algebra.adjoin F S) T := by
  let M := AlgebraicIndependent.matroid F E
  let N := AlgebraicIndependent.matroid (Algebra.adjoin F S) E
  obtain ⟨B,hB⟩ := M.exists_isBasis S (by simp [M])
  obtain ⟨C,hC⟩ := N.exists_isBasis T (by simp [N])
  have hcs : T ⊆ M.closure (S ∪ C) := by
    intro x hx
    have h := (AlgebraicIndependent.matroid_isBasis_iff.mp hC).2.2 x hx
    rw [show M = _ from rfl,AlgebraicIndependent.matroid_closure_eq,
      Algebra.adjoin_union_eq_adjoin_adjoin]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr h
  apply le_antisymm
  · have hs : S ∪ T ⊆ M.closure (S ∪ C) := union_subset
      (subset_union_left.trans (M.subset_closure _ (by simp [M]))) hcs
    have h := (M.cRk_mono hs).trans (M.cRk_closure _).le
    refine h.trans (le_add_self.trans ((M.cRk_inter_add_cRk_union_le S C).trans
      (add_le_add le_rfl ?_)))
    exact (M.cRk_le_cardinalMk _).trans hC.cardinalMk_eq_cRk.le
  have hI : AlgebraicIndependent F ((↑) : B → E) := hB.indep
  have hJ : AlgebraicIndependent (Algebra.adjoin F S) ((↑) : C → E) := hC.indep
  have hr : range ((↑) : B → E) ⊆ range (algebraMap (Algebra.adjoin F S) E) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,Algebra.subset_adjoin (hB.subset x.property)⟩,rfl⟩
  have h := hI.sumElim_of_tower hr hJ
  have hh : M.Indep (range (Sum.elim ((↑) : C → E) ((↑) : B → E))) := h.to_subtype_range
  have hl := hh.cardinalMk_le_cRk_of_subset (show _ ⊆ S ∪ T from by
    rintro _ ⟨(x|x),rfl⟩
    · exact Or.inr (hC.subset x.property)
    · exact Or.inl (hB.subset x.property))
  rw [mk_range_eq _ h.injective,mk_sum,lift_id,lift_id,add_comm,
    hB.cardinalMk_eq_cRk,hC.cardinalMk_eq_cRk] at hl
  exact hl

theorem adjoin_field_in_closure (F : Type) [Field F] [Algebra F E] (S : Set E) :
    (IntermediateField.adjoin F S : Set E) ⊆
      (AlgebraicIndependent.matroid F E).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  intro x hx
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact isAlgebraic_algebraMap (⟨y,Algebra.subset_adjoin hy⟩ : Algebra.adjoin F S)
  | algebraMap y => exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F S) y)
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv

theorem trank_adjoin (F : Type) [Field F] [Algebra F E] (S : Set E) :
    trank F S = Algebra.trdeg F (IntermediateField.adjoin F S) := by
  let M := AlgebraicIndependent.matroid F E
  let L := IntermediateField.adjoin F S
  apply le_antisymm
  · obtain ⟨B,hB⟩ := M.exists_isBasis S (by simp [M])
    let f : B → L := fun x => ⟨x,IntermediateField.subset_adjoin F S (hB.subset x.property)⟩
    have hi : AlgebraicIndependent F f :=
      AlgebraicIndependent.of_comp L.val (show AlgebraicIndependent F ((↑) : B → E) from hB.indep)
    exact hB.cardinalMk_eq_cRk.ge.trans hi.cardinalMk_le_trdeg
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis F L
  have hi := hB.1.map' (f := L.val) Subtype.val_injective
  have hM : M.Indep (range (L.val ∘ ((↑) : B → L))) := hi.to_subtype_range
  have hl := hM.cardinalMk_le_cRk_of_subset (show _ ⊆ M.closure S from by
    rintro _ ⟨x,rfl⟩
    exact adjoin_field_in_closure F S x.val.property)
  rw [mk_range_eq _ hi.injective,hB.cardinalMk_eq_trdeg,M.cRk_closure] at hl
  exact hl

theorem trank_extend_algebraic (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [NoZeroDivisors S] [Algebra.IsAlgebraic R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (T : Set E) : trank R T = trank S T := by
  let M := AlgebraicIndependent.matroid R E
  let N := AlgebraicIndependent.matroid S E
  apply le_antisymm
  · obtain ⟨B,hB⟩ := M.exists_isBasis T (by simp [M])
    have hi : AlgebraicIndependent R ((↑) : B → E) := hB.indep
    have hi' : N.Indep B := hi.extendScalars S
    exact hB.cardinalMk_eq_cRk.ge.trans (hi'.cardinalMk_le_cRk_of_subset hB.subset)
  obtain ⟨B,hB⟩ := N.exists_isBasis T (by simp [N])
  have hi : AlgebraicIndependent S ((↑) : B → E) := hB.indep
  have hi' : M.Indep B := hi.restrictScalars (show Function.Injective (algebraMap R S) from
    fun x y e => FaithfulSMul.algebraMap_injective R E (by
      rw [IsScalarTower.algebraMap_apply R S E,IsScalarTower.algebraMap_apply R S E,e]))
  exact hB.cardinalMk_eq_cRk.ge.trans (hi'.cardinalMk_le_cRk_of_subset hB.subset)

theorem trank_union (F : Type) [Field F] [Algebra F E] (S T : Set E) :
    trank F (S ∪ T) = trank F S + trank (IntermediateField.adjoin F S) T := by
  rw [trank_union_ring]
  let R := Algebra.adjoin F S
  let L := IntermediateField.adjoin F S
  have hl : R ≤ L.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin F S)
  let _ : Algebra R L := (R.inclusion hl).toAlgebra
  have : IsScalarTower R L E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic R L := by
    refine ⟨fun x => ?_⟩
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom R L E) Subtype.val_injective]
    have h := adjoin_field_in_closure F S x.property
    rw [AlgebraicIndependent.matroid_closure_eq] at h
    exact (Subalgebra.mem_algebraicClosure _ _).mp h
  exact congrArg (trank F S + ·) (trank_extend_algebraic R L T)

theorem trank_union_closure (F : Type) [Field F] [Algebra F E] (S T : Set E) :
    trank F (S ∪ T) = trank F S +
      trank (algebraicClosure (IntermediateField.adjoin F S) E) T := by
  rw [trank_union F S T]
  exact congrArg (trank F S + ·) (trank_extend_algebraic _ _ T)


theorem append_range {n m : ℕ} {α : Type} (u : Fin n → α) (v : Fin m → α) :
    range (Fin.append u v) = range u ∪ range v := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,(Fin.append_left _ _ _).symm⟩
    | right i => exact Or.inr ⟨i,(Fin.append_right _ _ _).symm⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨_,Fin.append_left u v i⟩
  · exact ⟨_,Fin.append_right u v i⟩

theorem append_expo {n m : ℕ} (a : Vec n) (b : Vec m) :
    expo (Fin.append a b) = Fin.append (expo a) (expo b) := by
  funext i
  cases i using Fin.addCases <;> simp [expo]

theorem coords_range {n : ℕ} (p : Point n) :
    range (coords p) = range p.1 ∪ range p.2 := by
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr i,rfl⟩

theorem append_graph_range {n m : ℕ} (a : Vec n) (b : Vec m) :
    range (coords (graph (Fin.append a b))) =
      range (coords (graph a)) ∪ range (coords (graph b)) := by
  simp only [coords_range,graph,append_expo,append_range]
  exact union_union_union_comm _ _ _ _

theorem trank_finite (F : Type) [Field F] [Algebra F E] {S : Set E} (hs : S.Finite) :
    trank F S < ℵ₀ := by
  have := hs.to_subtype
  exact ((AlgebraicIndependent.matroid F E).cRk_le_cardinalMk _).trans_lt mk_lt_aleph0

variable {n m : ℕ}

/-- Algebraic closure inside the actual complex field, for the given finite tuple. -/
abbrev coeffField (a : Vec n) := algebraicClosure (pairField a) ℂ

theorem tQ_rank (a : Vec n) :
    (tQ a : Cardinal) = trank ℚ (range (coords (graph a))) := by
  have hl := trank_finite ℚ (finite_range (coords (graph a)))
  rw [trank_adjoin,coords_range] at hl ⊢
  exact cast_toNat_of_lt_aleph0 hl

theorem relative_trdeg (a : Vec n) (b : Vec m) :
    (tQ (Fin.append a b) : Cardinal) = tQ a +
      trank (coeffField a) (range (coords (graph b))) := by
  rw [tQ_rank,tQ_rank,append_graph_range,coords_range (graph a),trank_union_closure]
  rfl

/-- Each instance of the numerical hypothesis yields the printed relative
bound over the algebraically closed coefficient field. -/
theorem stable3.relative {a : Vec n} (ha : stable3 a) (b : Vec m)
    (hb : relRank a b ≤ 3) :
    (relRank a b : Cardinal) ≤ trank (coeffField a) (range (coords (graph b))) := by
  have h := ha m b hb
  have he := relative_trdeg a b
  have hf := trank_finite (coeffField a) (finite_range (coords (graph b)))
  obtain ⟨r,hr⟩ := lt_aleph0.mp hf
  rw [hr] at he ⊢
  have he' : tQ (Fin.append a b) = tQ a + r := by exact_mod_cast he
  have hr' : relRank a b ≤ r := by omega
  exact_mod_cast hr'

end EAC.Theorem2A
end
