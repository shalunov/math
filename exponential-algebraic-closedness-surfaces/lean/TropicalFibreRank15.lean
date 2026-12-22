module
public import TropicalPhysicalFibre15
@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI.StrictCone
variable {K : Type} [Field K] [Algebra ℂ K] {d k r : ℕ} {a : Fin r → K}
  {e : ℂ →+* K}

theorem independent_over_parameter_move (h : ∀ x, x ∈ e.range ↔ x ∈ (geom K).closure (range a))
    (y : Fin d → K) :
    Function.Injective (eval₂Hom e y) ↔ AlgebraicIndependent (Algebra.adjoin ℂ (range a)) y := by
  let L := Algebra.adjoin ℂ (range a)
  let R := Subalgebra.algebraicClosure L K
  simp only [geom,AlgebraicIndependent.matroid_closure_eq] at h
  constructor
  · intro hi
    obtain ⟨f,hf⟩ := lift_range e (algebraMap L K) (fun x => (h _).mpr (R.algebraMap_mem x))
    have hin : Function.Injective f := by
      intro b c hh
      apply Subtype.ext
      change algebraMap L K b = algebraMap L K c
      rw [← hf,RingHom.comp_apply,RingHom.comp_apply,hh]
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q hp
    apply MvPolynomial.map_injective f hin
    apply hi
    rw [eval₂Hom_map_hom,eval₂Hom_map_hom,hf]
    exact hp
  · intro hi
    have hR : AlgebraicIndependent R y := hi.extendScalars _
    let f := e.codRestrict R (fun c => (h _).mp ⟨c,rfl⟩)
    intro p q hp
    apply MvPolynomial.map_injective f f.injective
    apply algebraicIndependent_iff_injective_aeval.mp hR
    rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,eval₂Hom_map_hom,eval₂Hom_map_hom]
    exact hp

theorem relative_character_rank (ha : AlgebraicIndependent ℂ a) {X : Set K}
    (hs : range a ⊆ X) (ht : X ⊆ (geom K).closure (range a)) (y : Fin k → K) :
    (↑(d+r) : Cardinal) ≤ (geom K).cRk (X ∪ range y) ↔
      ∃ u : Fin d ↪ Fin k, AlgebraicIndependent (Algebra.adjoin ℂ (range a)) (y ∘ u) := by
  let M := geom K
  have hA : M.Indep (range a) := ha.to_subtype_range
  constructor
  · intro hr
    obtain ⟨B,hB,hinc⟩ := hA.subset_isBasis_of_subset
      (hs.trans (subset_union_left (t := range y))) (by simp [M,geom])
    have hl : #(Fin d) ≤ #↥(B \ range a) := by
      rw [mk_fin]
      by_contra! hh
      obtain ⟨b,hb⟩ := Cardinal.lt_aleph0.mp (hh.trans natCast_lt_aleph0)
      rw [← hB.cardinalMk_eq_cRk,← mk_sdiff_add_mk hinc,hb,mk_range_eq _ ha.injective,mk_fin] at hr
      rw [hb] at hh
      have hb' : b < d := by exact_mod_cast hh
      have ht' : d+r ≤ b+r := by exact_mod_cast hr
      omega
    obtain ⟨u⟩ := (Cardinal.le_def _ _).mp hl
    have hv (i : Fin d) : ∃ j, y j = (u i).val := by
      rcases hB.subset (u i).property.1 with hx|hy
      · exfalso
        apply (u i).property.2
        apply (hB.indep.closure_inter_eq_self_of_subset hinc).subset
        exact ⟨ht hx,(u i).property.1⟩
      · exact hy
    choose v hv using hv
    have he : Function.Injective v := by
      intro i j hij
      exact u.injective (Subtype.ext (by rw [← hv,← hv,hij]))
    let z := Sum.elim (y ∘ v) a
    have hz : Function.Injective z := by
      rintro (i|i) (j|j) h
      · change y (v i) = y (v j) at h
        rw [hv,hv] at h
        exact congrArg Sum.inl (u.injective (Subtype.ext h))
      · exact ((u i).property.2 ⟨j,(show y (v i) = a j from h).symm.trans (hv i)⟩).elim
      · exact ((u j).property.2 ⟨i,(show a i = y (v j) from h).trans (hv j)⟩).elim
      · exact congrArg Sum.inr (ha.injective h)
    have hind : AlgebraicIndependent ℂ z := by
      apply AlgebraicIndependent.of_subtype_range hz
      change M.Indep (range z)
      apply hB.indep.subset
      rintro _ ⟨(i|i),rfl⟩
      · change y (v i) ∈ B
        rw [hv]
        exact (u i).property.1
      · exact hinc (mem_range_self i)
    exact ⟨⟨v,he⟩,(AlgebraicIndependent.sumElim_iff.mp hind).2⟩
  · rintro ⟨u,hu⟩
    have h : AlgebraicIndependent ℂ (Sum.elim (y ∘ u) a) :=
      AlgebraicIndependent.sumElim_iff.mpr ⟨ha,hu⟩
    have hb : M.Indep (range (Sum.elim (y ∘ u) a)) := h.to_subtype_range
    have hl := hb.cardinalMk_le_cRk_of_subset (show _ ⊆ X ∪ range y from by
      rintro _ ⟨(i|i),rfl⟩
      · exact Or.inr (mem_range_self (u i))
      · exact Or.inl (hs (mem_range_self i)))
    rw [mk_range_eq _ h.injective,mk_sum,lift_id,lift_id,mk_fin,mk_fin] at hl
    simpa only [Nat.cast_add] using hl
end EAC.ResultI.StrictCone
end
