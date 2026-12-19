module
public import Scaling
@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem lift_range {R : Type} [CommRing R] (e : ℂ →+* K) (g : R →+* K)
    (h : ∀ r, g r ∈ e.range) :
    ∃ f : R →+* ℂ, e.comp f = g := by
  choose f hf using (show ∀ r, ∃ c, e c = g r from h)
  refine ⟨{ toFun := f
            map_one' := e.injective (by rw [hf,map_one,map_one])
            map_zero' := e.injective (by rw [hf,map_zero,map_zero])
            map_add' := fun a b => e.injective (by rw [hf,map_add,map_add,hf,hf])
            map_mul' := fun a b => e.injective (by rw [hf,map_mul,map_mul,hf,hf]) },?_⟩
  exact RingHom.ext hf

theorem algebraic_in_range {R : Type} [CommRing R] [Algebra R K] (e : ℂ →+* K)
    (h : ∀ r, algebraMap R K r ∈ e.range) (hi : Function.Injective (algebraMap R K))
    {x : K} (hx : IsAlgebraic R x) : x ∈ e.range := by
  obtain ⟨f,hf⟩ := lift_range e _ h
  let : Algebra R ℂ := f.toAlgebra
  let : Algebra ℂ K := e.toAlgebra
  have : IsScalarTower R ℂ K := IsScalarTower.of_algebraMap_eq fun r =>
    (DFunLike.congr_fun hf r).symm
  have hf' : Function.Injective f := by
    intro a b hab
    apply hi
    rw [← hf,RingHom.comp_apply,RingHom.comp_apply,hab]
  have hm := mem_algebraicClosure_iff.mpr
    (hx.extendScalars (show Function.Injective (algebraMap R ℂ) from hf'))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff ℂ K).mpr inferInstance] at hm
  exact IntermediateField.mem_bot.mp hm

variable [Algebra ℂ K]
theorem move_pair (D : Set ℂ) (hD : D.Countable) {a : Fin 2 → K}
    (ha : AlgebraicIndependent ℂ a) :
    ∃ e : ℂ →+* K, (∀ d ∈ D, e d = algebraMap ℂ K d) ∧
      ∀ x, x ∈ e.range ↔ x ∈ (geom K).closure (range a) := by
  classical
  let B := Subfield.closure D
  have hB : #B ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max D).trans
    (max_le (mk_le_aleph0_iff.mpr hD.to_subtype) le_rfl)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis B ℂ
  have ht := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT hB aleph0_lt_mk
  obtain ⟨b⟩ : Nonempty (T ≃ Fin 2 ⊕ T) := by
    rw [← Cardinal.eq, mk_sum, lift_id, lift_id, Cardinal.add_eq_right]
    · rw [← ht]; exact aleph0_lt_mk.le
    · rw [← ht]; exact mk_le_aleph0.trans aleph0_lt_mk.le
  let L := Algebra.adjoin ℂ (range a)
  let r : Fin 2 → L := fun i => ⟨a i, Algebra.subset_adjoin (mem_range_self i)⟩
  let y := Sum.elim r (fun j : T => algebraMap ℂ L j)
  let w := y ∘ b
  have hw : AlgebraicIndependent B w := by
    apply AlgebraicIndependent.comp _ _ b.injective
    refine hT.1.sumElim_comp (S := ℂ) ?_
    apply AlgebraicIndependent.of_comp L.val
    exact ha
  let A := Algebra.adjoin B (range ((↑) : T → ℂ))
  let φ : A →ₐ[B] L := (aeval w).comp hT.1.aevalEquiv.symm.toAlgHom
  have hin : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hw).comp hT.1.aevalEquiv.symm.injective
  obtain ⟨e,he,hle⟩ := extend_to_complex (A := A) (L := L) (K := K) φ.toRingHom
    (show Function.Injective φ.toRingHom from hin) (show Function.Injective (algebraMap L K) from Subtype.val_injective)
    (show Module.IsTorsionFree A ℂ from Module.isTorsionFree_iff_algebraMap_injective.mpr
      (show Function.Injective ((↑) : A → ℂ) from Subtype.val_injective)) hT.isAlgebraic
  have hfix : ∀ d ∈ B, e d = algebraMap ℂ K d := by
    intro d hd
    let v : B := ⟨d,hd⟩
    exact (he (algebraMap B A v)).trans
      (congrArg ((↑) : L → K) (φ.commutes v))
  have hw' (j : Fin 2 ⊕ T) : (y j).val ∈ e.range := by
    let i := b.symm j
    let t := hT.1.aevalEquiv (X i)
    refine ⟨algebraMap A ℂ t,(he t).trans ?_⟩
    change (aeval w (hT.1.aevalEquiv.symm (hT.1.aevalEquiv (X i)))).val = _
    rw [AlgEquiv.symm_apply_apply,aeval_X]
    simp [w,i]
  have hA (t : A) : algebraMap A K t ∈ e.range := by
    obtain ⟨t, ht'⟩ := t
    change algebraMap ℂ K t ∈ e.range
    induction ht' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      exact hw' (.inr u)
    | algebraMap c => exact ⟨c,hfix _ c.property⟩
    | add _ _ _ _ h g => rw [map_add]; exact e.range.add_mem h g
    | mul _ _ _ _ h g => rw [map_mul]; exact e.range.mul_mem h g
  have hc (c : ℂ) : algebraMap ℂ K c ∈ e.range := by
    apply algebraic_in_range e hA
    · exact (algebraMap ℂ K).injective.comp (show Function.Injective (algebraMap A ℂ) from
        Subtype.val_injective)
    · exact (hT.isAlgebraic.isAlgebraic c).algebraMap
  have hl (z : L) : algebraMap L K z ∈ e.range := by
    obtain ⟨z, hz⟩ := z
    change z ∈ e.range
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      exact hw' (.inl u)
    | algebraMap c => exact hc c
    | add _ _ _ _ h g => exact e.range.add_mem h g
    | mul _ _ _ _ h g => exact e.range.mul_mem h g
  refine ⟨e,fun d hd => hfix d (Subfield.subset_closure hd),fun x => ?_⟩
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  change x ∈ e.range ↔ x ∈ Subalgebra.algebraicClosure L K
  rw [Subalgebra.mem_algebraicClosure]
  exact ⟨fun ⟨c,h⟩ => h ▸ hle c,algebraic_in_range e hl Subtype.val_injective⟩
end EAC.ResultI
end
