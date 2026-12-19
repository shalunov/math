module
public import Parameter

@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

omit [Algebra ℂ K] in
theorem extend_to_complex {A L : Type} [CommRing A] [IsDomain A] [CommRing L] [IsDomain L]
    [Algebra A ℂ] [Algebra L K] (φ : A →+* L) (hin : Function.Injective φ)
    (inj : Function.Injective (algebraMap L K)) (_h : Module.IsTorsionFree A ℂ)
    (_a : Algebra.IsAlgebraic A ℂ) :
    ∃ e : ℂ →+* K, (∀ x, e (algebraMap A ℂ x) = algebraMap L K (φ x)) ∧
      ∀ c, IsAlgebraic L (e c) := by
  let : Algebra A L := φ.toAlgebra
  let : Algebra A K := ((algebraMap L K).comp φ).toAlgebra
  have : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (inj.comp hin)
  let e : ℂ →ₐ[A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom,e.commutes,fun c =>
    ((_a.isAlgebraic c).algHom e).extendScalars (show Function.Injective (algebraMap A L) from hin)⟩

theorem shift_constants (D : Set ℂ) (hD : D.Countable) {a : K} (ha : Transcendental ℂ a) :
    ∃ e : ℂ →+* K, (∀ d ∈ D, e d = algebraMap ℂ K d) ∧
      (∃ c, e c = a) ∧ ∀ c, e c ∈ constants a := by
  classical
  let B := Subfield.closure D
  have hB : #B ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max D).trans
    (max_le (mk_le_aleph0_iff.mpr hD.to_subtype) le_rfl)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis B ℂ
  have ht := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hT hB aleph0_lt_mk
  obtain ⟨b⟩ : Nonempty (T ≃ Unit ⊕ T) := by
    rw [← Cardinal.eq, mk_sum, lift_id, lift_id, Cardinal.add_eq_right]
    · rw [← ht]; exact aleph0_lt_mk.le
    · rw [← ht]; exact mk_le_aleph0.trans aleph0_lt_mk.le
  let L := line a
  let r : L := ⟨a, Algebra.subset_adjoin (mem_range_self () (f := fun _ : Unit => a))⟩
  let y := Sum.elim (fun _ : Unit => r) (fun j : T => algebraMap ℂ L j)
  let w := y ∘ b
  have hw : AlgebraicIndependent B w := by
    apply AlgebraicIndependent.comp _ _ b.injective
    refine hT.1.sumElim_comp (S := ℂ) ?_
    apply AlgebraicIndependent.of_comp L.val
    exact algebraicIndependent_unique_type_iff.mpr ha
  let A := Algebra.adjoin B (range ((↑) : T → ℂ))
  let φ : A →ₐ[B] L := (aeval w).comp hT.1.aevalEquiv.symm.toAlgHom
  have hin : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hw).comp hT.1.aevalEquiv.symm.injective
  obtain ⟨e,he,hle⟩ := extend_to_complex (A := A) (L := L) (K := K) φ.toRingHom
    (show Function.Injective φ.toRingHom from hin) (show Function.Injective (algebraMap L K) from Subtype.val_injective)
    (show Module.IsTorsionFree A ℂ from Module.isTorsionFree_iff_algebraMap_injective.mpr
      (show Function.Injective ((↑) : A → ℂ) from Subtype.val_injective)) hT.isAlgebraic
  refine ⟨e,?_,?_,?_⟩
  · intro d hd
    let v : B := ⟨d,Subfield.subset_closure hd⟩
    exact (he (algebraMap B A v)).trans
      (congrArg ((↑) : L → K) (φ.commutes v))
  · let i := b.symm (Sum.inl ())
    let t := hT.1.aevalEquiv (X i)
    refine ⟨algebraMap A ℂ t,(he t).trans ?_⟩
    change (aeval w (hT.1.aevalEquiv.symm (hT.1.aevalEquiv (X i)))).val = a
    rw [AlgEquiv.symm_apply_apply,aeval_X]
    simp [w,i,y,r]
  · exact fun c => (Subalgebra.mem_algebraicClosure _ _).mpr (hle c)
end EAC.ResultI
end
