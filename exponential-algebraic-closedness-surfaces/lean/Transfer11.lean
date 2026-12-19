module
public import Finite11
@[expose] public section
noncomputable section
open Set Differential IntermediateField
namespace EAC.ResultI.Count.HP.Path.Residue

theorem transfer {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [Algebra.IsAlgebraic F K] (t : F) (line : Line k t)
    (z : K) {n : ℕ} (y : Fin n → K) (hy : ∀ i, y i ≠ 0) :
    ∃ (D : Derivation k K K) (R : K →ₗ[k] k) (N : ℕ), 0 < N ∧
      D (algebraMap F K t) = 1 ∧ R ((algebraMap F K t)⁻¹) = N ∧
      R (D z) = 0 ∧ ∀ i, ∃ m : ℤ, R (D (y i) / y i) = m := by
  obtain ⟨d,hd⟩ := line.derive
  change Line.Std k t at hd
  obtain ⟨dK,hK⟩ := (extend_unique F K).exists
  obtain ⟨r,one,van,integ⟩ := line.rational_residue hd
  obtain ⟨T,N,hN,base,⟨u,hu⟩,hv⟩ := finite_trace F z y hy
  have hc (c : k) : deriv (algebraMap k K c) = 0 := by
    rw [IsScalarTower.algebraMap_apply k F K,deriv_algebraMap,Line.dc hd,map_zero]
  let D : Derivation k K K := Derivation.mk'
    { toFun := deriv
      map_add' := map_add _
      map_smul' c x := by
        simp only [RingHom.id_apply,Algebra.smul_def,Derivation.leibniz,hc,mul_zero,add_zero]
        rfl } (fun x y => Derivation.leibniz deriv x y)
  refine ⟨D,r.comp (T.restrictScalars k),N,hN,?_,?_,?_,?_⟩
  · change deriv (algebraMap F K t) = 1
    rw [deriv_algebraMap,Line.dt hd,map_one]
  · change r (T ((algebraMap F K t)⁻¹)) = N
    rw [← map_inv₀,base,map_nsmul,one,nsmul_eq_mul,mul_one]
  · change r (T (deriv z)) = 0
    rw [hu,van]
  intro i
  obtain ⟨v,hv',he⟩ := hv i
  change ∃ m : ℤ, r (T (logDeriv (y i))) = m
  rw [he]
  exact integ v hv'

/-- For any extension of fields of characteristic zero. Both maps have domain K.
    The value at the simple pole is the positive degree of the single finite field. -/
theorem residue_field {C K : Type} [Field C] [CharZero C] [Field K] [CharZero K]
    [Algebra C K] (t z : K) (ht : Transcendental C t)
    (n : ℕ) (y : Fin n → K) (hy : ∀ i, y i ≠ 0) :
    ∃ (δ : Derivation C K K) (ρ : K →ₗ[C] C), δ t = 1 ∧
      ρ (t⁻¹) ≠ 0 ∧ ρ (δ z) = 0 ∧ ∀ i, ∃ m : ℤ, ρ (δ (y i) / y i) = m := by
  obtain ⟨k,ht',ha⟩ := split_basis ht
  let F := IntermediateField.adjoin k {t}
  let a : F := ⟨t,mem_adjoin_simple_self k t⟩
  obtain ⟨δ,r,N,hN,h1,h2,h3,h4⟩ := transfer a (rational_line ht') z y hy
  obtain ⟨f,hf⟩ := (Algebra.linearMap C k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap C k).injective)
  have hfix (x : C) : f (algebraMap C k x) = x := DFunLike.congr_fun hf x
  refine ⟨δ.restrictScalars C, f.comp (r.restrictScalars C),h1,?_,?_,?_⟩
  · change f (r ((algebraMap F K a)⁻¹)) ≠ 0
    rw [h2,← map_natCast (algebraMap C k),hfix]
    exact Nat.cast_ne_zero.mpr hN.ne'
  · change f (r (δ z)) = 0
    rw [h3,map_zero]
  intro i
  obtain ⟨m,hm⟩ := h4 i
  refine ⟨m,?_⟩
  change f (r (δ (y i)/y i)) = (m:C)
  rw [hm,← map_intCast (algebraMap C k),hfix]
end EAC.ResultI.Count.HP.Path.Residue
end
