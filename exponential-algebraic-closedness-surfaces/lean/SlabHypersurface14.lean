module
public import SlabTest14
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K : Type*} [Field K] {n : ℕ}

def polyAlgebra : MvPolynomial (Fin n) K →ₐ[K] LaurentRing K n where
  __ := polynomialIncl
  commutes' x := by
    change polynomialIncl (single 0 x) = single 0 x
    simp [incl_single]

theorem polyAlgebra_inj : Function.Injective (polyAlgebra (K := K) (n := n)) :=
  mapDomain_injective (R := K) exps_injective

/-- Generic integral codimension-one fiber has a genuine irreducible defining
    equation, not merely one polynomial known to vanish on it. -/
theorem integral_hypersurface (I : Ideal (LaurentRing K (n+1))) (hI : I.IsPrime)
    (lo : ∃ z : Fin n → LaurentRing K (n+1) ⧸ I, AlgebraicIndependent K z)
    (hi : ∀ z : Fin (n+1) → LaurentRing K (n+1) ⧸ I, ¬ AlgebraicIndependent K z) :
    ∃ F : LaurentRing K (n+1), Irreducible F ∧ I = Ideal.span {F} := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing K (n+1)) := laurent_ufd
  let π := Ideal.Quotient.mkₐ K I
  have hne : I ≠ ⊥ := by
    intro he
    have hiπ : Function.Injective π := by
      apply (injective_iff_map_eq_zero π).mpr
      intro x hx
      simpa [he] using Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact hi _ (((MvPolynomial.algebraicIndependent_X (Fin (n+1)) K).map' polyAlgebra_inj).map' hiπ)
  obtain ⟨F,hFI,hF⟩ := hI.exists_mem_prime_of_ne_bot hne
  refine ⟨F,hF.irreducible,le_antisymm (fun E hE => Ideal.mem_span_singleton.mpr ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFI))⟩
  by_contra h
  obtain ⟨z,hz⟩ := lo
  have hh := bad_codimension_two F E hF.irreducible h I hFI hE z hz
  omega

def skipCoordinate (i : Fin (n+1)) : (Fin n → ℤ) →+ (Fin (n+1) → ℤ) where
  toFun a := Fin.insertNth (α := fun _ => ℤ) i 0 a
  map_zero' := by ext j; induction j using i.succAboveCases <;> simp
  map_add' a b := by ext j; induction j using i.succAboveCases <;> simp

theorem skip_inj (i : Fin (n+1)) : Function.Injective (skipCoordinate i) := by
  intro a b e
  ext j
  simpa [skipCoordinate] using congrFun e (i.succAbove j)

theorem coset_exponent_lift {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (D : A →+ H) (c : Multiplicative A →* Kˣ) (F : K[A])
    (hinj : Set.InjOn D (↑F.coeff.support : Set A)) {a : H}
    (ha : a ∈ (coset D c F).coeff.support) : ∃ t ∈ F.coeff.support, D t = a := by
  classical
  rw [coset_support D c F hinj] at ha
  exact Finset.mem_image.mp ha

/-- Omitting a variable in which F has positive Newton width gives an actual
    injective Laurent coordinate algebra in the quotient, over the original
    coefficient field (no assumed dimension or geometric irreducibility). -/
theorem skip_in_hypersurface {F : LaurentRing K (n+1)} (hf : F ≠ 0) (i : Fin (n+1))
    (hi : 0 < directionalWidth (coordWeight i) F) :
    Function.Injective ((Ideal.Quotient.mkₐ K (Ideal.span {F})).comp
      (coset (skipCoordinate i) (1 : Multiplicative (Fin n → ℤ) →* Kˣ))) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  let D := skipCoordinate i
  let c : Multiplicative (Fin n → ℤ) →* Kˣ := 1
  let q := coset D c p
  have inj : Set.InjOn D (↑p.coeff.support : Set (Fin n → ℤ)) := (skip_inj i).injOn
  have hq : q ≠ 0 := coset_nonzero D c hn inj
  have hd : F ∣ q := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  obtain ⟨T,e⟩ := hd
  have ht : T ≠ 0 := fun eT => hq (by rw [e,eT,mul_zero])
  have wz : directionalWidth (coordWeight i) q ≤ 0 := by
    have h := width_of_interval (coordWeight i) hq (l := 0) (u := 0) (fun a ha => by
      change a ∈ (coset D c p).coeff.support at ha
      obtain ⟨a,_,rfl⟩ := coset_exponent_lift D c p inj ha
      simp [D,skipCoordinate,coordWeight])
    simpa using h
  rw [e,width_mul _ hf ht] at wz
  linarith only [wz,hi,width_nonneg (coordWeight i) ht]

/-- The actual fraction-field hypersurface selected by the slab theorem has
    relative dimension exactly r-1: independent parametrizing coordinates
    are exhibited, and no r-tuple in its coordinate algebra is independent. -/
theorem hypersurface_dimension {F : LaurentRing K (n+1)} (hf : Irreducible F) :
    (∃ z : Fin n → LaurentRing K (n+1) ⧸ Ideal.span {F}, AlgebraicIndependent K z) ∧
    ∀ m (z : Fin m → LaurentRing K (n+1) ⧸ Ideal.span {F}), AlgebraicIndependent K z → m ≤ n := by
  classical
  have ex : ∃ i, 0 < directionalWidth (coordWeight i) F := by
    by_contra! hn
    obtain ⟨a,c,hc,rfl⟩ := single_of_zero_width hf.ne_zero hn
    exact hf.not_isUnit (unit_single' a hc)
  obtain ⟨i,hi⟩ := ex
  have ind := ((MvPolynomial.algebraicIndependent_X (Fin n) K).map' polyAlgebra_inj).map'
    (skip_in_hypersurface hf.ne_zero i hi)
  refine ⟨⟨_,ind⟩,fun m z hz => ?_⟩
  have h := cut_dimension (Ideal.Quotient.mkₐ K (Ideal.span {F})) Ideal.Quotient.mk_surjective hf.ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton_self F)
    (fun _ => laurent_dim) z hz
  omega

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
