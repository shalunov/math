module
public import RelativeGlobalComparison14

@[expose] public section
noncomputable section
open Set Polynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra ℂ R]
    [Algebra R K] [Algebra ℂ K] [IsScalarTower ℂ R K] [FaithfulSMul R K] {k : ℕ}

theorem alg_of_equal_finite_degree {B E : Type} [CommRing B] [IsDomain B] [Field E]
    [Algebra ℂ B] [Algebra B E] [Algebra ℂ E] [IsScalarTower ℂ B E] [FaithfulSMul B E]
    {s : ℕ} (hb : Algebra.trdeg ℂ B = s) (he : Algebra.trdeg ℂ E = s) :
    Algebra.IsAlgebraic B E := by
  apply trdeg_eq_zero_iff.mp
  have eq := trdeg_add_eq ℂ B (A := E)
  rw [hb,he,Cardinal.add_eq_left_iff] at eq
  exact eq.resolve_left (fun h => (Cardinal.natCast_lt_aleph0 (n := s)).not_ge ((le_max_left ..).trans h))

theorem poly_base_degree (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] :
    Algebra.trdeg ℂ R[X] = Algebra.trdeg ℂ R + 1 := by
  rw [← trdeg_add_eq ℂ R,Polynomial.trdeg_of_isDomain]

/-- Elementary relative-dimension-one fact in the actual regular-function
    ring: every transcendental section is a parameter, i.e. all generic
    coordinates become algebraic over R[section]. -/
theorem relative_parameter_algebraic (hb : Algebra.trdeg ℂ R = k)
    (he : Algebra.trdeg ℂ K = (k+1:ℕ)) (u : K) (hu : Transcendental R u) :
    Algebra.IsAlgebraic (Algebra.adjoin R {u}) K := by
  let A := Algebra.adjoin R {u}
  let u' : A := ⟨u,Algebra.self_mem_adjoin_singleton R u⟩
  let f := aeval (R := R) u'
  have fi : Function.Injective f := by
    intro P Q h
    apply (transcendental_iff_injective.mp hu)
    exact (aeval_algHom_apply A.val u' P).trans ((congrArg A.val h).trans (aeval_algHom_apply A.val u' Q).symm)
  have fs : Function.Surjective f := by
    intro v
    obtain ⟨P,hP⟩ := Algebra.adjoin_mem_exists_aeval R (x := u) v.property
    refine ⟨P,Subtype.ext ?_⟩
    exact (aeval_algHom_apply A.val u' P).symm.trans hP
  have deg : Algebra.trdeg ℂ A = Algebra.trdeg ℂ R[X] :=
    le_antisymm (trdeg_le_of_surjective (f.restrictScalars ℂ) fs)
      (trdeg_le_of_injective (f.restrictScalars ℂ) fi)
  rw [poly_base_degree,hb,← Nat.cast_one (R := Cardinal),← Nat.cast_add] at deg
  exact alg_of_equal_finite_degree deg he

set_option maxHeartbeats 1600000 in
/-- Specialize any finite list of generically nonconstant functions on a
    relative curve, above all complex base points outside one principal
    divisor. Only the original finite degree strip, not reciprocal algebraicity
    or a smooth/flat-fiber hypothesis, is required. -/
theorem curve_open_of_degree {ι κ : Type} [Fintype ι] [Fintype κ]
    (hb : Algebra.trdeg ℂ R = k) (he : Algebra.trdeg ℂ K = (k+1:ℕ))
    (t : K) (ht : Transcendental R t)
    (z : ι → K) (u : κ → Algebra.adjoin R (range z))
    (hn : ∀ i, Transcendental R (u i).val) :
    ∃ d : R, d ≠ 0 ∧ ∀ σ : R →ₐ[ℂ] ℂ, σ d ≠ 0 →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L)
        (φ : Algebra.adjoin R (range z) →ₐ[ℂ] L),
        Algebra.trdeg ℂ L = 1 ∧ (∀ a : R, φ (algebraMap R _ a) = algebraMap ℂ L (σ a)) ∧
        ∀ i, Transcendental ℂ (φ (u i)) := by
  let f := (aeval (R := R) t).toRingHom
  let _ : Algebra R[X] K := f.toAlgebra
  let _ : IsScalarTower R R[X] K := IsScalarTower.of_algebraMap_eq fun x => (aeval_C t x).symm
  let _ : IsScalarTower ℂ R[X] K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply ℂ R R[X],← IsScalarTower.algebraMap_apply R R[X] K,← IsScalarTower.algebraMap_apply ℂ R K]
  let _ : FaithfulSMul R[X] K := (faithfulSMul_iff_algebraMap_injective ..).mpr (transcendental_iff_injective.mp ht)
  let _ : Algebra.IsAlgebraic R[X] K := alg_of_equal_finite_degree (by simp only [poly_base_degree,hb,Nat.cast_add,Nat.cast_one] : Algebra.trdeg ℂ R[X] = (k+1:ℕ)) he
  let H := Algebra.adjoin R[X] (range z)
  have sub : Algebra.adjoin R (range z) ≤ H.restrictScalars R :=
    Algebra.adjoin_le (fun _ hx => (Algebra.subset_adjoin hx : _ ∈ Algebra.adjoin R[X] (range z)))
  let j : Algebra.adjoin R (range z) →ₐ[ℂ] H :=
    { toFun := fun x => ⟨x.val,sub x.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := by apply Subtype.ext; rfl }
  have recip (i : κ) : IsAlgebraic (Algebra.adjoin R {(j (u i)).val}) (algebraMap R[X] K X) :=
    (relative_parameter_algebraic hb he _ (hn i)).isAlgebraic _
  obtain ⟨d,hd,reg⟩ := simultaneous_curve_place (R := R) z (j ∘ u) recip
  refine ⟨d,hd,fun σ hs => ?_⟩
  obtain ⟨L,_,_,φ,dim,coords,free⟩ := reg σ hs
  refine ⟨L,inferInstance,inferInstance,φ.comp j,dim,fun a => ?_,free⟩
  have e : j (algebraMap R (Algebra.adjoin R (range z)) a) = algebraMap R[X] H (C a) :=
    Subtype.ext (aeval_C t a).symm
  rw [AlgHom.comp_apply,e,coords]

end EAC.ResultI.Count.HP.Path.Relative
end
