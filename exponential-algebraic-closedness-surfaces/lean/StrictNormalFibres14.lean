module
public import StrictNormalPlace14
@[expose] public section
noncomputable section
open Set Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Normal14
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [Algebra.IsIntegral R S]

def overPlace (σ : R →ₐ[ℂ] ℂ) (τ : S →ₐ[ℂ] ℂ) := ∀ u : R, τ (algebraMap R S u) = σ u

theorem map_root {σ : R →ₐ[ℂ] ℂ} {τ : S →ₐ[ℂ] ℂ} (h : overPlace σ τ) (a : S)
    (p : R[X]) (hp : aeval a p=0) : (p.map σ.toRingHom).eval (τ a)=0 := by
  have agree : (algebraMap ℂ ℂ).comp σ.toRingHom = τ.toRingHom.comp (algebraMap R S) :=
    RingHom.ext fun u => (h u).symm
  change (Polynomial.aeval (τ a)) (p.map σ.toRingHom)=0
  exact (map_aeval_eq_aeval_map agree p a).symm.trans (by rw [hp,map_zero])

theorem avoid_above_nonzero (a : S) (ha : a ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ (σ : R →ₐ[ℂ] ℂ), σ c ≠ 0 → ∀ τ : S →ₐ[ℂ] ℂ, overPlace σ τ → τ a ≠ 0 := by
  obtain ⟨P,hc,hP⟩ := (Algebra.IsIntegral.isIntegral (R := R) a).isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  exact ⟨P.coeff 0,hc,fun σ hs τ hτ e => hs (by simpa [e,Polynomial.coeff_zero_eq_eval_zero] using map_root hτ a P hP)⟩

theorem fibre_finite {ι : Type} [Finite ι] (z : ι → S) (gen : Algebra.adjoin ℂ (range z)=⊤)
    (σ : R →ₐ[ℂ] ℂ) : Finite {τ : S →ₐ[ℂ] ℂ // overPlace σ τ} := by
  classical
  let J i := ((minpoly R (z i)).map σ.toRingHom).roots.toFinset
  let sel (τ : {τ : S →ₐ[ℂ] ℂ // overPlace σ τ}) (i : ι) : J i := ⟨τ.val (z i), by
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) _)).map _).ne_zero).mpr
      (map_root τ.property (z i) _ (minpoly.aeval _ _))⟩
  apply Finite.of_injective sel
  intro a b e
  apply Subtype.ext
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨i,rfl⟩
  exact congrArg Subtype.val (congrFun e i)

theorem fibre_separator (σ : R →ₐ[ℂ] ℂ) [Finite {τ : S →ₐ[ℂ] ℂ // overPlace σ τ}]
    (τ : S →ₐ[ℂ] ℂ) (hτ : overPlace σ τ) :
    ∃ a : S, τ a ≠ 0 ∧ ∀ ω : S →ₐ[ℂ] ℂ, overPlace σ ω → ω a = τ a → ω=τ := by
  classical
  let P := {ω : S →ₐ[ℂ] ℂ // overPlace σ ω ∧ ω ≠ τ}
  let _ : Finite P := Finite.of_injective (fun p : P => (⟨p.val,p.2.1⟩ : {f : S →ₐ[ℂ] ℂ // overPlace σ f}))
    (fun _ _ h => Subtype.ext (congrArg (fun v : {f : S →ₐ[ℂ] ℂ // overPlace σ f} => v.val) h))
  let _ : Fintype P := Fintype.ofFinite _
  have sep (p : P) : ∃ a : S, τ a ≠ p.val a := by
    by_contra! h
    exact p.2.2 (AlgHom.ext fun v => (h v).symm)
  choose a ha using sep
  let f p := a p - algebraMap ℂ S (p.val (a p))
  let A := ∏ p : P,f p
  have nzero : τ A ≠ 0 := by
    simp only [A,f,map_prod,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (ha i))
  refine ⟨A,nzero,fun ω hω eq => ?_⟩
  by_contra ne
  let p : P := ⟨ω,hω,ne⟩
  have zero : ω A = 0 := by
    rw [show ω A = ∏ v : P, ω (f v) from map_prod ..]
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [f,p]
  exact nzero (eq.symm.trans zero)

end EAC.ResultI.Normal14
end
