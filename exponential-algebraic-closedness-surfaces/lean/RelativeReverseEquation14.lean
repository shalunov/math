module
public import RelativeParameterPlace14

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

/-- A bivariate certificate making t algebraic over the field of u, with one
    explicit coefficient whose inverse prevents a specialization from turning
    the whole equation into zero. -/
structure ReverseEquation (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K]
    (t u : K) where
  p : Polynomial (Polynomial R)
  mark : ℕ
  nonzero : aeval u (p.coeff mark) ≠ 0
  root : p.eval₂ (aeval u).toRingHom t = 0

theorem reverseEquation_of_algebraic (t u : K) (alg : IsAlgebraic (Algebra.adjoin R {u}) t) :
    Nonempty (ReverseEquation R t u) := by
  classical
  let A := Algebra.adjoin R {u}
  let u' : A := ⟨u,Algebra.self_mem_adjoin_singleton R u⟩
  let f := aeval (R := R) u'
  have surj : Function.Surjective f := by
    intro y
    have hy := y.property
    change y.val ∈ Algebra.adjoin R {u} at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p,hp⟩ := hy
    refine ⟨p,Subtype.ext ?_⟩
    exact (aeval_algHom_apply A.val u' p).symm.trans hp
  obtain ⟨P,hP,ev⟩ := alg
  obtain ⟨Q,eq⟩ := map_surjective f.toRingHom surj P
  let i := P.natDegree
  have mapC : (algebraMap A K).comp f.toRingHom = (aeval (R := R) u).toRingHom := by
    ext j <;> simp [f,u']
  refine ⟨Q,i,?_,?_⟩
  · have h : f (Q.coeff i) ≠ 0 := by
      change f.toRingHom (Q.coeff i) ≠ 0
      rw [← coeff_map,eq,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hP
    intro he
    apply h
    apply Subtype.val_injective
    exact (DFunLike.congr_fun mapC (Q.coeff i)).trans he
  · change P.eval₂ (algebraMap A K) t = 0 at ev
    rw [← eq,eval₂_map,mapC] at ev
    exact ev

/-- Under specialization fixing the residue constants, the marked bivariate
    equation keeps its second coordinate transcendental whenever its first
    coordinate is; the argument does not invoke generic smoothness or an
    unproved assertion about all irreducible components. -/
theorem reverseEquation_persists {S L : Type} [CommRing S] [Algebra R S] [Field L]
    [Algebra ℂ L] (σ : R →+* ℂ) (φ : S →+* L)
    (agree : φ.comp (algebraMap R S) = (algebraMap ℂ L).comp σ)
    (t u : S) (p : Polynomial (Polynomial R)) (i : ℕ)
    (nz : φ (aeval u (p.coeff i)) ≠ 0) (root : p.eval₂ (aeval u).toRingHom t = 0)
    (ht : Transcendental ℂ (φ t)) : Transcendental ℂ (φ u) := by
  intro alg
  obtain ⟨c,hc⟩ := algebraic_constant alg
  let f := eval₂RingHom σ c
  have coeff : φ.comp (aeval (R := R) u).toRingHom = (algebraMap ℂ L).comp f := by
    ext1
    · apply RingHom.ext
      intro a
      simpa [f,RingHom.comp_apply] using DFunLike.congr_fun agree a
    · simpa [f,RingHom.comp_apply] using hc.symm
  have hp : p.map f ≠ 0 := by
    intro e
    have he : f (p.coeff i) = 0 := by simpa using congrArg (fun P : ℂ[X] => P.coeff i) e
    exact nz ((DFunLike.congr_fun coeff _).trans (by rw [RingHom.comp_apply,he,map_zero]))
  apply ht
  refine ⟨p.map f,hp,?_⟩
  change (p.map f).eval₂ (algebraMap ℂ L) (φ t) = 0
  rw [eval₂_map,← coeff,← hom_eval₂,root,map_zero]

end EAC.ResultI.Count.HP.Path.Relative
end
