module
public import Steiner.SplittingGroup
public import Mathlib.RingTheory.Invariant.Galois

public import Steiner.RootLift
public import Steiner.RootPeriod
public import Steiner.FullAction

@[expose] public section

namespace Steiner.Arithmetic
open Polynomial
open scoped Pointwise
noncomputable section

lemma liftFrob {S : Type} [CommRing S] [IsDomain S] [Algebra.IsIntegral ℤ S]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G ℤ S]
    (p : Ideal ℤ) (P : Ideal S) [P.LiesOver p] [p.IsMaximal] [P.IsMaximal]
    (e : (ℤ ⧸ p) ≃+* ZMod 19) :
    ∃ g : G, ∀ x : S, Ideal.Quotient.mk P (g • x) = Ideal.Quotient.mk P x ^ (19^5) := by
  let : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let : Fintype (ℤ ⧸ p) := Fintype.ofEquiv (ZMod 19) e.symm.toEquiv
  have hc : Fintype.card (ℤ ⧸ p) = 19 := (Fintype.card_congr e.toEquiv).trans (ZMod.card _)
  let u := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ p) (S ⧸ P)
  obtain ⟨g,hg⟩ := Ideal.Quotient.stabilizerHom_surjective G p P (u^5)
  refine ⟨g.val,?_⟩
  intro x
  change Ideal.Quotient.stabilizerHom P p G g (Ideal.Quotient.mk P x) = _
  rw [hg]
  unfold u
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,hc]

set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 750000 in
lemma liftAutomorphism (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 19) E)
      (φ : integralClosure ℤ K →+* E) (g : K ≃ₐ[ℚ] K),
      ∀ (x y : integralClosure ℤ K), y.val = g x.val → φ y = (φ x)^(19^5) := by
  classical
  let S := integralClosure ℤ K
  let G := K ≃ₐ[ℚ] K
  have : Module.Finite ℤ S := IsIntegralClosure.finite ℤ ℚ K S
  have : IsFractionRing S K := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ K S
  let : MulSemiringAction G S := IsIntegralClosure.MulSemiringAction ℤ ℚ K S
  have : IsGaloisGroup G ℤ S := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  let p := Ideal.span {(19:ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by norm_num : (19:ℤ) ≠ 0)).mpr (by norm_num; decide)
  have : p.IsMaximal := hp.isMaximal (by
    intro eq
    have hh : (19:ℤ) ∈ p := Ideal.subset_span (by exact Set.mem_singleton _)
    rw [eq,Ideal.mem_bot] at hh; norm_num at hh)
  let e : (ℤ ⧸ p) ≃+* ZMod 19 := Int.quotientSpanNatEquivZMod 19
  have : FaithfulSMul ℤ S := (faithfulSMul_iff_algebraMap_injective ℤ S).mpr (by
    intro a b e
    apply (Int.cast_injective (α:=K))
    exact congrArg (fun x : S => x.val) e)
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=S) p
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver p := P.property.2
  have : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val p
  obtain ⟨g,hg⟩ := liftFrob G p P.val e
  let : Field (S ⧸ P.val) := Ideal.Quotient.field _
  let φ := (algebraMap (ℤ ⧸ p) (S ⧸ P.val)).comp e.symm.toRingHom
  refine ⟨S ⧸ P.val,inferInstance,φ.toAlgebra,Ideal.Quotient.mk P.val,g,?_⟩
  intro x y hy
  have eq : y = g • x := by
    apply Subtype.ext
    exact hy.trans (algebraMap_galRestrict_apply ℤ g x).symm
  rw [eq]
  exact hg x

end
end Steiner.Arithmetic


noncomputable section
namespace Steiner.Arithmetic.Certificate
open Polynomial Elim
open scoped Classical
variable {f : ℤ[X]} (h : Certificate f)
include h

set_option maxHeartbeats 1400000

/-- A lift of the fifth power of Frobenius at 19 fixes the root reducing
to zero and all five roots of the quintic. It exchanges the remaining two. -/
theorem swapExists (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [hs : Fact (((f.integralNormalization.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)).Splits)]
    (hn : Nat.card ((f.integralNormalization.map (algebraMap ℤ ℚ)).rootSet K) = 8) :
    ∃ g : (f.integralNormalization.map (algebraMap ℤ ℚ)).Gal,
    (Gal.galActionHom (f.integralNormalization.map (algebraMap ℤ ℚ)) K g).IsSwap := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let p := f.integralNormalization
  let q := p.map (algebraMap ℤ ℚ)
  let S := integralClosure ℤ K
  have hm : p.Monic := monic_integralNormalization h.nonzero
  have hK : (p.map (algebraMap ℤ K)).Splits := by
    have hq : (q.map (algebraMap ℚ K)).Splits := hs.out
    unfold q at hq
    rw [Polynomial.map_map,Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))
      (algebraMap ℤ K)] at hq
    exact hq
  have hS := splitsIntegral hm K hK
  obtain ⟨E,ef,ea,φ,g,hg⟩ := liftAutomorphism K
  have hE : (p.map (algebraMap ℤ E)).Splits := by
    have he := hS.map φ
    rw [Polynomial.map_map,Subsingleton.elim (φ.comp (algebraMap ℤ S)) (algebraMap ℤ E)] at he
    exact he
  obtain ⟨hl,hmap,ho,hz⟩ := h.resData hE
  obtain ⟨P,Q,hP,hQ,fp,fq,h₁,h₂⟩ := residuePowers (RingEquiv.refl (ZMod 19)) ho hz
  let ψ := fun x : q.rootSet K => φ (liftRoot hm x) / algebraMap ℤ E f.leadingCoeff
  let s := Gal.galActionHom q K (Gal.restrict q K g)
  refine ⟨Gal.restrict q K g,fromResidual hn hP hQ fp fq (fun y hy => (h₁ _ hy).2)
    (fun y hy => (h₂ _ hy).2) ψ s ?_ ?_⟩
  · intro x
    unfold ψ
    rw [div_pow,fixedInt,hg (liftRoot hm x) (liftRoot hm (s x)) (Gal.galActionHom_restrict q K g x)]
  intro y hy
  apply h.liftOctic hS φ hl hmap
  exact hy.elim (fun e => (h₁ _ e).1) (fun e => (h₂ _ e).1)

/-- Full symmetric group on the eight roots. The integral normalization
is the invertible rational substitution x ↦ leadingCoeff(f) · x. -/
theorem fullGroup :
    Nonempty ((f.integralNormalization.map (algebraMap ℤ ℚ)).Gal ≃* Equiv.Perm (Fin 8)) := by
  classical
  let q := f.integralNormalization.map (algebraMap ℤ ℚ)
  let K := q.SplittingField
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,SplittingField.instNormal q⟩
  let : Fact (Splits (q.map (algebraMap ℚ K))) := ⟨SplittingField.splits q⟩
  let : MulAction q.Gal (q.rootSet K) := Gal.galAction q K
  let : MulAction.IsPretransitive q.Gal (q.rootSet K) := Gal.galAction_isPretransitive q K h.irred
  let : FaithfulSMul q.Gal (q.rootSet K) := by
    constructor
    intro a b h
    apply Gal.galActionHom_injective (p:=q) (E:=K)
    exact Equiv.Perm.ext h
  have hd : q.natDegree = 8 := by
    unfold q
    rw [(monic_integralNormalization h.nonzero).natDegree_map,natDegree_integralNormalization,h.deg]
  have hn : Nat.card (q.rootSet K) = 8 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree h.irred.separable (SplittingField.splits q)).trans hd
  have h5 := divisibleFive (monic_integralNormalization h.nonzero) h.residue
  obtain ⟨g,hg⟩ := h.swapExists K hn
  have hb : Function.Bijective (Gal.galActionHom q K) :=
    ⟨Gal.galActionHom_injective q K,eightFull (G:=q.Gal) (g:=g) hn h5 hg⟩
  let e : q.rootSet K ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hn)
  let d : Equiv.Perm (q.rootSet K) ≃* Equiv.Perm (Fin 8) :=
    { e.permCongr with map_mul' := by intro x y; ext a; simp }
  exact ⟨(MulEquiv.ofBijective _ hb).trans d⟩

omit h in
lemma normalizationSplits {K : Type} [Field K] [CharZero K] (hf : f ≠ 0) :
    (f.integralNormalization.map (algebraMap ℤ K)).Splits ↔ (f.map (algebraMap ℤ K)).Splits := by
  let g := f.map (algebraMap ℤ K)
  have hl : algebraMap ℤ K f.leadingCoeff ≠ 0 := by simpa using leadingCoeff_ne_zero.mpr hf
  have hn : g ≠ 0 := (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)).mpr hf
  rw [← integralNormalization_map _ _ hl]
  refine ⟨unscale hn,fun hs => ?_⟩
  have h' := hs.scaleRoots g.leadingCoeff
  change (scaleRoots g g.leadingCoeff).Splits at h'
  rw [← integralNormalization_mul_C_leadingCoeff] at h'
  exact h'.of_dvd (mul_ne_zero (monic_integralNormalization hn).ne_zero
    (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))) (dvd_mul_right _ _)

omit h in
lemma splitMap (K : Type) [Field K] [Algebra ℚ K] (r : ℤ[X]) :
    (r.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) = r.map (algebraMap ℤ K) := by
  rw [Polynomial.map_map,Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]

/-- The same Galois group for the original polynomial, without
normalization. Each splitting field splits the other polynomial. -/
theorem originalGroup :
    Nonempty ((f.map (algebraMap ℤ ℚ)).Gal ≃* Equiv.Perm (Fin 8)) := by
  let p := f.map (algebraMap ℤ ℚ)
  let q := f.integralNormalization.map (algebraMap ℤ ℚ)
  let : Fact (Splits (q.map (algebraMap ℚ p.SplittingField))) := by
    constructor
    unfold q
    rw [splitMap,normalizationSplits h.nonzero,← splitMap]
    exact SplittingField.splits p
  let : Fact (Splits (p.map (algebraMap ℚ q.SplittingField))) := by
    constructor
    unfold p
    rw [splitMap,← normalizationSplits h.nonzero,← splitMap]
    exact SplittingField.splits q
  have : Normal ℚ p.SplittingField := SplittingField.instNormal p
  have : Normal ℚ q.SplittingField := SplittingField.instNormal q
  let m : p.Gal →* q.Gal := Gal.restrict q p.SplittingField
  let n : q.Gal →* p.Gal := Gal.restrict p q.SplittingField
  have hm : Function.Surjective m := Gal.restrict_surjective q _
  have hn : Function.Surjective n := Gal.restrict_surjective p _
  have hb := hm.bijective_of_nat_card_le (Nat.card_le_card_of_surjective _ hn)
  obtain ⟨e⟩ := h.fullGroup
  exact ⟨(MulEquiv.ofBijective _ hb).trans e⟩

end Steiner.Arithmetic.Certificate


namespace Steiner.Disphenoid
open Polynomial Elim
theorem octic_group : Nonempty ((octic (X : ℚ[X])).Gal ≃* Equiv.Perm (Fin 8)) := by
  have h := Arithmetic.exampleCertificate.originalGroup
  unfold Arithmetic.examplePoly at h
  rw [Arithmetic.octic_map] at h
  exact h
end Steiner.Disphenoid
