module
public import Steiner.OrderEight
public import Steiner.FiniteTest
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

namespace Steiner.Arithmetic
open Polynomial

lemma notSolvableAux {q : ℚ[X]} (K : Type) [Field K] [Algebra ℚ K]
    (hi : Irreducible q) (hs : Splits (q.map (algebraMap ℚ K)))
    (hd : q.natDegree = 8) (hc : 5 ∣ Nat.card q.Gal) : ¬ Group.IsSolvable q.Gal := by
  classical
  let : Fact (Splits (q.map (algebraMap ℚ K))) := ⟨hs⟩
  let : MulAction.IsPretransitive q.Gal (q.rootSet K) := Gal.galAction_isPretransitive q K hi
  let : FaithfulSMul q.Gal (q.rootSet K) := by
    constructor
    intro a b h
    apply Gal.galActionHom_injective (p:=q) (E:=K)
    exact Equiv.Perm.ext h
  apply eightNotSolvable (q.rootSet K) _ hc
  rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hs,hd]

/-- Every root of a monic integer polynomial lies in the integral closure in
its splitting field. Thus it splits in every residue field above a prime. -/
theorem splitsIntegral {f : ℤ[X]} (hm : f.Monic) (K : Type) [Field K] [Algebra ℚ K]
    (hs : (f.map (algebraMap ℤ K)).Splits) :
    (f.map (algebraMap ℤ (integralClosure ℤ K))).Splits := by
  let S := integralClosure ℤ K
  let φ := algebraMap S K
  have he : (f.map (algebraMap ℤ S)).map φ = f.map (algebraMap ℤ K) := by
    rw [Polynomial.map_map]
    congr 1
  apply Splits.of_splits_map_of_injective (i:=φ) (show Function.Injective φ from
    fun _ _ h => Subtype.ext h) (by rw [he]; exact hs)
  rw [he]
  intro x hx
  have e := (mem_roots (hm.map _).ne_zero).mp hx
  have h : IsIntegral ℤ x := ⟨f,hm,(eval_map_algebraMap f x).symm.trans e⟩
  exact ⟨⟨x,h⟩,rfl⟩

theorem divisibleFive {f : ℤ[X]} (hm : f.Monic)
    (h : ∀ (F K : Type) [Field F] [Field K] [Algebra F K], (F ≃+* ZMod 19) →
      (f.map (algebraMap ℤ K)).Splits → 5 ∣ Module.finrank F K) :
    5 ∣ Nat.card (f.map (algebraMap ℤ ℚ)).Gal := by
  classical
  let q := f.map (algebraMap ℤ ℚ)
  let K := q.SplittingField
  let S := integralClosure ℤ K
  let G := K ≃ₐ[ℚ] K
  have hs : (f.map (algebraMap ℤ K)).Splits := by
    have hq : (q.map (algebraMap ℚ K)).Splits := SplittingField.splits q
    unfold q at hq
    rw [Polynomial.map_map,Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))
      (algebraMap ℤ K)] at hq
    exact hq
  have hz := splitsIntegral hm K hs
  change (f.map (algebraMap ℤ S)).Splits at hz
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,SplittingField.instNormal q⟩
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
  let ep : p.ResidueField ≃+* ZMod 19 :=
    (RingEquiv.ofBijective _ p.bijective_algebraMap_quotient_residueField).symm.trans
      (Int.quotientSpanNatEquivZMod 19)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Ideal.primesOver p S))
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver p := P.property.2
  let := Localization.AtPrime.algebraOfLiesOver p P.val
  change 5 ∣ Nat.card G
  rw [← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P.val G,Ideal.inertiaDeg_eq p P.val]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  apply h p.ResidueField P.val.ResidueField ep
  have hd := hz.map (algebraMap S P.val.ResidueField)
  rw [Polynomial.map_map] at hd
  convert hd using 2
  all_goals exact Subsingleton.elim _ _

end Steiner.Arithmetic
