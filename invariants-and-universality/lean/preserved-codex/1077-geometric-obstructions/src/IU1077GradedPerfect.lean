import IU1077NegativeConnectors
set_option autoImplicit false
namespace IU1077.Graded
open Presentation Function Subgroup
variable {Q : Type} [CommGroup Q]

theorem block_ratio (f : F₂ →* Q) (A T U : Word) (g : Q)
    (he : value f T = value f U * g) (l k : ℕ) :
    value f (blocks A T l k) = value f (blocks A U l k) * g^k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks,value,spell_append,map_mul] at ih he ⊢
    rw [ih,he,pow_succ]
    ac_rfl

namespace Parameters
variable (P : Parameters)

theorem letter_ratio (hd : 2 ≤ P.d) (f : P.GroupAtInfinity →* Q) (i : Fin 2) :
    f (P.limitMap (FreeGroup.of i)) ^ P.gaps = 1 := by
  obtain ⟨A,ha,hp⟩ := P.rank_one i
  have hlen : A.length = 1 := ha.1.1
  let v := f.comp P.limitMap
  have hrel (k : ℕ) (hk : 0 < k) (hle : k ≤ 2) :
      v (FreeGroup.of i) * value v (blocks A (negs i k) (P.n+i.val) P.gaps) = 1 := by
    have h := P.kill (k := 0) (e := (A,some (i,negs i k)))
      ⟨ha,P.negs_allowed hp hk (by rw [hlen,mul_one]; omega)⟩
    have h' : v (P.relation (A,some (i,negs i k))) = 1 := by
      rw [MonoidHom.comp_apply,h,map_one]
    rwa [second_word,map_mul] at h'
  have hs : value v (negs i 1) = value v (negs i 2) * v (FreeGroup.of i) := by
    change v (FreeGroup.of i)⁻¹ = v (spell ([(i,false)] ++ [(i,false)])) * _
    rw [spell_append,map_mul]
    change v (FreeGroup.of i)⁻¹ = v (FreeGroup.of i)⁻¹ * v (FreeGroup.of i)⁻¹ * _
    rw [map_inv,mul_assoc,inv_mul_cancel,mul_one]
  have h₁ := hrel 1 (by decide) (by decide)
  have h₂ := hrel 2 (by decide) le_rfl
  rw [block_ratio v A _ _ _ hs,← mul_assoc,h₂,one_mul] at h₁
  exact h₁

/-- The two specified rank-one relators per generator already kill the
abelianization in the presence of the prime exponent. -/
theorem perfect (hd : 2 ≤ P.d) (hg : 0 < P.gaps) (hp : P.gaps < P.p.val) :
    Group.IsPerfect P.GroupAtInfinity := by
  have hcop := P.p.property.coprime_iff_not_dvd.mpr
    (show ¬ P.p.val ∣ P.gaps from fun h => hp.not_ge (Nat.le_of_dvd hg h))
  have hs (i : Fin 2) : P.limitMap (FreeGroup.of i) ∈
      (Abelianization.of : P.GroupAtInfinity →* _).ker := by
    apply MonoidHom.mem_ker.mpr
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_coprimes hcop
    · exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow,P.exponent,map_one])
    exact orderOf_dvd_of_pow_eq_one (P.letter_ratio hd Abelianization.of i)
  exact ⟨(Abelianization.ker_of _).symm.trans (P.both_letters _ (hs 0) (hs 1))⟩

theorem no_finite_quotient (hd : 2 ≤ P.d) (hg : 0 < P.gaps) (hp : P.gaps < P.p.val)
    {V : Type} [Group V] [Finite V] (f : P.GroupAtInfinity →* V) (hf : Surjective f) :
    Subsingleton V := by
  have := P.perfect hd hg hp
  have := Group.IsPerfect.ofSurjective hf
  have : Fact (Nat.Prime P.p.val) := ⟨P.p.property⟩
  have hv : IsPGroup P.p.val V := by
    intro v
    obtain ⟨u,rfl⟩ := hf v
    exact ⟨1,by rw [pow_one,← map_pow,P.exponent,map_one]⟩
  by_contra hn
  have := not_subsingleton_iff_nontrivial.mp hn
  exact Group.IsPerfect.not_isNilpotent V hv.isNilpotent

theorem collapse_or_infinite (hd : 2 ≤ P.d) (hg : 0 < P.gaps) (hp : P.gaps < P.p.val) :
    Subsingleton P.GroupAtInfinity ∨ Infinite P.GroupAtInfinity := by
  by_cases h : Finite P.GroupAtInfinity
  · exact Or.inl (P.no_finite_quotient hd hg hp (MonoidHom.id _) surjective_id)
  exact Or.inr ⟨h⟩

end Parameters
end IU1077.Graded
