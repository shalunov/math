import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Group.Uniform

/-! Cardinality of finite prime-field supports and preservation of **exact**
prime exponent under an injective dense homomorphism into a normed group. -/

namespace IU179
universe u
open Cardinal
variable {E : Type u} [NormedAddCommGroup E] {ι : Type u}

theorem zmodSupports {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hi : #ι ≤ θ)
    (q : ℕ) (hq : q.Prime) : #(ι →₀ ZMod q) ≤ θ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have hq' : lift.{u} #(ZMod q) ≤ θ :=
    (lift_le_aleph0.mpr (lt_aleph0_of_finite _).le).trans hθ
  cases fintypeOrInfinite ι
  · rw [mk_finsupp_lift_of_fintype]
    exact (pow_le_pow_left' hq' _).trans (power_nat_le hθ)
  · rw [mk_finsupp_lift_of_infinite, lift_uzero]
    exact max_le hi hq'

theorem exponentFromDense {q : ℕ} (hq : q.Prime) (f : (ι →₀ ZMod q) →+ E)
    (hd : DenseRange f) (hi : Function.Injective f) (hne : Nonempty ι) :
    AddMonoid.exponent E = q ∧ ∀ x : E, q • x = 0 := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have he : ∀ x : E, q • x = 0 := by
    refine fun x => hd.induction_on (p := fun x => q • x = 0) x ?_ ?_
    · exact isClosed_eq (continuous_nsmul q) continuous_const
    · intro x
      rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  refine ⟨?_, he⟩
  have hdiv : AddMonoid.exponent E ∣ q :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr he
  refine (Nat.dvd_prime hq).mp hdiv |>.resolve_left ?_
  intro hone
  have h := (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero
    (G := E) (n := 1)).mp (dvd_of_eq hone) (f (Finsupp.single hne.some 1))
  rw [one_smul, ← map_zero f] at h
  have heq := congrArg (fun x : ι →₀ ZMod q => x hne.some) (hi h)
  simp at heq

end IU179

#print axioms IU179.zmodSupports
#print axioms IU179.exponentFromDense
