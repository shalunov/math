import IU1077CanonicalLimit
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Set Function Subgroup

variable (P : Parameters)
def Represented (g : P.GroupAtInfinity) : Prop :=
  g = 1 ∨ ∃ (k : ℕ) (A : Word), A ∈ periods (P.q k) (k+1) ∧
    ∃ (u : P.GroupAtInfinity) (z : ℤ), g = u * (value P.limitMap A)^z * u⁻¹

theorem closed {g : P.GroupAtInfinity} (h : P.Represented g)
    (b : P.GroupAtInfinity) (m : ℤ) : P.Represented (b*g^m*b⁻¹) := by
  rcases h with rfl|⟨k,A,ha,u,z,rfl⟩
  · exact Or.inl (by simp)
  exact Or.inr ⟨k,A,ha,b*u,z*m,by rw [conj_zpow,zpow_mul,mul_inv_rev]; simp only [mul_assoc]⟩

theorem descend {k : ℕ} {A B : Word} {m : ℤ}
    (h : IsConj (value (P.q k) A) (value (P.q k) B ^ m))
    (hb : P.Represented (value P.limitMap B)) :
    P.Represented (value P.limitMap A) := by
  obtain ⟨b,he⟩ := isConj_iff.mp h.symm
  have h' := congrArg (P.send k) he
  rw [map_mul,map_mul,map_inv,map_zpow,value_factor,value_factor] at h'
  rw [← h']
  exact P.closed hb _ _

theorem represent_word (w : Word) : P.Represented (value P.limitMap w) := by
  suffices h : ∀ n : ℕ, ∀ v : Word, v.length = n → P.Represented (value P.limitMap v) from
    h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff.mp hu]
      exact Or.inl (map_one _)
    | succ k =>
      by_cases h : primitiveAt (P.q k) (k+1) u
      · obtain ⟨A,hA,he⟩ := period_cover _ h
        have hrep : P.Represented (value P.limitMap A) :=
          Or.inr ⟨k,A,hA,1,1,by simp⟩
        rcases he with he|he
        · exact P.descend (k := k) (m := 1) (by rw [zpow_one]; exact he) hrep
        exact P.descend (k := k) (m := -1) (by rw [zpow_neg_one]; exact he) hrep
      obtain ⟨v,hv,m,hm⟩ :
          ∃ v : Word, v.length < k+1 ∧ ∃ m : ℤ, IsConj (value (P.q k) u)
            (value (P.q k) v ^ m) := by
        by_contra! hn
        exact h ⟨hu,hn⟩
      exact P.descend hm (ih _ hv v rfl)

theorem represent (g : P.GroupAtInfinity) : P.Represented g := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (N P.relator) g
  have h := P.represent_word a.toWord
  rw [value,spell,FreeGroup.mk_toWord] at h
  exact h

theorem exponent (g : P.GroupAtInfinity) : g ^ P.p.val = 1 := by
  rcases P.represent g with rfl|⟨k,A,ha,u,z,rfl⟩
  · exact one_pow _
  rw [conj_pow,← zpow_natCast,← zpow_mul,mul_comm z,zpow_mul,zpow_natCast,
    P.kill_period ha,one_zpow,mul_one,mul_inv_cancel]

theorem finite_order (g : P.GroupAtInfinity) : IsOfFinOrder g :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨_,P.p.property.pos,P.exponent g⟩

theorem cyclic_size {g : P.GroupAtInfinity} (h : g ≠ 1) :
    Nat.card (zpowers g) = P.p.val := by
  have : Fact P.p.val.Prime := ⟨P.p.property⟩
  rw [Nat.card_zpowers,orderOf_eq_prime (P.exponent g) h]

theorem power_disks (w : Word) :
    ∃ d, boundary P.relator d = (spell w)^P.p.val :=
  (exponent_disks _ _).mp P.exponent w

end
end IU1077.Graded.Parameters
