import IU1077PowerTower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable (F : Frame) (e : ℕ → Seed) (he : Surjective e)

include he
theorem power_period (x : (powersTower F e).Limit) : IsOfFinOrder x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (powersTower F e).total x
  obtain ⟨i,rfl⟩ := he g
  exact ((powersTower F e).finish (i+1)).isOfFinOrder (row_step F e i).2.2.1

omit he in
theorem limit_orbits (A : Tower Seed) (ready : ∀ i, Eligible ⟨A.N i,A.normal i⟩)
    (period : ∀ u : Seed, ∃ i, IsOfFinOrder (A.atStage i u))
    (x : A.Limit) (nx : x ≠ 1) : PrimeOrbit x := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective A.total x
  obtain ⟨i,fin⟩ := period u
  have n (j : ℕ) : A.atStage j u ≠ 1 :=
    fun eq => nx ((congrArg (A.finish j) eq).trans (map_one _))
  have g := ready i
  have p := old_prime g (n _) fin
  have : Fact (Nat.Prime (orderOf (A.atStage i u))) := ⟨p⟩
  have o : orderOf (A.toLimit u) = orderOf (A.atStage i u) := by
    apply orderOf_eq_prime _ nx
    rw [← A.finish_at i,← map_pow,pow_orderOf_eq_one,map_one]
  refine ⟨(congrArg Nat.Prime o).mpr p,(congrArg Odd o).mpr (g.torsion _ (n _) fin).1,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := A.finish_onto i y
  obtain ⟨l,hl⟩ := mem_zpowers_iff.mp hy
  have t : A.finish i ((A.atStage i u)^l) =
      A.finish i (MulAut.conj v (A.atStage i u)) := by
    rw [MulAut.conj_apply,map_zpow,map_mul,map_mul,map_inv,A.finish_at]
    exact hl
  obtain ⟨j,r,eq⟩ := A.finish_eq.mp t
  rw [MulAut.conj_apply,map_zpow,map_mul,map_mul,map_inv,A.push_at] at eq
  have ft : IsOfFinOrder (A.atStage j u) := (A.push r).isOfFinOrder fin
  have m : A.push r v ∈ zpowers (A.atStage j u) :=
    old_normalizer (ready j) (n j) ft _ (mem_zpowers_iff.mpr ⟨_,eq⟩)
  obtain ⟨a,ha⟩ := mem_zpowers_iff.mp m
  have q := congrArg (A.finish j) ha
  rw [map_zpow,A.finish_at] at q
  have eq' : A.finish j (A.push r v) = A.finish i v := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (A.N i) v
    rfl
  exact mem_zpowers_iff.mpr ⟨_,q.trans eq'⟩

end
end IU1077.Cap.Filling
