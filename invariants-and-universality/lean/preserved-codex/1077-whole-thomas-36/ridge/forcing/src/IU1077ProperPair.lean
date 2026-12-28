import IU1077SimplePeriod
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def ProperPair (M : Stage) : Prop :=
  ∃ x y : M.Q, ¬ Commute x y ∧
    let H := Subgroup.closure ({x,y} : Set M.Q)
    H ≠ ⊤ ∧ Infinite H ∧ H.index = 0

theorem residual_pair (simple : IsSimpleGroup L.Q) (inf : Infinite L.Q)
    (ax : ∀ x : L.Q, x ≠ 1 → PrimeOrbit x) (pr : PrimeFinite L)
    (bad : ¬ QuasiFinite L.Q) : ProperPair L := by
  unfold QuasiFinite at bad
  push Not at bad
  obtain ⟨K,k,i⟩ := bad
  obtain ⟨⟨x,hx⟩,nx⟩ := exists_ne (1 : K)
  have n : x ≠ 1 := fun e => nx (Subtype.ext e)
  have ff := (ax x n).regular.finite_zpowers
  have ex : ∃ y ∈ K, y ∉ zpowers x := by
    by_contra! all
    apply i.not_finite
    exact Finite.of_injective (Subgroup.inclusion (show K ≤ zpowers x from fun y => all y))
      (Subgroup.inclusion_injective _)
  obtain ⟨y,hy,ny⟩ := ex
  have nc : ¬ Commute x y := by
    intro c
    apply ny
    exact (ax x n).rigid y (by rw [MulAut.conj_apply,← c.eq,mul_inv_cancel_right]; exact mem_zpowers _)
  let H := Subgroup.closure ({x,y} : Set L.Q)
  have le : H ≤ K := (closure_le _).mpr
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  have h : H ≠ ⊤ := fun g => k (top_unique (g.ge.trans le))
  refine ⟨x,y,nc,h,⟨?_⟩,?_⟩
  · intro f
    have cyc : IsCyclic H := by
      rcases pr H f with c|c
      · have := (Nat.card_eq_one_iff_unique.mp c).1
        exact ⟨1,fun u => ⟨0,Subsingleton.elim _ _⟩⟩
      have : Fact (Nat.card H).Prime := ⟨c⟩
      exact isCyclic_of_prime_card rfl
    have j := IsCyclic.isMulCommutative (α := H)
    exact nc (congrArg Subtype.val (j.is_comm.comm
      (⟨x,subset_closure (by simp)⟩ : H) ⟨y,subset_closure (by simp)⟩))
  change H.index = 0
  by_contra nz
  have : H.FiniteIndex := ⟨nz⟩
  have b : H.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with e|e
  · rw [e,Subgroup.index_bot,Nat.card_eq_zero_of_infinite] at b
    exact b rfl
  exact h (top_unique (e.ge.trans H.normalCore_le))

theorem simple_gap (fail : ¬ KazhdanExists) (R : ℕ) :
    ∃ M : Stage, keeps origin M (seedWords.ball R) ∧ Infinite M.Q ∧ IsSimpleGroup M.Q ∧
      icc M.Q ∧ Kazhdan M.Q ∧ (∀ x : M.Q, IsOfFinOrder x) ∧
      (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧ PrimeFinite M ∧ ProperPair M := by
  obtain ⟨M,c,i,s,j,k,p,o,f⟩ := simple_seed R
  exact ⟨M,c,i,s,j,k,p,o,f,residual_pair s i o f (fun q => fail ⟨M.Q,_,i,s,q,k⟩)⟩

end
end IU1077.Cap.Filling
