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

def TwoStop : Prop :=
  ∃ (M : Stage) (R : ℕ) (s : Letter) (u v : Seed),
    let H := Subgroup.closure ({u,v} : Set Seed)
    Listed M ∧ Eligible M ∧ Kazhdan M.Q ∧ ¬ IsOfFinOrder (M.π u) ∧
    ¬ Commute (M.π v) (M.π u) ∧
    (∀ i j : ℤ, i ≠ 0 → MulAut.conj (M.π v) ((M.π u)^i) ≠ (M.π u)^j) ∧
    (H.map M.π).index = 0 ∧ LetterStop M R H s ∧
    ∀ m : ℕ, 0 < m → (M.π s.val)^m ∈ H.map M.π →
      ∀ K ≤ H.map M.π, M.π s.val ∈ normalizer K → Infinite K → IsCyclic K

theorem two_failure (bad : ¬ KazhdanExists) : TwoStop := by
  obtain ⟨M,ls,h,k,R,H,s,_,inf,nc,b⟩ := single_failure bad
  obtain ⟨u,hu,v,hv,t,y,z⟩ := subgroup_axes h inf nc
  let J := Subgroup.closure ({u,v} : Set Seed)
  have incl : J ≤ H := (closure_le _).mpr
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
  have q : LetterStop M R J s :=
    ⟨fun j => b.1 (Subgroup.map_mono incl j),fun x m => b.2 x (incl m)⟩
  refine ⟨M,R,s,u,v,ls,h,k,t,y,z,stop_index h q,q,?_⟩
  intro m l p K le n i
  by_contra e
  obtain ⟨a,ha,g⟩ := solve_normalized h le i e s n (m := m+m)
    (by omega) (by rw [pow_add]; exact mul_mem p p) R
  exact q.2 a ha g

end
end IU1077.Cap.Filling
