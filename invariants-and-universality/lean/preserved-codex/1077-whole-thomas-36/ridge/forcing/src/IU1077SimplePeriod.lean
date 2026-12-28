import IU1077NormalSequence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

/-- An actual infinite simple periodic Kazhdan quotient preserving
an arbitrary finite test set. This statement controls finite subgroups
but does not require proper subgroups to be finite. -/
theorem simple_periodic (r : Reached L) {S : Set Seed} (hs : S.Finite) :
    ∃ M : Stage, L.N ≤ M.N ∧ keeps L M S ∧ Infinite M.Q ∧ IsSimpleGroup M.Q ∧
      icc M.Q ∧ Kazhdan M.Q ∧ (∀ x : M.Q, IsOfFinOrder x) ∧
      (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧ PrimeFinite M := by
  obtain ⟨e,_,_,he,_⟩ := seedWords.enumerate
  let F : Frame := ⟨L,r,S,hs⟩
  let A := normal_tower F e
  let M : Stage := ⟨A.total,A.totalNormal⟩
  obtain ⟨held,test⟩ := normal_protect F e
  have ready (i) : Eligible (normal_row F e i) := (normal_frames F e i).attained.ready
  have inf : Infinite A.Limit := A.limit_infinite e held (fun i => (ready i).infinite)
  have ic : icc A.Limit := A.limit_icc e held (fun i => (ready i).conjugates) he
  have finite (u : Seed) : ∃ i, IsOfFinOrder (A.atStage i u) := by
    obtain ⟨i,rfl⟩ := he u
    exact ⟨i+1,(normal_next F e i).2.2.1⟩
  have simple : IsSimpleGroup A.Limit := by
    apply limit_generators
    intro u
    obtain ⟨i,rfl⟩ := he u
    exact ⟨i+1,(normal_next F e i).2.2.2⟩
  have ax : ∀ x : M.Q, x ≠ 1 → PrimeOrbit x := limit_orbits A ready finite
  refine ⟨M,fun _ hg => ⟨0,hg⟩,test,inf,simple,ic,stage_property M,?_,ax,
    mixed_finite (L := M) (fun x nx _ => ax x nx)⟩
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective M.N x
  obtain ⟨i,b⟩ := finite u
  exact (A.finish i).isOfFinOrder b

theorem simple_seed (R : ℕ) :
    ∃ M : Stage, keeps origin M (seedWords.ball R) ∧ Infinite M.Q ∧ IsSimpleGroup M.Q ∧
      icc M.Q ∧ Kazhdan M.Q ∧ (∀ x : M.Q, IsOfFinOrder x) ∧
      (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧ PrimeFinite M := by
  obtain ⟨M,_,t⟩ := simple_periodic .start (seedWords.ball_finite R)
  exact ⟨M,t⟩

end
end IU1077.Cap.Filling
