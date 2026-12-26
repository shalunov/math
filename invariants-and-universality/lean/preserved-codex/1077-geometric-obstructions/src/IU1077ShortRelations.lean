import IU1077QuotientObstruction
set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Set Subgroup
variable {G : Type} [Group G]

namespace Tower
variable (A : Tower G) (W : Alphabet G) (e : ℕ → G)

def radius (i : ℕ) :=
  Nat.find (W.finite_request (A.finite_tests e W.ball_finite i) i)
theorem radius_covers (i : ℕ) :
    i ≤ A.radius W e i ∧ A.tests e W.ball i ⊆ W.ball (A.radius W e i) :=
  Nat.find_spec (W.finite_request (A.finite_tests e W.ball_finite i) i)

theorem short_relation (h : ¬ A.Protected e W.ball) :
    ∃ i, ∃ g ∈ W.ball (2*A.radius W e i), g ∉ A.N i ∧ g ∈ A.N (i+1) := by
  by_contra! hb
  apply h
  rintro i _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  have hl := (A.radius_covers W e i).2
  have hh := W.ball_mul (W.ball_inv (hl hu)) (hl hv)
  rw [← two_mul] at hh
  apply QuotientGroup.eq.mpr
  by_contra hn
  exact hb i _ hh hn (QuotientGroup.eq.mp he)

end Tower

namespace Choices
variable {W : Alphabet G} (c : Choices W)

/-- A literal short source word is newly killed by a normal closure in
one of the two prescribed operations. -/
def ShortRelation : Prop :=
  (∃ n, ∃ g ∈ W.ball (2*c.tower.radius W c.element (2*n)),
    (c.round n).π g ≠ 1 ∧ (c.round n).π g ∈ normalClosure
      ((c.round n).powerWords (c.element n) (c.root n) (c.m n))) ∨
  (∃ n, ∃ g ∈ W.ball (2*c.tower.radius W c.element (2*n+1)),
    (c.intermediate n).π g ≠ 1 ∧ ∃ f, c.force n = some f ∧
      (c.intermediate n).π g ∈ normalClosure
        ((c.intermediate n).forceWords W (c.H n) f))

theorem explicit_loss (h : ¬ c.tower.Protected c.element W.ball) : c.ShortRelation := by
  obtain ⟨i,g,hg,hn,hm⟩ := c.tower.short_relation W c.element h
  change g ∉ (c.stage i).N at hn
  change g ∈ (c.stage (i+1)).N at hm
  by_cases he : i%2 = 0
  · obtain ⟨n,rfl⟩ : ∃ n, i = 2*n := ⟨i/2,by omega⟩
    rw [stage_even] at hn
    rw [stage_odd] at hm
    exact Or.inl ⟨n,g,hg,fun e => hn ((QuotientGroup.eq_one_iff _).mp e),hm⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = 2*n+1 := ⟨i/2,by omega⟩
  rw [stage_odd] at hn
  rw [show 2*n+1+1 = 2*(n+1) by omega,stage_even,round] at hm
  change g ∈ (c.even (c.intermediate n) n).N at hm
  unfold even at hm
  cases hf : c.force n with
  | none => rw [hf] at hm; exact (hn hm).elim
  | some f =>
    rw [hf] at hm
    exact Or.inr ⟨n,g,hg,fun e => hn ((QuotientGroup.eq_one_iff _).mp e),f,hf,hm⟩

end Choices
end
end IU1077
