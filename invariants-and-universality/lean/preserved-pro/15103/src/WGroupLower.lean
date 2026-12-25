import WGroupCut
import WGroupRank
import WGroupDefs

open scoped Cardinal commutatorElement
universe u v
namespace Width

/-- A central extension of a two-step group with the stated strict block bound.
Neither the ambient group nor the quotient is required to have exponent p. -/
def GroupHost (H : Type v) [Group H] (I : Type u) : Prop :=
  ∃ (Q : Type v) (_q : Group Q) (π : H →* Q),
    Function.Surjective π ∧ (∀ x y : H, π x = 1 → ⁅x,y⁆ = 1) ∧ GroupBase Q I

def GroupExclusion (G : Type u) [Group G] (I : Type u) : Prop :=
  ∀ (H : Type v) [Group H], GroupHost H I →
    ∀ e : G →* H, ¬ Function.Injective e

theorem group_obstruction {G I : Type u} [Group G] [Infinite I] {p : ℕ}
    (hp : 0 < p) (power : ∀ x : G, x ^ p = 1) (diag : GroupDiag G I) :
    GroupExclusion.{u,v} G I := by
  intro H _ host e inject
  obtain ⟨Q, inst, π, _, central, D⟩ := host
  obtain ⟨a,b,w,t,hdiag,hoff,hmove⟩ := diag
  let φ := π.comp e
  have nw : φ w ≠ 1 := by
    intro h
    apply hmove
    apply inject
    rw [map_one, map_commutatorElement]
    exact central _ _ h
  obtain ⟨s,f,small,fix,mem⟩ := D.keep (φ w)
  let ψ := f.comp φ
  refine no_small_diagonal D.1 small (ψ ∘ a) (ψ ∘ b) (fun i => mem (φ (a i))) ?_ ?_ hp ?_
  · intro i
    rw [Function.comp_apply, Function.comp_apply, ← map_commutatorElement, hdiag]
    exact fun he => nw (fix.symm.trans he)
  · intro i j hij
    rw [Function.comp_apply, Function.comp_apply, ← map_commutatorElement,
      hoff i j hij, map_one]
  · intro i
    rw [Function.comp_apply, ← map_pow, power, map_one]

end Width
