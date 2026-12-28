import RelayMeetingPlayNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def leadWinsOn (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) : Prop :=
  ∃ f, LeadCausal V f ∧
    ∀ y, V.mem y (V.power V.omega) → P (V.app f y) y

def replyWinsOn (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) : Prop :=
  ∃ g, ReplyCausal V g ∧
    ∀ x, V.mem x (V.power V.omega) → P x (V.app g x)

/-- Realization of the opposing strategies forbids two complementary
avoidance witnesses in the actual collapse extension. -/
theorem no_opposite_avoidance {E : ZFCModel.{0}} {T U : E.obj → E.obj → Prop}
    (covers : ∀ x y, E.mem x (E.power E.omega) →
      E.mem y (E.power E.omega) → T x y ∨ U x y)
    (a : replyWinsOn E (fun x y => ¬T x y))
    (b : leadWinsOn E (fun x y => ¬U x y)) : False := by
  obtain ⟨g,rg,ga⟩ := a
  obtain ⟨f,lf,fb⟩ := b
  obtain ⟨x,y,xr,yr,j,k⟩ := internal_strategies_meet lf rg
  have nt := ga _ xr
  have nu := fb _ yr
  rw [k] at nt
  rw [j] at nu
  exact (covers x y xr yr).elim nt nu

/-- The final logical join in the complementing-tree argument. The two
forcing dichotomies must be proved independently; they are not consequences
of the finite strategy construction or of this theorem. -/
theorem decision_from_complementing_collapse {V E : ZFCModel.{0}}
    {P : V.obj → V.obj → Prop} {T U : E.obj → E.obj → Prop}
    (covers : ∀ x y, E.mem x (E.power E.omega) →
      E.mem y (E.power E.omega) → T x y ∨ U x y)
    (left : leadWinsOn V P ∨ replyWinsOn E (fun x y => ¬T x y))
    (right : replyWinsOn V (fun x y => ¬P x y) ∨ leadWinsOn E (fun x y => ¬U x y)) :
    leadWinsOn V P ∨ replyWinsOn V (fun x y => ¬P x y) := by
  rcases left with h|a
  · exact Or.inl h
  rcases right with h|b
  · exact Or.inr h
  exact (no_opposite_avoidance covers a b).elim

end IU13B2.Dyadic.InternalTree.Loom
