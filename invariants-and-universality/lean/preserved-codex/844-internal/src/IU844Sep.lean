import IU844Syntax
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {α : Type}

set_option maxHeartbeats 2000000
macro "fol_step" : tactic => `(tactic|
  first
  | assumption
  | apply FO.const
  | apply FO.proj
  | apply FO.lift
  | apply FO.mem
  | apply FO.eq
  | apply FO.conj
  | apply FO.disj
  | apply FO.neg
  | apply FO.iff
  | apply FO.imp
  | apply FO.ex
  | apply FO.all)

macro "fol" : tactic => `(tactic| repeat' fol_step)

namespace FO
variable {a b c : (α → M) → M}

theorem pair (ha : TermD a) (hb : TermD b) (hc : TermD c) :
    PredD (fun v => Pair (a v) (b v) (c v)) := by
  unfold Pair
  fol

theorem ordered (ha : TermD a) (hb : TermD b) (hc : TermD c) :
    PredD (fun v => Ordered (a v) (b v) (c v)) := by
  unfold Ordered
  have ha₂ := FO.lift (FO.lift ha)
  have hb₂ := FO.lift (FO.lift hb)
  have hc₂ := FO.lift (FO.lift hc)
  repeat' first | apply FO.pair | fol_step

theorem app (ha : TermD a) (hb : TermD b) (hc : TermD c) :
    PredD (fun v => App (a v) (b v) (c v)) := by
  unfold App
  repeat' first | apply FO.ordered | fol_step

end FO

namespace ZF
variable (h : ZF M)
include h

theorem sep (p : M → Prop) (a : M)
    (hp : PredD (fun v : Fin 1 → M => p (v 0))) :
    ∃ s, ∀ x, x ∈ᵐ s ↔ x ∈ᵐ a ∧ p x :=
  h.separation {x | p x} hp a

theorem diff (a b : M) : ∃ d, Diff a b d := by
  apply h.sep (fun x => ¬ x ∈ᵐ b) a
  fol

theorem imageIn (f a b : M) : ∃ s, ∀ y, y ∈ᵐ s ↔ y ∈ᵐ b ∧ ∃ x, x ∈ᵐ a ∧ App f x y := by
  apply h.sep (fun y => ∃ x, x ∈ᵐ a ∧ App f x y) b
  repeat' first | apply FO.app | fol_step

end ZF
end IU844
