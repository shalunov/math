import Directed.ListStraightening
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

variable {R₁ : N M → N M → Real M → Prop}

theorem close_complement (a b c d ω : N M)
    (v : closeCounts a (a+b) c (c+d) ω) :
    closeCounts b (a+b) d (c+d) ω := by
  have z : Predictor.diff (b*(c+d)) (d*(a+b)) = Predictor.diff (a*(c+d)) (c*(a+b)) := by
    apply diff_unique
    rcases diff_spec (a*(c+d)) (c*(a+b)) with t|t
    · right;grind only
    left;grind only
  unfold closeCounts
  rw [z]
  exact v

theorem realized_together (h : RowsAt Φ D₀ f R₁) (w : ∀ j, j ≤ f j)
    (a : Together (pathTrack h X) (pathTrack h X)) :
    Together (realized h X) (realized h X) := by
  intro i t
  obtain ⟨n,b⟩ := a i t
  refine ⟨plus (S i) n,fun j l v u => ?_⟩
  have y := b j l (ll (leQ _ _) v) (ll (leQ _ _) u)
  have g := share_split (rowD h.test j) (h.clopen j (Cyl (Φ X) j))
    (ll (leP _ _) (ll v (w j))) X
  have q := share_split (rowD h.test l) (h.clopen l (Cyl (Φ X) l))
    (ll (leP _ _) (ll u (w l))) X
  have z : Agree X X i := fun _ _ => rfl
  change closeCounts (Predictor.share _ _ _ _ _ _) (amt _ _ i _)
    (Predictor.share _ _ _ _ _ _) (amt _ _ i _) _ at y
  change closeCounts (amt _ _ (S i) _) (amt _ _ i _) (amt _ _ (S i) _) (amt _ _ i _) _
  rcases alternatives X i with e|e
  · rw [←share_branch (R₁ j) _ _ z e,←share_branch (R₁ l) _ _ z e]
    exact y
  rw [g,q,←share_branch (R₁ j) _ _ z e,←share_branch (R₁ l) _ _ z e]
  rw [g,q] at y
  exact close_complement _ _ _ _ _ y

theorem trial_cauchy (h : Inside f) (v : Correct f k S₀ X) (l : i < k)
    (a : Together (actualTrack h i (S₀ i X) X) (actualTrack h i (S₀ i X) X)) :
    Together (trial h i X) (trial h i X) := by
  obtain ⟨b,w⟩ := v
  intro n t
  obtain ⟨s,z⟩ := a n t
  refine ⟨plus b (plus s (S n)),fun j m u r => ?_⟩
  have x := w j (ll (leP _ _) u) i l
  have y := w m (ll (leP _ _) r) i l
  have p := ll (leQ _ _) u
  have q := ll (leQ _ _) r
  have a := ll (leQ _ _) p
  have b := ll (leQ _ _) q
  simp only [trial,wt_actual x a,wt_actual x (le_of_lt (Sle.mp a)),
    wt_actual y b,wt_actual y (le_of_lt (Sle.mp b))]
  exact z j m (ll (leP _ _) p) (ll (leP _ _) q)

end Tensor

end Directed
