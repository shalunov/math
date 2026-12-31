import Directed.PauseShell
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def stepTier (f : Fn M) (r b : N M) := S (plus b (shell f b (S (horizon (S r)))))
def tier (f : Fn M) := iter 0 (stepTier f)
def threshold (f : Fn M) (n : N M) := tier f (S (horizon (S n)))

theorem tierStep (h : Inside f) : Step (stepTier f) :=
  fun i b => (b.add (shellAtD h b (horizonD i.s).s)).s

theorem tier_in (h : Inside f) : Inside (tier f) :=
  graph_exists (Num.iter (s:=fun _ => stepTier f) (Num.const 0) (Num.norm (V.root M))
    (tierStep h (Num.norm (V.last _)).up (Num.norm (V.last _))))

theorem threshold_in (h : Inside f) : Inside (threshold f) :=
  graph_exists ((FnV.fixed (tier_in h)).call (horizonD (Num.norm (V.root M)).s).s)

theorem tier_up (h : Inside f) (i : N M) : tier f i < tier f (S i) := by
  rw [tier,iter_succ _ (tierStep h)]
  exact ltS.mpr (leP _ _)

theorem tier_mono (h : Inside f) (p : i ≤ j) : tier f i ≤ tier f j :=
  advance_le (tier_in h) (fun n => le_of_lt (tier_up h n)) p

theorem tier_cost (h : Inside f) (u : Inside a) (v : Inside b) (r : PlaysII f a b)
    (g : ∀ j, j ≤ i → a j ≤ tier f k) (l : i ≤ horizon (S k)) :
    stakes b i < tier f (S k) := by
  have y := shell_stakes h u v r g l
  rw [tier,iter_succ _ (tierStep h)]
  exact ltS.mpr (ll y (leQ _ _))

theorem tier_distinct (h : Inside f) (p : tier f i ≤ n) (q : n < tier f (S i))
    (r : tier f j ≤ n) (s : n < tier f (S j)) : i = j :=
  anti ((total _ _).resolve_right fun e => nlt p (tll s (tier_mono h (Sle.mpr e))))
    ((total _ _).resolve_right fun e => nlt r (tll q (tier_mono h (Sle.mpr e))))

end Game

end Observation

end Directed
