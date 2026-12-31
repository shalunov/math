import CohenWords.Forward
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

variable {W : List Letter} {l : Letter} {J : ℕ → ℕ → Prop}

/-- A single search for all levels and all rectangles, with no advice from
the earlier tuple. The rows are valid for every actual V and all random S. -/
theorem tables (l : Letter) (A : Tape) (r e f : ℕ) (W : List Letter) :
    ∃ J, Selected W A (forward l A r e f) J ∧
      ∀ V S, MartinLofRelative (A ⊔ₜ V) S →
        ∃ n, ∀ d j, J (Nat.pair n d) j → ¬ TestHit l r (Input l A V) S (key n d j) := by
  obtain ⟨J,k⟩ := select_tables W (forward_open l A r e f)
  refine ⟨J,k,fun V S m => ?_⟩
  have h : Input l A V ≤ₜ A ⊔ₜ V := by
    cases l with
    | C => exact below_r _ _
    | L => exact .refl _
  exact avoids_level k (below_l _ _) (testhit_open _ _ h) (cheap_hit _ _ _) m

def Avoid (l : Letter) (A : Tape) (r e f : ℕ) (J : ℕ → ℕ → Prop) (n : ℕ) (xs : List Tape) :=
  ∃ V S, run e (data (bank A xs)) = data V ∧ run f (data (bank A xs)) = data S ∧
    ∀ d j, J (Nat.pair n d) j → ¬ TestHit l r (Input l A V) S (key n d j)

/-- All possible searches are fixed before level avoidance is used. -/
theorem witness_levels (l : Letter) (A : Tape) (r e f : ℕ) (W : List Letter) :
    ∃ J, Selected W A (forward l A r e f) J ∧
      (∀ xs V S, run e (data (bank A xs)) = data V → run f (data (bank A xs)) = data S →
        MartinLofRelative (A ⊔ₜ V) S → ∃ n, Avoid l A r e f J n xs) ∧
      ∀ n d, LocalHigh W d (Avoid l A r e f J n) →
        ¬ ∃ j, Accepts W A (forward l A r e f) d (key n d j) := by
  obtain ⟨J,t,g⟩ := tables l A r e f W
  refine ⟨J,t,?_,fun n d h => failed_search t (forward_open _ _ _ _ _) n d h ?_⟩
  · intro xs V S x y u
    obtain ⟨n,s⟩ := g V S u
    exact ⟨n,V,S,x,y,s⟩
  rintro xs _ ⟨V,S,x,y,a⟩ j p q
  exact a d j p ((forward_exact _ _ _ _ x y).mp q)

/-- On any actual total forward pair, the C table test is exactly
membership of the indicated row subject to the dyadic row cap. -/
theorem cat_table {e f : ℕ} (u : run e (data X) = data V) (v : run f (data X) = data S) :
    forward C A r e f X j ↔ tagPair j V S ∧ fairHaar {s | tagPair j V s} ≤ credit j :=
  (forward_exact _ _ _ _ u v).trans (category_hit _ _ _ _)

/-- A selected prefix of the actual target and a low reverse probability
suffice, even if the reverse program is partial on other fair tapes. -/
theorem mix_table {e f : ℕ} (u : run e (data X) = data V) (v : run f (data X) = data S)
    (z : run r (data (A ⊔ₜ V ⊔ₜ S)) = data Z)
    (t : tagWord j Z) (p : fairHaar (Law r j (A ⊔ₜ V)) < credit j) :
    forward L A r e f X j :=
  (forward_exact _ _ _ _ u v).mpr (reverse_hit z t p)

end CohenWords
