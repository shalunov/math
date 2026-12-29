import RR.ModelVoteLine
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

def signal (r : Rays M) (d : N M) (c : Coins m) (R : Op M)
    (v i s : N M) (Y : Real M) :=
  let n := widthOf v i s
  let b := eight (pow d)
  let t := tapeTime d n
  times (line v i s) (trials b c t n) < times (pow n) (successes r b c R Y v t n i)

theorem signal_test (r : Rays M) (d : N M) (sol : Solves c p q R)
    (v : Computes (Null M) α) (i : Computes (Null M) β) (s : Computes (Null M) γ) :
    Test (fun j => signal r d c R (α j) (β j) (γ j)) := by
  let b := eight (pow d)
  let n := fun j => widthOf (α j) (β j) (γ j)
  let t := fun j => tapeTime d (n j)
  let P := fun j z Y =>
    times (line (α j) (β j) (γ j)) (trials b c (t j) (n j)) < times (pow (n j)) z ∧
    z ≤ successes r b c R Y (α j) (t j) (n j) (β j)
  have u : Computes (Null M) n := widthPC v i s
  have a : Computes (Null M) t := tapeTimePC _ u
  have w : Test (fun j => P (lo j) (hi j)) :=
    (test_check (Check.lt ((mulPC (linePC v i s) (trialsPC b c a u)).ap ident.left)
      (mulPC (powerPC (u.ap ident.left)) ident.right))).both
        (successes_test r b sol (v.ap ident.left) (a.ap ident.left) (u.ap ident.left)
          (i.ap ident.left) ident.right)
  apply (Test.ex (F:=P) w).congr
  intro j Y
  exact ⟨fun ⟨_,p,q⟩ => tll p (left_mono _ q),fun h => ⟨_,h,refl _⟩⟩

theorem forces_signal (r : Rays M) (sol : Solves c p q R) (Y : Real M)
    (h : pow s = plus C (pow (cut s k))) (e : eighth M ≤ cut s k)
    (f : let n := widthOf v i s
         let b := eight (pow d)
         let t := tapeTime d n
         times (pow n) (failures r b c R Y v t n i) ≤ times (S (S C)) (trials b c t n)) :
    signal r d c R v i s Y := by
  let n := widthOf v i s
  let b := eight (pow d)
  let t := tapeTime d n
  apply (total _ _).resolve_left
  intro p
  have l := sum_mono f p
  rw [←times_add,comm (failures ..),balance r b sol,←add_times,trial_power] at l
  rw [times_comm (pow n),times_comm (plus (S (S C)) _)] at l
  exact nlt (strip_power _ l) (line_gap h e)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
