import RR.ModelHighCap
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

variable {E A₀ : Real M} {o : N M}

def line (v i s : N M) := S (S (S (S (complementUnits v i s))))

theorem widthPC (v : Computes (Null M) α) (i : Computes (Null M) β)
    (s : Computes (Null M) γ) :
    Computes (Null M) (fun j => widthOf (α j) (β j) (γ j)) :=
  (v.left.add ((kon (S (S 1))).add i.succ).succ.succ).add s

theorem linePC (v : Computes (Null M) α) (i : Computes (Null M) β)
    (s : Computes (Null M) γ) :
    Computes (Null M) (fun j => line (α j) (β j) (γ j)) :=
  ((powerPC (widthPC v i s)).cut (powerPC s)).succ.succ.succ.succ

theorem trialsPC (b : N M) (c : Coins m) (a : Computes (Null M) α) (g : Computes (Null M) β) :
    Computes (Null M) (fun i => trials b c (α i) (β i)) :=
  mulPC (powerPC (depthPC c a)) (countPC b g)

theorem trial_power (d : N M) (c : Coins m) (t n : N M) :
    trials (eight (pow d)) c t n = pow (plus (depth c t) (times n (S (S (S d))))) := by
  rw [trials,eight_pow,volume_pow,pow_mul]

theorem line_gap (h : pow s = plus C (pow (cut s k))) (e : eighth M ≤ cut s k) :
    plus (S (S C)) (line v i s) < pow (widthOf v i s) := by
  have g : S (S (S (S (S (S (S 0)))))) < pow (eighth M) := by
    simp only [eighth,pow,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  have t := tll g (Radius.pow_mono e)
  have p := strictR C t
  simp only [ps,p0] at p
  rw [units_eq v i s,h,comm (plus C _),comm (S (S C)),line]
  simp only [sp,ps]
  have a := strictR (complementUnits v i s) (tll (next _) (le_of_lt p))
  simp only [ps] at a
  exact a

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
