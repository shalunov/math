import RR.ModelMarkVote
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

variable {J : Bi M} {t v : N M}

theorem balance (r : Rays M) (b : N M) (sol : Solves c p q R)
    (Y : Real M) (v t n i : N M) :
    plus (successes r b c R Y v t n i) (failures r b c R Y v t n i) = trials b c t n := by
  let f := markCount r c R Y v t n i
  let g := missCount r c R Y v t n i
  have y : totalWords b n (fun w => plus (f w) (g w)) =
      totalWords b n (fun _ => pow (depth c t)) :=
    word_eq fun w _ => pieces (observeR r R Y v t n i w) (observeL sol _ _ _ _ _ _ _)
  rw [word_add b n (mark_in _ _ _ _ _ _ _ _) (miss_in _ _ _ _ _ _ _ _),word_const,times_comm] at y
  exact y

def positiveAt (J : Bi M) (v i : N M) (x y : Real M) :=
  ¬Agree (sample v) x (lo v) ∨ bit (J x y) i = 1

def EnclosesTrue (J : Bi M) (v i : N M) (B : Real M) :=
  ∀ x y, positiveAt J v i x y → ∃ j, rect B j x y

def response (R : Op M) (g : Real M → Real M) (x : Real M)
    (t n w : N M) := trial R (visible g x) t (Path.encode w n)

theorem observe_price (g : Real M → Real M) (r : Rays M) (v i : N M)
    (a : Distance (response R g x t n w) (J (Path.act r.act w n x)) t 1) :
    Price (observe r R (visible g x) v t n i w)
      (positiveAt J v i (Path.act r.act w n x)) t 1 ∧
    Price (fun y => ¬observe r R (visible g x) v t n i w y)
      (fun y => ¬positiveAt J v i (Path.act r.act w n x) y) t 1 := by
  let E := fun z : Real M => outside r w n v (visible g x) ∨ bit z i = 1
  have l : Region M E := fun z => (outsideD r (Num.const _) n v (visible g x)).or
    ((bitD z (Num.const _)).eq (Num.const _))
  have u : Inc E := fun _ _ h p => p.imp id (h _)
  have o : Overt E := fun x h => ⟨S i,fun y p => h.imp id
    (fun e => (p _ (next i)).symm.trans e)⟩
  have e : positiveAt J v i (Path.act r.act w n x) =
      (fun y => E (J (Path.act r.act w n x) y)) := by
    funext y
    unfold E positiveAt
    rw [outside_spec]
  rw [e]
  exact ⟨a.1 E l u o,flip_price (a.2 E l u o)⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
