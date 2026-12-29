import RR.ModelWordSum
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

open Path
variable {b : N M}

/-- Unnormalised walk, counted on the same literal words as the simulation. -/
def walk (r : Rays M) (b : N M) (F : Real M → N M) (n : N M) (x : Real M) :=
  totalWords b n (fun w => F (Path.act r.act w n x))

theorem walkD (r : Rays M) (b : N M) (u : Measured F) : Scalar (walk r b F) :=
  by
    intro Γ A I Y i x
    exact wordsD b (X:=fun t w => F (Path.act r.act w (I t) (Y t))) i
      (u (actD r.actD (Num.norm (V.last _)) i.up x.up))

theorem walk0 (r : Rays M) (b : N M) (F : Real M → N M) : walk r b F 0 = F := by
  funext x
  have h : (fun w => F (Path.act r.act w 0 x)) = (fun _ : N M => F x) :=
    funext fun _ => congrArg _ (act0 r.actD _ _)
  rw [walk,h,word_const,volume,iter_zero _ (vol_step _),times_comm,times_one]

theorem cons_act (r : Rays M) (n i w : N M) (x : Real M) :
    Path.act r.act (consWord n i w) (S n) x = Path.act r.act w n (r.act i x) := by
  obtain ⟨v,f,h⟩ := first_step r (consWord n i w) n x
  rw [cons_head] at h
  exact h.trans (Trial.same_path r.actD
    (fun j l => (f j l).trans (cons_tail i w l)) _).1

theorem walkS (r : Rays M) (b : N M) (u : Measured F) (n : N M) :
    walk r b F (S n) = neighbor r b (walk r b F n) := by
  funext x
  have y : Inside (fun w => F (Path.act r.act w (S n) x)) := graph_exists
    (u (actD r.actD (Num.norm (V.root M)) (Num.const _) (RV.const _)))
  rw [walk,words_step y]
  apply congrArg (sigma b)
  funext i
  apply word_eq
  intro w _
  rw [cons_act]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
