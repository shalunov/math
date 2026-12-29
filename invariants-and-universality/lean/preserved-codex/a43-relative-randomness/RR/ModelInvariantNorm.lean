import RR.ModelSummedCost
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

def pull (r : Rays M) (s : N M) (F : Real M → N M) (x : Real M) := F (r.act s x)
theorem pullM (r : Rays M) (s : N M) (u : Measured F) : Measured (pull r s F) :=
  fun x => u (r.actD (Num.const _) x)

theorem recode_mass (c : Coins m) (u : Measured F) (v : Window k F) (a : r.Reaches s k c.width) :
    mass c (pull r s F) = mass c F := by
  have y : (pull r s F) = fun x => F (r.clip s c.width x) :=
    funext fun x => (v _ _ (r.clip_prefix a x)).symm
  rw [y]
  exact reflect c (T:=r.clip s c.width) u (extend v a.1)
    (fun x => r.clipD _ _ x) (r.clip_inv _ _) (fun _ _ => r.clip_agree _)

theorem recode_dot (c : Coins m) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window k H) (a : r.Reaches s k c.width) :
    dot c (pull r s F) (pull r s H) = dot c F H :=
  recode_mass c (F:=fun x => times (F x) (H x)) (fun x => timesD (u x) (p x))
    (fun x y t => by simp only [v x y t,q x y t]) a
theorem recode_norm (c : Coins m) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window k H) (a : r.Reaches s k c.width) :
    norm c (pull r s F) (pull r s H) = norm c F H := by
  rw [norm,recode_dot c u v u v a,recode_dot c u v p q a,recode_dot c p q u v a,
    recode_dot c p q p q a]
  rfl

theorem full_split (c : Coins m) (r : Rays M) (s n : N M) (u : Measured F)
    (p : Measured U) (q : Measured W₁) {l a b : N M}
    (t : Credit c (part c F (rising r s) n) (flat c F n) U W₁ l a)
    (g : Credit c (part c F (except r s) n) (flat c F n) U W₁ l b) :
    Credit c (cond c F n) (cond c F 0) U W₁ l (plus a b) :=
  combine_credit (Scalar.row (partD c u (riseD r s)) n) (Scalar.row (flatD c u) n)
    p q (Scalar.row (partD c u (exceptP r s)) n) t g (cm _ u _) (cm _ u _)
    (split_cond c r s u n)
theorem pulled_split (c : Coins m) (r : Rays M) (s n : N M) (u : Measured F)
    (p : Measured U) (q : Measured W₁) {l a b : N M}
    (t : Credit c (pull r s (part c F (rising r s) n)) (pull r s (flat c F n)) U W₁ l a)
    (g : Credit c (pull r s (part c F (except r s) n)) (pull r s (flat c F n)) U W₁ l b) :
    Credit c (pull r s (cond c F n)) (pull r s (cond c F 0)) U W₁ l (plus a b) :=
  combine_credit (pullM r s (Scalar.row (partD c u (riseD r s)) n))
    (pullM r s (Scalar.row (flatD c u) n)) p q
    (pullM r s (Scalar.row (partD c u (exceptP r s)) n)) t g
    (pullM r s (cm _ u _)) (pullM r s (cm _ u _)) (fun _ => split_cond c r s u n _)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
