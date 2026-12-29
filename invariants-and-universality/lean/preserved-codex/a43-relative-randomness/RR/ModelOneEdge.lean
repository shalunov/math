import RR.ModelInvariantNorm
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

def priceEdge (c : Coins m) (r : Rays M) (s l : N M) (F : Real M → N M) (k : N M) :=
  plus (times (times l l) (energy c F (except r s) k)) (endpoint c F k)

theorem priceEdgeD (c : Coins m) (r : Rays M) (l k : N M) (u : Measured F)
    {I : Γ → N M} (i : Num A I) :
    Num A (fun z => priceEdge c r (I z) l F k) :=
  (timesD (Num.const _) (exceptD c r u i (Num.const _))).add (Num.const _)

theorem edge_credit (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (q : Window c.width H)
    (a : r.Reaches s k c.width) (b : n ≤ c.width) (l : N M) :
    Credit c (pull r s (cond c F k)) (pull r s (cond c F 0))
      (cond c H n) (cond c H 0) (plus l l)
      (plus (priceEdge c r s l H n) (priceEdge c r s l F k)) := by
  have w : Measured (part c F (rising r s) k) := Scalar.row (partD c u (riseD _ _)) _
  have y : Measured (part c F (except r s) k) := Scalar.row (partD c u (exceptP _ _)) _
  have z : Measured (flat c F k) := Scalar.row (flatD c u) _
  have o : Orth c (pull r s (part c F (rising r s) k)) (pull r s (flat c F k))
      (part c H (rising r s) n) (flat c H n) := rising_orthogonal c u v p q a b
  have t := young c (Scalar.row (partD c p (exceptP r s)) n) (Scalar.row (flatD c p) n)
    (pullM r s w) (pullM r s z) l
  rw [recode_norm c w (partW c u (riseD r s) k) z (flatW c u k) a] at t
  have g := sym_credit (full_split c r s n p (pullM r s w) (pullM r s z)
    (orth_credit o.sym (plus l l)) t)
  rw [zp] at g
  have j := young c (pullM r s y) (pullM r s z) (cm c p n) (cm c p 0) l
  rw [recode_norm c y (partW c u (exceptP r s) k) z (flatW c u k) a] at j
  apply credit_raise (pulled_split c r s k u (cm c p n) (cm c p 0) g j)
  unfold priceEdge
  rw [add_swap,add_swap (times (times l l) (energy c H (except r s) n))]
  apply sum_mono (refl _)
  rw [comm (endpoint _ _ _)]
  exact sum_mono (masked_bound c u v (riseD r s) a.1) (refl _)

theorem left_mono (l : N M) {x y : N M} (t : x ≤ y) : times l x ≤ times l y := by
  rw [times_comm,times_comm l y]
  exact Grid.scaled_mono t l

theorem price_sum (c : Coins m) (r : Rays M) (u : Measured F) (v : Window c.width F)
    (a : k ≤ c.width) (b l : N M) :
    sigma b (fun s => priceEdge c r s l F k) ≤
    times (plus (times l l) b) (endpoint c F k) := by
  have g : Inside (fun s => times (times l l) (energy c F (except r s) k)) :=
    graph_exists (timesD (Num.const _) (exceptD c r u (Num.norm (V.root M)) (Num.const _)))
  unfold priceEdge
  rw [sigma_add g (inside_const _),sigma_times _ (except_in c r u _),add_times]
  exact sum_mono (left_mono _ (exceptional_bound c r u v b a)) (refl _)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
