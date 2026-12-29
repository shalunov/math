import RR.ModelOneEdge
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

def constant (x : N M) (_ : Real M) := x
theorem constM (x : N M) : Measured (constant x) :=
  fun _ => Num.const _
theorem const_dot (c : Coins m) (u : Measured F) (a : N M) :
    dot c (constant a) F = times a (mass c F) :=
  sigma_times a (measured_in c u) m

theorem z_cond (c : Coins m) (F : Real M → N M) :
    cond c F 0 = constant (mass c F) :=
  funext (cond_zero c F)

theorem full_cond (c : Coins m) (v : Window k F) : cond c F k = scale m F :=
  funext (cond_full c v)

theorem end_dot (c : Coins m) (u : Measured F) (a : N M) :
    dot c (constant a) (scale m F) = times m (times (mass c F) a) := by
  rw [dot_comm,dot_scale c m u (constM a),dot_comm,const_dot c u,times_comm a]

theorem fixed_dot (c : Coins m) (a b : N M) :
    dot c (constant a) (constant b) = times m (times a b) := by
  rw [const_dot c (constM b)]
  change times a (times m b) = _
  ac_rfl

theorem endpoint_bound (c : Coins m) (u : Measured F) (v : Window k F) :
    endpoint c F k ≤ times (times m m) (dot c F F) := by
  unfold endpoint
  rw [full_cond c v,z_cond]
  have g := norm_eq c (scaleM m u) (constM (mass c F))
  rw [dot_scaled c m u u,dot_comm c (scale m F) (constant _),end_dot c u,fixed_dot] at g
  apply strip (d:=times m (times (mass c F) (mass c F)))
  rw [comm _ (times (times m m) _),←g,add_assoc]
  exact leQ _ _

theorem edge_scalar (c : Coins m) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window n H)
    (a : r.Reaches s k c.width) (b : n ≤ c.width) (l : N M) :
    times (plus l l) (times (times m m) (dot c (pull r s F) H)) ≤
    plus (times (plus l l) (times m (times (mass c F) (mass c H))))
      (plus (priceEdge c r s l H n) (priceEdge c r s l F k)) := by
  have y := edge_credit c u (extend v a.1) p (extend q b) a b l
  have t : pull r s (scale m F) = scale m (pull r s F) := rfl
  have g (x : N M) : pull r s (constant x) = constant x := rfl
  unfold Credit at y
  rw [full_cond c v,full_cond c q,z_cond,z_cond,g,t,
    dot_scaled c m (pullM r s u) p,fixed_dot,
    dot_comm c (scale m (pull r s F)) (constant _),
    end_dot c (pullM r s u),recode_mass c u v a,end_dot c p,
    times_comm (mass c H) (mass c F),times_add,times_add (plus l l) (times m _)] at y
  rw [comm (times _ (times (times m m) _)),add_assoc] at y
  exact strip y

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
