import RR.ModelExpanded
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

variable {E : Real M → Prop}

def Supported (E : Real M → Prop) (F : Real M → N M) := ∀ x, ¬E x → F x = 0
theorem one_cross (c : Coins m) (p : Measured H) (a : N M) :
    dot c H (constant a) = times (mass c H) a := by
  rw [dot_comm,const_dot c p,times_comm]

theorem times_mass (c : Coins m) (a : N M) (p : Measured H) :
    mass c (fun x => times a (H x)) = times a (mass c H) :=
  sigma_times a (measured_in c p) m

theorem pairM (u : Measured F) (p : Measured H) :
    Measured (fun x => times (F x) (H x)) := fun x => timesD (u x) (p x)

theorem half_square (a b : N M) : times a b ≤ plus (times a a) (times b b) :=
  ll (leP _ _) (square_aux a b)

theorem masked_pair (t : Supported E F) (h : Supported E H) (x y : Real M) :
    times (F x) (H y) ≤ plus (times (times (F x) (F x)) (ind E y))
      (times (ind E x) (times (H y) (H y))) := by
  by_cases g : E x
  · by_cases j : E y
    · rw [ind,ite_eq_left j,ind,ite_eq_left g,times_one,times_comm 1,times_one]
      exact half_square _ _
    rw [h _ j,times_zero]
    exact zle _
  rw [t _ g,times0]
  exact zle _

theorem mask_row (c : Coins m) (u : Region M E) (p : Measured H)
    (t : Supported E F) (h : Supported E H) (x : Real M) :
    times (F x) (mass c H) ≤ plus (times (times (F x) (F x)) (mass c (ind E)))
      (times (ind E x) (dot c H H)) := by
  have w : Measured (fun y => times (H y) (H y)) := pairM p p
  have a : Measured (fun y => times (times (F x) (F x)) (ind E y)) :=
    scaleM _ (indM u)
  have b : Measured (fun y => times (ind E x) (times (H y) (H y))) :=
    scaleM _ (F:=fun y => times (H y) (H y)) w
  rw [←times_mass c _ p,←times_mass c _ (indM u),dot,
    ←times_mass c (H:=fun y => times (H y) (H y)) _ w,←mass_plus c a b]
  exact mass_mono c (scaleM _ p) (plusM
    (F:=fun y => times (times (F x) (F x)) (ind E y))
    (H:=fun y => times (ind E x) (times (H y) (H y))) a b) (masked_pair t h x)

theorem sparse_pair (c : Coins m) (u : Region M E) (v : Local c.width E)
    (f : Measured F) (p : Measured H) (t : Supported E F) (h : Supported E H) :
    times (mass c F) (mass c H) ≤ times (size E c.width) (plus (dot c F F) (dot c H H)) := by
  let Y := fun y => times (F y) (F y)
  have w : Measured Y := pairM f f
  have a : Measured (fun y => times (Y y) (mass c (ind E))) :=
    pairM w (constM _)
  have b : Measured (fun y => times (ind E y) (dot c H H)) :=
    pairM (indM u) (constM _)
  rw [←ind_mass c u v,times_add,times_comm (mass c (ind E)) (dot c F F)]
  change _ ≤ plus (times (mass c Y) _) _
  rw [←one_cross c f,←one_cross c w,←one_cross c (indM u)]
  unfold dot
  rw [←mass_plus c a b]
  apply mass_mono c
  · exact pairM f (constM _)
  · exact plusM (F:=fun y => times (Y y) (mass c (ind E)))
      (H:=fun y => times (ind E y) (dot c H H)) a b
  exact mask_row c u p t h

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
