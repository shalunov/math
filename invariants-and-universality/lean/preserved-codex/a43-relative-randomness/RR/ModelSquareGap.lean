import RR.ModelGrowSum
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

theorem elementary (a b : N M) (h : a ≤ b) :
    plus (times a b) (times b a) ≤ plus (times a a) (times b b) := by
  obtain ⟨d,rfl⟩ := apart h
  simp only [times_add,add_times]
  have t := leP (plus (times a (plus a d)) (times (plus a d) a)) (times d d)
  simp only [times_add,add_times] at t
  exact ll t (Or.inl (by ac_rfl))

theorem square_aux (a b : N M) :
    plus (times a b) (times b a) ≤ plus (times a a) (times b b) := by
  rcases total a b with h|h
  · exact elementary a b h
  rw [comm,comm (times a a)]
  exact elementary b a (.inr h)

theorem pair_bound (c : Coins m) (u : Measured F) (v : Measured H) :
    plus (dot c F H) (dot c H F) ≤ plus (dot c F F) (dot c H H) := by
  have a {X Y : Real M → N M} (p : Measured X) (q : Measured Y) :
      Measured (fun x => times (X x) (Y x)) := fun x => timesD (p x) (q x)
  unfold dot
  rw [← mass_plus c (a u v) (a v u),← mass_plus c (a u u) (a v v)]
  exact mass_mono c
    (F:=fun x => plus (times (F x) (H x)) (times (H x) (F x)))
    (H:=fun x => plus (times (F x) (F x)) (times (H x) (H x)))
    (fun x => (a u v x).add (a v u x)) (fun x => (a u u x).add (a v v x))
    (fun _ => square_aux _ _)

def norm (c : Coins m) (F H : Real M → N M) :=
  cut (plus (dot c F F) (dot c H H)) (plus (dot c F H) (dot c H F))

theorem norm_eq (c : Coins m) (u : Measured F) (v : Measured H) :
    plus (plus (dot c F H) (dot c H F)) (norm c F H) = plus (dot c F F) (dot c H H) := by
  obtain ⟨d,h⟩ := apart (pair_bound c u v)
  rw [norm,h,cut_plus]

theorem norm_self (c : Coins m) (F : Real M → N M) : norm c F F = 0 :=
  (cut_le _ _).mpr (refl _)

theorem dot_right (c : Coins m) (u : Measured F) (v : Measured H) (p : Measured U) :
    dot c U (fun x => plus (F x) (H x)) = plus (dot c U F) (dot c U H) := by
  rw [dot_comm,dot_plus c u v p,dot_comm c U F,dot_comm c U H]

theorem plusM (u : Measured F) (v : Measured H) : Measured (fun x => plus (F x) (H x)) :=
  fun x => (u x).add (v x)

theorem orth_norm (c : Coins m) (u : Measured F) (v : Measured H)
    (a : Measured U) (b : Measured W₁) (w : Orth c F H U W₁) :
    norm c (fun x => plus (F x) (U x)) (fun x => plus (H x) (W₁ x)) =
    plus (norm c F H) (norm c U W₁) := by
  have z := Orth.sym w
  unfold Orth at w z
  apply cancel (a:=plus (dot c (fun x => plus (F x) (U x)) (fun x => plus (H x) (W₁ x)))
    (dot c (fun x => plus (H x) (W₁ x)) (fun x => plus (F x) (U x))))
  rw [norm_eq c (plusM u a) (plusM v b)]
  simp only [dot_plus c (T:=fun x => plus (F x) (U x)) u a (plusM u a),dot_plus c (T:=fun x => plus (H x) (W₁ x)) v b (plusM v b),
    dot_plus c (T:=fun x => plus (H x) (W₁ x)) u a (plusM v b),dot_plus c (T:=fun x => plus (F x) (U x)) v b (plusM u a),
    dot_right c u a u,dot_right c u a a,dot_right c u a v,dot_right c u a b,
    dot_right c v b u,dot_right c v b a,dot_right c v b v,dot_right c v b b]
  calc
    _ = plus (plus (plus (dot c F F) (dot c H H)) (plus (dot c U U) (dot c W₁ W₁)))
            (plus (plus (dot c F U) (dot c H W₁)) (plus (dot c U F) (dot c W₁ H))) := by ac_rfl
    _ = _ := by
      rw [w,z,←norm_eq c u v,←norm_eq c a b]
      ac_rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
