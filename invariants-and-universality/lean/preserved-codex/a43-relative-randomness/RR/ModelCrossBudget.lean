import RR.ModelScaling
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

theorem double_credit (c : Coins m) (f : Measured F) (h : Measured H)
    (u : Measured U) (w : Measured W₁) :
    Credit c F H U W₁ (plus 1 1) (plus (norm c F H) (norm c U W₁)) := by
  have y : Measured (fun x => plus (F x) (W₁ x)) := plusM f w
  have z : Measured (fun x => plus (H x) (U x)) := plusM h u
  have a := pair_bound c (F:=fun x => plus (F x) (W₁ x)) (H:=fun x => plus (H x) (U x)) y z
  simp only [dot_plus c f w (T:=fun x => plus (F x) (W₁ x)) y,
    dot_plus c h u (T:=fun x => plus (F x) (W₁ x)) y,
    dot_plus c h u (T:=fun x => plus (H x) (U x)) z,
    dot_plus c f w (T:=fun x => plus (H x) (U x)) z,
    dot_right c f w f,dot_right c f w h,dot_right c f w u,dot_right c f w w,
    dot_right c h u f,dot_right c h u h,dot_right c h u u,dot_right c h u w] at a
  rw [dot_comm c W₁ H,dot_comm c U F,dot_comm c W₁ F,dot_comm c U H] at a
  have one (x : N M) : times 1 x = x := (times_comm _ _).trans (times_one x)
  unfold Credit
  simp only [add_times,one]
  apply strip (d:=plus (plus (dot c F H) (dot c H F)) (plus (dot c U W₁) (dot c W₁ U)))
  refine ll (Or.inl ?_) (ll a (Or.inl ?_))
  · ac_rfl
  symm
  rw [add_swap (plus (dot c F H) (dot c H F))]
  calc
    _ = plus (plus (plus (dot c F H) (dot c H F)) (norm c F H))
          (plus (plus (plus (dot c U W₁) (dot c W₁ U)) (norm c U W₁))
            (plus (plus (dot c F W₁) (dot c H U)) (plus (dot c F W₁) (dot c H U)))) := by ac_rfl
    _ = _ := by
      rw [norm_eq c f h,norm_eq c u w]
      ac_rfl

theorem young (c : Coins m) (f : Measured F) (h : Measured H)
    (u : Measured U) (w : Measured W₁) (l : N M) :
    Credit c F H U W₁ (plus l l)
      (plus (times (times l l) (norm c F H)) (norm c U W₁)) := by
  have y := double_credit c (scaleM l f) (scaleM l h) u w
  unfold Credit at *
  rw [dot_scale c l f u,dot_scale c l h w,dot_scale c l f w,dot_scale c l h u,
    ← times_add,← times_add,Grid.chain, Grid.chain (plus 1 1) l,add_times,
    times_comm 1,times_one,norm_scale c l f h] at y
  exact y

variable {X Y₁ : Real M → N M} {l q d : N M}
theorem add_credit (f : Measured F) (h : Measured H)
    (u : Measured U) (w : Measured W₁) (x : Measured X) (y : Measured Y₁)
    (a : Credit c F H U W₁ l q) (b : Credit c X Y₁ U W₁ l d) :
    Credit c (fun z => plus (F z) (X z)) (fun z => plus (H z) (Y₁ z)) U W₁ l (plus q d) := by
  unfold Credit at *
  rw [dot_plus c f x u,dot_plus c h y w,dot_plus c f x w,dot_plus c h y u,
    add_swap,add_swap (dot c F W₁),times_add,times_add l (plus (dot c F W₁) (dot c H U)),
    add_swap (times l _)]
  exact sum_mono a b

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
