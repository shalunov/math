import RR.ModelCrossBudget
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

variable {X Y₁ : Real M → N M} {l q d : N M}

theorem credit_change (f : Measured F) (h : Measured H)
    (u : Measured U) (w : Measured W₁) (x : Measured X) (y : Measured Y₁)
    (a : Credit c F H U W₁ l q)
    (e : ∀ z, plus (F z) (Y₁ z) = plus (H z) (X z)) :
    Credit c X Y₁ U W₁ l q := by
  have b := congrArg (fun g => dot c g U) (funext e)
  have j := congrArg (fun g => dot c g W₁) (funext e)
  rw [dot_plus c f y u,dot_plus c h x u] at b
  rw [dot_plus c f y w,dot_plus c h x w] at j
  unfold Credit at *
  apply strip (d:=times l (plus (dot c F W₁) (dot c H U)))
  have z : plus (plus (dot c F W₁) (dot c H U)) (plus (dot c X U) (dot c Y₁ W₁)) =
      plus (plus (dot c F U) (dot c H W₁)) (plus (dot c X W₁) (dot c Y₁ U)) := by
    calc
      _ = plus (plus (dot c H U) (dot c X U)) (plus (dot c F W₁) (dot c Y₁ W₁)) := by ac_rfl
      _ = _ := by rw [←b,j]; ac_rfl
  rw [←times_add,z,times_add]
  exact ll (monoL _ a) (Or.inl (by ac_rfl))

theorem combine_credit (f : Measured F) (h : Measured H)
    (u : Measured U) (w : Measured W₁) (x : Measured X)
    (a : Credit c F H U W₁ l q) (b : Credit c X H U W₁ l d)
    {R T : Real M → N M} (r : Measured R) (t : Measured T)
    (e : ∀ z, plus (plus (F z) (X z)) (T z) = plus (plus (H z) (H z)) (R z)) :
    Credit c R T U W₁ l (plus q d) :=
  credit_change (F:=fun z => plus (F z) (X z)) (H:=fun z => plus (H z) (H z))
    (plusM f x) (plusM h h) u w r t (add_credit f h u w x h a b) e

theorem split_cond (c : Coins m) (r : Rays M) (s : N M) (u : Measured F)
    (n : N M) (x : Real M) :
    plus (plus (part c F (rising r s) n x) (part c F (except r s) n x)) (cond c F 0 x) =
    plus (plus (flat c F n x) (flat c F n x)) (cond c F n x) := by
  let B := part c F (rising r s)
  let C := part c F (except r s)
  let D₁ := flat c F
  let T := cond c F
  have a : Scalar B := partD c u (riseD _ _)
  have b : Scalar C := partD c u (exceptP _ _)
  have g : Scalar D₁ := flatD _ u
  have t : Scalar T := fun i y => condD _ u i y
  have p : Scalar (term c F (rising r s)) := termD c u (riseD _ _)
  have q : Scalar (term c F (except r s)) := termD c u (exceptP _ _)
  apply D.ind (r:=fun j =>
    plus (plus (B j x) (C j x)) (T 0 x) = plus (plus (D₁ j x) (D₁ j x)) (T j x)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (((a i (RV.const _)).add (b i (RV.const _))).add (Num.const _)).eq
      (((g i (RV.const _)).add (g i (RV.const _))).add (t i (RV.const _)))
  · unfold B C D₁ part flat
    rw [sum0 p,sum0 q,sum0 t]
  intro j ih
  unfold B C D₁ part flat at ih ⊢
  rw [sumS p,sumS q,sumS t]
  have z : plus (term c F (rising r s) j x) (term c F (except r s) j x) =
      plus (T j x) (T (S j) x) := by
    unfold T term rising except
    by_cases e : s = r.tag j
    · simp [e]
    simp [e,comm]
  rw [add_swap,z,add_swap (partialSum (cond c F) j x)]
  rw [add_assoc,comm (plus (T j x) (T (S j) x)),←add_assoc,ih]
  ac_rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
