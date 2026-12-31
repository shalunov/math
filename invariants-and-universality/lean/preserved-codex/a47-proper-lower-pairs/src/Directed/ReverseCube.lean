import Directed.MaskDefect
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400

def back (c : Coins m) (F : Real M → N M) (i : N M) (x : Real M) :=
  mass c (fun y => F (patch i y x))

theorem backD (c : Coins m) (h : Measured F) : Scalar (back c F) :=
  fun {_} {_} {i} {x} a b => massD c (f:=fun z y => F (patch (i z) y (x z)))
    (h (patchD a.up (pointD c (Num.norm (V.last _))) b.up))

def Tail (i : N M) (F : Real M → N M) :=
  ∀ x y, (∀ j, i ≤ j → bit x j = bit y j) → F x = F y

theorem Tail.shift (h : Tail i F) (l : j < i) (x : Real M) : F (flip j x) = F x := by
  apply h
  intro k a
  rw [flip_bit,ite_eq_right (Ne.symm (ne_of_lt (tll l a)))]

theorem back_tail (c : Coins m) (F : Real M → N M) (i : N M) : Tail i (back c F i) := by
  intro x y h
  have e (z) : patch i z x = patch i z y := by
    apply Real.by_bit
    intro k
    rw [patch_bit,patch_bit]
    rcases total i k with l|l
    · rw [h k l]
    rw [ite_eq_left l,ite_eq_left l]
  simp only [back,e]

theorem back_win (c : Coins m) (v : Window c.width F) (i : N M) :
    Window c.width (back c F i) := by
  intro x y h
  exact congrArg (mass c) (funext (fun z => patch_local i z v x y h))

theorem back_start (c : Coins m) (F : Real M → N M) : back c F 0 = scale m F := by
  funext x
  have e (z) : patch 0 z x = x :=
    Real.by_bit (fun k => by rw [patch_bit,ite_eq_right (lt0 _)])
  simp only [back,e]
  rfl

theorem back_end (c : Coins m) (v : Window c.width F) (l : c.width ≤ i) :
    back c F i = fun _ => mass c F := by
  funext x
  have e (z) : F (patch i z x) = F z :=
    v _ _ (fun k a => by rw [patch_bit,ite_eq_left (tll a l)])
  simp only [back,e]

theorem back_pair (c : Coins m) (u : Measured F) (w : Window c.width F)
    (i : N M) (x : Real M) :
    back c F (S i) x + back c F (S i) x = back c F i x + back c F i (flip i x) := by
  have t j y : Measured (fun z => F (patch j z y)) :=
    fun z => u (patchD (Num.const _) z (RV.const y))
  have v : Window c.width (fun z => F (patch (S i) z x)) := by
    intro y z h
    apply w
    intro k a
    rw [patch_bit,patch_bit,h _ a]
  have a := congrArg (mass c) (funext (fun y => pair_patch i F y x))
  rw [mass_plus c (t _ _) (H:=fun y => F (patch (S i) (flip i y) x))
    (fun y => t (S i) x (flipD _ y)),mass_plus c (t _ _) (t _ _),
    flip_mass c (t _ _) v i] at a
  exact a

end PrefixGap

end Directed
