import Directed.Expense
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {r u v y₀ L : N M}
variable {p₁ p₂ p₃ p₄ : Γ → N M}
local instance : Std.Associative (times (M:=M)) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (times (M:=M)) := ⟨times_comm⟩
local infixl:70 " ⋆ " => times

theorem side_move (f : Fn M) (j i v r : N M) (a : Agree X Y m) :
    side f j i v X m r = side f j i v Y m r := by
  unfold side amt
  apply congrArg (fun p => size p (span f j))
  funext x
  apply propext
  exact and_congr_left' ⟨fun h d l => (a d l).symm.trans (h d l),
    fun h d l => (a d l).trans (h d l)⟩

theorem side_branch (f : Fn M) (j i v : N M) (a : Agree X Y m) (b : bit Y m = r) :
    side f j i v X m r = overlap f j i v Y (S m) := by
  unfold side overlap amt
  apply congrArg (fun p => size p (span f j))
  funext x
  apply propext
  constructor
  · rintro ⟨u,p,w⟩
    refine ⟨fun t l => ?_,w⟩
    rcases ltS.mp l with rfl|z
    · exact b.trans p.symm
    exact (a t z).symm.trans (u t z)
  rintro ⟨u,w⟩
  exact ⟨fun t l => (a t l).trans (u t (IU823FO.trans l (next _))),
    (u m (next _)).symm.trans b,w⟩

theorem factor_move (f : Fn M) (e : Bool) (j i v : N M) (a : Agree X Y m) :
    factor e f j i v X m = factor e f j i v Y m := by
  unfold factor
  rw [side_move _ _ _ _ _ a,side_move _ _ _ _ _ a,overlap_move _ _ _ _ a]

theorem expense_move (h : Inside f) (e : Bool) (j i v : N M) (a : Agree X Y m) :
    expense e f j i v X m = expense e f j i v Y m := by
  revert a
  apply IU823FO.D.ind (r:=fun m => Agree X Y m →
    expense e f j i v X m = expense e f j i v Y m) _ _ _ m
  · let n := Num.norm (V.root M)
    have t (x : Real M) := expenseD h e (Num.const j) (Num.const i) (Num.const v) (RV.const x) n
    exact (agreeD (RV.const _) (RV.const _) n).imp ((t X).eq (t Y))
  · intro _
    rw [expense_zero h,expense_zero h]
  intro n ih y
  have b := y.mono (le_of_lt (next _))
  rw [expense_s h,expense_s h,ih b,factor_move _ _ _ _ _ b]

theorem expense_push (h : Inside f) (e : Bool) (j i v : N M) (a : Agree X Y m) :
    expense e f j i v Y (S m) = expense e f j i v X m ⋆ factor e f j i v X m := by
  rw [expense_s h,expense_move h _ _ _ _ a,factor_move _ _ _ _ _ a]

end Predictor

end Directed
