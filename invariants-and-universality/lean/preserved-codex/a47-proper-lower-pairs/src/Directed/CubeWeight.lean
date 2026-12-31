import Directed.ReverseCube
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

structure Weight (c : Coins m) where
  val : Real M → N M
  read : Measured val
  win : Window c.width val

namespace Weight
variable {c : Coins m}

def add (A B : Weight c) : Weight c where
  val x := plus (A.val x) (B.val x)
  read := plusM A.read B.read
  win x y e := by simp only [A.win _ _ e,B.win _ _ e]

def scalar (n : N M) (A : Weight c) : Weight c where
  val := scale n A.val
  read := scaleM n A.read
  win x y e := by simp only [scale,A.win _ _ e]

def proj (F : Weight c) (i : N M) : Weight c where
  val := back c F.val i
  read := Scalar.row (backD c F.read) _
  win := back_win c F.win i

def inner (A B : Weight c) := dot c A.val B.val

theorem sym (A B : Weight c) : inner A B = inner B A := dot_comm _ _ _

theorem inner_add (A B C : Weight c) : inner (A.add B) C = inner A C + inner B C :=
  dot_plus c A.read B.read C.read

theorem add_inner (A B C : Weight c) : inner A (B.add C) = inner A B + inner A C :=
  dot_right c B.read C.read A.read

theorem inner_scale (A B : Weight c) (q : N M) : inner (A.scalar q) B = q * inner A B :=
  dot_scale c q A.read B.read

theorem scale_inner (A B : Weight c) (q : N M) : inner A (B.scalar q) = q * inner A B := by
  rw [sym,inner_scale,sym]

theorem constant_proj (A B : Weight c) (h : ∀ x, B.val (flip i x) = B.val x) :
    inner (A.proj (S i)) B = inner (A.proj i) B := by
  apply dot_eq c (A.proj (S i)).read (A.proj (S i)).win (A.proj i).read
    (A.proj i).win B.read B.win i h
  intro x
  change plus (back _ _ _ _) (back _ _ _ (flip i x)) = _
  rw [(back_tail c A.val (S i)).shift (next i)]
  exact back_pair c A.read A.win _ _

theorem proj_tail (A B : Weight c) (h : Tail i B.val) :
    inner (A.proj i) B = m * inner A B := by
  apply D.ind (r:=fun j => j ≤ i → inner (A.proj j) B = m * inner A B) _ _ _ i (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const i)).imp ((dotScalar c (backD c A.read) B.read j).eq (Num.const _))
  · intro _
    change dot c (back c A.val 0) B.val = _
    rw [back_start]
    exact dot_scale c _ A.read B.read
  intro j t l
  rw [constant_proj A B (h.shift (Sle.mp l))]
  exact t (le_of_lt (Sle.mp l))

theorem nested (A B : Weight c) (l : i ≤ j) :
    inner (A.proj i) (B.proj j) = m * inner A (B.proj j) :=
  proj_tail A _ (fun x y t => back_tail c B.val j x y (fun _ a => t _ (ll l a)))

end Weight
end PrefixGap

end Directed
