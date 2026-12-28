import IUA41Pull
import IUA41Mix

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41


abbrev Triple := Cantor × Cantor × Cantor
abbrev Params (ι : Type) := Coeff ι × Oct

namespace Shear

open Oct

def xy (f : Cantor → Cantor) (u : Triple) : Triple := (u.1 + f u.2.1, u.2.1, u.2.2)
def yz (f : Cantor → Cantor) (u : Triple) : Triple := (u.1, u.2.1 + f u.2.2, u.2.2)
def zx (f : Cantor → Cantor) (u : Triple) : Triple := (u.1, u.2.1, u.2.2 + f u.1)
def xz (f : Cantor → Cantor) (u : Triple) : Triple := (u.1 + f u.2.2, u.2.1, u.2.2)
def yx (f : Cantor → Cantor) (u : Triple) : Triple := (u.1, u.2.1 + f u.1, u.2.2)
def zy (f : Cantor → Cantor) (u : Triple) : Triple := (u.1, u.2.1, u.2.2 + f u.2.1)

variable {ι : Type} [Fintype ι] (p : ι → Operator) (t : Cantor)

def lin (a : Params ι) (v : Cantor) : Cantor := Coeff.mix p a.1 v + scale a.2 t

theorem lin_add (a b : Params ι) (v : Cantor) :
    lin p t (a+b) v = lin p t a v + lin p t b v := by
  simp only [lin, Prod.fst_add, Prod.snd_add, Coeff.plus, scale_add]
  abel

def A : Family (Params ι) Triple where
  move a := xy (lin p t a)
  zero u := by simp [xy, lin, Coeff.zero, scale_zero]
  plus a b u := by simp only [xy, lin_add, add_assoc]
  inv a u := by simp only [xy, cancel_right]

def B : Family Oct Triple where
  move b := yz (scale b)
  zero u := by simp [yz, scale_zero]
  plus a b u := by simp only [yz, scale_add, add_assoc]
  inv a u := by simp only [yz, cancel_right]

def C : Family Oct Triple where
  move c := zx (scale c)
  zero u := by simp [zx, scale_zero]
  plus a b u := by simp only [zx, scale_add, add_assoc]
  inv a u := by simp only [zx, cancel_right]

/-- The dummy translation parameter is retained in the first commutator
family, to make right multiplication literally a permutation of parameters. -/
def AB : Family (Params ι) Triple where
  move a := xz (Coeff.mix p a.1)
  zero u := by simp [xz, Coeff.zero]
  plus a b u := by simp only [xz, Prod.fst_add, Coeff.plus, add_assoc]
  inv a u := by simp only [xz, cancel_right]

def AC : Family (Params ι) Triple where
  move a := zy (lin p t a)
  zero u := by simp [zy, lin, Coeff.zero, scale_zero]
  plus a b u := by simp only [zy, lin_add, add_assoc]
  inv a u := by simp only [zy, cancel_right]

def BC : Family Oct Triple where
  move c := yx (scale c)
  zero u := by simp [yx, scale_zero]
  plus a b u := by simp only [yx, scale_add, add_assoc]
  inv a u := by simp only [yx, cancel_right]

def pairAB : Exchange (A p t) B where
  Z := AB p
  card := card
  k b := Prod.map (Coeff.right b) id
  bij b h := (Coeff.right_bij b h).prodMap Function.bijective_id
  left i j u := by
    simp only [A, AB, xy, xz, Prod.mk.injEq, and_true]
    abel
  right _ _ _ := rfl
  exch a b u := by
    simp only [A, B, AB, xy, yz, xz, lin, Prod.map_fst, Coeff.right_rule, Coeff.additive,
      Prod.mk.injEq, and_true]
    rw [add_comm (Coeff.mix p a.1 u.2.1) (Coeff.mix p a.1 (b.scale u.2.2)),
      add_assoc (Coeff.mix p a.1 (b.scale u.2.2)) _ _, ← add_assoc (u.1 + _) _ _,
      cancel_right]

def pairAC : Exchange (A p t) C where
  Z := AC p t
  card := card
  k c := Prod.map (Coeff.left c) (mul c)
  bij c h := (Coeff.left_bij c h).prodMap (mul_bij c h)
  left _ _ _ := rfl
  right i j u := by
    simp only [C, AC, zx, zy, Prod.mk.injEq, true_and]
    abel
  exch a c u := by
    simp only [A, C, AC, xy, zx, zy, lin, Prod.map_fst, Prod.map_snd,
      Coeff.left_rule, scale_mul, add_scale, Prod.mk.injEq, true_and]
    abel

def pairBC : Exchange B C where
  Z := BC
  card := card
  k c := mul c
  bij c h := mul_bij c h
  left i j u := by
    simp only [B, BC, yz, yx, Prod.mk.injEq, true_and, and_true]
    abel
  right _ _ _ := rfl
  exch b c u := by
    simp only [B, C, BC, yz, zx, yx, Prod.mk.injEq, true_and, and_true, add_scale,
      comm c b, scale_mul]
    rw [add_comm (scale b u.2.2) _, ← add_assoc, cancel_right]

end Shear
end IUA41
