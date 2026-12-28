import ConjugationTheory1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

def Test (μ : V.obj → V.obj → V.obj) (p n q r w : V.obj) :=
  let t := μ (μ p w) n
  μ t p = μ p w ∧ μ t q = μ q w ∧ μ t r ≠ μ r w

def checks (V : ZFCModel.{0}) : TestsAt V where
  tuples H := eight V (obj V H)
  zero H x y := mul V H (P₀ V x) (c₀ V y) = mul V H (c₀ V y) (P₀ V x)
  one H y z := mul V H (Z₁ V z) (c₀ V y) = mul V H (c₀ V y) (W₀ V z) ∧
    mul V H (U₀ V z) (c₀ V y) = mul V H (c₀ V y) (U₀ V z)
  test H x z d := Test (V:=V) (mul V H) (P₀ V x) (Z₀ V x) (Z₁ V z) (W₀ V z) (U₀ V d)
  dom := by
    intro _ _ _ h
    exact sqDF V (sqDF V (sqDF V (fieldDF V false h)))
  d0 := by
    intro _ _ _ _ _ h x y
    have a := hardDF V (fieldDF V false x)
    have b := softDF V (fieldDF V true y)
    exact DP.eq ((fieldDF V true h).ev (a.ordered b)) ((fieldDF V true h).ev (b.ordered a))
  d1 := by
    intro _ _ _ _ _ h y z
    have l := fieldDF V true h
    have a := softDF V (fieldDF V true y)
    have b := fieldDF V false z
    have k := hardDF V (fieldDF V true z)
    exact (DP.eq (l.ev ((argDF V b).ordered a)) (l.ev (a.ordered (resDF V b)))).both
      (DP.eq (l.ev (k.ordered a)) (l.ev (a.ordered k)))
  d2 := by
    intro _ _ _ _ _ _ h x z d
    have l := fieldDF V true h
    have p := hardDF V (fieldDF V false x)
    have n := softDF V (fieldDF V false x)
    have q := argDF V (fieldDF V false z)
    have r := resDF V (fieldDF V false z)
    have w := hardDF V (fieldDF V true d)
    have t := l.ev ((l.ev (p.ordered w)).ordered n)
    exact (DP.eq (l.ev (t.ordered p)) (l.ev (p.ordered w))).both
      ((DP.eq (l.ev (t.ordered q)) (l.ev (q.ordered w))).both
       (DP.eq (l.ev (t.ordered r)) (l.ev (r.ordered w))).neg)

theorem impossible {Γ : Type} [Group Γ] {p q r w d t : Γ}
    (a : p*d = d*p) (b : q*d = d*r) (c : w*d = d*w)
    (e : t*p = p*w) (g : t*q = q*w) : t*r = r*w := by
  have u : t*d = d*t := by
    apply mul_right_cancel (b:=p)
    rw [mul_assoc,←a,←mul_assoc,e,mul_assoc,c,←mul_assoc,a,mul_assoc,←e,mul_assoc]
  apply mul_left_cancel (a:=d)
  rw [←mul_assoc,←u,mul_assoc,←b,←mul_assoc,g,mul_assoc,c,←mul_assoc,b,mul_assoc]

end Conjugation
end Interval
end IU1636.Relative
