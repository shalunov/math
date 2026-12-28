import ConjugationHorn1636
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

variable (G : GroupCode V)
theorem force {p q r w d t : V.obj} (hp : V.mem p G.carrier)
    (hq : V.mem q G.carrier) (hr : V.mem r G.carrier) (hw : V.mem w G.carrier)
    (hd : V.mem d G.carrier) (ht : V.mem t G.carrier)
    (a : mul V (code G) p d = mul V (code G) d p)
    (b : mul V (code G) q d = mul V (code G) d r)
    (c : mul V (code G) w d = mul V (code G) d w)
    (e : mul V (code G) t p = mul V (code G) p w)
    (g : mul V (code G) t q = mul V (code G) q w) :
    mul V (code G) t r = mul V (code G) r w := by
  have l {x y z u : Point G}
      (h : mul V (code G) x.v y.v = mul V (code G) z.v u.v) : x*y = z*u :=
    Point.ext ((atPoint G x y).symm.trans (h.trans (atPoint G z u)))
  have t := impossible (p:=(⟨p,hp⟩ : Point G)) (q:=⟨q,hq⟩) (r:=⟨r,hr⟩) (w:=⟨w,hw⟩)
    (d:=⟨d,hd⟩) (t:=⟨t,ht⟩) (l a) (l b) (l c) (l e) (l g)
  exact (atPoint G ⟨_,ht⟩ ⟨_,hr⟩).trans ((congrArg Point.v t).trans (atPoint G ⟨_,hr⟩ ⟨_,hw⟩).symm)

theorem excludes : (checks V).Excludes (code G) := by
  intro x y z d hx hy hz hd a b c e
  simp only [checks,code,obj,π₀_pair] at hx hy hz hd
  have m : OnSet V G.carrier (mul V (code G)) := by
    have r : OnSet V (obj V (code G)) (mul V (code G)) := (semi G).closed
    rw [obj,code,π₀_pair] at r
    exact r
  have p := first (first (first hx))
  have w := first (first (second hd))
  exact e.2.2 (force G p (first (second (first hz))) (second (second (first hz))) w
    (second (first (second hy))) (m (m p w) (second (first (first hx)))) a b.1 c.2 e.1 e.2.1)

end Conjugation
end Interval
end IU1636.Relative
