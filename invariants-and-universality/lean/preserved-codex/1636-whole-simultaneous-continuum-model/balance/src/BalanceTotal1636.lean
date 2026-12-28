import BalanceBlock1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

namespace Quad
variable {s : Letters G} {r t : Quad G}

theorem Fit.total_mul (p : Fit s r) (q : Fit s t) : (r*t).total = r.total * t.total := by
  obtain ⟨x,y,u,v,_⟩ := p
  obtain ⟨x',y',u',v',_⟩ := q
  change r.x*t.x*(r.u*t.u)⁻¹*(r.y*t.y*(r.v*t.v)⁻¹) = _
  rw [mul_inv_rev,mul_inv_rev,s.exchange (s.inverse u') (s.inverse u),
    s.exchange (s.inverse v') (s.inverse v),s.plane.add4 x' (s.inverse u),
    s.plane.add4 y' (s.inverse v),
    s.plane.add4 (s.add x' (s.inverse u')) (s.add y (s.inverse v))]

theorem Fit.total_inv (p : Fit s r) : (r⁻¹).total = r.total⁻¹ := by
  have t := p.total_mul p.inv
  change r.x*r.x⁻¹*(r.u*r.u⁻¹)⁻¹*(r.y*r.y⁻¹*(r.v*r.v⁻¹)⁻¹) = _ at t
  simp only [mul_inv_cancel,inv_one,mul_one] at t
  exact (inv_eq_of_mul_eq_one_right t.symm).symm

theorem Fit.trigger (p : Fit s r) (a : Quad G) : Fit s (act s.toCubic r a) := by
  obtain ⟨x,y,u,v,_⟩ := p
  exact ⟨s.pair _ _,s.pair _ _,s.pair _ _,s.pair _ _,u.1 _ _,u.1 _ _,v.1 _ _,v.1 _ _,
    (x.1 _ _).trans (u.1 _ _).symm,(u.1 _ _).trans (v.1 _ _).symm,
    fun z => (y.1 _ z).trans (v.1 _ z).symm⟩

theorem Fit.against (p : Fit s r) (k : Point G) :
    s.br r.total k = s.br r.x k * (s.br r.u k)⁻¹ := by
  obtain ⟨x,y,u,v,_,_,_,_,_,_,e⟩ := p
  rw [total,s.product _ (s.add y (s.inverse v)).1,s.product _ (s.inverse u).1,
    s.product _ (s.inverse v).1,s.neg,s.neg,e,mul_inv_cancel,mul_one]

abbrev control (s : Letters G) : Quad G := ⟨s.a,s.a⁻¹,1,1⟩
abbrev placed (x y : Point G) : Quad G := ⟨x,y,x,y⟩
abbrev marked (x : Point G) : Quad G := ⟨x,1,1,1⟩

theorem Fit.for_control (p : Fit s r) :
    (act s.toCubic r (control s)).total = 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,d⟩ := p
  simp only [total,s.trivial,s.minus,a,b,d,inv_one,mul_one,mul_inv_cancel]

theorem Fit.for_placed (p : Fit s r) (m n : Point G) :
    (act s.toCubic r (placed m n)).total = s.br r.total m := by
  have d := p.2.2.2.2.2.2.2.2.2.2
  rw [p.against]
  simp only [total,d,mul_inv_cancel,mul_one]

theorem Fit.for_marked (p : Fit s r) {m : Point G} (l : s.Layer m) :
    (act s.toCubic r (marked m)).total = 1 := by
  simp only [total,s.trivial,p.1.2 _ l.1,inv_one,mul_one]

theorem Fit.for_unit (p : Fit s r) :
    (act s.toCubic r 1).total = 1 := by
  have x := p.for_marked (s.central s.z_unit)
  exact x

end Quad
end Balance
end Interval
end IU1636.Relative
