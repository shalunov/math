import BalanceRoles1636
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

structure Quad (G : GroupCode V) where
  x : Point G
  y : Point G
  u : Point G
  v : Point G

namespace Quad
instance : One (Quad G) := ⟨⟨1,1,1,1⟩⟩
instance : Mul (Quad G) := ⟨fun r s => ⟨r.x*s.x,r.y*s.y,r.u*s.u,r.v*s.v⟩⟩
instance : Inv (Quad G) := ⟨fun r => ⟨r.x⁻¹,r.y⁻¹,r.u⁻¹,r.v⁻¹⟩⟩
abbrev total (r : Quad G) := r.x * r.u⁻¹ * (r.y * r.v⁻¹)
abbrev map (f : Point G → Point G) (r : Quad G) : Quad G :=
  ⟨f r.x,f r.y,f r.u,f r.v⟩
abbrev act (c : Cubic G) (r s : Quad G) : Quad G :=
  ⟨c.br r.x s.x,c.br r.y s.y,c.br r.u s.u,c.br r.v s.v⟩

def Fit (s : Letters G) (r : Quad G) :=
  s.Layer r.x ∧ s.Layer r.y ∧ s.Layer r.u ∧ s.Layer r.v ∧
  s.br r.u s.b = 1 ∧ s.br r.u s.c = 1 ∧
  s.br r.v s.b = 1 ∧ s.br r.v s.c = 1 ∧
  s.br r.x s.a = s.br r.u s.a ∧ s.br r.u s.a = s.br r.v s.a ∧
  ∀ z, s.br r.y z = s.br r.v z

namespace Fit
variable {s : Letters G} {r t : Quad G}
theorem unit (s : Letters G) : Fit s 1 := by
  have u := s.central s.z_unit
  exact ⟨u,u,u,u,s.zero _,s.zero _,s.zero _,s.zero _,rfl,rfl,fun _ => rfl⟩

theorem combined (p : Fit s r) : s.Layer r.total :=
  s.add (s.add p.1 (s.inverse p.2.2.1)) (s.add p.2.1 (s.inverse p.2.2.2.1))

theorem mul (p : Fit s r) (q : Fit s t) : Fit s (r*t) := by
  obtain ⟨x,y,u,v,ub,uc,vb,vc,a,b,d⟩ := p
  obtain ⟨x',y',u',v',ub',uc',vb',vc',a',b',d'⟩ := q
  refine ⟨s.add x x',s.add y y',s.add u u',s.add v v',?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro z
    change s.br (_ * _) _ = _
    simp only [show (r*t).u = r.u*t.u from rfl,show (r*t).v = r.v*t.v from rfl,
      s.product _ x'.1,s.product _ y'.1,s.product _ u'.1,s.product _ v'.1,
      ub,uc,vb,vc,a,b,d,ub',uc',vb',vc',a',b',d',mul_one]

theorem inv (p : Fit s r) : Fit s r⁻¹ := by
  obtain ⟨x,y,u,v,ub,uc,vb,vc,a,b,d⟩ := p
  refine ⟨s.inverse x,s.inverse y,s.inverse u,s.inverse v,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro z
    change s.br (_⁻¹) _ = _
    simp only [show (r⁻¹).u = r.u⁻¹ from rfl,show (r⁻¹).v = r.v⁻¹ from rfl,
      s.neg,ub,uc,vb,vc,a,b,d,inv_one]

end Fit
end Quad

end Balance
end Interval
end IU1636.Relative
