import BalanceSeparation1636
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

structure Scalar (s : Letters G) (f : Point G → Point G) : Prop where
  df : ∀ {X : Type} {D : V.Ctx X} {g : X → Point G}, DG D g → DG D (fun z => f (g z))
  add : ∀ x y, f (x*y) = f x * f y
  maps : ∀ x y, s.br (f x) y = f (s.br x y)

namespace Scalar
variable {s : Letters G} {f : Point G → Point G} (h : Scalar s f)
include h

theorem unit : f 1 = 1 := by
  have e := h.add 1 1
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem neg (x : Point G) : f x⁻¹ = (f x)⁻¹ := by
  have e := h.add x x⁻¹
  rw [mul_inv_cancel,h.unit] at e
  exact (inv_eq_of_mul_eq_one_right e.symm).symm

theorem mapsR (x y : Point G) : s.br x (f y) = f (s.br x y) := by
  rw [←s.swap (f y),h.maps,←h.neg,s.swap]

theorem layer {x : Point G} (a : s.Layer x) : s.Layer (f x) := by
  constructor
  · intro y z
    rw [h.maps,h.maps,a.1 _ _,h.unit]
  intro y u
  rw [h.maps,a.2 _ u,h.unit]

theorem fitting {r : Quad G} (p : Quad.Fit s r) : Quad.Fit s (r.map f) := by
  obtain ⟨x,y,u,v,ub,uc,vb,vc,a,b,d⟩ := p
  refine ⟨h.layer x,h.layer y,h.layer u,h.layer v,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro z
    simp only [h.maps,ub,uc,vb,vc,a,b,d,h.unit]

theorem null {x : Seq G} (p : Null s x) : Null s (fun i => (x i).map f) := by
  have q := s.plane.image h.df h.unit (fun _ t => h.layer t) (fun _ _ _ _ => h.add _ _) p.inside p.2
  rw [h.unit] at q
  refine ⟨fun i k => h.fitting (p.1 i k),q.congr ?_⟩
  intro _ _
  simp only [totals,Quad.total,h.add,h.neg]

end Scalar

end Balance
end Interval
end IU1636.Relative
