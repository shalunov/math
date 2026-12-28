import AlternationTests1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable (s : Letters G)

theorem perturb {x y b c : Point G} (p : s.Layer b) (q : s.Layer c) :
    s.br (x*b) (y*c) = s.br x y * (s.br b y * s.br x c) := by
  have z : s.Central (s.br x c) := by rw [←s.swap c]; exact s.z_neg (q.1 x)
  rw [s.product _ p.1,s.productR _ _ q.1,s.productR _ _ q.1,p.2 c q.1,mul_one,mul_assoc,s.comm (z _)]

theorem perturb_all {x y b c : Quad G} (p : Quad.Fit s b) (q : Quad.Fit s c) :
    Quad.act s.toCubic (x*b) (y*c) =
      Quad.act s.toCubic x y * (Quad.act s.toCubic b y * Quad.act s.toCubic x c) := by
  obtain ⟨a,u,v,w,_⟩ := p
  obtain ⟨a',u',v',w',_⟩ := q
  exact Quad.eq (perturb s (x:=x.x) (y:=y.x) a a') (perturb s (x:=x.y) (y:=y.y) u u')
    (perturb s (x:=x.u) (y:=y.u) v v') (perturb s (x:=x.v) (y:=y.v) w w')

theorem single_fit (m : Point G) (i j : V.obj) : Quad.Fit s ((mark s m).val i j) := by
  have u := s.central s.z_unit
  by_cases h : i = j
  · change Quad.Fit s (Quad.marked (if i = j then s.br m s.a else 1))
    rw [ite_eq_left h]
    exact ⟨s.pair _ _,u,u,u,s.zero _,s.zero _,s.zero _,s.zero _,
      (s.repeated _ _).trans (s.zero _).symm,rfl,fun _ => rfl⟩
  change Quad.Fit s (Quad.marked (if i = j then s.br m s.a else 1))
  rw [ite_eq_right h]
  exact Quad.Fit.unit s

theorem group_observation (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (w : Uniform V F i j k) :
    ¬ Null s (action s (combined s F s.b i j k * (mark s s.b).val k)
      (combined s F s.c i j k * (mark s s.c).val k)) := by
  intro n
  apply lie_observation s F i j hk
  apply ((unmarked s hk jk ij w).inv.mul n).congr
  intro r _
  change (Quad.act s.toCubic _ _)⁻¹ * (Quad.act s.toCubic (_*_) (_*_)) = _
  rw [perturb_all s (single_fit s s.b k r) (single_fit s s.c k r),inv_mul_cancel_left]
  rfl

end Alternation
end Interval
end IU1636.Relative
