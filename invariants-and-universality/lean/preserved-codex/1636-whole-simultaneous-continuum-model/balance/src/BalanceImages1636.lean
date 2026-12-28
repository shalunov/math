import BalanceClasses1636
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

open Equations (Closed Ternary)
structure Image (V : ZFCModel.{0}) (K X o Y d f I : V.obj)
    (μ ν : V.obj → V.obj → V.obj → V.obj) : Prop extends Projection V X Y f I where
  df : Ternary V μ
  zero : V.mem o X
  closed : Closed V K X μ
  atZero : V.ev f o = d
  hom : ∀ ⦃k x y⦄, V.mem k K → V.mem x X → V.mem y X →
    V.ev f (μ k x y) = ν k (V.ev f x) (V.ev f y)

namespace Image
variable (prj : Image V K X o Y d f I μ ν)
include prj
theorem exists_lift (h : V.mem y Y) : ∃ x, V.mem x X ∧ V.ev f x = y :=
  ⟨_,ev_mem prj.section_map h,prj.onto h⟩

theorem point : V.mem d Y := prj.atZero ▸ ev_mem prj.map prj.zero
theorem stable : Closed V K Y ν := by
  intro l k x y a b
  obtain ⟨u,c,rfl⟩ := prj.exists_lift a
  obtain ⟨w,e,rfl⟩ := prj.exists_lift b
  rw [←prj.hom k c e]
  exact ev_mem prj.map (prj.closed _ k c e)

theorem forward (a : V.Map v V.omega Y) (q : Equations.Valid V K n l)
    (b : Equations.Reads V K Y d ν v r n l) :
    ∃ w t, V.Map w V.omega X ∧ Equations.Reads V K X o μ w t n l ∧
      ∀ i, V.mem i n → V.ev f (V.ev t i) = V.ev r i := by
  obtain ⟨w,m,u⟩ := V.func V.omega X (fun i => V.ev I (V.ev v i)) (by cells1634)
    (fun _ i => ev_mem prj.section_map (ev_mem a i))
  obtain ⟨t,h⟩ := Equations.total prj.df prj.zero prj.closed m q
  obtain ⟨S,g,e⟩ := V.func n Y (fun i => V.ev f (V.ev t i)) (by cells1634)
    (fun _ i => ev_mem prj.map (ev_mem h.1 i))
  have c : Equations.Reads V K Y d ν v S n l := by
    refine ⟨g,?_⟩
    intro i hi
    rw [e _ hi]
    rcases h.2 i hi with ⟨s,z⟩|⟨j,y,s,z⟩|⟨k,x,y,u,j,r',s,z⟩
    · exact .inl ⟨s,by rw [z,prj.atZero]⟩
    · exact .inr (.inl ⟨j,y,s,by rw [z,u _ y,prj.onto (ev_mem a y)]⟩)
    have x' := V.omega_ord.2.1 _ q.1 _ hi _ j
    have y' := V.omega_ord.2.1 _ q.1 _ hi _ r'
    exact .inr (.inr ⟨k,x,y,u,j,r',s,by rw [z,e _ x',e _ y',prj.hom u (ev_mem h.1 x') (ev_mem h.1 y')]⟩)
  obtain rfl := Equations.unique q c b
  exact ⟨_,_,m,h,fun _ i => (e _ i).symm⟩

theorem equations (a : Equations.Satisfies V K E X o μ) : Equations.Satisfies V K E Y d ν := by
  intro n l i j h q u w v r m b
  obtain ⟨_,_,g,c,t⟩ := prj.forward m q b
  rw [←t _ u,←t _ w,a _ _ _ _ h q u w _ _ g c]
end Image

end Balance
end Interval
end IU1636.Relative
