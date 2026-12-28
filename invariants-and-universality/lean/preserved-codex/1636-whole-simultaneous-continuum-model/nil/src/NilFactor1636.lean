import NilNormal1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem times (ha : V.mem a n) (hb : V.mem b n) (u : Normal V n p a)
    (v : Normal V n p b)
    (w : ∀ X o M v r, Data V n p X o M v r → V.ev r i = op V M (V.ev r a) (V.ev r b)) :
    Normal V n p i := by
  rcases u with l|⟨x,hx,l⟩|⟨x,y,hx,hy,l⟩
  · left
    intro X o M t r d
    rw [w _ _ _ _ _ d,l _ _ _ _ _ d]
    exact (d.2.2.1.2 _ (ev_mem d.2.2.2.2.2.1 hb)).1
  · rcases v with m|⟨y,hy,m⟩|⟨y,z,hy,hz,m⟩
    · left
      intro X o M t r d
      rw [w _ _ _ _ _ d,m _ _ _ _ _ d]
      exact (d.2.2.1.2 _ (ev_mem d.2.2.2.2.2.1 ha)).2
    · refine .inr (.inr ⟨x,y,hx,hy,?_⟩)
      intro X o M t r d
      rw [w _ _ _ _ _ d,l _ _ _ _ _ d,m _ _ _ _ _ d]
    left
    intro X o M t r d
    have g := d.2.2.2.2.1
    rw [w _ _ _ _ _ d,m _ _ _ _ _ d,←d.2.1 (ev_mem d.2.2.2.2.2.1 ha) (ev_mem g hy) (ev_mem g hz)]
    exact d.2.2.2.1 (ev_mem d.2.2.2.2.2.1 ha) (ev_mem g hy) (ev_mem g hz)
  left
  intro X o M t r d
  have g := d.2.2.2.2.1
  rw [w _ _ _ _ _ d,l _ _ _ _ _ d]
  exact d.2.2.2.1 (ev_mem g hx) (ev_mem g hy) (ev_mem d.2.2.2.2.2.1 hb)

theorem normalize (q : Equations.Valid V V.one n p) :
    ∀ i, V.mem i n → Normal V n p i := by
  refine IU16410.Construct.induct _ (normalDP _ _) (V.omega_ord.2.1 _ q.1) ?_
  intro i hi ih
  rcases q.2.2 i hi with z|⟨j,h,e⟩|⟨l,a,b,m,u,v,e⟩
  · left
    intro X o M t r d
    exact Equations.step_unique (d.2.2.2.2.2.2 _ hi) (.inl ⟨z,rfl⟩)
  · refine .inr (.inl ⟨j,h,?_⟩)
    intro X o M t r d
    exact Equations.step_unique (d.2.2.2.2.2.2 _ hi) (.inr (.inl ⟨_,h,e,rfl⟩))
  apply times (V.omega_ord.2.1 _ q.1 _ hi _ u) (V.omega_ord.2.1 _ q.1 _ hi _ v) (ih _ u) (ih _ v)
  intro X o M t r d
  exact Equations.step_unique (d.2.2.2.2.2.2 _ hi) (.inr (.inr ⟨_,_,_,m,u,v,e,rfl⟩))

end Nil
end Interval
end IU1636.Relative
