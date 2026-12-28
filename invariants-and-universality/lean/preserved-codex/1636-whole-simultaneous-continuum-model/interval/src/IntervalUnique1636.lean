import IntervalLanguage1636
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

namespace Equations
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v P' : V.obj}

theorem pair_ne (V : ZFCModel.{0}) (a b : V.obj) : V.ordered a b ≠ V.empty :=
  nonempty_set (M:=V) (X:=V.ordered a b)
    ((V.laws.pair_spec _ _ (V.singleton a)).mpr (.inl rfl))

theorem tags_ne (V : ZFCModel.{0}) : V.empty ≠ V.one :=
  (nonempty_set (M:=V) (X:=V.one) ((V.mem_succ V.empty V.empty).mpr (.inr rfl))).symm

theorem step_unique (h : Step V K o μ v r i d x) (g : Step V K o μ v r i d y) :
    x = y := by
  rcases h with ⟨rfl,rfl⟩|⟨j,_,rfl,rfl⟩|⟨l,a,b,_,_,_,rfl,rfl⟩ <;>
    rcases g with ⟨e,rfl⟩|⟨k,_,e,rfl⟩|⟨m,p,q,_,_,_,e,rfl⟩
  · rfl
  · exact (pair_ne V _ _ e.symm).elim
  · exact (pair_ne V _ _ e.symm).elim
  · exact (pair_ne V _ _ e).elim
  · rw [(ordered_inj (M:=V) e).2]
  · exact (tags_ne V (ordered_inj (M:=V) e).1).elim
  · exact (pair_ne V _ _ e).elim
  · exact (tags_ne V (ordered_inj (M:=V) e).1.symm).elim
  obtain ⟨rfl,t⟩ := ordered_inj (M:=V) (ordered_inj (M:=V) e).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
  rfl

theorem unique (u : Valid V K n p) (h : Reads V K X o μ v r n p)
    (g : Reads V K X o μ v w n p) : r = w := by
  apply ev_ext h.1 g.1
  refine IU16410.Construct.induct (fun i => V.ev r i = V.ev w i) (by cells1634)
    ((V.omega_ord).2.1 _ u.1) ?_
  intro i hi f
  exact step_unique (step_same (h.2 _ hi) f) (g.2 _ hi)

end Equations
end Interval
end IU1636.Relative
