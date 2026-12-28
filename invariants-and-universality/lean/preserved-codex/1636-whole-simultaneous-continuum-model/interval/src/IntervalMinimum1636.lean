import IntervalEmbeddings1636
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

namespace Language
open Multiplication
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

/-- The failure witness can be any internal model of the identities,
without a size restriction. Only the subpower used as a guest is small. -/
theorem lower (g : Guesses V D) (u : ScaleAt V T) (fail : Fails V.toSets E)
    (a : Universal V.toSets E U) : V.AtMost T U := by
  by_contra bad
  obtain ⟨X,M,o,h,x,z,b,hx,hz,hb,n⟩ := fail
  have r := native h.1.1
  obtain ⟨c,q,k⟩ := r.model.mp h
  rw [r.same hx hz,r.same (r.closed hx hz) hb] at n
  let s : Seed V := ⟨X,mul V (V.ordered X M),o,x,z,b,V.empty,mulDF _ _,r.closed,q,hx,hz,hb,n⟩
  obtain ⟨Y,l,m,y,t,_,w⟩ := omit_subpower g u (ambient a.1) bad s s.bin s.cl
  have eq : Equations.Satisfies V V.one E Y (silent V (grid V) s.o) (fun _ => s.prod) :=
    Equations.subpower m (fun _ ht => silent_at s.zero.1 ht)
      (fun _ _ _ _ f h _ ht => s.prodAt (m _ f) (m _ h) ht) k
  obtain ⟨H,i,f,e⟩ := capture a (powerBin s.bin _) t (powerAssoc s.bin s.cl c m)
    (powerZero s.bin s.cl s.zero m y) l eq
  exact w H i f e

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (fail : Fails V.toSets E) :
    Minimum V.toSets E T := by
  obtain ⟨U,a,b⟩ := upper u E
  exact ⟨⟨U,a,antisymm b (lower g u fail a)⟩,fun _ h => lower g u fail h⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : Negative V.toSets := by
  intro L n E f
  obtain rfl := next_unique u.1 n
  exact minimum g u f

end Language
end Interval
end IU1636.Relative
