import ConjugationRelabel1636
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

theorem upper (u : ScaleAt V T) (E : V.obj) :
    ∃ U, Covers V.toSets E U ∧ V.AtMost U T := by
  obtain ⟨U,h⟩ := V.defineSet (shelf V) (Record V) (recordDP V)
  refine ⟨U,⟨?_,?_⟩,IU16410.ZFCModel.trans (sub_bound (fun x k => ((h x).mp k).1)) (shelf_bound u)⟩
  · intro H t
    obtain ⟨m,r⟩ := (h _).mp t
    obtain ⟨G,rfl⟩ := extract r
    have a := first m
    rw [code,π₀_pair] at a
    exact ⟨_,_,_,_,rfl,native G,sub_bound ((V.laws.power_spec _ _).mp a)⟩
  intro X M o I a b
  obtain ⟨Y,N,y,r,g⟩ := relabel (group a.1) b
  exact ⟨Y,N,(h _).mpr ⟨y,r⟩,g⟩

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (h : Failure V.toSets E) :
    Minimum V.toSets E T := by
  obtain ⟨U,c,r⟩ := upper u E
  exact ⟨⟨U,c,antisymm r (lower g u h c)⟩,fun _ a => lower g u h a⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : Negative V.toSets := by
  intro W n E h
  obtain rfl := next_unique u.1 n
  exact minimum g u h

end Conjugation
end Interval
end IU1636.Relative
