import DerivationRelabel1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem upper (u : ScaleAt V T) (f : Field V.toSets K A B z e)
    (t : Alphabet V.toSets K L) (E : V.obj) :
    ∃ U, Covers V.toSets K A B e L E U ∧ V.AtMost U T := by
  obtain ⟨U,h⟩ := V.defineSet (room V) (Record V) (recordDP V)
  refine ⟨U,⟨?_,?_⟩,IU16410.ZFCModel.trans (sub_bound (fun x k => ((h x).mp k).1)) (room_bound u)⟩
  · intro H b
    obtain ⟨m,w,I,r⟩ := (h _).mp b
    exact ⟨_,_,_,I,_,w,displayed.mp r,sub_bound ((V.laws.power_spec _ _).mp (first (first m)))⟩
  intro X P o I M H a b
  obtain ⟨Y,Q,d,N,y,r,g⟩ := (scaled f t a).relabel b
  exact ⟨Y,Q,d,N,(h _).mpr ⟨y,r⟩,g⟩

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (f : Field V.toSets K A B z e)
    (b : V.AtMost K V.omegaTwo) (t : Alphabet V.toSets K L) (h : Failure V.toSets K A B e L E) :
    Minimum V.toSets K A B e L E T := by
  obtain ⟨U,c,r⟩ := upper u f t E
  exact ⟨⟨U,c,antisymm r (lower g u f b t h c)⟩,fun _ a => lower g u f b t h a⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : Negative V.toSets := by
  intro W n K A B z e f b
  obtain rfl := next_unique u.1 n
  obtain ⟨L,t⟩ := alphabet V K
  exact ⟨L,t,fun _ h => minimum g u f b t h⟩

end Derivation
end Interval
end IU1636.Relative
