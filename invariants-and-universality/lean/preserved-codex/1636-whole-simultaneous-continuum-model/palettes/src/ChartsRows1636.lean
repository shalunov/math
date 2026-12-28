import ChartsDecoder1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

namespace Presentation
variable (P' : Presentation V X)

def rowbits (I x : V.obj) :=
  mask V (cross V I P'.K) (fun p => V.mem (π₁ V p) (P'.put (V.ev x (π₀ V p))))

theorem pred (x : V.obj) :
    Predicate V (fun p => V.mem (π₁ V p) (P'.put (V.ev x (π₀ V p)))) :=
  DP.mem (fieldDF V true (DF.input _)) (P'.encode ((DF.const _ x).ev (fieldDF V false (DF.input _))))

theorem rowDF (I : V.obj) : InternalFn V (P'.rowbits I) := by
  intro _ _ w d
  exact mask_df _ (p:=fun z p => V.mem (π₁ V p) (P'.put (V.ev (w z) (π₀ V p))))
    (fun _ => P'.pred _) (DP.mem (fieldDF V true (DF.here _)) (P'.encode (d.up.ev (fieldDF V false (DF.here _)))))

theorem row_mem (I x : V.obj) : V.mem (P'.rowbits I x) (V.power (cross V I P'.K)) :=
  mask_mem _ (P'.pred x)

theorem row_bit (a : V.mem i I) (b : V.mem k P'.K) (x : V.obj) :
    V.mem (V.ordered i k) (P'.rowbits I x) ↔ V.mem k (P'.put (V.ev x i)) := by
  unfold rowbits
  rw [mask_iff _ (P'.pred x),and_iff_right (pair_mem a b),π₀_pair,π₁_pair]

theorem row_column (a : V.mem i I) (h : V.Map x I X) :
    column V P'.K i (P'.rowbits I x) = P'.put (V.ev x i) := by
  apply sub_ext (column_mem _ _ _ _) (P'.codes _ (ev_mem h a))
  intro k b
  rw [column_bit _ _ b,P'.row_bit a b]

theorem row_signal (s : ∀ i, V.mem i I → P'.Plot Z A (fun z => V.ev (α z) i)) :
    Signal V Z A (cross V I P'.K) (fun z => P'.rowbits I (α z)) := by
  intro p h
  obtain ⟨i,k,u,v,rfl⟩ := (cross_spec V _ _ _).mp h
  exact ((s i u).2.2 _ v).congr fun _ _ => (P'.row_bit u v _).symm

def rows (I y : V.obj) := vec V I (fun i => P'.read (column V P'.K i y))

theorem entry (y : V.obj) : InternalFn V (fun i => P'.read (column V P'.K i y)) :=
  fun a => P'.decode (columnDF _ _ a (DF.const _ _))

theorem rowsD (I : V.obj) : InternalFn V (P'.rows I) := by
  intro _ _ w d
  exact vectorsDF (φ:=fun z i => P'.read (column V P'.K i (w z))) (fun _ => P'.entry _)
    (P'.decode (columnDF _ _ (DF.here _) d.up.up))

theorem maps (I y : V.obj) : V.Map (P'.rows I y) I X :=
  vector (P'.entry _) (fun _ _ => P'.typed _ (column_mem _ _ _ _))

theorem at_row (a : V.mem i I) (y : V.obj) : V.ev (P'.rows I y) i = P'.read (column V P'.K i y) :=
  (ev_map (P'.maps _ _) a).trans (value (P'.entry _) a)

end Presentation
end Charts
end Interval
end IU1636.Relative
