import ChartsRetract1636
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

def mask (V : ZFCModel.{0}) (K : V.obj) (p : V.obj → Prop) :=
  collect V fun i => V.mem i K ∧ p i

def Predicate (V : ZFCModel.{0}) (p : V.obj → Prop) :=
  DP (singleC V) (fun i => p i)

theorem mask_iff (K : V.obj) (h : Predicate V ρ) (i) :
    V.mem i (mask V K ρ) ↔ V.mem i K ∧ ρ i :=
  collect_iff (V.defineSet K ρ h) i

theorem mask_mem (K : V.obj) (h : Predicate V ρ) :
    V.mem (mask V K ρ) (V.power K) :=
  (V.laws.power_spec _ _).mpr (fun _ a => ((mask_iff _ h _).mp a).1)

theorem mask_df (K : V.obj) {p : 𝒳 → V.obj → Prop}
    (d : ∀ z, Predicate V (p z)) (a : DP (bindC 𝒞) (fun z => p z.1 z.2)) :
    DF 𝒞 (fun z => mask V K (p z)) :=
  collect_df (fun z i => V.mem i K ∧ p z i)
    ((DP.mem (DF.here _) (DF.const _ K)).both a)
    (fun z => V.defineSet K (p z) (d z))

theorem mask_signal (K : V.obj) (p : V.obj → V.obj → Prop) (d : ∀ z, Predicate V (p z))
    (u : ∀ i, V.mem i K → Event V Z A (fun z => p z i)) :
    Signal V Z A K (fun z => mask V K (p z)) :=
  fun i h => (u i h).congr fun t _ => by rw [mask_iff K (d t),and_iff_right h]

def reindex (V : ZFCModel.{0}) (K f x : V.obj) :=
  mask V K fun i => V.mem (V.ev f i) x

theorem indexDF (V : ZFCModel.{0}) (K f : V.obj) : InternalFn V (reindex V K f) :=
  fun u => mask_df K (p:=fun z i => V.mem (V.ev f i) _) (fun _ => by unfold Predicate;cells1634)
    (DP.mem ((DF.const _ f).ev (DF.here _)) u.up)

theorem index_mem (V : ZFCModel.{0}) (K f x : V.obj) :
    V.mem (reindex V K f x) (V.power K) :=
  mask_mem _ (by unfold Predicate;cells1634)

theorem index_bit (f x : V.obj) (a : V.mem i K) :
    V.mem i (reindex V K f x) ↔ V.mem (V.ev f i) x :=
  (mask_iff _ (by unfold Predicate;cells1634) _).trans (and_iff_right a)

theorem index_signal (r : V.Map f K I) (v : Signal V Z A I α) :
    Signal V Z A K (fun t => reindex V K f (α t)) :=
  fun _ h => (v _ (ev_mem r h)).congr fun _ _ => (index_bit _ _ h).symm
end Charts
end Interval
end IU1636.Relative
