import ChartsPullback1636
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

theorem choose_plot (P' : Presentation V Y) (a : Family V Z A) (e : Event V Z A ρ)
    (d : InternalFn V (fun t => if ρ t then α t else β t))
    (h : P'.Plot Z A α) (g : P'.Plot Z A β) :
    P'.Plot Z A (fun t => if ρ t then α t else β t) := by
  refine ⟨d,?_,?_⟩
  · intro t ht
    dsimp only
    split
    · exact h.2.1 _ ht
    exact g.2.1 _ ht
  exact (Signal.branch a e h.2.2 g.2.2).congr fun t _ => by dsimp only;split <;> rfl

def acceptable (P' : Presentation V Y) (X : V.obj) :=
  V.sub X Y ∧ ∀ {Z A} {α : V.obj → V.obj}, Family V Z A → P'.Plot Z A α →
    Event V Z A (fun t => V.mem (α t) X)

variable (P' : Presentation V Y)

def clip (X x t : V.obj) := if V.mem (P'.read t) X then P'.read t else x

theorem clipD (X x : V.obj) : InternalFn V (clip P' X x) :=
  fun a => branch (DP.mem (P'.decode a.up) (DF.const _ _)) (P'.decode a) (DF.const _ _)

def restrict (u : acceptable P' X) (v : V.mem x X) : Presentation V X where
  K := P'.K
  put := P'.put
  read := clip P' X x
  low := P'.low
  encode := P'.encode
  decode := clipD _ _ _
  codes := fun _ h => P'.codes _ (u.1 _ h)
  typed := by
    intro t _
    unfold clip
    split
    · assumption
    exact v
  left := by
    intro y h
    rw [clip,P'.left _ (u.1 _ h),ite_eq_left h]
  norm := by
    intro Z A α a d h e
    have b := P'.decoded a d h e
    exact (choose_plot (α:=fun t => P'.read (α t)) (β:=fun _ => x) P' a (u.2 a b) (fun t => clipD P' X x (d t)) b
      (P'.const a (u.1 _ v))).2.2

def fromStandard (g : Standard V.toSets X K) (e : V.mem x X) : Presentation V X :=
  restrict (cube V K g.1) ⟨g.2.1,fun a h => membership g a h.1 h.2.1 h.2.2⟩ e

theorem map_signal (m : V.Map f Z X) (b : Bits V.toSets Z A K (V.app f)) :
    Signal V Z A K (V.ev f) :=
  fun _ u => (show Event V Z A _ from b _ u).congr fun _ h => by rw [ev_map m h]

def Represents (R : V.obj) := ∀ y, V.mem y R ↔ ∃ x, V.mem x Y ∧ P'.put x = y

theorem lift_map (a : Family V Z A) (r : Represents P' R)
    (m : V.Map f Z R) (b : Bits V.toSets Z A P'.K (V.app f)) :
    P'.Plot Z A (fun t => P'.read (V.ev f t)) := by
  refine P'.decoded a (fun t => (DF.const _ _).ev t) ?_ (map_signal m b)
  intro t h
  obtain ⟨x,k,e⟩ := (r _).mp (ev_mem m h)
  exact e ▸ P'.codes x k
end Charts
end Interval
end IU1636.Relative
