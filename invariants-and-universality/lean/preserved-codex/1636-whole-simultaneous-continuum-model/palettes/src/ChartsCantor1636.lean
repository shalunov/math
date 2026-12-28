import ChartsBits1636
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

variable {g : V.obj}
open BorelHosts (Cantor)

theorem sub_ext (a : V.mem x (V.power K)) (b : V.mem y (V.power K))
    (h : ∀ i, V.mem i K → (V.mem i x ↔ V.mem i y)) : x = y := by
  apply V.laws.ext
  exact fun _ => ⟨fun p => (h _ ((V.laws.power_spec _ _).mp a _ p)).mp p,
    fun p => (h _ ((V.laws.power_spec _ _).mp b _ p)).mpr p⟩

theorem retract (a : V.Map f K V.omega) (b : ∀ x, V.mem x K → V.ev g (V.ev f x) = x)
    (e : V.mem x (V.power K)) :
    reindex V K f (reindex V V.omega g x) = x := by
  apply sub_ext (index_mem _ _ _ _) e
  intro i h
  rw [index_bit _ _ h,index_bit _ _ (ev_mem a h),b _ h]

def cube (V : ZFCModel.{0}) (K : V.obj) (u : V.AtMost K V.omega) : Presentation V (V.power K) where
  K := K
  put := id
  read := id
  low := u
  encode := fun t => t
  decode := fun t => t
  codes := fun _ h => h
  typed := fun _ h => h
  left := fun _ _ => rfl
  norm := fun _ _ _ h => h

def cantor (V : ZFCModel.{0}) : Presentation V (Cantor V) :=
  cube V V.omega (V.refl_bound _)

structure Readout (P : Presentation V X) where
  pack : V.obj → V.obj
  get : V.obj → V.obj
  source : InternalFn V pack
  out : InternalFn V get
  input : ∀ x, V.mem (pack x) (Cantor V)
  typed : ∀ y, V.mem y (Cantor V) → V.mem (get y) X
  left : ∀ x, V.mem x X → get (pack x) = x
  measurable : ∀ {Z A} {α : V.obj → V.obj}, Family V Z A → (cantor V).Plot Z A α →
    P.Plot Z A (fun t => get (α t))

theorem readout (P' : Presentation V X) : Nonempty (Readout P') := by
  obtain ⟨f,g,m,b⟩ := Palette.inverse P'.low
  refine ⟨⟨fun x => reindex V V.omega g (P'.put x),
    fun y => P'.read (reindex V P'.K f y),
    fun u => indexDF _ _ _ (P'.encode u),fun u => P'.decode (indexDF _ _ _ u),
    fun _ => index_mem _ _ _ _,fun _ _ => P'.typed _ (index_mem _ _ _ _),?_,?_⟩⟩
  · intro x a
    rw [retract m b (P'.codes _ a),P'.left _ a]
  intro Z A α h k
  exact P'.decoded (α:=fun z => reindex V P'.K f (α z)) h
    (fun u => indexDF _ _ _ (k.1 u)) (fun _ _ => index_mem _ _ _ _)
    (index_signal (α:=α) m k.2.2)

end Charts
end Interval
end IU1636.Relative
