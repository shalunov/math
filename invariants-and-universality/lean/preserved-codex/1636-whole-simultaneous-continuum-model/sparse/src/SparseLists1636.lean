import SparseIsolation1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

structure Listing (P : Presentation V X) (Z A : V.obj) (α : V.obj → V.obj) where
  I : V.obj
  small : V.AtMost I V.omega
  source : InternalFn V α
  flag : V.obj → V.obj → Prop
  val : V.obj → V.obj → V.obj
  test : Internal2 V flag
  df : Binary V val
  active : ∀ i, V.mem i I → Event V Z A (flag i)
  item : ∀ i, V.mem i I → P.Plot Z A (val i)
  iff : ∀ t, V.mem t Z → ∀ x, V.mem x (α t) ↔ ∃ i, V.mem i I ∧ flag i t ∧ val i t = x

namespace Listing
variable (q' : Listing P' Z A α)

include q'
theorem occurs (a : Family V Z A) (u : Internal2 V ψ)
    (h : ∀ y, P'.Plot Z A y → Event V Z A (fun t => ψ t (y t))) :
    Event V Z A (fun t => ∃ x, V.mem x (α t) ∧ ψ t x) := by
  have k := a.some (L₀:=fun i t => q'.flag i t ∧ ψ t (q'.val i t)) q'.small
    (fun i t => (q'.test i t).both (u t (q'.df i t)))
    (fun _ s => a.both (q'.active _ s) (h _ (q'.item _ s)))
  refine k.congr ?_
  intro t b
  constructor
  · rintro ⟨i,l,e,r⟩
    exact ⟨_,(q'.iff _ b _).mpr ⟨i,l,e,rfl⟩,r⟩
  rintro ⟨x,c,d⟩
  obtain ⟨i,l,e,rfl⟩ := (q'.iff _ b _).mp c
  exact ⟨_,l,e,d⟩

theorem every (a : Family V Z A) (u : Internal2 V ψ)
    (h : ∀ y, P'.Plot Z A y → Event V Z A (fun t => ψ t (y t))) :
    Event V Z A (fun t => ∀ x, V.mem x (α t) → ψ t x) :=
  (a.negate (q'.occurs (ψ:=fun t y => ¬ψ t y) a (fun t y => (u t y).neg)
    (fun _ v => a.negate (h _ v)))).congr (fun _ _ => by simp)

theorem mem (a : Family V Z A) (p : P'.Plot Z A β) :
    Event V Z A (fun t => V.mem (β t) (α t)) :=
  (q'.occurs (ψ:=fun t y => y = β t) a (fun t y => DP.eq y (p.1 t))
    (fun _ h => P'.equal_plot a h p)).congr (fun _ _ => by simp)

theorem unique_hit (s : Subsets V P'.K F) (p : V.mem i (Base V F))
    (a : Family V Z A) (b : P'.Plot Z A β) : Event V Z A (fun t => unique P' (α t) i (β t)) :=
  a.both (q'.mem a b) (a.both (in_cell s p a b)
    (q'.every (ψ:=fun t y => cell P' i y → y = β t) a
      (fun t y => (cellD _ (DF.const _ _) y).imp (DP.eq y (b.1 t)))
      (fun _ h => (a.either (a.negate (in_cell s p a h)) (P'.equal_plot a h b)).congr
        (fun _ _ => by tauto))))
end Listing
end Sparse
end Interval
end IU1636.Relative
