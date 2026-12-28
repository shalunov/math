import ChartsColumns1636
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

theorem inc_left (V : ZFCModel.{0}) (K L : V.obj) : V.sub K (join V K L) :=
  fun _ h => (join_iff _ _ _ _).mpr (.inl h)

theorem inc_right (V : ZFCModel.{0}) (K L : V.obj) : V.sub L (join V K L) :=
  fun _ h => (join_iff _ _ _ _).mpr (.inr h)

theorem bit_zero (V : ZFCModel.{0}) : V.mem V.empty V.omega := V.laws.infinity.1.1
theorem bit_one (V : ZFCModel.{0}) : V.mem V.one V.omega := V.laws.infinity.1.2 _ (bit_zero V)

theorem merge_at (x y : V.obj) (hi : V.mem i V.omega) (hj : V.mem j (join V K L)) :
    V.mem (V.ordered i j) (merge V K L x y) ↔
      (i = V.empty ∧ V.mem j x) ∨ (i ≠ V.empty ∧ V.mem j y) := by
  unfold merge axes
  rw [mask_iff _ (by unfold Predicate;cells1634),and_iff_right (pair_mem hi hj),π₀_pair,π₁_pair]

theorem merge_left (L y : V.obj) (a : V.mem x (V.power K)) :
    column V K V.empty (merge V K L x y) = x := by
  apply sub_ext (column_mem _ _ _ _) a
  intro i h
  rw [column_bit _ _ h,merge_at _ _ (bit_zero V) (inc_left _ _ _ _ h)]
  simp

theorem merge_right (K x : V.obj) (a : V.mem y (V.power L)) :
    column V L V.one (merge V K L x y) = y := by
  apply sub_ext (column_mem _ _ _ _) a
  intro i h
  rw [column_bit _ _ h,merge_at _ _ (bit_one V) (inc_right _ _ _ _ h)]
  simp [(Equations.tags_ne V).symm]

theorem plot_congr (P' : Presentation V X) (u : P'.Plot Z A α) (d : InternalFn V β)
    (r : ∀ t, V.mem t Z → α t = β t) : P'.Plot Z A β :=
  ⟨d,fun t h => r t h ▸ u.2.1 _ h, u.2.2.congr fun t h => congrArg P'.put (r t h)⟩

theorem columns (P' : Presentation V X) (s : V.sub P'.K B) (h : V.mem i I)
    (a : Family V Z A) (u : InternalFn V α) (v : Signal V Z A (cross V I B) α) :
    P'.Plot Z A (fun t => P'.read (column V P'.K i (α t))) :=
  P'.decoded (α:=fun t => column V P'.K i (α t)) a
    (fun f => columnDF _ _ (DF.const _ _) (u f)) (fun _ _ => column_mem _ _ _ _) (v.column s h)
end Charts
end Interval
end IU1636.Relative
