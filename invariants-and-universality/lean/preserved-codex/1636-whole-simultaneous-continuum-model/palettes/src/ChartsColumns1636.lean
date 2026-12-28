import ChartsCantor1636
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

theorem Signal.at_any (s : Signal V Z A K α) (a : Family V Z A)
    (h : ∀ t, V.mem t Z → V.mem (α t) (V.power K)) (i : V.obj) :
    Event V Z A (fun t => V.mem i (α t)) := by
  by_cases p : V.mem i K
  · exact s i p
  exact a.none.congr fun t u =>
    ⟨False.elim,fun w => p ((V.laws.power_spec _ _).mp (h _ u) _ w)⟩

def column (V : ZFCModel.{0}) (K i x : V.obj) :=
  mask V K fun k => V.atPair x i k

theorem columnDF (V : ZFCModel.{0}) (K : V.obj) : Binary V (column V K) :=
  fun i x => mask_df K (p:=fun z k => V.atPair _ _ k) (fun _ => by unfold Predicate;cells1634)
    (DP.atPair x.up i.up (DF.here _))

theorem column_mem (V : ZFCModel.{0}) (K i x : V.obj) :
    V.mem (column V K i x) (V.power K) :=
  mask_mem _ (by unfold Predicate;cells1634)

theorem column_bit (i x : V.obj) (h : V.mem j K) :
    V.mem j (column V K i x) ↔ V.mem (V.ordered i j) x :=
  (mask_iff _ (by unfold Predicate;cells1634) _).trans (and_iff_right h)

theorem Signal.column (s : Signal V Z A (cross V I B) α) (l : V.sub K B) (a : V.mem i I) :
    Signal V Z A K (fun z => Charts.column V K i (α z)) :=
  fun _ j => (s _ (pair_mem a (l _ j))).congr fun _ _ => (column_bit _ _ j).symm

def axes (V : ZFCModel.{0}) (K L : V.obj) := cross V V.omega (join V K L)

def merge (V : ZFCModel.{0}) (K L x y : V.obj) :=
  mask V (axes V K L) fun p => (π₀ V p = V.empty ∧ V.mem (π₁ V p) x) ∨
    (π₀ V p ≠ V.empty ∧ V.mem (π₁ V p) y)

theorem mergeDF (V : ZFCModel.{0}) (K L : V.obj) : Binary V (merge V K L) := by
  intro _ 𝒟 f g a b
  apply mask_df (p:=fun z p => (π₀ V p = V.empty ∧ V.mem (π₁ V p) (f z)) ∨
    (π₀ V p ≠ V.empty ∧ V.mem (π₁ V p) (g z)))
  · intro z;unfold Predicate; cells1634
  have c := DP.eq (fieldDF V false (DF.here _)) (DF.const (bindC 𝒟) V.empty)
  exact (c.both (DP.mem (fieldDF V true (DF.here _)) a.up)).either
    (c.neg.both (DP.mem (fieldDF V true (DF.here _)) b.up))

theorem merge_mem (V : ZFCModel.{0}) (K L x y : V.obj) :
    V.mem (merge V K L x y) (V.power (axes V K L)) :=
  mask_mem _ (by unfold Predicate;cells1634)

theorem merge_signal (a : Family V Z A) (u : Signal V Z A K α) (v : Signal V Z A L β)
    (l : ∀ t, V.mem t Z → V.mem (α t) (V.power K))
    (r : ∀ t, V.mem t Z → V.mem (β t) (V.power L)) :
    Signal V Z A (axes V K L) (fun t => merge V K L (α t) (β t)) := by
  apply mask_signal _ (fun t p => (π₀ V p = V.empty ∧ V.mem (π₁ V p) (α t)) ∨
    (π₀ V p ≠ V.empty ∧ V.mem (π₁ V p) (β t))) (by intro;unfold Predicate;cells1634)
  intro p _
  exact a.either (a.both (constant a _) (u.at_any a l _))
    (a.both (constant a _) (v.at_any a r _))
end Charts
end Interval
end IU1636.Relative
