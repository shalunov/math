import ProfilesRelative1636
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

def Signal (V : ZFCModel.{0}) (Z A K : V.obj) (α : V.obj → V.obj) :=
  ∀ i, V.mem i K → Event V Z A (fun z => V.mem i (α z))

theorem Signal.congr (h : Signal V Z A K α) (e : ∀ t, V.mem t Z → α t = β t) :
    Signal V Z A K β :=
  fun i a => (h i a).congr fun t h => by rw [e t h]

theorem iff_event (a : Family V Z A) (h : Event V Z A ρ) (g : Event V Z A σ) :
    Event V Z A (fun t => ρ t ↔ σ t) :=
  (a.either (a.both h g) (a.both (a.negate h) (a.negate g))).congr (fun _ _ => by tauto)

theorem equal (a : Family V Z A) (b : V.AtMost K V.omega)
    (u : InternalFn V α) (v : InternalFn V β)
    (f : Signal V Z A K α) (g : Signal V Z A K β)
    (e : ∀ t, V.mem t Z → V.mem (α t) (V.power K))
    (w : ∀ t, V.mem t Z → V.mem (β t) (V.power K)) :
    Event V Z A (fun t => α t = β t) := by
  have m := a.every (L₀:=fun i t => V.mem i (α t) ↔ V.mem i (β t)) b
    (fun i t => (DP.mem i (u t)).iff (DP.mem i (v t))) (fun _ i => iff_event a (f _ i) (g _ i))
  refine m.congr ?_
  intro t h
  constructor
  · intro c
    apply V.laws.ext
    intro i
    exact ⟨fun p => (c _ ((V.laws.power_spec _ _).mp (e t h) _ p)).mp p,
      fun p => (c _ ((V.laws.power_spec _ _).mp (w t h) _ p)).mpr p⟩
  intro c i _
  rw [c]

theorem by_cases_event (a : Family V Z A) (p : Event V Z A ρ)
    (u : Event V Z A σ) {τ : V.obj → Prop} (v : Event V Z A τ) :
    Event V Z A (fun t => if ρ t then σ t else τ t) :=
  (a.either (a.both p u) (a.both (a.negate p) v)).congr (fun t _ => by split <;> tauto)

theorem Signal.branch (a : Family V Z A) (p : Event V Z A ρ)
    (u : Signal V Z A K α) (v : Signal V Z A K β) :
    Signal V Z A K (fun t => if ρ t then α t else β t) := by
  intro i h
  apply (by_cases_event a p (u _ h) (v _ h)).congr
  intro t _
  dsimp only
  split <;> rfl
end Charts
end Interval
end IU1636.Relative
