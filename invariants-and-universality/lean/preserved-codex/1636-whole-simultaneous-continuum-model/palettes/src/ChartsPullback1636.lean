import ChartsArrays1636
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

def Pulled (V : ZFCModel.{0}) (Z A Y : V.obj) (α : V.obj → V.obj) (C : V.obj) :=
  ∀ U, V.mem U C ↔ V.mem U (V.power Y) ∧ Event V Z A (fun t => V.mem (α t) U)

theorem pulled (Z A Y : V.obj) (d : InternalFn V α) : ∃ C, Pulled V Z A Y α C := by
  apply V.defineSet
  unfold Event
  apply DP.some
  apply DP.both (DP.mem (DF.here _) (DF.const _ _))
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  exact (DP.mem (DF.here _) DF.here1).iff (DP.mem (d (DF.here _)) (DF.input V).up.up)

theorem pulled_sigma (d : InternalFn V α) (a : Family V Z A)
    (u : ∀ t, V.mem t Z → V.mem (α t) Y) (c : Pulled V Z A Y α C) :
    Discrete.Sigma V.toSets Y C := by
  refine ⟨fun _ h => ((c _).mp h).1,⟨Y,(c Y).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ h => h),
    (Discrete.top a).congr fun _ h => iff_of_true trivial (u _ h)⟩⟩,?_,?_⟩
  · intro B b
    obtain ⟨W,w⟩ := V.defineSet Y (fun i => ¬ V.mem i B) (by cells1634)
    refine ⟨W,(c W).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ h => ((w _).mp h).1),
      (a.negate ((c _).mp b).2).congr fun _ h => ?_⟩,fun _ h => ?_⟩
    · rw [w,and_iff_right (u _ h)]
    rw [w,and_iff_right h]
  intro S s
  obtain ⟨W,w⟩ := V.defineSet Y (fun i => ∃ n, V.mem n V.omega ∧ V.mem i (V.ev S n)) (by cells1634)
  have e := a.some (L₀:=fun n t => V.mem (α t) (V.ev S n)) (V.refl_bound V.omega)
    (fun n t => DP.mem (d t) ((DF.const _ S).ev n)) (fun _ h => ((c _).mp (ev_mem s h)).2)
  refine ⟨W,(c W).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ h => ((w _).mp h).1),
    e.congr fun _ h => ?_⟩,fun i h => ?_⟩
  · rw [w,and_iff_right (u _ h)]
  rw [w,and_iff_right h]
  exact exists_congr fun _ => and_congr_right fun m => by rw [ev_map s m]

theorem membership (g : Standard V.toSets X K) (a : Family V Z A) (d : InternalFn V α)
    (b : ∀ t, V.mem t Z → V.mem (α t) (V.power K)) (s : Signal V Z A K α) :
    Event V Z A (fun t => V.mem (α t) X) := by
  obtain ⟨C,c⟩ := pulled Z A (V.power K) d
  apply ((c X).mp (g.2.2 C (pulled_sigma d a b c) ?_)).2
  intro i h
  obtain ⟨U,u⟩ := V.defineSet (V.power K) (fun x => V.mem i x) (by cells1634)
  refine ⟨U,(c U).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ w => ((u _).mp w).1),
    (s _ h).congr fun _ w => ?_⟩,fun _ w => ?_⟩
  · rw [u,and_iff_right (b _ w)]
  rw [u,and_iff_right w]
  rfl
end Charts
end Interval
end IU1636.Relative
