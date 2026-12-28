import SparseChange1636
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

variable {P' : Presentation V X} {Q' : Presentation V I}

theorem implies (a : Family V Z A) (h : Event V Z A ρ) (g : Event V Z A σ) :
    Event V Z A (fun t => ρ t → σ t) :=
  (a.either (a.negate h) g).congr fun _ _ => by tauto

theorem valid_event (a : Family V Z A) (e : V.mem o X)
    (r : Listing (pair Q' P') Z A α) :
    Event V Z A (fun t => Valid V o (α t)) := by
  refine r.every (ψ:=fun t p => π₁ V p ≠ o ∧ ∀ q, V.mem q (α t) →
    π₀ V p = π₀ V q → π₁ V p = π₁ V q) a ?_ ?_
  · intro _ _ _ _ t p
    apply DP.both (DP.eq (fieldDF V true p) (DF.const _ _)).neg
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) (r.source t.up))
    exact (DP.eq (fieldDF V false p.up) (fieldDF V false (DF.here _))).imp
      (DP.eq (fieldDF V true p.up) (fieldDF V true (DF.here _)))
  intro β b
  refine a.both (a.negate (P'.equal_plot a (snd _ _ a b) (P'.const a e))) ?_
  refine r.every (ψ:=fun t q => π₀ V (β t) = π₀ V q → π₁ V (β t) = π₁ V q) a ?_ ?_
  · intro _ _ _ _ t p
    exact (DP.eq (fieldDF V false (b.1 t)) (fieldDF V false p)).imp
      (DP.eq (fieldDF V true (b.1 t)) (fieldDF V true p))
  exact fun _ h => implies a (Q'.equal_plot a (fst _ _ a b) (fst _ _ a h))
    (P'.equal_plot a (snd _ _ a b) (snd _ _ a h))

theorem subset_ok (s : Subsets V (pair Q' P').K F) (e : V.mem o X) :
    acceptable (chart (pair Q' P') s) (subset V I X o) := by
  refine ⟨fun _ h => (subset_iff.mp h).1,?_⟩
  intro Z A α a h
  obtain ⟨u,⟨r⟩⟩ := (plots s a).mp h
  exact (valid_event a e r).congr fun _ t => (subset_iff.trans (and_iff_right (u _ t))).symm

theorem subset_nil (V : ZFCModel.{0}) (I X o : V.obj) :
    V.mem V.empty (subset V I X o) :=
  subset_iff.mpr ⟨nil _ _,fun _ h => (V.laws.empty_spec _ h).elim⟩
end Sparse
end Interval
end IU1636.Relative
