import InternalBasis1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

variable {g₀ g₁ : V.obj → V.obj}

theorem Family.closed (c : Family V Z C) (d : InternalFn V g₀) (e : InternalFn V g₁)
    (a : Reads V Z C g₀) (b : Reads V Z C g₁)
    (p : ∀ t, V.mem t Z → V.mem (g₀ t) (V.power V.omega))
    (q : ∀ t, V.mem t Z → V.mem (g₁ t) (V.power V.omega))
    (h : ClosedSet V.toSets (V.power V.omega) A) :
    Event V Z C (fun t => V.atPair A (g₀ t) (g₁ t)) := by
  obtain ⟨F,u,v⟩ := finite_subsets (omegaInf V) (V.refl_bound V.omega)
  have n : Event V Z C (fun t => ∃ i, V.mem i V.omega ∧ ∃ x, V.mem x F ∧
      ∃ y, V.mem y F ∧ Box V A i x y (g₀ t) (g₁ t)) := by
    apply c.some (V.refl_bound V.omega)
    · intro B J i t l k
      apply DP.some
      apply DP.both (DP.mem (DF.here _) (DF.const _ _))
      apply DP.some
      apply DP.both (DP.mem (DF.here _) (DF.const _ _))
      exact boxDP V A l.up.up (DF.here _).up (DF.here _) (d k.up.up) (e k.up.up)
    intro i hi
    apply c.some u
    · intro B J x t l k
      apply DP.some
      apply DP.both (DP.mem (DF.here _) (DF.const _ _))
      exact boxDP V A (DF.const _ i) l.up (DF.here _) (d k.up) (e k.up)
    intro x _
    apply c.some u
    · exact fun l k => boxDP V A (DF.const _ i) (DF.const _ x) l (d k) (e k)
    exact fun y _ => c.box d e a b hi x y A
  apply (c.negate n).congr
  intro t ht
  exact (not_congr (basis h (p _ ht) (q _ ht) v).symm).trans not_not

theorem Family.bit (c : Family V Z C) (d : InternalFn V g₀) (e : InternalFn V g₁)
    (a : Reads V Z C g₀) (b : Reads V Z C g₁)
    (p : ∀ t, V.mem t Z → V.mem (g₀ t) (V.power V.omega))
    (q : ∀ t, V.mem t Z → V.mem (g₁ t) (V.power V.omega))
    (h : Syntax.LMSW.Sigma V.toSets (V.power V.omega) W D) (hi : V.mem i V.omega) :
    Event V Z C (fun t => V.mem i (V.app D (V.ordered (g₀ t) (g₁ t)))) := by
  obtain ⟨F,m,u,v⟩ := h _ hi
  have k : Event V Z C (fun t => ∃ j, V.mem j V.omega ∧ V.atPair (V.ev F j) (g₀ t) (g₁ t)) := by
    apply c.some (V.refl_bound V.omega)
    · exact fun j t => DP.atPair ((DF.const _ F).ev j) (d t) (e t)
    intro j hj
    rw [ev_map m hj]
    exact c.closed d e a b p q (u _ hj)
  apply k.congr
  intro t ht
  exact (exists_congr fun j => and_congr_right fun hj => by rw [ev_map m hj]).trans
    (v _ _ (p _ ht) (q _ ht)).symm

end BorelHosts
end IU1636.Relative
