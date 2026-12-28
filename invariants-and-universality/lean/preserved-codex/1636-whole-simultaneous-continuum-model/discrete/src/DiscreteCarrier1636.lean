import DiscreteDefinitions1636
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
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}

def Row (V : ZFCModel.{0}) (B i f : V.obj) :=
  ∃ y, V.mem y B ∧ V.atPair f i y ∧ ∀ z, V.mem z B → ¬ (V.atPair f i z ∧ ¬ z = y)

theorem contained (h : V.Map f I B) : V.mem f (V.power (cross V I B)) := by
  apply (V.laws.power_spec _ _).mpr
  intro t u
  obtain ⟨i,a,rfl⟩ := h.1 t u
  exact pair_mem a (h.2 _ a).1

theorem rows (h : V.mem f (V.power (cross V I B))) :
    V.Map f I B ↔ ∀ i, V.mem i I → Row V B i f := by
  constructor
  · intro m i a
    exact ⟨_,(m.2 _ a).1,(m.2 _ a).2,fun z _ l => l.2 (map_at m l.1).symm⟩
  intro p
  have dom (t : V.obj) (u : V.mem t f) := (cross_spec V I B t).mp ((V.laws.power_spec _ _).mp h t u)
  have valid {i y} (e : V.atPair f i y) : V.mem y B := by
    obtain ⟨x,z,_,v,d⟩ := dom _ e
    exact (ordered_inj (M:=V) d).2.symm ▸ v
  have w (i) (a : V.mem i I) : V.mem (V.app f i) B ∧ V.atPair f i (V.app f i) ∧
      ∀ y, V.atPair f i y → y = V.app f i := by
    obtain ⟨y,b,c,k⟩ := p _ a
    have u (z) (e : V.atPair f i z) : z = y :=
      Classical.byContradiction fun l => k z (valid e) ⟨e,l⟩
    rw [V.laws.application _ _ _ c u]
    exact ⟨b,c,u⟩
  refine ⟨?_,fun i a => ⟨(w i a).1,(w i a).2.1⟩⟩
  intro t u
  obtain ⟨i,y,a,_,rfl⟩ := dom _ u
  exact ⟨i,a,congrArg (V.ordered i) ((w i a).2.2 y u)⟩

theorem row_event (i : V.mem j I) (b : V.AtMost B V.omega)
    (a : Family V (V.power (cross V I B)) A)
    (s : Bits V.toSets (V.power (cross V I B)) A (cross V I B) id) :
    Event V (V.power (cross V I B)) A (Row V B j) := by
  unfold Row
  apply a.some b (by intro _ _ _ _ d e;apply DP.both (DP.atPair e (DF.const _ _) d)
                     apply DP.every
                     exact (DP.mem (DF.here _) (DF.const _ _)).imp
                       (((DP.atPair e.up (DF.const _ _) (DF.here _)).both
                       (DP.eq (DF.here _) d.up).neg).neg))
  intro y u
  apply a.both (s _ (pair_mem i u))
  apply a.every b (by intro _ _ _ _ d e
                      exact ((DP.atPair e (DF.const _ _) d).both (DP.eq d (DF.const _ _)).neg).neg)
  intro z v
  exact a.negate (a.both (s _ (pair_mem i v)) (constant a (¬z = y)))

theorem standard (u : V.AtMost I V.omega) (b : V.AtMost B V.omega)
    (d : ∀ f, V.mem f X ↔ V.Map f I B) :
    Standard V.toSets X (cross V I B) := by
  have k : V.sub X (V.power (cross V I B)) := fun _ e => contained ((d _).mp e)
  refine ⟨product_low (cross_spec V _ _) (omegaInf V) u b,k,?_⟩
  intro A r s
  have a := family r
  apply by_bits k a
  have h : Event V (V.power (cross V I B)) A (fun f => ∀ i, V.mem i I → Row V B i f) := by
    apply a.every u _ (fun _ i => row_event i b a s)
    intro _ _ _ _ i f
    unfold Row
    apply DP.some
    apply DP.both (DP.mem (DF.here _) (DF.const _ _))
    apply DP.both (DP.atPair f.up i.up (DF.here _))
    apply DP.every
    exact (DP.mem (DF.here _) (DF.const _ _)).imp
      (((DP.atPair f.up.up i.up.up (DF.here _)).both (DP.eq (DF.here _) DF.here1).neg).neg)
  exact h.congr fun t ht => ((d t).trans (rows ht)).symm

end Discrete
end Interval
end IU1636.Relative
