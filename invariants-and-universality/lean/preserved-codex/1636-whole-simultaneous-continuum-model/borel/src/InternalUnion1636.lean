import InternalEvent1636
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

variable {L₀ : V.obj → V.obj → Prop}

/-- The selected union sequence belongs to the algebra's own model. -/
theorem Family.some (c : Family V Z C) (a : V.AtMost B V.omega) (d : Internal2 V L₀)
    (h : ∀ i, V.mem i B → Event V Z C (L₀ i)) :
    Event V Z C (fun t => ∃ i, V.mem i B ∧ L₀ i t) := by
  obtain ⟨I,J,i,e⟩ := Palette.inverse a
  obtain ⟨S,s⟩ := V.defineRel V.omega C
    (fun n U => ∀ t, V.mem t Z →
      (V.mem t U ↔ V.mem (V.ev J n) B ∧ L₀ (V.ev J n) t)) (by
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
    apply DP.iff (DP.mem (DF.here _) (DF.here _).up)
    have j := (DF.const (bindC (bindC (bindC (singleC V)))) J).ev (DF.here _).up.up
    exact (DP.mem j (DF.const _ _)).both (d j (DF.here _)))
  obtain ⟨F,m,k⟩ := select s (by
    intro n _
    by_cases v : V.mem (V.ev J n) B
    · obtain ⟨U,u,r⟩ := h _ v
      exact ⟨U,u,fun t ht => (r _ ht).trans (and_iff_right v).symm⟩
    obtain ⟨U,u,r⟩ := c.none
    exact ⟨U,u,fun t ht => (r _ ht).trans (by simp only [v,false_and])⟩)
  obtain ⟨W,w,p⟩ := c.union _ m
  refine ⟨W,w,fun t ht => (p _ ht).trans ?_⟩
  constructor
  · rintro ⟨n,hn,u⟩
    exact ⟨_,(k n hn t ht).mp u⟩
  rintro ⟨x,hx,l⟩
  refine ⟨_,ev_mem i hx,(k _ (ev_mem i hx) _ ht).mpr ?_⟩
  rw [e _ hx]
  exact ⟨hx,l⟩

theorem Family.every (c : Family V Z C) (a : V.AtMost B V.omega) (d : Internal2 V L₀)
    (h : ∀ i, V.mem i B → Event V Z C (L₀ i)) :
    Event V Z C (fun t => ∀ i, V.mem i B → L₀ i t) := by
  have e := c.some (L₀:=fun i t => ¬ L₀ i t) a (fun i t => (d i t).neg)
    (fun i hi => c.negate (h _ hi))
  exact (c.negate e).congr (fun _ _ => by simp)

def Reads (V : ZFCModel.{0}) (Z C : V.obj) (f : V.obj → V.obj) :=
  ∀ j, V.mem j V.omega → Event V Z C (fun t => V.mem j (f t))

theorem Family.prefix (c : Family V Z C) {g : V.obj → V.obj} (a : InternalFn V g)
    (h : Reads V Z C g) (u : V.mem i V.omega) (x : V.obj) :
    Event V Z C (fun t => agrees V.toSets i x (g t)) := by
  refine c.every (L₀:=fun j t => V.mem j x ↔ V.mem j (g t))
    (sub_bound (V.omega_ord.1 _ u)) (fun j t => (DP.mem j (DF.const _ x)).iff (DP.mem j (a t))) ?_
  intro j hj
  have e := h _ (V.omega_ord.1 _ u _ hj)
  by_cases p : V.mem j x
  · exact e.congr (fun _ _ => by simp [p])
  exact (c.negate e).congr (fun _ _ => by simp [p])

end BorelHosts
end IU1636.Relative
