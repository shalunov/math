import BalanceCongruence1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

abbrev Related (s : Letters G) (x y : V.obj) := Eqn s (sectionAt G x) (sectionAt G y)
def fibre (s : Letters G) (X x : V.obj) := collect V fun t => V.mem t X ∧ Related s x t

variable (s : Letters G)

theorem fibre_iff (X x y : V.obj) : V.mem y (fibre s X x) ↔ V.mem y X ∧ Related s x y :=
  collect_iff (V.defineSet X (Related s x) (eqnDP s (DF.const _ x) (DF.input V))) y

theorem fibreDF (X : V.obj) : InternalFn V (fibre s X) := by
  intro _ _ f d
  exact collect_df (fun z t => V.mem t X ∧ Related s (f z) t)
    ((DP.mem (DF.here _) (DF.const _ X)).both (eqnDP s d.up (DF.here _)))
    (fun _ => ⟨_,fibre_iff _ _ _⟩)

theorem fibre_eq (hy : V.mem y X) : fibre s X x = fibre s X y ↔ Related s x y := by
  constructor
  · intro e
    refine ((fibre_iff s X x y).mp ?_).2
    rw [e,fibre_iff]
    exact ⟨hy,Eqn.refl _ _⟩
  intro a
  apply V.laws.ext
  intro t
  rw [fibre_iff,fibre_iff]
  exact and_congr Iff.rfl ⟨fun h => a.symm.trans h,fun h => a.trans h⟩

structure Projection (V : ZFCModel.{0}) (X Y f I : V.obj) : Prop where
  map : V.Map f X Y
  section_map : V.Map I Y X
  onto : ∀ ⦃y⦄, V.mem y Y → V.ev f (V.ev I y) = y

structure Classes (s : Letters G) (X Y f I : V.obj) : Prop extends Projection V X Y f I where
  kernel : ∀ ⦃x y⦄, V.mem x X → V.mem y X → (V.ev f x = V.ev f y ↔ Related s x y)

theorem quotient (X : V.obj) : ∃ Y f I, V.AtMost Y X ∧ Classes s X Y f I := by
  obtain ⟨Y,h,b⟩ := image_family (fibreDF s X) X
  obtain ⟨f,m,u⟩ := V.func X Y (fibre s X) (fibreDF s X (DF.input V))
    (fun _ k => (h _).mpr ⟨_,k,rfl⟩)
  obtain ⟨R,r⟩ := V.defineRel Y X (fun y x => V.ev f x = y) (by cells1634)
  obtain ⟨I,t,w⟩ := select r (by
    intro y k
    obtain ⟨x,a,rfl⟩ := (h _).mp k
    exact ⟨_,a,u _ a⟩)
  refine ⟨_,_,_,b,⟨⟨m,t,?_⟩,?_⟩⟩
  · intro y k
    rw [ev_map t k]
    exact w _ k
  intro x y a c
  rw [u _ a,u _ c,fibre_eq s c]

end Balance
end Interval
end IU1636.Relative
