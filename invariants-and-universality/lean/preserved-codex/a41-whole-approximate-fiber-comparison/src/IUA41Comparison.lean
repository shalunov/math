import IUA41Transfer
import IUA41TwoTape

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


/-- Approximate fiber comparison, provisional §A.4.1.

For arbitrary Borel lifts F and G above the identity on a cone, Borel
probability fields on the G-degrees in the F-fibers suffice if they
exist at cofinally many bases and agree asymptotically on each pair
in an F-fiber. No support bound, limit or invariant choice is assumed. -/
theorem approximate_fiber_comparison (F G : Cantor → Cantor)
    (hf : BorelLift F) (hg : BorelLift G)
    (hF : MartinLe id F) (hG : MartinLe id G)
    (fields : CofinalFields F G) :
    MartinLe F G := by
  by_contra h
  obtain ⟨b,hb⟩ := (failure hf hg h).inter
    ((show OnCone (fun t => ActualTuringLe t (F t)) from hF).inter hG)
  obtain ⟨c,hc,p,hp⟩ := fields b
  have base (x : Cantor) (hx : ActualTuringLe c x) := hb x (hc.trans hx)
  have af : AboveAt F c := fun x hx => (base x hx).2.1
  have ag : AboveAt G c := fun x hx => (base x hx).2.2
  let e : Addresses := physicalArithmeticAddress
  obtain ⟨a,ha⟩ := (range_cone hf.measurable af).inter (TapeAction.all_preserve e)
  have ha' := ha a (ActualTuringLe.refl a)
  let B : Search Triple F G c := {
    fm := hf.measurable
    gm := hg.measurable
    aboveF := af
    aboveG := ag
    Y := TapeAction.Y a
    measurable := (TapeAction.continuous_Y _).measurable
    injective := TapeAction.injective_Y _
    found := fun z => (ha _ (TapeAction.base_le a z)).1 }
  obtain ⟨Q,agree⟩ := B.transfer hp
  obtain ⟨v,i,hi,read⟩ := TapeAction.slice_hit B.names ha'.2 Q B.stable agree
  have ht := B.over hi
  exact (base _ ht.1).1 ((eq_le ht.2).trans read)

end IUA41
