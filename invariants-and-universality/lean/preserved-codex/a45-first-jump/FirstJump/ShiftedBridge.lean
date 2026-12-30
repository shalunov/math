import FirstJump.EstimatesBridge
import FirstJump.TransferBridge
import FirstJump.Shifted.FromTransfer

/-! From the shifted description in §3 to the actual §6 recovery. -/
open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join split_continuous)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR (At Cone Lift)
namespace FirstJump
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
variable {H : ActualDegrees → ActualDegrees}

theorem criterion_cofinal (d : Cone (At H ActualTuringLe)) (t : Cofinal (At H Tested)) :
    Minima.Cofinal (At H Shifted.Criterion) := by
  intro b
  obtain ⟨x,l,⟨y,e,h⟩,_,w,k⟩ := cofinal_cone t d b
  have u := k.trans ((actualDegree_eq_iff _ _).mp (w.symm.trans e)).1
  exact ⟨x,l,y,e,(Transfer.commonTest_iff u).mp ((common_test_iff u).mp h)⟩

namespace Shifted
variable {F : Parameters} {y : Tape → Tape} {a j : ℕ} {C : Word}

def toSelection (q : Family F.L y)
    (h : ∀ v, ∃ r, H (actualDegree (y v)) = actualDegree r ∧
      ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C) :
    Recovery.Selection H where
  y := y
  m v := minimum (base (y v)) (parameter (y v))
  K := {z | z.2 ∈ K (base (y z.1)) (parameter (y z.1))}
  W n v s m := {u | (((base (y v),parameter (y v)),(m,u)),s) ∈ E (j,C,n)}
  P := {p | ConditionP (base (y p.1)) (parameter (y p.1)) (shift (y p.1)) p.2 a j C}
  a := a
  c := C
  closed := q.closed
  minimal v := q.least v
  high := by
    obtain ⟨b,w⟩ := q.equivalent
    exact ⟨b,fun v u => ⟨(w v u).symm,q.random v⟩⟩
  predicate := by
    have t : Measurable shift :=
      split_continuous.fst.measurable.comp split_continuous.snd.measurable
    exact condition_borel a j C (q.continuous_base.measurable.comp measurable_fst)
      (q.continuous_parameter.measurable.comp measurable_fst)
      ((t.comp q.continuous_y.measurable).comp measurable_fst) measurable_snd
  choice := h
  inner v r g := by
    have t : ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C := g
    exact ⟨_,(high_iff _ _).mp t.2.2,fun s k n => ⟨(k.2 n).1,good_containment k C n⟩⟩
  event n := by
    have op : IsOpen (E (j,C,n)) := Majorants.event_open fairHaar cylinder
      (run (j,C,n)) (cap (j,C,n)) cylinder_open (run_open (j,C,n))
    exact op.measurableSet.preimage
      ((((q.continuous_base.measurable.prodMk q.continuous_parameter.measurable).comp
        measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)

theorem recover_selected (q : Family F.L y) (u : Analytic F q j C)
    (h : ∀ v, ∃ r, H (actualDegree (y v)) = actualDegree r ∧
      ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C)
    (adjoin : Recovery.Adjoins H) (d : Cone (At H ActualTuringLe)) :
    Cone (At H AboveJump) := by
  obtain ⟨S,good⟩ := u.schedule
  have est := FirstJump.Estimates.selected_estimates
    cylinder conditionCell height run cell_nonzero cylinder_open run_open
    F (indexAt j C) (height_indexAt j C) (into (F:=F) q) q.continuous_into good
  let D := toSelection (F:=F) q h
  exact recover_cone D S (Recovery.limitsOf D est) adjoin d

end Shifted
end
end FirstJump
