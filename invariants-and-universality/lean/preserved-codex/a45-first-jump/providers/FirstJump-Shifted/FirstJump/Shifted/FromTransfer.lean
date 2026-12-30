import FirstJump.Shifted
import FirstJump.Transfer

/-! The exact two-test criterion of (iv), using arbitrary increasing
oracle-computable rational approximants and a single random target. -/
open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open InvariantsUniversality.InvariantChoice.FiniteHead (actualPairEvent_ae_prod_iff)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word rawCylinder)

def Criterion (x r : Tape) :=
  ∃ m, MartinLofRelative x m ∧ Transfer.LeftCE x m ∧ Minima.TwoTests x r m

theorem criterion_iff {x r : Tape} (u : ActualTuringLe x r) :
    Criterion x r ↔ TestAt x r := by
  rw [show Criterion x r = Minima.CommonTest x r from propext (Transfer.commonTest_iff u).symm]
  constructor
  · intro h m hm
    obtain ⟨V,W,hV,hW,k⟩ := Transfer.transfer u h hm
    refine ⟨V,W,hV,hW,fun n => ⟨(k n).1,?_,(k n).2.2⟩⟩
    rw [Set.sdiff_eq_empty.mpr (k n).2.1, measure_empty]
  intro h
  obtain ⟨m,v⟩ := Minima.exists_randomMinimum x
  exact ⟨m,v.1,v.leftCE,h m v⟩

theorem cofinal_iv {f : Tape → Tape} (low : Cone (fun x => ActualTuringLe x (f x)))
    (h : Minima.Cofinal (fun x => Criterion x (f x))) :
    Minima.Cofinal (fun x => TestAt x (f x)) := by
  obtain ⟨a,k⟩ := low
  intro b
  obtain ⟨d,p,q⟩ := tape_cones_meet a b
  obtain ⟨x,e,t⟩ := h d
  exact ⟨x,ActualTuringLe.trans q e,
    (criterion_iff (k x (ActualTuringLe.trans p e))).mp t⟩

theorem cofinal_iv_degree {H : ActualDegrees → ActualDegrees}
    (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H Criterion)) :
    Minima.Cofinal (At H TestAt) := by
  obtain ⟨a,k⟩ := low
  intro b
  obtain ⟨d,p,q⟩ := tape_cones_meet a b
  obtain ⟨x,e,r,i,t⟩ := h d
  obtain ⟨s,j,v⟩ := k x (ActualTuringLe.trans p e)
  have u := ActualTuringLe.trans v ((actualDegree_eq_iff _ _).mp (j.symm.trans i)).1
  exact ⟨x,ActualTuringLe.trans q e,r,i,(criterion_iff u).mp t⟩

theorem iv_borel {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (low : Cone (fun x => ActualTuringLe x (f x)))
    (h : Minima.Cofinal (fun x => Criterion x (f x))) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (q : Family F.L y),
      Analytic F q j C ∧ ∀ v, ConditionP (base (y v)) (parameter (y v))
        (shift (y v)) (f (y v)) a j C :=
  shifted_borel hf hi low (cofinal_iv low h)

theorem iv_ad (ad : NaturalAD) {H : ActualDegrees → ActualDegrees}
    (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H Criterion)) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (q : Family F.L y),
      Analytic F q j C ∧ ∀ v, ∃ r, H (actualDegree (y v)) = actualDegree r ∧
        ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C :=
  shifted_ad ad low (cofinal_iv_degree low h)

theorem iv_degree_borel {H : ActualDegrees → ActualDegrees} {f : Tape → Tape}
    (hf : Measurable f) (q : Lift H f) (low : Cone (At H ActualTuringLe))
    (h : Minima.Cofinal (At H Criterion)) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (s : Family F.L y),
      Analytic F s j C ∧ ∀ v, ConditionP (base (y v)) (parameter (y v))
        (shift (y v)) (f (y v)) a j C :=
  shifted_degree_borel hf q low (cofinal_iv_degree low h)

end
end FirstJump.Shifted
