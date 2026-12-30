import FirstJump.Shifted.Degrees
import FirstJump.Shifted.Clipping
import FirstJump.Majorants.Coding

/-! Selection into the closed majorant family for the actual clipped oracle
events. The input of this component is the post-transfer cofinal assertion.
The output includes the Coding schedule, with mathematical levels n ≥ 1. -/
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

def indexAt (j : ℕ) (C : Word) (n : ℕ) : Index := (j,C,n-1)

theorem height_indexAt (j : ℕ) (C : Word) (n : ℕ) (hn : 1 ≤ n) :
    height (indexAt j C n) = n := Nat.sub_add_cancel hn

def into {F : Parameters} {y : Tape → Tape} (q : Family F.L y) (v : Tape) : F.L :=
  ⟨(base (y v),parameter (y v)),q.member v⟩

def fieldOf (F : Parameters) {y : Tape → Tape} (q : Family F.L y) (j : ℕ) (C : Word) :=
  F.codingField (level:=height) (indexAt j C) (into (F:=F) q)

def selectedB (y : Tape → Tape) (j : ℕ) (C : Word) (n : ℕ) (z : Tape × Tape × Tape) :=
  B (indexAt j C n) ((base (y z.1),parameter (y z.1)),z.2)

structure Analytic (F : Parameters) {y : Tape → Tape} (q : Family F.L y)
    (j : ℕ) (C : Word) : Prop where
  lower : ∀ n, LowerSemicontinuous (selectedB y j C n)
  bounds : Coding.Bounds (fieldOf F q j C)
  schedule : ∃ S : Coding.Schedule, Coding.Good (fieldOf F q j C) S
  dominates : ∀ n v, ∀ᵐ w ∂fairHaar.prod fairHaar,
    selectedB y j C n (v,w) ≤ fieldOf F q j C n v w

theorem analytic (F : Parameters) {y : Tape → Tape} (q : Family F.L y) (j : ℕ) (C : Word) :
    Analytic F q j C := by
  have hs : Continuous (into (F:=F) q) := q.continuous_into
  refine ⟨fun n => ?_,F.codingBounds (level:=height) _ _ (height_indexAt _ _) hs,
    F.codingSchedule (level:=height) _ _ (height_indexAt _ _) hs,
    fun n v => F.codingDominates (level:=height) (indexAt j C) (into (F:=F) q) n v⟩
  exact (majorants.1 (indexAt j C n)).comp
    (((q.continuous_base.prodMk q.continuous_parameter).comp continuous_fst).prodMk continuous_snd)

theorem shifted_borel {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (low : Cone (fun x => ActualTuringLe x (f x))) (h : Minima.Cofinal (fun x => TestAt x (f x))) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (q : Family F.L y),
      Analytic F q j C ∧ ∀ v, ConditionP (base (y v)) (parameter (y v))
        (shift (y v)) (f (y v)) a j C := by
  obtain ⟨F⟩ := majorants.2.2.2
  obtain ⟨a,j,C,y,q,d⟩ := selection_borel F.closed F.sections hf hi low (cofinal_tests h)
  exact ⟨F,a,j,C,y,q,analytic F q j C,d⟩

theorem shifted_ad (ad : NaturalAD) {H : ActualDegrees → ActualDegrees}
    (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H TestAt)) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (q : Family F.L y),
      Analytic F q j C ∧ ∀ v, ∃ r, H (actualDegree (y v)) = actualDegree r ∧
        ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C := by
  obtain ⟨F⟩ := majorants.2.2.2
  obtain ⟨a,j,C,y,q,d⟩ := degree_selection_ad ad F.sections low h
  exact ⟨F,a,j,C,y,q,analytic F q j C,d⟩

theorem shifted_degree_borel {H : ActualDegrees → ActualDegrees} {f : Tape → Tape}
    (hf : Measurable f) (q : Lift H f) (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H TestAt)) :
    ∃ (F : Parameters) (a j : ℕ) (C : Word) (y : Tape → Tape) (s : Family F.L y),
      Analytic F s j C ∧ ∀ v, ConditionP (base (y v)) (parameter (y v))
        (shift (y v)) (f (y v)) a j C := by
  obtain ⟨u,k⟩ := lift_inputs q low h
  apply shifted_borel hf q.invariant u
  intro b
  obtain ⟨x,d,z⟩ := k b
  exact ⟨x,d,(testAt_iff _ _).mpr z⟩

end
end FirstJump.Shifted
