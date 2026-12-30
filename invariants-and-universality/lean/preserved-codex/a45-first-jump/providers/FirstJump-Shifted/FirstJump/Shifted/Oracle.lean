import FirstJump.Shifted.Selection

/-! Interfaces in terms of the monograph's literal partial recursive programs. -/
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
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem dichotomy_ad (ad : NaturalAD) {P : Tape → Prop}
    (i : ∀ {x y}, actualDegree x = actualDegree y → P x → P y) :
    Cone P ∨ Cone (fun x => ¬ P x) :=
  cone_dichotomy (cone_of_cofinal_ad ad i)

theorem dichotomy_borel {P : Tape → Prop} (h : MeasurableSet {x | P x})
    (i : ∀ {x y}, actualDegree x = actualDegree y → P x → P y) :
    Cone P ∨ Cone (fun x => ¬ P x) :=
  cone_dichotomy (RR.cone_of_cofinal h i)

theorem tests_iff (A B m : Tape) : HasTests A B m ↔
    ∃ v w : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle A) v ∧ Nat.RecursiveIn (tapeOracle B) w ∧
    ∀ n, m ∈ oracleEnumeratedLevel v n ∧
      fairHaar (oracleEnumeratedLevel v n \ oracleEnumeratedLevel w n) = 0 ∧
      fairHaar (oracleEnumeratedLevel w n) ≤ fairTestBudget n := by
  constructor
  · rintro ⟨a,j,h⟩
    refine ⟨_,_,(tape_denotation A (exprAt a)).1,(tape_denotation B (exprAt j)).1,fun n => ?_⟩
    rw [← actualTestLevel_section_exact,← actualTestLevel_section_exact]
    exact h n
  rintro ⟨v,w,hv,hw,h⟩
  obtain ⟨a,p⟩ := encodeRows hv
  obtain ⟨j,q⟩ := encodeRows hw
  refine ⟨a,j,fun n => ?_⟩
  rw [← p,← q]
  exact h n

theorem literal_tests {A B m : Tape} {v w : ℕ →. ℕ}
    (hv : Nat.RecursiveIn (tapeOracle A) v) (hw : Nat.RecursiveIn (tapeOracle B) w)
    (h : ∀ n, m ∈ oracleEnumeratedLevel v n ∧
      oracleEnumeratedLevel v n ⊆ oracleEnumeratedLevel w n ∧
      fairHaar (oracleEnumeratedLevel w n) ≤ fairTestBudget n) : HasTests A B m := by
  refine (tests_iff A B m).mpr ⟨v,w,hv,hw,fun n => ⟨(h n).1,?_,(h n).2.2⟩⟩
  rw [Set.sdiff_eq_empty.mpr (h n).2.1,measure_empty]

theorem twoTests_iff (x A m : Tape) :
    Minima.TwoTests x A m ↔ HasTests A (jumpTape x) m := by
  rw [tests_iff]
  constructor
  · rintro ⟨V,W,⟨v,hv,a⟩,⟨w,hw,b⟩,g⟩
    refine ⟨v,w,hv,hw,fun n => ?_⟩
    rw [← a,← b]
    exact g n
  rintro ⟨v,w,hv,hw,g⟩
  exact ⟨_,_,⟨v,hv,fun _ => rfl⟩,⟨w,hw,fun _ => rfl⟩,g⟩

theorem at_join {A x m : Tape} (r : Minima.RandomMinimum x m) :
    Minima.TwoTests x A m ↔ HasTests A (join (x,m)) m := by
  rw [twoTests_iff]
  obtain ⟨a,b⟩ := (actualDegree_eq_iff _ _).mp r.jump
  exact ⟨fun g => g.mono (ActualTuringLe.refl _) b,
    fun g => g.mono (ActualTuringLe.refl _) a⟩

def TestAt (x r : Tape) := ∀ m, Minima.RandomMinimum x m → Minima.TwoTests x r m

theorem testAt_iff (f : Tape → Tape) (x : Tape) :
    TestAt x (f x) ↔ EveryMinimum f x :=
  forall_congr' fun _ => forall_congr' fun h => at_join h

theorem cofinal_tests {f : Tape → Tape}
    (h : Minima.Cofinal (fun x => TestAt x (f x))) : Cofinal (EveryMinimum f) := by
  intro b
  obtain ⟨x,d,g⟩ := h b
  exact ⟨x,d,(testAt_iff f x).mp g⟩

end
end FirstJump.Shifted
