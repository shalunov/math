import IUYuStatements

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open Descriptive GaleStewartGame
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.Chapter8.ConeGame8111 (board Follows x z ban)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

theorem join_upper {a b t : Tape} (ha : physicalTapeReducesTo a t)
    (hb : physicalTapeReducesTo b t) : physicalTapeReducesTo (join (a,b)) t := by
  have hx : ActualTotalRecursiveIn (tapeOracle t) (tapeNat a) := ha
  have hy : ActualTotalRecursiveIn (tapeOracle t) (tapeNat b) := hb
  have hd : ActualTotalRecursiveIn (tapeOracle t) (fun n => n / 2) :=
    .divideConst (by decide)
  have hm : ActualTotalRecursiveIn (tapeOracle t) (fun n => n % 2) :=
    .modConst (by decide)
  have he : tapeNat (join (a,b)) = fun n =>
      if n % 2 = 0 then tapeNat a (n / 2) else tapeNat b (n / 2) := by
    funext n
    simp only [tapeNat, join, apply_ite Bool.toNat]
  change ActualTotalRecursiveIn (tapeOracle t) (tapeNat (join (a,b)))
  rw [he]
  exact .branchZero hm (.comp hx hd) (.comp hy hd)

theorem join_projects (a b : Tape) :
    physicalTapeReducesTo a (join (a,b)) ∧ physicalTapeReducesTo b (join (a,b)) := by
  let w := join (a,b)
  have h : ActualTotalRecursiveIn (tapeOracle w) (tapeNat w) := ActualTuringLe.refl w
  have h0 : physicalTapeReducesTo (split w).1 w := ActualTotalRecursiveIn.comp h (.mulConst 2)
  have h1 : physicalTapeReducesTo (split w).2 w :=
    ActualTotalRecursiveIn.comp h (.sum (.mulConst 2) (.const 1))
  have he : split w = (a,b) := split_join _
  rw [he] at h0 h1
  exact ⟨h0, h1⟩

theorem join_mono {a b c d : Tape} (ha : physicalTapeReducesTo a c)
    (hb : physicalTapeReducesTo b d) : physicalTapeReducesTo (join (a,b)) (join (c,d)) :=
  join_upper (physicalTapeReducesTo_trans ha (join_projects c d).1)
    (physicalTapeReducesTo_trans hb (join_projects c d).2)

end InvariantsUniversality.Chapter8.YuRawCone8114
