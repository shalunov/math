import FirstJump.Minima.Pair

/-! Joint effectivity in the oracle and the tested tape. -/
open Set MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Enum RR.Universal

namespace FirstJump.Minima
noncomputable section

/-- The joined open sets use no oracle, even for the tested real in the
oracle coordinate. The n-th level here has budget 2^-(n+1) on each section. -/
theorem universal_joint :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn ∅ f ∧ ∀ n w,
      w ∈ oracleEnumeratedLevel f n ↔ (split w).2 ∈ level (split w).1 n := by
  let G := fun X => columns (componentGraph 0 (proj 1 X)) (componentGraph 1 (proj 1 X))
  have t : Test (fun X => raw (G X)) :=
    Operator.comp (F:=fun X => {i | raw X i}) raw_test
      (columns_op ((componentGraph_op 0).comp (proj_op 1)) ((componentGraph_op 1).comp (proj_op 1)))
  have u : CE ∅ (fun _ => ∅) := semi_const False
  obtain ⟨f,h,e⟩ := enumerate_event t u
  refine ⟨f,h,fun n w => ?_⟩
  rw [← e]
  simp only [RR.Mass.event,mem_ofPred_eq,G,right,componentGraph_zero,componentGraph_one,raw_exact]

theorem universal_joint_open (n : ℕ) :
    IsOpen {p : Tape × Tape | p.2 ∈ level p.1 n} := by
  obtain ⟨f,_,e⟩ := universal_joint
  have u : {p : Tape × Tape | p.2 ∈ level p.1 n} = join ⁻¹' oracleEnumeratedLevel f n := by
    ext p
    simp only [mem_ofPred_eq,mem_preimage,e,split_join]
  rw [u]
  exact (oracleEnumeratedLevel_open _ _).preimage join_continuous

theorem universal_program (y : Tape) :
    ∃ f : ℕ →. ℕ, IsUniversalTest y f ∧ ∀ n, oracleEnumeratedLevel f n = level y n := by
  obtain ⟨f,r,e⟩ := universal_uniform y
  refine ⟨f,⟨r,fun n => by rw [← e]; exact level_mass _ _,?_⟩,fun n => (e n).symm⟩
  intro g t b w hw
  rw [← e]
  by_contra a
  obtain ⟨n,hn⟩ := avoid a g t b
  exact hn (mem_iInter.mp hw n)

end
end FirstJump.Minima
