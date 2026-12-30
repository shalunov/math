import FirstJump.Scalar.Support
import FirstJump.Scalar.Minimum

/-! The two-coefficient scalar provider. The minimum uses the lexicographic order
on the original binary tapes. Both expansions belong to the closed relation. -/

open Set
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe)
open InvariantsUniversality.InvariantChoice.RelativeRandomness (MartinLofRelative)

namespace FirstJump.Scalar

theorem compact_random_minimum {r x m : Tape} {K : Set Tape}
    (hr : ActualTuringLe r x) (hm : MartinLofRelative x m)
    (hK : IsClosed K) (hk : m ∈ K) (hmin : ∀ u ∈ K, toLex m ≤ toLex u) :
    IsCompact (pullback r K) ∧
    ∃ z ∈ pullback r K, (∀ w ∈ pullback r K, toLex z ≤ toLex w) ∧
      Rel r z m ∧ MartinLofRelative x z ∧ Irrational (val z) ∧ T r z = m ∧
      (∀ w, Rel r w m → w = z) ∧ (∃ l ≥ 3, z ∈ strip l) := by
  obtain ⟨z,hz,h,ml,hi,e,u⟩ := random_minimum hr hm (K:=K) ⟨hk,hmin⟩
  exact ⟨(closed_pullback hK).isCompact,z,hz.1,hz.2,h,ml,hi,e,u,exists_strip hi⟩

end FirstJump.Scalar
