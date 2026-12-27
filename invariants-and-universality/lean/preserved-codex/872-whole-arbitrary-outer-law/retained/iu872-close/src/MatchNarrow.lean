import MatchResidual
import CoinSplit
import FiberSlice
import UseBallot

/-! An unconditional reduction. Only the first alternative is the
full conclusion for the given degree and law data. -/
namespace IU872.ZF.ZFAD
universe u

theorem matching_narrow
    {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        (z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        A.ObjectStatement B S U L T) ∨
        z.model.CoinSplit ∨ z.model.BallotFailure ∨ A.RowFailure L := by
  obtain ⟨transfer,main⟩ := z.matching_reduction uV hi hj ha hb
  refine ⟨transfer,?_⟩
  intro D q L d A B T t
  rcases main D q L d A B T t with yes|fa|fb|ex|bad
  · exact .inl yes
  · exact .inr (.inl (A.coin_split d fa))
  · exact .inr (.inl (B.coin_split d fb))
  · exact .inr (.inr (.inl (z.model.ballot_failure
      (z.use_closed_of_exception d B ex))))
  · rcases A.decide_or_failure d with dec|fail
    · exact .inr (.inr (.inr (z.fiber_slice_failure d A B uV dec bad)))
    · exact .inr (.inl (A.coin_split d fail))

end IU872.ZF.ZFAD

