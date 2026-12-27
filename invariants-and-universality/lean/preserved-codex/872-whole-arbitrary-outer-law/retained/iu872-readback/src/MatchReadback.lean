import ReadSpread

/-! The surviving alternative is a singleton obstruction. The second
component of that alternative no longer refers to arrays or quotients.
The requested theorem itself would require excluding this alternative. -/
namespace IU872.ZF.ZFAD
universe u

theorem matching_readback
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
        z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        (A.ObjectStatement B S U L T ∨
          z.model.SingleObstruction D q L ∧ z.model.TapeObstruction) := by
  obtain ⟨transfer,main⟩ := z.matching_support uV hi hj ha hb
  refine ⟨transfer,?_⟩
  intro D q L d A B T t
  obtain ⟨ua,ub,answer⟩ := main D q L d A B T t
  refine ⟨ua,ub,?_⟩
  rcases answer with yes|head|solo
  · exact .inl yes
  · exact (z.no_head_impossible d A head.2.1).elim
  · have s := z.single_obstruction d solo
    exact .inr ⟨s,z.tape_obstruction d s⟩

end IU872.ZF.ZFAD

