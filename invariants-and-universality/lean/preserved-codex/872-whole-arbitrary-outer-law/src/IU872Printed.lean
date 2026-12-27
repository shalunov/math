import SliceObstacle
import IU881MartinOuter

namespace IU872.ZF.ZFAD
universe u

/-- Both alternatives of the marked obstruction give a code on the
membership model itself. Its AD witness uses the same natural games. -/
theorem no_mark_gap {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {D q L : V} (obj : z.model.Degrees D q L) : ¬ z.model.MarkGap D q L := by
  intro bad
  exact IU881.Freeze.no_failureCode (To823.face z) (To823.determinacy z)
    (To823.marked_failureCode z obj bad)

/-- InvariantChoice, inv:t:match. The ordered tensor and the joint
remainder image use the full internal laws. The second conjunct of
ObjectStatement quantifies over every realizing function graph. -/
theorem printed_matching_8_7_2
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
        A.ObjectStatement B S U L T := by
  obtain ⟨transfer, matching⟩ := z.matching_marked uV hi hj ha hb
  refine ⟨transfer, ?_⟩
  intro D q L obj A B T tensor
  obtain ⟨source, target, alternatives⟩ := matching D q L obj A B T tensor
  exact ⟨source, target, alternatives.resolve_right (fun failure =>
    z.no_mark_gap obj failure.2.2)⟩

end IU872.ZF.ZFAD
