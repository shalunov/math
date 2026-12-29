import RR.Borel
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
namespace RR
noncomputable section

/-- The c.e. equality conclusion specialized to one fixed expression index. -/
theorem fixed_index (e : ℕ) (h : Invariant (W e))
    (l : Cone (fun x => Strict x (W e x))) :
    Cone (fun x => actualDegree (W e x) = actualDegree (jumpTape x)) := by
  apply (borel (W e) (W_borel e) h l).2
  exact ⟨fun _ => false,fun _ _ => ⟨e,rfl⟩⟩

/-- Sacks's question as stated in Walsh, §6, Question 6.3. -/
theorem sacks : WalshNegative := by
  rintro ⟨e,h,l⟩
  obtain ⟨b,q⟩ := fixed_index e h ⟨fun _ => false,fun x _ => (l x).1⟩
  exact (l b).2.2 ((actualDegree_eq_iff _ _).mp (q b (ActualTuringLe.refl b))).2

end
end RR
