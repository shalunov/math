import FirstJump.Shifted.Oracle

/-! Ordinary degree maps without a given representative map, and measurable
lifts with the specified representatives. -/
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

theorem lift_inputs {H : ActualDegrees → ActualDegrees} {f : Tape → Tape}
    (q : Lift H f) (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H TestAt)) :
    Cone (fun x => ActualTuringLe x (f x)) ∧ Cofinal (EveryMinimum f) := by
  constructor
  · obtain ⟨b,k⟩ := low
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨r,d,g⟩ := k _ hx
    exact ActualTuringLe.trans g ((actualDegree_eq_iff _ _).mp (d.symm.trans (q x))).1
  intro b
  obtain ⟨x,u,r,d,g⟩ := h b
  exact ⟨x,u,fun m hm => ((at_join hm).mp (g m hm)).mono ((actualDegree_eq_iff _ _).mp (d.symm.trans (q x))).1
    (ActualTuringLe.refl _)⟩

theorem degree_selection_ad (ad : NaturalAD) {L : Set (Tape × Point)} (l : ∀ b, ∃ p, (b,p) ∈ L)
    {H : ActualDegrees → ActualDegrees} (low : Cone (At H ActualTuringLe))
    (h : Minima.Cofinal (At H TestAt)) :
    ∃ a j C y, Family L y ∧ ∀ v, ∃ r, H (actualDegree (y v)) = actualDegree r ∧
      ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C := by
  let f (x : Tape) := (actualDegree_surjective (H (actualDegree x))).choose
  have q : Lift H f := fun x => (actualDegree_surjective _).choose_spec.symm
  obtain ⟨u,k⟩ := lift_inputs q low h
  obtain ⟨a,j,C,y,g,p⟩ := selection_ad ad l q.invariant u k
  refine ⟨a,j,C,y,g,fun v => ?_⟩
  obtain ⟨r,d,w⟩ := p v
  exact ⟨r,(q _).trans d.symm,w⟩

theorem degree_selection_borel {L : Set (Tape × Point)} (c : IsClosed L) (l : ∀ b, ∃ p, (b,p) ∈ L)
    {H : ActualDegrees → ActualDegrees} {f : Tape → Tape} (hf : Measurable f) (q : Lift H f)
    (low : Cone (At H ActualTuringLe)) (h : Minima.Cofinal (At H TestAt)) :
    ∃ a j C y, Family L y ∧ ∀ v,
      ConditionP (base (y v)) (parameter (y v)) (shift (y v)) (f (y v)) a j C := by
  obtain ⟨u,k⟩ := lift_inputs q low h
  exact selection_borel c l hf q.invariant u k

end
end FirstJump.Shifted
