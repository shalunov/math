import RR.Avoid
open MeasureTheory RR.Enum RR.Cube RR.Laws
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace RR
noncomputable section

/-- One operator on a conull domain, at fixed coding and higher points.
The proof constructs the output. It does not select an inverse fiber. -/
theorem relative_random_extraction {b : Tape} {a z : Point} {μ : ℕ → Law}
    (p : Prepared b (fun _ => True) (Decor.law Round.q) a z μ) :
    ∃ (s : Tape → Tape) (H : Transport.Record → Transport.Record),
      Measurable s ∧ Operator H ∧ ∀ᵐ r ∂fairHaar,
      H (columns (cuts z) (graph r)) = graph (s r) ∧
      (∃ m, (r,s r) ∉ Universal.joint (cuts a) m) ∧ MartinLofRelative (name a r) (s r) := by
  obtain ⟨k,H,m,g,l,w⟩ := Extract.before_sample p
  refine ⟨_,H,Extract.tape_meas m,g,?_⟩
  filter_upwards [w,Extract.avoids a m l,Universal.extract_if_avoid a] with r h t e
  exact ⟨h,t,e _ t⟩

theorem cofinal_random {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (hs : Cone (fun x => Strict x (f x))) (b : Tape) :
    ∃ x, ActualTuringLe b x ∧ RandomBelow x (f x) := by
  obtain ⟨a,z,μ,h,e,g⟩ := prepare hf hi hs b (fun _ => True) (Decor.law Round.q)
  obtain ⟨s,H,_,t,w⟩ := relative_random_extraction h
  obtain ⟨r,⟨_,u,_⟩,v,_,l⟩ := (g.and w).exists
  exact ⟨_,(e r).1,s r,(graph_iff _ _).mp (Reduces.trans ⟨H,t,v⟩ u),l⟩

/-- Edition XII, Theorem A.4.3, ordinary Borel-lift setting. -/
theorem borel : BorelTheorem := by
  intro f hf hi hs
  have r := random_cone hf hi (cofinal_random hf hi hs)
  refine ⟨r,jump_on_cone ?_ r⟩
  obtain ⟨b,h⟩ := hs
  exact ⟨b,fun x l => (h x l).1⟩

/-- The degree-valued formulation with existence of an ordinary Borel lift. -/
theorem borel_degree : BorelDegreeTheorem := quotient_iff.mpr borel

end
end RR
