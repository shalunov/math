import GH.Profile

/-! Boldface projective complexity, with real quantification over Baire space. -/
open Set MeasureTheory
namespace IUA11

def Sigma12 {T : Type} [TopologicalSpace T] (A : Set T) :=
  ∃ B : Set (T × GH.Par), AnalyticSet Bᶜ ∧ ∀ t, t ∈ A ↔ ∃ u, (t,u) ∈ B

end IUA11
