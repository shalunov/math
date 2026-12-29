import RR.ModelA43
import RR.Sacks

/-! Theorem A.4.3 and the following Sacks corollary in Edition XII. -/
namespace RR
universe u

theorem editionXII_A43 : Internal.ADTheorem.{u} ∧ BorelDegreeTheorem :=
  ⟨Internal.ad, borel_degree⟩

theorem editionXII_graph : Internal.GraphTheorem.{u} ∧ BorelDegreeTheorem :=
  ⟨Internal.ad_degree, borel_degree⟩

theorem editionXII_with_Sacks :
    Internal.ADTheorem.{u} ∧ BorelDegreeTheorem ∧ WalshNegative :=
  ⟨editionXII_A43.1, (editionXII_A43.{u}).2, sacks⟩

end RR
