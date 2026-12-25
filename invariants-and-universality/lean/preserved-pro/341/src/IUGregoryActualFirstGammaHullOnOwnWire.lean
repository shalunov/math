import IUGregoryActualFixedHullWithCertificate
import IUGregoryActualGammaOneBaireSound
import IUGregoryActualGammaOneBaireComplete

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

theorem actual_literal_fixedHull_of_one_baire_certificate
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (safe : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤ →
      S.Countable) :
    ∃ b : EnumerationTest,
      (∀ q,(∃ w,AvoidsForbidden F q w)→b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤ →
          S.Countable :=
  actual_literal_fixedHull_of_Gamma_certificate F e onto safe _ actualGregoryOneBaireAcceptance_borel
    (fun a w=>actualGregoryOneBaireAcceptance_sound e (originalComparisonBank F a) w)
    (fun a D R=>actualGregoryOneBaireAcceptance_complete e onto (originalComparisonBank F a) D R)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_literal_fixedHull_of_one_baire_certificate
