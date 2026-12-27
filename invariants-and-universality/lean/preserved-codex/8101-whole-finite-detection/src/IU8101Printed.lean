import IU8101CategoryDetection
import IU8101PDetection

namespace IU8101.FO

universe u

/-- InvariantChoice, Finite detection (inv:t:detect), both readings in the
same model of ZF with AD. Each reading has its own exceptional tail.
The product law and its uniqueness are conclusions for every row bank. -/
theorem printed_finite_detection_8_10_1
    (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) {X Dm C R E : M.obj}
    (p : CBER M X Dm C R E) :
    ((Category.AllCovered M X Dm C E ↔ ∃ h, Category.TailErgodic M X Dm E h) ∧
      ∀ h, Category.TailErgodic M X Dm E h → ∀ U,
        M.sub U (Q M X E M.omega) → Category.Measurable M X Dm C E U →
        ∃ H, Category.HeadBorel M X Dm E h H ∧
          Category.Agrees M X Dm C E h (fun t => M.mem t U) H) ∧
    (∀ μ, Probability.Supplied M X Dm μ →
      (∃! ν, Probability.ProductLaw M X Dm μ M.omega ν) ∧
      ∀ ν, Probability.ProductLaw M X Dm μ M.omega ν →
        Probability.ProbabilityDetection M X Dm E μ ν) :=
  ⟨Category.category_finite_detection ad p,
    Probability.probability_finite_detection_8_10_1 M ad X Dm C R E p⟩

end IU8101.FO
