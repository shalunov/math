import IU8101PSeparation
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E : M.obj}

/-- Cylinder nullity in the product is exactly nullity for the given
finite marginal. No invariance of the probability is used. -/
theorem quotient_small_prefix (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (E W : M.obj) :
    QuotientSmall M X Dm E ν W ↔ M.sub W (Q M X E M.omega) ∧
      ∃ n : N M, ∃ U, M.sub U (Q M X E (initial M n.v)) ∧
        Event (piChart M X Dm (initial M n.v)) (pullQ M X E (initial M n.v) U) ∧
        (∀ ξ, ProductLaw M X Dm μ (initial M n.v) ξ →
          read M ξ (pullQ M X E (initial M n.v) U) = M.empty) ∧
        ∀ t, M.mem t (Q M X E M.omega) → (M.mem t W ↔ M.mem (rest M (initial M n.v) t) U) := by
  apply and_congr_right
  intro _
  apply exists_congr
  intro n
  apply exists_congr
  intro U
  apply and_congr_right
  intro _
  apply and_congr_right
  intro b
  apply and_congr_left
  intro _
  have a := opposite (prefix_sub n)
  have t := product_law ad p s (tail_sub a)
  constructor
  · intro e ξ h
    rwa [←cylinder_value p s a m h t b]
  intro h
  have v := product_law ad p s (prefix_sub n)
  rw [cylinder_value p s a m v t b]
  exact h _ v

/-- The probability clause on one supplied product, with its completion
taken on the original product of the Polish spaces. -/
def ProbabilityDetection (M : Model.{u}) (X Dm E μ ν : M.obj) :=
  (NullDetection M X Dm E ν ↔ ∃ h, EventuallyErgodic M X Dm E μ h) ∧
  ∀ h : N M, EventuallyErgodic M X Dm E μ h →
    ∀ Z, M.sub Z (Q M X E M.omega) → ∀ r,
      CompletedEvent (piChart M X Dm M.omega) ν (pullQ M X E M.omega Z) r →
      QuotientHead M X Dm E ν Z h

theorem probability_detection (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) :
    ProbabilityDetection M X Dm E μ ν :=
  ⟨⟨probability_detection_reverse ad c s m,fun ⟨_,e⟩ => probability_detection_forward ad c s m e⟩,
    fun _ e Z z _ v => probability_head ad c s m e Z z v⟩

/-- The probability reading of Finite detection. The original charts, relations
and arbitrary row probabilities are supplied. Existence and uniqueness of the
joint law are conclusions. The statement also accepts any separately supplied
graph with the same rectangle values. -/
def ProbabilityReading (M : Model.{u}) :=
  ∀ X Dm C R E, CBER M X Dm C R E → ∀ μ, Supplied M X Dm μ →
    (∃! ν, ProductLaw M X Dm μ M.omega ν) ∧
    ∀ ν, ProductLaw M X Dm μ M.omega ν → ProbabilityDetection M X Dm E μ ν

theorem probability_finite_detection_8_10_1 (M : Model.{u}) (ad : AD M) :
    ProbabilityReading M :=
  fun _ _ _ _ _ c _ s =>
    ⟨unique_product ad c.codes s (fun _ h => h),fun _ m => probability_detection ad c s m⟩

end IU8101.FO.Probability
