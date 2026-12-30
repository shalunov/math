import FirstJump.Estimates.ScalarBridge
import FirstJump.Estimates.MajorantBridge
import FirstJump.Coding

/-! Continuous upper estimates and uniform separation, for the original
scalar transform, the signed coding schedule and the selected open rows. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates


open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe actualDegree)
open InvariantsUniversality.Chapter8.MissingMass (join)

/-- One schedule, fixed before x, works for every strip, outer prefix, positive
level and finite selector. The separation threshold is independent of x and
of both dimensions of a matching selector. -/
def Conclusion (H : Coding.Field) (s : Coding.Schedule) (B : ℕ → Field) : Prop :=
  ∀ l, 3 ≤ l → ∀ k (p : Fin k → Bool),
    (∀ n, 1 ≤ n → ∀ q : Selector,
      TendstoUniformly (fun d (b : Tape × ↥(Scalar.strip l)) =>
        expectation p q Scalar.T b.2.val (Coding.vd s d b.1) (rep H n))
        (fun b => upper H s p n q b.1 b.2.val) atTop ∧
      Continuous (fun b : Tape × ↥(Scalar.strip l) => upper H s p n q b.1 b.2.val) ∧
      ∀ x w, w ∈ Scalar.strip l →
        expectation p q Scalar.T w (Coding.v s x) (B n) ≤ upper H s p n q x w) ∧
    (∀ w ∈ Scalar.strip l, ∀ z ∈ Scalar.strip l, Scalar.val w ≠ Scalar.val z →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x (q : Selector), q.Matches Scalar.T z →
        upper H s p n q x w ∈ Ico (0 : ℝ) ε) ∧
      ∀ x, Tendsto (fun n => sSup {b : ℝ | ∃ q : Selector,
        q.Matches Scalar.T z ∧ upper H s p n q x w = b}) atTop (𝓝 0))

theorem estimates_for {H : Coding.Field} {s : Coding.Schedule} {B : ℕ → Field}
    (h : Coding.Bounds H) (good : Coding.Good H s)
    (hb : ∀ n, 1 ≤ n → LowerSemicontinuous (Function.uncurry (B n)) ∧
      (∀ a y, B n a y ∈ Icc (0 : ℝ) 1) ∧ (∀ a, ∀ᵐ y ∂ν, B n a y ≤ H n a y)) :
    Conclusion H s B := by
  intro l hl k p
  constructor
  · intro n hn q
    obtain ⟨hB,h01,hm⟩ := hb n hn
    exact estimate_at h good hl hn hB h01 hm p q
  · intro w hw z hz hne
    exact ⟨fun _ => separate_uniform h good hl hw hz hne p,
      separate_at h good hl hw hz hne p⟩

variable {ι D : Type} [Countable ι] (cyl : D → Set Tape) (C : ι → Set Tape)
  (lev : ι → ℕ) (run : ι → ℕ → Majorants.Input Tape Tape → Option D)
  (hC : ∀ i, μ (C i) ≠ 0) (ho : ∀ d, IsOpen (cyl d))
  (hw : ∀ i n d, IsOpen {y | run i n y = some d})

include hC ho hw

/-- Use a family and schedule already selected by the caller. -/
theorem selected_estimates
    (F : TrimFamily cyl C lev run) (r : ℕ → ι) (hr : ∀ n, 1 ≤ n → lev (r n) = n)
    (sel : Tape → F.L) (hs : Continuous sel) {s : Coding.Schedule}
    (good : Coding.Good (F.codingField r sel) s) :
    Conclusion (F.codingField r sel) s (selected F r sel) :=
  estimates_for (F.codingBounds r sel hr hs) good (fun n _ =>
    selected_bounds hC ho hw F r sel hs n)

/-- Construct one family before the parameter selection. Given any continuous
selection and choice of rows, construct one schedule with the degree property
and both estimates. No condition is imposed on a representative at the limit. -/
theorem receive :
    ∃ F : TrimFamily cyl C lev run,
      ∀ (r : ℕ → ι), (∀ n, 1 ≤ n → lev (r n) = n) →
      ∀ (sel : Tape → F.L), Continuous sel →
        Coding.Bounds (F.codingField r sel) ∧
        ∃ (s : Coding.Schedule) (b : Tape), Coding.Good (F.codingField r sel) s ∧
          (∀ x, ActualTuringLe b x → ∀ R,
            actualDegree (Coding.v s x R) = actualDegree (join (x,R))) ∧
          Conclusion (F.codingField r sel) s (selected F r sel) := by
  obtain ⟨F,hF⟩ := Majorants.fair_majorants cyl C lev run hC ho hw
  refine ⟨F,?_⟩
  intro r hr sel hs
  obtain ⟨h,s,good⟩ := hF r hr sel hs
  obtain ⟨b,deg⟩ := Coding.degree s
  exact ⟨h,s,b,good,deg,selected_estimates cyl C lev run hC ho hw F r hr sel hs good⟩

end FirstJump.Estimates
