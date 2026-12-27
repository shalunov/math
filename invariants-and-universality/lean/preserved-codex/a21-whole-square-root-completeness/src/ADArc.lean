import ADCriterion
import ADForecast

/-! Two cyclic readings at unrelated phases have one simultaneous
uncut subinterval of length at least a third of a period. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

def phase (q p i : ℕ) := if p+i < q then p+i else p+i-q

theorem common_arc {q p r : ℕ} (hp : p < q) (hr : r < q) :
    ∃ s l u v : ℕ, q ≤ 3*l ∧ s+l ≤ q ∧ u+l ≤ q ∧ v+l ≤ q ∧
      ∀ i < l, phase q p (s+i) = u+i ∧ phase q r (s+i) = v+i := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b < q) :
      ∃ s l u v : ℕ, q ≤ 3*l ∧ s+l ≤ q ∧ u+l ≤ q ∧ v+l ≤ q ∧
        ∀ i < l, phase q a (s+i) = u+i ∧ phase q b (s+i) = v+i := by
    by_cases h : q ≤ 3*(q-b)
    · refine ⟨0,q-b,a,b,h,by omega,by omega,by omega,?_⟩
      intro i hi
      unfold phase
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      simp
    by_cases h' : q ≤ 3*(b-a)
    · refine ⟨q-b,b-a,a+(q-b),0,h',by omega,by omega,by omega,?_⟩
      intro i hi
      unfold phase
      rw [ite_eq_left (by omega),ite_eq_right (by omega)]
      constructor <;> omega
    refine ⟨q-a,a,0,b-a,by omega,by omega,by omega,by omega,?_⟩
    intro i hi
    unfold phase
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    constructor <;> omega
  rcases le_total p r with h|h
  · exact aux p r h hr
  obtain ⟨s,l,u,v,h₁,h₂,h₃,h₄,h₅⟩ := aux r p h hp
  exact ⟨s,l,v,u,h₁,h₂,h₄,h₃,fun i hi => (h₅ i hi).symm⟩

variable {A : Type} [DecidableEq A]

def defects (q p : ℕ) (w : List A) (f : ℕ → A) :=
  (Finset.range q).filter (fun i => w[phase q p i]? ≠ some (f i))

def fits (q : ℕ) (δ : ℝ) (w : List A) (f : ℕ → A) :=
  ∃ p < q, ((defects q p w f).card : ℝ) ≤ q*δ

omit [DecidableEq A] in
theorem crop_at {w : List A} {u l i : ℕ} (hi : i < l) :
    (crop w u l)[i]? = w[u+i]? := by
  simp [crop,hi]

end ToralAbC.Nested.Descent.Shift
