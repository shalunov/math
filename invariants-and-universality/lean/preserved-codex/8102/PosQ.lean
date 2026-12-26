import PosPart

open Set MeasureTheory
namespace FD

variable {X : ℕ → Type} (E : ∀ i, Setoid (X i))

abbrev Q (A : Set ℕ) := Part (fun i => Quotient (E i)) A

def q {A : Set ℕ} (x : Part X A) : Q E A :=
  fun i => Quotient.mk (E i.val) (x i)

theorem q_onto {A : Set ℕ} : Function.Surjective (q E (A := A)) := by
  intro u
  exact ⟨fun i => (u i).out, funext fun i => Quotient.out_eq (u i)⟩

def proj (n : ℕ) : Q E univ → Q E (Iio n) := rest (subset_univ _)

variable [∀ i, MeasurableSpace (X i)]

/-- The entire pullback σ-algebra for the joint quotient. -/
def qBorel (A : Set ℕ) : MeasurableSpace (Q E A) :=
  MeasurableSpace.map (q E) inferInstance

theorem measurable_q {A : Set ℕ} :
    @Measurable _ _ _ (qBorel E A) (q E) := fun _ hs => hs

theorem measurable_proj {M : MeasurableSpace (Q E univ)}
    (hM : qBorel E univ ≤ M) (n : ℕ) :
    @Measurable _ _ M (qBorel E (Iio n)) (proj E n) := by
  intro S hs
  apply hM
  have hr : Measurable (rest (X := X) (subset_univ (Iio n))) := by
    unfold rest
    fun_prop
  exact hr (measurable_q E hs)

#print axioms q_onto
#print axioms measurable_q
#print axioms measurable_proj
end FD
