import IU11121Colored
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The colored seed and the universal null ideal in the ordinary standard
Borel setting. The coordinate hypotheses encode specific outputs of the
random-extension argument; they are not consequences of ordinary ZFC alone.
The noise parameter uses Mathlib's closed unit interval with volume. -/
open Set Cardinal Function MeasureTheory ProbabilityTheory unitInterval
namespace IU11121.Colored
variable {X J : Type} [MeasurableSpace X]

theorem sizeOfUncountable {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    (h : ¬ Countable A) : #A = 𝔠 := by
  rw [mk_congr (PolishSpace.measurableEquivNatBoolOfNotCountable h).toEquiv]
  simp

theorem sizeOfBorel (A : Type) [MeasurableSpace A] [StandardBorelSpace A] :
    #{s : Set A | MeasurableSet s} ≤ 𝔠 := by
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := MeasurableSpace.countableGeneratingSet A)
    ((mk_le_aleph0_iff.mpr MeasurableSpace.countable_countableGeneratingSet).trans
      aleph0_le_continuum)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at h
  exact h

def live (D : Set (X × I)) : Set X := {x | volume (Prod.mk x ⁻¹' D) ≠ 0}

def Requests (X : Type) [MeasurableSpace X] :=
  {D : Set (X × I) // MeasurableSet D ∧ ¬ (live D).Countable}

def ColoredSeed (s : X → I) (color : X → J) : Prop :=
  (∀ D : Set (X × I), MeasurableSet D → ¬(live D).Countable →
    ∀ j, ∃ x, color x = j ∧ (x, s x) ∈ D) ∧
  ∀ D : Set (X × I), MeasurableSet D →
    {x | (x, s x) ∈ D ∧ volume (Prod.mk x ⁻¹' D) = 0}.Countable

/-- No common countable support of the input points is required. -/
theorem shared [StandardBorelSpace X] [Nonempty J] (hX : ¬ Countable X)
    (hJ : #J = 𝔠) (r : J → I) (support : X → Set J)
    (small : ∀ x, (support x).Countable)
    (hits : ∀ S : Set I, MeasurableSet S → volume S ≠ 0 → 𝔠 ≤ #(r ⁻¹' S))
    (avoidance : ∀ D : Set (X × I), MeasurableSet D →
      ∃ C : Set J, C.Countable ∧ ∀ x j, j ∉ support x → j ∉ C →
        volume (Prod.mk x ⁻¹' D) = 0 → (x,r j) ∉ D) :
    ∃ idx color : X → J, Injective idx ∧ (∀ x, idx x ∉ support x) ∧
      ColoredSeed (r ∘ idx) color := by
  classical
  have cardX := sizeOfUncountable hX
  have req : #(Requests X) ≤ 𝔠 :=
    (mk_subtype_mono (fun _ h => h.1)).trans (sizeOfBorel (X × I))
  have bound : #(Requests X × J) ≤ #X := by
    rw [mk_prod, lift_id, lift_id, hJ, cardX]
    exact (mul_le_mul' req (le_refl 𝔠)).trans_eq continuum_mul_self
  have enough (d : Requests X) : #X ≤ #(live d.val) := by
    have ms : MeasurableSet (live d.val) :=
      (measurable_measure_prodMk_left (ν := (volume : Measure I)) d.property.1)
        (measurableSet_singleton 0).compl
    let := ms.standardBorel
    exact (cardX.trans (sizeOfUncountable d.property.2).symm).le
  let allowed (x : X) (d : Requests X) := r ⁻¹' (Prod.mk x ⁻¹' d.val)
  have hv (x : X) (d : Requests X) (hx : x ∈ live d.val) :
      #X ≤ #(allowed x d) := by
    rw [cardX]
    exact hits _ (measurable_prodMk_left d.property.1) hx
  obtain ⟨idx,col,inj,free,hit⟩ := assign (fun d : Requests X => live d.val)
    allowed support bound (cardX ▸ aleph0_lt_continuum) enough
    (cardX.trans hJ.symm).le hv small
  refine ⟨idx,col,inj,free,?_,?_⟩
  · intro D mD big j
    obtain ⟨x,_,eq,h⟩ := hit ⟨D,mD,big⟩ j
    exact ⟨x,eq,h⟩
  · intro D mD
    obtain ⟨C,hC,avoid⟩ := avoidance D mD
    refine (hC.preimage inj).mono ?_
    rintro x ⟨h,zero⟩
    by_contra hn
    exact avoid x (idx x) (free x) hn zero h

end IU11121.Colored
