import IUA41Cut
import IUA41Degrees

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


namespace Grid

variable {Z : Type} [MeasurableSpace Z] (G : Grid Z Degree)

/-- Borel real names and countability of the inverse incidences.
The Borel names on inactive slots have no required values. -/
structure Names where
  rep : Z → ℕ → Cantor
  degree : ∀ z i, G.valid z i → actualDegree (rep z i) = G.name z i
  measurable : ∀ i, Measurable (fun z => rep z i)
  thin : ∀ d, {z | d ∈ range (G.label z)}.Countable

namespace Names

variable {G} (N : G.Names) (S : G.Cut) (Y : Z → Cantor)

/-- On a nonempty set of at most k selected labels, use a complete
k-list (repetitions allowed). Else use copies of the base code. -/
def output (k : ℕ) (z : Z) (i : Fin k) : Cantor :=
  if S.fits k z then N.rep z (S.list k z i) else Y z

theorem test {k : ℕ} (h : Measurable Y) (i : Fin k) :
    Measurable fun z => N.output S Y k z i := by
  have m : Measurable (fun w : Z × ℕ => N.rep w.1 w.2) :=
    measurable_from_prod_countable_left N.measurable
  exact Measurable.ite (S.mfits k)
    (m.comp (measurable_id.prodMk ((S.mlist k).eval (a := i)))) h

theorem incident {k : ℕ} {z : Z} (h : S.fits k z) (i : Fin k) :
    actualDegree (N.output S Y k z i) = G.name z (S.list k z i) := by
  rw [output,ite_eq_left h]
  exact N.degree _ _ (S.valid _ _ (S.entry h i))

theorem covers {k : ℕ} {z : Z} (h : S.fits k z) {i : ℕ} (hi : i ∈ S.slots z) :
    ∃ j, N.output S Y k z j = N.rep z i := by
  rw [← S.list_range h] at hi
  obtain ⟨j,rfl⟩ := hi
  exact ⟨j,by rw [output,ite_eq_left h]⟩

theorem child {k : ℕ} {x y : Z} (h : S.twin x y)
    (he : actualDegree (Y y) = actualDegree (Y x)) (i : Fin k) :
    ∃ j, ActualTuringLe (N.output S Y k y j) (N.output S Y k x i) := by
  by_cases hx : S.fits k x
  · have hy := S.fits_transfer h hx
    obtain ⟨t,ht,e⟩ := h.1 _ (S.entry hx i)
    obtain ⟨j,hj⟩ := N.covers S Y hy ht
    refine ⟨j,eq_le ?_⟩
    rw [hj,N.degree _ _ (S.valid _ _ ht),N.incident S Y hx,e]
  · have hy : ¬S.fits k y := fun hh => hx (S.fits_transfer ⟨h.2,h.1⟩ hh)
    refine ⟨i,eq_le ?_⟩
    rw [output,output,ite_eq_right hx,ite_eq_right hy,he]

theorem occur (inj : Function.Injective Y) (q : Cantor) :
    ∃ U : Set Z, U.Countable ∧ ∀ k z i, N.output S Y k z i = q → z ∈ U := by
  refine ⟨{z | actualDegree q ∈ range (G.label z)} ∪ (Y ⁻¹' {q}),
    (N.thin _).union ((countable_singleton q).preimage inj), ?_⟩
  intro k z i e
  by_cases h : S.fits k z
  · left
    rw [← e, N.incident S Y h]
    exact ⟨⟨_,S.valid _ _ (S.entry h i)⟩,rfl⟩
  · right
    rw [output,ite_eq_right h] at e
    exact e

end Names
end Grid
end IUA41
