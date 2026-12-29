import PFJ.Bridge
import Martin.ExpansionEnd

noncomputable section
open MeasureTheory Set
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41
open Martin.Computability
namespace PFJ

/-- The KH theorem transported to the book's exact degree quotient. -/
theorem random_slice {f : Cantor → Cantor} (hf : Measurable f) (hi : Inv f) (a : Degree) :
    (∃ c, ConullAt a {d | induced f d = c}) ∨
    ConullAt a {d | d ≼ induced f d} := by
  obtain ⟨x,rfl⟩ := actualDegree_surjective a
  rcases Martin.RandomSlice.randomSliceDichotomy hf (kh_inv hi) x with ⟨t,h⟩|h
  · left
    refine ⟨actualDegree t,?_⟩
    simp only [ConullAt,dj_real,mem_ofPred_eq,induced_real hi]
    simpa only [kh_same,kh_pair] using h
  · right
    simp only [ConullAt,dj_real,mem_ofPred_eq,induced_real hi,below_real]
    simpa only [kh_reduce,kh_pair] using h

theorem stability {f : Cantor → Cantor} (hf : Measurable f) (hi : Inv f)
    (hn : ¬ DomCone (induced f)) : OnCone (Stable (induced f)) := by
  obtain ⟨s,hs⟩ := (decide_cone (nondom_borel hf hi)).resolve_left hn
  refine (decide_cone (stable_borel hf hi)).resolve_right ?_
  rintro ⟨t,ht⟩
  obtain ⟨x,hx⟩ := actualDegree_surjective (dj s t)
  rcases Martin.RandomSlice.randomSliceDichotomy hf (kh_inv hi) x with ⟨y,h⟩|h
  · obtain ⟨u,hu⟩ := (Martin.RandomSlice.stable_ae (kh_inv hi) h).exists
    rw [← stable_real hi,kh_pair,← dj_real,hx] at hu
    exact ht _ ((le_dj_right s t).trans (le_dj_left _ _)) hu
  · obtain ⟨u,hu⟩ := h.exists
    rw [kh_reduce,← below_real,← induced_real hi,kh_pair,← dj_real,hx] at hu
    exact hs _ ((le_dj_left s t).trans (le_dj_left _ _)) hu

/-- Both arbitrary conull sets used for a fixed high pair really are
Borel pullbacks. The empty face belongs to the first one. -/
theorem fiber_slices {f : Cantor → Cantor} (hf : Measurable f) (hi : Inv f)
    (hn : ¬ DomCone (induced f)) :
    OnCone fun a => ∀ b, a ≼ b →
      let A := {d | induced f d = induced f a}
      let B := {d | induced f d = induced f b}
      DBorel A ∧ DBorel B ∧ ConullAt a A ∧ ConullAt b B ∧ a ∈ A := by
  obtain ⟨s,hs⟩ := stability hf hi hn
  exact ⟨s,fun a ha b hb => ⟨output_borel hf hi _,output_borel hf hi _,
    hs a ha, hs b (ha.trans hb),rfl⟩⟩

end PFJ
