import PFJ.Family
import PFJ.Escape

/-! Edition XII, A.4.4. None of these results accepts a configuration,
dichotomy, determinacy principle, or uniformization as an argument. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

/-- On the same cone, at each base, each higher target has witnesses
for every threshold. This includes constant maps. -/
theorem image_theorem : ImageTheorem := by
  intro f hf hi hn
  apply onCone_mono (cone_inter Tree.family_high (fiber_slices hf hi hn))
  rintro a ⟨hfamily, hstable⟩
  have hr : Realizes (induced f) a := by
    intro b hb k hk
    obtain ⟨_, _, ha', hb', _⟩ := hstable b hb
    obtain ⟨P,hP⟩ := hfamily b hb k hk _ _ ha' hb'
    exact ⟨P,hP.witness hb hk,hP.carries⟩
  exact ⟨hr,hr.exactImage⟩

theorem incomparable_theorem : IncomparableTheorem := by
  intro f hf hi hn hc
  apply onCone_mono (cone_inter (escape hf hi hn hc) (image_theorem f hf hi hn))
  exact fun _ h => outputs_of_escape hf hi hc h.1 h.2.2

/-- Only one good base and its own threshold are selected. -/
theorem conditional_part_one : Target := by
  intro f hf hi hg
  by_cases hn : DomCone (induced f)
  · exact .inr hn
  left
  by_contra hc
  exact good_excludes_perfect hg (incomparable_theorem f hf hi hn hc)

/-- The full printed trichotomy, the uniform nondominating case,
and conditional Martin I. -/
theorem edition_xii_A_4_4 : EditionXII := by
  intro f hf hi
  refine ⟨?_,?_,conditional_part_one f hf hi⟩
  · by_cases hd : DomCone (induced f)
    · apply onCone_mono (domination_empty hd)
      intro a ha
      exact ⟨fun _ => ha, fun hc => (const_not_dom hc hd).elim, fun hn => (hn hd).elim⟩
    by_cases hc : ConstCone (induced f)
    · apply onCone_mono (cone_inter (const_singleton hc) (image_theorem f hf hi hd))
      intro a ha
      exact ⟨fun h => (hd h).elim, fun _ => ha.1 ha.2.2, fun _ h => (h hc).elim⟩
    · apply onCone_mono (cone_inter (image_theorem f hf hi hd)
        (incomparable_theorem f hf hi hd hc))
      intro a ha
      exact ⟨fun h => (hd h).elim,fun h => (hc h).elim,fun _ _ => ⟨ha.1.2,ha.1.1,ha.2⟩⟩
  · intro hn
    exact onCone_mono (image_theorem f hf hi hn) (fun _ h => h.symm)

end PFJ
