import IU222SectionsAD

/- Internal rowwise zero-one for the original cylinder budget.
   The finite-mask estimate is IU221FO.saturation_thin. Its proof uses
   internal word levels and compactness, with no standard bound on a mask. -/
open IU16410 IU823FO IU821FO IU221FO
noncomputable section
namespace IU222FO
universe u
set_option autoImplicit false
variable {M : Model.{u}} {I e J U : M.obj}

namespace Dyadic

/-- The bound may depend on the internal row. Unused addresses in the
    numbering impose no extra condition on the row arrays. -/
theorem sample_flip (I e : M.obj) {x y : Real M} (h : RowTail x y) :
    FlipPair M I (sample I e x) (sample I e y) := by
  intro i hi
  obtain ⟨b,v⟩ := h (serial M e i)
  exact ⟨b,fun j hj => by rw [sample_bit hi,sample_bit hi,v j hj]⟩

/-- A prefix mask on just the retained sites, with the complementary
    rows fixed. The depth n lies in the model's own omega. -/
theorem splice_prefix_flip (num : Numbered M I e) (j : M.sub J I)
    (c : Complement M I J U) (x y z : Real M) (n : N M) :
    FlipPair M I
      (splice M I J (sample J e (addBits x (clip n z))) (sample U e y))
      (splice M I J (sample J e x) (sample U e y)) := by
  rw [← sample_mix num j c,← sample_mix num j c]
  apply sample_flip
  intro i
  obtain ⟨b,v⟩ := add_tail x z n i
  refine ⟨b,fun t ht => ?_⟩
  rw [mix_bit (usedD _ _),mix_bit (usedD _ _),v t ht]

/-- A formula on row arrays gives a definable tape event by pulling
    back its separated set of rows along the numbering chart. -/
theorem sample_region (I e : M.obj) {P : M.obj → Prop} (p : D (base M) P) :
    Region M (fun x => P (sample I e x)) := by
  obtain ⟨B,b⟩ := event_set I p
  intro Γ A x a
  exact ((sampleD a I e).mem (V.const B)).congr
    (fun _ => (b _).trans (and_iff_right (sample_rows _ _ _)))

/-- Positive events have a positive closed part on the chart. The
    row-tail saturation of this part has thin complement at every
    internal precision, hence the complement is null on the rows. -/
theorem typical_of_positive (ad : AD M) (num : Numbered M I e) {P : M.obj → Prop}
    (p : D (base M) P)
    (inv : ∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → (P r ↔ P t))
    (pos : Positive M I P) : Typical M I P := by
  have d : Region M (fun x => P (sample I e x)) := sample_region I e p
  have big : ¬Vanishes (fun x => P (sample I e x)) :=
    fun h => pos ((sample_null ad num d).mpr h)
  obtain ⟨W,b,w,q⟩ := inner ad d big
  apply (sample_null ad num (P:=fun r => ¬P r) (fun x => (d x).neg)).mpr
  intro k
  exact saturation_thin ad w q
    (fun _ _ h => (inv _ _ (sample_rows _ _ _) (sample_rows _ _ _) (sample_flip I e h)).mp) k

end Dyadic

/-- Zero-one for internally definable events on arbitrary internally
    countable products, under simultaneous finite changes in each row. -/
theorem zero_one_of_ad (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) :
    ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
      (∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → (P r ↔ P t)) →
      Typical M I P ∨ Null M I P := by
  rintro I ⟨e,num⟩ P p inv
  by_cases empty : I = M.empty
  · subst I
    by_cases h : P M.empty
    · exact .inl ((empty_law M P).mpr h)
    have t := (empty_law M (fun r => ¬P r)).mpr h
    exact .inr (Null.subset t (fun _ _ a v => v a))
  by_cases h : Null M I P
  · exact .inr h
  exact .inl (Dyadic.typical_of_positive ad (e:=e) num p inv h)

/-- The four fair-product facts, all on the same arbitrary model. -/
theorem fair_facts_of_ad (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) : FairFacts M where
  sections := sections_of_ad M ad
  full := full_product
  simultaneous := simultaneous_of_ad ad
  zero_one := zero_one_of_ad M ad

end IU222FO
