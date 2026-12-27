import IU631AllFinite

open IU823 IU631Final IU631FO.Presentation
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1200000

/-- Theorem 6.3.1, Products. Both graphs are formed in the original model.
In the countable case the unordered conclusion holds for every finite n ≥ 3. -/
theorem printed_products_6_3_1 : ProductsSpec := by
  intro L Z ad κ h init n hn b branch
  have forward := IU631FO.products_necessity_6_3_1 L Z ad κ h init n hn b branch
  suffices (∃ f, Criterion Z h n b f) → Positive Z h n from
    ⟨⟨forward,fun p => (this p).1⟩,fun p => (this p).2⟩
  rintro ⟨f,hf⟩
  let I := identification Z
  have a := I.determinacy ad
  obtain ⟨j,hj⟩ := fixedMap I a
  cases branch with
  | countable size _ =>
    subst κ
    exact countablePositive I a hn hj
  | high size cof single =>
    have hb : Num (K Z h) b := by rw [funext single]; exact Num.const 0
    exact sectionsPositive hb ⟨0,(Ordinal.natCast_lt_omega0 0).trans size⟩ hj hf
      (common I a init size (.inl cof))
  | low size _ _ part =>
    exact sectionsPositive part.1 ⟨0,(Ordinal.natCast_lt_omega0 0).trans size⟩ hj hf
      (common I a init size (.inr part))

end IU631
