import IUReadout

/-!
# External completeness of the Borel syntax

All choices in this file take place in the ambient universe. Choosing a
sequence of codes here gives no membership of its graph in any ground model.
The ground membership assertion for the bank is proved in IUReadout.
-/

noncomputable section
namespace IU1082
open MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)

namespace Code

/-- The denotations form a σ-algebra by the syntax constructors. -/
private abbrev codedSpace : MeasurableSpace Cantor where
  MeasurableSet' s := ∃ c : Code, c.denote = s
  measurableSet_empty := ⟨empty,denote_empty⟩
  measurableSet_compl := by
    rintro _ ⟨c,rfl⟩
    exact ⟨c.neg,rfl⟩
  measurableSet_iUnion := by
    intro s hs
    choose c hc using hs
    exact ⟨join c, congrArg (fun f : ℕ → Set Cantor => ⋃ n, f n) (funext hc)⟩

theorem exists_of_measurable {s : Set Cantor} (hs : MeasurableSet s) :
    ∃ c : Code, c.denote = s := by
  have hi : @Measurable Cantor Cantor codedSpace inferInstance id := by
    let : MeasurableSpace Cantor := codedSpace
    apply measurable_pi_iff.mpr
    intro n
    apply measurable_to_bool
    exact ⟨bit n,rfl⟩
  exact hi hs

end Code

/-- Each coordinate preimage has a code. Their indicators agree everywhere. -/
theorem exists_evaluate {f : Cantor → Cantor} (hf : Measurable f) :
    ∃ c : ℕ → Code, evaluate c = f := by
  have h (n : ℕ) : MeasurableSet {x | f x n = true} :=
    (measurable_pi_iff.mp hf n) (measurableSet_singleton true)
  choose c hc using fun n => Code.exists_of_measurable (h n)
  refine ⟨c,?_⟩
  funext x n
  apply Bool.eq_iff_iff.mpr
  rw [evaluate,decide_eq_true_eq,hc n]
  rfl

end IU1082
