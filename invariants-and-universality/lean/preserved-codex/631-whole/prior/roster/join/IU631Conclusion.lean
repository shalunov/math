import IU631Law
import IU631Original
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}

open Presentation

theorem mixed_confinement {κ W : M.obj} (ad : AD M) (l : Linear M κ)
    (B : M.obj) (hw : Functional M W) :
    ∃ (z : Real M) (G : M.obj), Joint M κ B W z G ∧
      ∀ E, TagEmbedding M κ E →
        ∃ P A H, (∀ t, M.mem t P ↔ AllPairs M κ t) ∧
          (∀ t, M.mem t A ↔ Area M κ E G B t) ∧ M.sub A P ∧
          Bijection M P A H ∧ Confined M κ B W E A z :=
  native_mixed_subset ad l (singleToCharts (PairTest.index_constancy ad l)) B hw

/-- Necessity in the model of IU631.ProductsSpec, on every printed branch. -/
theorem products_necessity_6_3_1 (L : U) (Z : TransitiveZF L) (ad : IU823.AD L)
    (κ : Ordinal.{0}) (h : κ.toZFSet ∈ L) (init : IU631.InitialIn Z h)
    (n : ℕ) (hn : 3 ≤ n) (b : Tag κ → ℕ) (branch : IU631.Case Z h n b) :
    (∃ w, IU631.Witness (X Z h) n (IU631.graph (X Z h)) w) →
    ∃ f, IU631.Criterion Z h n b f := by
  rintro ⟨w,hw⟩
  let I := identification Z
  exact criterion_of_witness Z ad h init hn branch
    (fun _ _ => PairTest.index_constancy (I.determinacy ad) (I.linear h)) hw

end IU631FO
