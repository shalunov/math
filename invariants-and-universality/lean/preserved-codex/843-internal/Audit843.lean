import Endpoint843
open IU823FO IU16410 IU843FO
universe u
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true

-- The following ascription checks the standing assumptions, raw square tests,
-- the Baire graph, eventual inequality and exact quotient image.
#check (IU843FO.printed_bounding_8_4_3.{u} :
    ∀ (M : Model.{u}), AD M → ∀ μ : M.obj,
      (IU842.prob M.empty M.omega (IU842.bor M.omega (C M)) (C M) μ ∧
        ∀ (n : N M) x a, M.mem x (C M) → IU842.cyl (C M) n.v x a →
          IU842.mass (sameZF M) μ a = IU842.Mass.real (fraction 1 n)) →
    ∀ Y q τ : M.obj,
      Maps M (C M) Y q →
      (∀ y, M.mem y Y → (∃ x, IU842.G q x y) ∧
        ∃ f, IU842.inj f (fun x => IU842.G q x y) (IU842.N M.omega)) →
      IU842.prob M.empty M.omega (fun a => IU842.sub a Y) Y τ →
      (∀ F, (IU842.fn F (fun i => M.mem i M.omega ∧ i ≠ M.empty) (SquareOpen M) ∧
        ∀ (i : N M) U, IU842.G F i.v U → ∀ t, M.mem t (C M) →
          ∃ B, (∀ r, M.mem r B ↔ M.atPair U r t) ∧
          IU842.mass (sameZF M) μ B ≤ IU842.Mass.real (fraction 1 i)) →
        ∃ Z, IU842.sub Z (C M) ∧ IU842.G μ Z M.empty ∧
          ∀ r, M.mem r (C M) → ¬ M.mem r Z →
            ∃ K J, (∀ t, M.mem t K ↔ M.mem t (C M) ∧
              ∀ i U, IU842.G F i U → M.atPair U r t) ∧
              IU842.image q K J ∧ IU842.G τ J M.empty) →
      ∀ A g, M.sub A (C M) →
        (MapBaire M A g ∧ ∀ t, M.mem t A → ∀ n : N M, ∃ l : N M, ∀ s, M.mem s A →
          (∀ j : N M, j < l → (M.mem j.v s ↔ M.mem j.v t)) →
            digits M g s n = digits M g t n) →
        ∃ h : N M → N M, (∃ H, Graph h H) ∧
          ∃ D J, (∀ t, M.mem t D ↔ M.mem t A ∧
            ¬ ∃ i : N M, ∀ n, i ≤ n → digits M g t n ≤ h n) ∧
            (∀ y, M.mem y J ↔ ∃ x, M.mem x D ∧ IU842.G q x y) ∧ IU842.G τ J M.empty)

#print IU823FO.Model
#print IU823FO.AD
#print IU823FO.Wins
#print IU823FO.Graph
#print IU843FO.C
#print IU843FO.Maps
#print IU842.prob
#print IU842.law
#print IU842.bor
#print IU843FO.FairProbability
#print IU843FO.FairCyl
#print IU843FO.fraction
#print IU843FO.NoRawHit
#print IU843FO.RawTest
#print IU843FO.SquareOpen
#print IU843FO.Section
#print IU843FO.MapBaire
#print IU843FO.digits
#print IU843FO.BoundedClasses
#print IU843FO.printed_bounding_8_4_3
#check IU843FO.no_raw_hit_represents
#check IU843FO.sample_borel_probability
#check IU821FO.printed_local_selection_measure_821
#check IU842.printed_internal_raw_comparisons_8_4_2
#check IU844.printed_internal_positive_part_8_4_4
