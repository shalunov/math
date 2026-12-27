import IU324InternalAD

open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection)
noncomputable section
namespace IU324AD
universe u

/-- Printed corollary, arbitrary-model ZF+AD reading, unbundled. -/
theorem printed_sharp_multiplicities (M : Model.{u}) (ad : AD M) :
    (∀ m : N M, 0 < m → ∃! r, Maximum M m r) ∧
    (∀ m r : N M, 0 < m → Maximum M m r →
    Coloring M m.v (witness M m.v) ∧
    (∀ a, Domain M m.v a → read M (witness M m.v) a = cl M a) ∧
    Bounded M m.v (space M) (witness M m.v) r.v ∧
    ∀ t, injection M t (space M) (space M) →
      (∃ y, Size M r.v (fiberSet M m.v (push M t (space M)) (witness M m.v) y)) ∧
      ∀ b : N M, (Achievable M t m b ↔ r ≤ b) ∧
        (Bounded M m.v (push M t (space M)) (witness M m.v) b.v ↔ r ≤ b)) ∧
    (∀ T ord u F, Well M T ord →
    (∀ i, M.mem i T → Coloring M (ar M u i).v (read M F i)) →
    ∀ t, injection M t (space M) (space M) →
    ∃ e f, injection M e (hat M) (space M) ∧ injection M f (space M) (space M) ∧
      (∀ x, M.mem x (space M) → read M f x = read M t (read M e x)) ∧
      M.sub (push M f (space M)) (push M t (space M)) ∧
      ∀ i, M.mem i T → 0 < ar M u i → ∀ r, Maximum M (ar M u i) r →
        Bounded M (ar M u i).v (push M f (space M)) (read M F i) r.v) ∧
    (∀ t, injection M t (space M) (space M) →
    ∃ e l g, Thinning M t e l g ∧ Realized M t g ∧
      ∀ D, Pos M D → M.sub D (hat M) →
        M.mem (meet M D) (hat M) ∧ read M g (meet M D) = meet M (push M g D)) ∧
    (Maximum M (num M 1) (num M 1) ∧ Maximum M (num M 2) (num M 1) ∧
    Maximum M (num M 3) (num M 1) ∧ Maximum M (num M 4) (num M 4) ∧
    Maximum M (num M 5) (num M 11) ∧ Maximum M (num M 6) (num M 55)) ∧
    (Rainbow M (num M 2)) ∧
    (Rainbow M (num M 3)) ∧
    (Four M) := by
  have h := sharp_multiplicities_3_2_4 M ad
  exact ⟨h.formula,h.exact,h.upper,h.lower,h.values,h.pairs,h.triples,h.quadruples⟩

end IU324AD
