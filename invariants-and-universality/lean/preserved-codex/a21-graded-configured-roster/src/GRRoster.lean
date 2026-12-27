import GRChosen

/-! Finite roster conclusions on both configured entries. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan) (B : Book Bits) (e : Tolerances)

/-- The first two digits, decoded as the two actual keys. -/
def pathQ : (stageOne P B e).Level (by decide : 2 ≤ 3) ≃
    (P.S (phaseOne P B e).a).Second :=
  ((stageOne P B e).display (by decide : 2 ≤ 3)).trans
    ((finTwoArrowEquiv (Fin P.B)).trans (prodCongr finProdFinEquiv.symm finProdFinEquiv.symm))

theorem path_q_project (x : RowOf (W₁ P B e)) :
    pathQ P B e ((stageOne P B e).project (by decide : 2 ≤ 3) x) =
    (P.S (phaseOne P B e).a).q
      (P.nextEquiv (phaseOne P B e).s (P.first_height B e) (rowMap (P.second_entry B e) x)) := by
  let z := P.nextEquiv (phaseOne P B e).s (P.first_height B e) (rowMap (P.second_entry B e) x)
  exact Prod.ext (finProdFinEquiv.symm_apply_apply z.1)
    (finProdFinEquiv.symm_apply_apply z.2.1)

theorem path_birth_q (T : Trees) (hT : (second T).length = 2) (x y : RowOf (W₁ P B e)) :
    pathCentral P B e T x y ↔
    (P.S (phaseOne P B e).a).q
      (P.nextEquiv (phaseOne P B e).s (P.first_height B e) (rowMap (P.second_entry B e) x)) =
    (P.S (phaseOne P B e).a).q
      (P.nextEquiv (phaseOne P B e).s (P.first_height B e) (rowMap (P.second_entry B e) y)) := by
  rw [path_birth P B e T hT,← path_q_project,← path_q_project]
  exact (pathQ P B e).injective.eq_iff.symm

theorem path_product_count (T : Trees) (x : RowOf (W₁ P B e)) :
    Nat.card {y // pathProduct P B e T y x} = P.B^2 := by
  simp only [path_product]
  exact (stageOne P B e).row_count (by decide : 1 ≤ 3) _

theorem path_birth_count (T : Trees) (hT : (second T).length = 2) (x : RowOf (W₁ P B e)) :
    Nat.card {y // pathCentral P B e T y x} = P.B := by
  simp only [path_birth P B e T hT]
  exact ((stageOne P B e).row_count (by decide : 2 ≤ 3) _).trans (pow_one P.B)

theorem configured_rosters :
    (stageZero P B e).Counts ∧ (stageOne P B e).Counts ∧
    (∀ w x y, (∀ j : Fin P.firstLength, central P.p₀ P.first.J P.firstLength j.val →
      pathFirst P B e w x j = pathFirst P B e w y j) ↔
      (stageZero P B e).project (by decide : 1 ≤ 2) x =
      (stageZero P B e).project (by decide : 1 ≤ 2) y) ∧
    (∀ T, Injective (pathWord P B e T)) ∧
    (∀ T x y, pathProduct P B e T x y ↔
      (stageOne P B e).project (by decide : 1 ≤ 3) x =
      (stageOne P B e).project (by decide : 1 ≤ 3) y) ∧
    (∀ T, (second T).length = 2 → ∀ x y, pathCentral P B e T x y ↔
      (stageOne P B e).project (by decide : 2 ≤ 3) x =
      (stageOne P B e).project (by decide : 2 ≤ 3) y) ∧
    (∀ T, (second T).length = 1 → ∀ i j : Fin P.B,
      let row := fun k : Fin P.B => (stageOne P B e).code.symm ![i,j,k]
      birthBit T = false ∧ Injective (fun k => pathWord P B e T (row k)) ∧
      ∀ k l, pathProduct P B e T (row k) (row l)) :=
  ⟨(path_counts P B e).1,(path_counts P B e).2,path_original P B e,path_full P B e,
    path_product P B e,path_birth P B e,path_sibling P B e⟩

end ToralAbC.Nested.Graded
