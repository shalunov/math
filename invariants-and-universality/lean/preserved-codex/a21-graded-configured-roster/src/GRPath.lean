import GRBook

/-! Final comparison tests on the literal two entries of the configured path. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan) (B : Book Bits) (e : Tolerances)

theorem path_original (w : Word Bits 1) (x y : RowOf (W₀ P B e)) :
    (∀ j : Fin P.firstLength, central P.p₀ P.first.J P.firstLength j.val →
      pathFirst P B e w x j = pathFirst P B e w y j) ↔
    (stageZero P B e).project (by decide : 1 ≤ 2) x =
      (stageZero P B e).project (by decide : 1 ≤ 2) y := by
  simp only [path_first_at]
  exact (original_class P w _ _).trans
    (carry_level (P.first_entry B e) (firstRoster P) (by decide : 1 ≤ 2) x y).symm

variable (T : Trees)
def pathProduct (x y : RowOf (W₁ P B e)) : Prop :=
  ∀ i : Outer P B e, ∀ j : Fin P.firstLength, central P.p₀ P.first.J P.firstLength j.val →
    pathWord P B e T x i j = pathWord P B e T y i j

def pathCentral (x y : RowOf (W₁ P B e)) : Prop :=
  ∀ i : Outer P B e,
    central P.p₁ (P.S (phaseOne P B e).a).J ((P.S (phaseOne P B e).a).nextLength P.p₁) i.val →
      ∀ j : Fin P.firstLength, pathWord P B e T x i j = pathWord P B e T y i j

theorem path_product (x y : RowOf (W₁ P B e)) :
    pathProduct P B e T x y ↔
      (stageOne P B e).project (by decide : 1 ≤ 3) x =
      (stageOne P B e).project (by decide : 1 ≤ 3) y := by
  unfold pathProduct
  simp only [path_word_at]
  exact (product_class P _ _ (P.first_height B e) _ T _ _).trans
    (carry_level (P.second_entry B e) (inherited P B e) (by decide : 1 ≤ 3) x y).symm

theorem path_birth (hT : (second T).length = 2) (x y : RowOf (W₁ P B e)) :
    pathCentral P B e T x y ↔
      (stageOne P B e).project (by decide : 2 ≤ 3) x =
      (stageOne P B e).project (by decide : 2 ≤ 3) y := by
  unfold pathCentral
  simp only [path_word_at]
  exact (birth_class P _ _ (P.first_height B e) _ T (decide_eq_true hT) _ _).trans
    (carry_level (P.second_entry B e) (inherited P B e) (by decide : 2 ≤ 3) x y).symm

theorem path_full : Injective (pathWord P B e T) := by
  intro x y he
  apply (rowMap (P.second_entry B e)).injective
  apply joined_injective P (phaseOne P B e).a _ (P.first_height B e) (phaseOne P B e).past T
  funext i j
  exact (path_word_at P B e T x i j).symm.trans
    ((congrFun (congrFun he i) j).trans (path_word_at P B e T y i j))

theorem path_sibling (hT : (second T).length = 1) (i j : Fin P.B) :
    let row := fun k : Fin P.B => (stageOne P B e).code.symm ![i,j,k]
    birthBit T = false ∧ Injective (fun k => pathWord P B e T (row k)) ∧
    ∀ k l, pathProduct P B e T (row k) (row l) := by
  intro row
  refine ⟨by simp [birthBit,hT],?_,?_⟩
  · intro k l he
    have h := (stageOne P B e).code.symm.injective (path_full P B e T he)
    exact congrFun h 2
  · intro k l
    rw [path_product,Roster.project_eq]
    unfold Roster.classify row
    rw [apply_symm_apply,apply_symm_apply]
    funext r
    fin_cases r
    rfl

end ToralAbC.Nested.Graded
