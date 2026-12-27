import GRWindows

/-! Physical row counts for the relations already identified by Classes. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan)

theorem original_count (w : Word Bits 1) (x : FirstRow P) :
    Nat.card {y : FirstRow P // originalCentral P w y x} = P.A := by
  simp only [original_class]
  exact ((firstRoster P).row_count (by decide : 1 ≤ 2) _).trans (pow_one P.A)

variable (a : Angle) (s : Pos) (hs : s.val = P.oldRows)
    (past : List (Pos × Pos × Pos)) (T : Trees)

theorem product_count (x : NextRow P s) :
    Nat.card {y : NextRow P s // productWindow P a s hs past T y x} = P.B^2 := by
  simp only [product_class]
  exact (nextRoster P s hs).row_count (by decide : 1 ≤ 3) _

theorem birth_count (hT : (second T).length = 2) (x : NextRow P s) :
    Nat.card {y : NextRow P s // birthWindow P a s hs past T y x} = P.B := by
  have hb : birthBit T = true := decide_eq_true hT
  simp only [birth_class P a s hs past T hb]
  exact ((nextRoster P s hs).row_count (by decide : 2 ≤ 3) _).trans (pow_one P.B)

theorem birth_refines (hT : (second T).length = 2) (x y : NextRow P s)
    (h : birthWindow P a s hs past T x y) : productWindow P a s hs past T x y := by
  have hb : birthBit T = true := decide_eq_true hT
  have he := (birth_class P a s hs past T hb x y).mp h
  have hh := congrArg ((nextRoster P s hs).truncate (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 3)) he
  rw [Roster.truncate_project,Roster.truncate_project] at hh
  exact (product_class P a s hs past T x y).mpr hh

/-- In the sibling case the two trailing keys distinguish full words,
while the inherited product observes only the first key. -/
theorem sibling_words (hT : (second T).length = 1) (x y : NextRow P s) :
    birthBit T = false ∧
    (productWindow P a s hs past T x y ↔
      (nextRoster P s hs).code x 0 = (nextRoster P s hs).code y 0) ∧
    (joined P a s hs past T x = joined P a s hs past T y ↔
      (nextRoster P s hs).code x = (nextRoster P s hs).code y) := by
  refine ⟨by simp [birthBit,hT],?_,?_⟩
  · rw [product_class,next_class]
    exact finProdFinEquiv.injective.eq_iff.symm
  · exact (joined_injective P a s hs past T).eq_iff.trans
      (nextRoster P s hs).code.injective.eq_iff.symm

theorem sibling_variation (hT : (second T).length = 1) (i j : Fin P.B) :
    let row := fun k : Fin P.B => (nextRoster P s hs).code.symm ![i,j,k]
    Injective (fun k => joined P a s hs past T (row k)) ∧
    ∀ k l, productWindow P a s hs past T (row k) (row l) := by
  intro row
  constructor
  · intro k l h
    have he := (joined_injective P a s hs past T) h
    have eq := (nextRoster P s hs).code.symm.injective he
    exact congrFun eq 2
  · intro k l
    apply (sibling_words P a s hs past T hT (row k) (row l)).2.1.mpr
    unfold row
    rw [apply_symm_apply,apply_symm_apply]
    rfl

end ToralAbC.Nested.Graded
