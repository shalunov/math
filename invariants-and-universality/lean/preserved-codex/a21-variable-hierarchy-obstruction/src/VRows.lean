import VContinuity

/-! A common carrier for the output of one substitution and the input of the
next. The cast to the physical Book.entry is tracked on both axes. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable (T : Trees) (e : Tolerances)

abbrev Row (n : ℕ) := Fin (Scale.rows n (rank T n))
abbrev Column (n : ℕ) := (frame T e n).Col

def code (n : ℕ) : Row T n ≃ Code n (rank T n + 1) :=
  (numerical n (rank T n)).code.trans (vecCode n _)

def toNext (n : ℕ) : Row T (n+1) ≃ (frame T e n).New :=
  (finCongr (show height T e n * (frame T e n).grid.ratio.val =
    Scale.rows (n+1) (rank T (n+1)) from (frame T e n).output)).symm

def fromOld (n : ℕ) : Fin (height T e n) ≃ Row T n := finCongr (height_eq T e n)

theorem old_code (n : ℕ) (j : Fin (height T e n)) :
    code T n (fromOld T e n j) = (frame T e n).oldCode j := rfl

theorem new_code (n : ℕ) (j : Row T (n+1)) :
    (frame T e n).newCode (toNext T e n j) = code T (n+1) j := by
  let E := (toNext T e n).symm
  have he : (frame T e n).newCode = E.trans (code T (n+1)) := rfl
  rw [he]
  exact congrArg (code T (n+1)) ((toNext T e n).symm_apply_apply _)

def old (n : ℕ) (j : Row T (n+1)) (z : Column T e n) : Row T n :=
  fromOld T e n ((frame T e n).letter (toNext T e n j) z)

theorem old_inj (n : ℕ) : Injective (old T e n) := by
  intro j k he
  apply (toNext T e n).injective
  apply (frame T e n).letter_inj
  exact funext fun z => (fromOld T e n).injective (congrFun he z)

def nativeRow (n : ℕ) : Row T (n+1) ≃ RowOf (actual T e n) :=
  (toNext T e n).trans (rowMap (realized T e n)).symm

def nativeCol (n : ℕ) : Column T e n ≃ ColOf (actual T e n) := colMap (realized T e n)

theorem physical_read (n : ℕ) (j : Row T (n+1)) (z : Column T e n) (w : Word Bits (n+1)) :
    fromOld T e n ((actual T e n).letters w (nativeCol T e n z,nativeRow T e n j)) =
      old T e n j z := by
  unfold nativeCol nativeRow
  erw [carry_letter (realized T e n),trans_apply,apply_symm_apply]
  rfl

theorem instruction_read (n : ℕ) (j : Row T (n+1)) (z : Column T e n) (w : Word Bits (n+1)) :
    let D := actual T e n
    fromOld T e n (rowLabel (s := height T e n) (d := D.ratio.val)
      (D.instruction.perm w (nativeCol T e n z,nativeRow T e n j))) = old T e n j z := by
  exact (congrArg (fromOld T e n) ((actual T e n).reads w _)).trans
    (physical_read T e n j z w)

theorem native_pairs (n : ℕ) (w : Word Bits (n+1)) :
    let W := actual T e n
    ∀ j : RowOf W, ∀ d : Fin (Twist.blocks n ((book T).program.phase e n).a.q), ∀ x y : Fin ((book T).program.phase e n).s.val,
    Fintype.card {i : Fin W.c.val // (W.letters w (finProdFinEquiv (d,i),j),
      W.letters w (finProdFinEquiv (finRotate _ d,i),j)) = (x,y)} = W.c.val / ((book T).program.phase e n).s.val^2 := by
  rw [realized]
  exact fun j d x y => (frame T e n).exact_pairs _ w j d x y

end ToralAbC.Nested.Variable
