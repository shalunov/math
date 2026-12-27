import FAColor
import FAGuards

/-! Cost of any matching of two in-range crops of the actual decorated
names. Only fresh markers are discarded, independently on each side. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable (e : Tolerances) (w v : Word Bits 1) (j k : Row e 1) {o T p U m : ℕ}

theorem physical_bound (hne : seed e w j ≠ seed e v k)
    (h : o + T ≤ (angle e 1).q) (h' : p + U ≤ (angle e 1).q)
    (M : Match (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U) m) :
    512*m ≤ 67*(T+U) + 128*ell e 0 + 9*(ell e 0 * L e) +
      512*(T / ell e 0 + U / ell e 0 + 4) := by
  let X := absolute _ o T M.left
  let Y := absolute _ p U M.right
  have hx (i) : X.x i < (angle e 1).q := (X.hi i).trans_le h
  have hy (i) : Y.x i < (angle e 1).q := (Y.hi i).trans_le h'
  have he (i) (hi : i ∈ X.keep Y (ell e 0)) :
      read e w j (X.x i / ell e 0) = read e v k (Y.x i / ell e 0) := by
    obtain ⟨nx,ny⟩ := (X.keep_iff Y (ell e 0) i).mp hi
    exact surviving e w v j k (hx i) (hy i) nx ny
      ((absolute_get _ _ _ M.left i).trans ((congrArg some (M.letters i)).trans
        (absolute_get _ _ _ M.right i).symm))
  have hb := body_bound X Y (ell_pos e) (shape 0).scale_pos hne
    (read_cells e w j) (read_cells e v k) (fine_positive e)
    (fun i => (hx i).trans_eq (length_formula e))
    (fun i => (hy i).trans_eq (length_formula e)) _ he
  exact (Nat.mul_le_mul_left 512 (X.fresh_loss Y (ell_pos e))).trans
    (by rw [Nat.mul_add]; exact Nat.add_le_add_right hb _)

theorem match_quarter (hne : seed e w j ≠ seed e v k)
    (h : o + T ≤ (angle e 1).q) (h' : p + U ≤ (angle e 1).q)
    (hT : (angle e 1).q ≤ T*16) (hU : (angle e 1).q ≤ U*16)
    (M : Match (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U) m) :
    4*m ≤ T+U :=
  quarter (ell_large e) (fine_positive e) (long_enough e hT hU)
    (physical_bound e w v j k hne h h' M)
end ToralAbC.Symbolic.DepthOne.Fine
