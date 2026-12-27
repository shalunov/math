import DABlocks
import DAFresh

/-! Literal crop positions of surviving pairs determine the two coarse
coordinates, with their common orientation. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

open Rule Branch
variable {A : Type} {m o T p U : ℕ}

def absolute (u : List A) (o T : ℕ) (f : Fin m ↪o Fin (crop u o T).length) :
    Track m T where
  x i := o + (f i).val
  inc := by intro i j h; exact Nat.add_lt_add_left (Fin.lt_def.mp (f.strictMono h)) _
  base := o
  lo := fun _ => Nat.le_add_right _ _
  hi := by
    intro i
    apply Nat.add_lt_add_left
    exact (f i).isLt.trans_le ((crop_length u o T).le.trans (min_le_left ..))

theorem crop_at (u : List A) (o T n : ℕ) (hi : n < T) :
    u[o+n]? = (crop u o T)[n]? := by
  rw [crop, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem absolute_get (u : List A) (o T : ℕ) (f : Fin m ↪o Fin (crop u o T).length) (i) :
    u[(absolute u o T f).x i]? = some ((crop u o T).get (f i)) := by
  have hi : (f i).val < T := (f i).isLt.trans_le ((crop_length u o T).le.trans (min_le_left ..))
  calc
    _ = (crop u o T)[(f i).val]? := crop_at u o T _ hi
    _ = _ := List.getElem?_eq_getElem (f i).isLt

variable (e : Tolerances) {w v : Word Bits 1} {j k : Row e 1}

theorem ell_pos : 0 < ell e 0 := lt_of_lt_of_le (by decide : 0 < 11) (ell_large e)

theorem scale_pos : 0 < scale e := Nat.mul_pos (Expansion.Wpos _ _ _) (ell_pos e)

theorem width_eq : Rule.length e 0 * ell e 0 = coarseSize e * scale e := by
  rw [side_count]
  exact Nat.mul_assoc _ _ _

theorem read_pair (cube : (decoded e j).1 = (decoded e k).1)
    {x y : ℕ} (hx : x < coarseSize e * scale e) (hy : y < coarseSize e * scale e)
    (nx : x % ell e 0 ≠ 0) (ny : y % ell e 0 ≠ 0)
    (he : (name e true 1 w j)[x]? = (name e true 1 v k)[y]?) :
    signRead (shape 0).N (D e) (scale e) (seed e w j) (flip (decoded e j).1) x =
    signRead (shape 0).N (D e) (scale e) (seed e v k) (flip (decoded e j).1) y := by
  rw [literal, literal, chunk_at (symbol e w j) (ell_pos e) x (hx.trans_eq (width_eq e).symm) nx,
      chunk_at (symbol e v k) (ell_pos e) y (hy.trans_eq (width_eq e).symm) ny] at he
  have hdiv (t : ℕ) : t / scale e = t / ell e 0 / copiesPer e := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  unfold signRead
  rw [hdiv x, hdiv y]
  let i : Position e 0 := ⟨x / ell e 0, (Nat.div_lt_iff_lt_mul (ell_pos e)).mpr
    (hx.trans_eq (width_eq e).symm)⟩
  let i' : Position e 0 := ⟨y / ell e 0, (Nat.div_lt_iff_lt_mul (ell_pos e)).mpr
    (hy.trans_eq (width_eq e).symm)⟩
  have hl : symbol e w j i = symbol e v k i' := Option.some.inj he
  unfold symbol at hl
  exact pair_raw e (w := w) (v := v) cube i i' (Sum.inl.inj hl)

theorem match_bound (cube : (decoded e j).1 = (decoded e k).1)
    (hne : seed e w j ≠ seed e v k) (h : o + T ≤ (angle e 1).q)
    (h' : p + U ≤ (angle e 1).q)
    (M : Match (crop (name e true 1 w j) o T) (crop (name e true 1 v k) p U) m) :
    (shape 0).N * m ≤ 2 * (T+U) + (8 + 3 * period e) * scale e +
      (shape 0).N * (T / ell e 0 + U / ell e 0 + 4) := by
  let X := absolute _ o T M.left
  let Y := absolute _ p U M.right
  have hx (i) : X.x i < coarseSize e * scale e := (X.hi i).trans_le (h.trans_eq (q_one e))
  have hy (i) : Y.x i < coarseSize e * scale e := (Y.hi i).trans_le (h'.trans_eq (q_one e))
  refine Track.combined X Y (s := (shape 0).N) (D := D e) (by decide) hne
    (flip (decoded e j).1) (Expansion.Bpos _ _ _) (scale_pos e) (ell_pos e) hx hy ?_
  intro i nx ny
  exact read_pair e cube (hx i) (hy i) nx ny
    ((absolute_get _ _ _ M.left i).trans ((congrArg some (M.letters i)).trans
      (absolute_get _ _ _ M.right i).symm))
end ToralAbC.Symbolic.DepthOne
