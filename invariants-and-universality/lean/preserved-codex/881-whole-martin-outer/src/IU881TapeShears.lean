import IU881TapeGrid
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}

theorem carry_residue (q : c < pow k) (v : n = 0 ∨ n = 1)
    (e : ordVal a + ordVal b = ordVal c + period k * ordVal n) : resAdd k a b = c := by
  unfold resAdd
  rcases v with rfl|rfl
  · rw [ord_zero] at e
    have h : a +ₘ b = c := ord_inj (by rw [ord_add]; grind only)
    rw [h,ite_eq_left q]
  rw [ord_one] at e
  have h : a +ₘ b = pow k +ₘ c := by
    apply ord_inj; rw [ord_add,ord_add]; unfold period at e; grind only
  rw [h,ite_eq_right (nlt (leP _ _)),IU823FO.offset_eq]

theorem shear_lift (f : Lines l w a b) (x : Real M) (k : N M) :
    ordVal (row a w x k) + ordVal (row b w x k) =
      ordVal (row a w (Block.shear a b w 1 x) k) + period k * ordVal (carry a b w 1 x k) := by
  let y := Block.shear a b w 1 x
  apply D.ind (r:=fun k => ordVal (row a w x k) + ordVal (row b w x k) =
    ordVal (row a w y k) + period k * ordVal (carry a b w 1 x k)) _ _ _ k
  · let i := Num.norm (V.root M)
    exact ((ordV (rowV a w (RV.const _) i)).add (ordV (rowV b w (RV.const _) i))).eq
      ((ordV (rowV a w (RV.const _) i)).add ((dyadicValV i).mul (ordV (carryV _ _ _ _ (RV.const _) i))))
  · rw [row_zero,row_zero,row_zero,carry_zero,ord_zero]; grind only
  intro i ih
  have z := signed_sum f (t:=1) (.inr rfl) x i
  simp only [ite_true] at z
  have t := congrArg ordVal z
  simp only [ord_add] at t
  have e := congrArg (fun r => period i * r) t
  simp only [row_next,ord_add,ord_mul,period_next]
  unfold y period at *
  grind only

theorem shear_row (f : Lines l w a b) (x : Real M) (k : N M) :
    row a w (Block.shear a b w 1 x) k = resAdd k (row a w x k) (row b w x k) :=
  (carry_residue (row_bound _ _ _ _) (carry_bit _ _ _ _ _ _) (shear_lift f x k)).symm

theorem shear_rows (l k : N M) (p : r < m) (q : s < m) (e : r ≠ s) (x : Real M) :
    rows l m k (Block.shear (l +ₘ width M r) (l +ₘ width M s) (width M m) 1 x) =
      shear k r s (rows l m k x) := by
  apply grid_ext (rows_mem _ _ _ _) ((shearPerm k p q e).fwd _ (rows_mem _ _ _ _))
  intro j v
  rw [rows_axis _ v]
  change _ = axis j (shear k r s (rows l m k x))
  unfold shear shift
  by_cases z : j=r
  · subst j; rw [axis_put,rows_axis _ p,rows_axis _ q]
    exact shear_row (offsets l (width_lt p) (width_lt q) (width_ne e)) x k
  rw [axis_other z,rows_axis _ v]
  apply (row_eq _ _ _ _ _).mpr
  intro i _
  have t : 0 < width M m := llt (zle _) (width_lt p)
  exact shear_fixed _ _ _ _ t _ (slot_neq (offset_slot _ (width_lt v)) (offset_slot _ (width_lt p))
    t (fun y => width_ne z (cancel y)) _)

theorem unshear_rows (l k : N M) (p : r < m) (q : s < m) (e : r ≠ s) (x : Real M) :
    rows l m k (Block.shear (l +ₘ width M r) (l +ₘ width M s) (width M m) 0 x) =
      unshear k r s (rows l m k x) := by
  let y := Block.shear (l +ₘ width M r) (l +ₘ width M s) (width M m) 0 x
  have g := shear_rows l k p q e y
  have h := shear_inverse (offsets l (width_lt p) (width_lt q) (width_ne e)) (t:=0) (.inl rfl) x
  rw [toggleBit,ite_eq_left rfl] at h
  unfold y at g
  rw [h] at g
  rw [g]; exact ((shearPerm k p q e).left _ (rows_mem _ _ _ y)).symm
end IU881.Freeze.Block.Fourier
