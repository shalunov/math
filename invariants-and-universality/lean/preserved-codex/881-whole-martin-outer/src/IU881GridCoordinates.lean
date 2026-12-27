import IU881ResidueGrid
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

variable {u v : N M} {r s : Nat}

def axis : Nat → N M → N M
  | 0,x => lo x
  | r+1,x => axis r (hi x)

def put : Nat → N M → N M → N M
  | 0,b,x => cp b (hi x)
  | r+1,b,x => cp (lo x) (put r b (hi x))

theorem axisV (r : Nat) (h : Num A i) : Num A (fun t => axis r (i t)) := by
  induction r generalizing i with
  | zero => exact h.lo
  | succ r ih => exact ih h.hi

theorem putV (r : Nat) (g : Num A j) (h : Num A i) : Num A (fun t => put r (j t) (i t)) := by
  induction r generalizing i with
  | zero => exact g.cp h.hi
  | succ r ih => exact h.lo.cp (ih h.hi)

theorem axis_put (r : Nat) (b x : N M) : axis r (put r b x) = b := by
  induction r generalizing x with
  | zero => rw [axis,put,lo_cp]
  | succ r ih => rw [axis,put,hi_cp,ih]

theorem axis_other (e : r ≠ s) (b x : N M) : axis r (put s b x) = axis r x := by
  induction r generalizing s x with
  | zero =>
    cases s with
    | zero => exact (e rfl).elim
    | succ s => rw [put,axis,lo_cp]; rfl
  | succ r ih =>
    cases s with
    | zero => rw [put,axis,hi_cp]; rfl
    | succ s => rw [put,axis,hi_cp,ih (fun t => e (congrArg Nat.succ t))]; rfl

theorem axis_mem (e : grid m k a) (h : r < m) : axis r a < pow k := by
  induction m generalizing r a with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    cases r with
    | zero => exact e.2.1
    | succ r => exact ih (a:=hi a) (r:=r) e.2.2 (Nat.lt_of_succ_lt_succ h)

theorem put_mem (e : grid m k a) (h : r < m) (l : b < pow k) : grid m k (put r b a) := by
  induction m generalizing r a with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    cases r with
    | zero => exact grid_cp.mpr ⟨l,e.2.2⟩
    | succ r => exact grid_cp.mpr ⟨e.2.1,ih e.2.2 (Nat.lt_of_succ_lt_succ h)⟩

theorem grid_ext (p : grid m k a) (q : grid m k b)
    (e : ∀ r, r < m → axis r a = axis r b) : a=b := by
  induction m generalizing a b with
  | zero => exact (show a = 0 from p).trans (show b = 0 from q).symm
  | succ m ih =>
    have t : hi a = hi b := ih p.2.2 q.2.2 (fun r h => e (r+1) (Nat.succ_lt_succ h))
    exact p.1.trans ((congrArg₂ cp (show lo a = lo b from e 0 (Nat.zero_lt_succ _)) t).trans q.1.symm)

def shift (k : N M) (r : Nat) (b x : N M) := put r (resAdd k (axis r x) b) x
theorem shiftV (k : N M) (r : Nat) (u : Num A i) (v : Num A j) :
    Num A (fun t => shift k r (i t) (j t)) := putV r (resAddV k (axisV r v) u) v
theorem shift_mem (p : grid m k a) (h : r < m) (l : b < pow k) :
    grid m k (shift k r b a) :=
  put_mem p h (res_add_law (axis_mem p h) l).1

theorem shift_undo (p : grid m k a) (h : r < m) (l : b < pow k) :
    shift k r (resNeg k b) (shift k r b a) = a ∧
    shift k r b (shift k r (resNeg k b) a) = a := by
  have u := (res_neg_law l).1
  have t := res_undo (axis_mem p h) l
  constructor
  · apply grid_ext (shift_mem (shift_mem p h l) h u) p
    intro i _
    by_cases e : i = r
    · subst i; unfold shift; rw [axis_put,axis_put]; exact t.1
    unfold shift; rw [axis_other e,axis_other e]
  apply grid_ext (shift_mem (shift_mem p h u) h l) p
  intro i _
  by_cases e : i = r
  · subst i; unfold shift; rw [axis_put,axis_put]; exact t.2
  unfold shift; rw [axis_other e,axis_other e]

theorem basis_shift (p : grid m k a) (h : r < m) (l : b < pow k) (y : N M) :
    basis m k y (shift k r b a) = basis m k y a * mode k (axis r y) b := by
  induction m generalizing r a y with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    cases r with
    | zero =>
      rw [basis,basis,shift,put,lo_cp,hi_cp,axis,axis,res_mode p.2.1 l]; grind only
    | succ r =>
      rw [basis,basis,shift,put,lo_cp,hi_cp,axis,axis]
      have t := ih p.2.2 (Nat.lt_of_succ_lt_succ h) (hi y)
      unfold shift at t
      rw [t]; grind only

def shear (k : N M) (r s : Nat) (x : N M) := shift k r (axis s x) x
def unshear (k : N M) (r s : Nat) (x : N M) := shift k r (resNeg k (axis s x)) x

def shearPerm (k : N M) (h : r < m) (g : s < m) (e : r ≠ s) : GPerm m k where
  run := shear k r s
  back := unshear k r s
  fr := fun _ _ _ u => shiftV _ _ (axisV _ u) u
  br := fun _ _ _ u => shiftV _ _ (resNegV _ (axisV _ u)) u
  fwd := fun _ t => shift_mem t h (axis_mem t g)
  bwd := fun _ t => shift_mem t h (res_neg_law (axis_mem t g)).1
  left := by
    intro a t
    unfold unshear shear shift
    rw [axis_other (Ne.symm e)]
    exact (shift_undo t h (axis_mem t g)).1
  right := by
    intro a t
    unfold unshear shear shift
    rw [axis_other (Ne.symm e)]
    exact (shift_undo t h (axis_mem t g)).2

theorem basis_transpose (h : r < m) (g : s < m) (p : grid m k a) (q : grid m k b) :
    basis m k b (shear k r s a) = basis m k (shear k s r b) a := by
  unfold shear
  rw [basis_shift p h (axis_mem p g),basis_swap m k (shift _ _ _ _),
    basis_shift q g (axis_mem q h),basis_swap m k a b,mode_swap]

theorem basis_inverse (h : r < m) (g : s < m) (p : grid m k a) (q : grid m k b) :
    basis m k b (unshear k r s a) = basis m k (unshear k s r b) a := by
  unfold unshear
  rw [basis_shift p h (res_neg_law (axis_mem p g)).1,basis_swap m k (shift _ _ _ _),
    basis_shift q g (res_neg_law (axis_mem q h)).1,basis_swap m k a b,
    res_mode_neg (axis_mem p g),res_mode_neg (axis_mem q h),mode_swap]
end IU881.Freeze.Block.Fourier
