import IU881ScalarSums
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

variable {J K : N M → FC M} {r s : Nat}

def GPerm.inv (p : GPerm m k) : GPerm m k :=
  ⟨p.back,p.run,p.br,p.fr,p.bwd,p.fwd,p.right,p.left⟩

def translatePerm (h : r < m) (g : b < pow k) : GPerm m k where
  run := shift k r b
  back := shift k r (resNeg k b)
  fr := fun _ _ _ u => shiftV _ _ (Num.const _) u
  br := fun _ _ _ u => shiftV _ _ (Num.const _) u
  fwd := fun _ t => shift_mem t h g
  bwd := fun _ t => shift_mem t h (res_neg_law g).1
  left := fun _ t => (shift_undo t h g).1
  right := fun _ t => (shift_undo t h g).2

def GPerm.act (p : GPerm m k) (J : N M → FC M) (a : N M) := J (p.back a)
theorem GPerm.coded (p : GPerm m k) (h : Coded J) : Coded (p.act J) := h.comp p.br

theorem spectrum_move (p : GPerm m k) (h : Coded J) (a : N M) :
    gridFt m k (p.act J) a = gsum m k (fun i => J i * basis m k (p.run i) a) := by
  have t := (basis_matrix m k).col a
  have g := (p.coded h).mul t
  rw [gridFt,← reindex p g]
  apply gsum_congr (g.comp p.fr) (h.mul (t.comp p.fr))
  intro i e
  rw [GPerm.act,p.left _ e]

theorem spectrum_shear (h : Coded J) (u : r < m) (v : s < m) (e : r ≠ s) (t : grid m k a) :
    gridFt m k ((shearPerm k u v e).act J) a = gridFt m k J (shear k s r a) := by
  let p := shearPerm k u v e
  rw [spectrum_move _ h,gridFt]
  apply gsum_congr (h.mul (((basis_matrix m k).col a).comp p.fr))
    (h.mul ((basis_matrix m k).col _))
  intro i g
  change J i * basis m k (shear k r s i) a = _
  rw [basis_swap m k _ a,basis_transpose u v g t,basis_swap m k _ i]

theorem spectrum_inverse (h : Coded J) (u : r < m) (v : s < m) (e : r ≠ s) (t : grid m k a) :
    gridFt m k ((shearPerm k u v e).inv.act J) a = gridFt m k J (unshear k s r a) := by
  let p := (shearPerm k u v e).inv
  rw [spectrum_move _ h,gridFt]
  apply gsum_congr (h.mul (((basis_matrix m k).col a).comp p.fr))
    (h.mul ((basis_matrix m k).col _))
  intro i g
  change J i * basis m k (unshear k r s i) a = _
  rw [basis_swap m k _ a,basis_inverse u v g t,basis_swap m k _ i]

theorem spectrum_translate (h : Coded J) (u : r < m) (v : b < pow k) (a : N M) :
    gridFt m k ((translatePerm u v).act J) a = gridFt m k J a * mode k (axis r a) b := by
  let p := translatePerm u v
  have t := h.mul ((basis_matrix m k).col a)
  rw [spectrum_move _ h,gridFt,← gsum_right _ t]
  apply gsum_congr (h.mul (((basis_matrix m k).col a).comp p.fr)) (t.mul (Coded.const _))
  intro i g
  change J i * basis m k (shift k r b i) a = _
  rw [basis_swap m k _ a,basis_shift g u v,basis_swap m k a i,mul_assoc]

def distance (m : Nat) (k : N M) (J K : N M → FC M) :=
  normSum m k (fun i => J i - K i)

theorem distance_parseval (h : Coded J) (g : Coded K) (m : Nat) (k : N M) :
    distance m k (gridFt m k J) (gridFt m k K) = distance m k J K * volume m k := by
  unfold distance
  rw [← norm_parseval (h.sub g),funext (grid_ft_sub h g m k)]

theorem distance_nonnegative (h : Coded J) (g : Coded K) (m : Nat) (k : N M) :
    0 ≤ distance m k J K :=
  total_nonneg (h.sub g).mass fun _ _ => sq_nonnegative _

theorem translation_energy (h : Coded J) (u : r < m) (v : (1 : N M) < pow k) :
    totalMass m k (fun i => defect k (axis r i) * sq (gridFt m k J i)) =
      distance m k J ((translatePerm u v).act J) * volume m k := by
  have g := gridFtC h m k
  have f : RC (fun i => defect k (axis r i)) := by
    intro Γ A i w
    exact ((CV.const _).sub (waveV (Num.const _) (axisV _ w))).square
  rw [← distance_parseval h ((translatePerm u v).coded h)]
  apply total_congr (f.mul g.mass) (g.sub (gridFtC ((translatePerm u v).coded h) m k)).mass
  intro i _
  rw [spectrum_translate h u v,mode_one,defect,← sq_mul]
  exact congrArg sq (by grind only)
end IU881.Freeze.Block.Fourier
