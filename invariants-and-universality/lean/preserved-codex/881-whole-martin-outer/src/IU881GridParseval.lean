import IU881GridCharacters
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

variable {J K : N M → FC M}

def gridFt (m : Nat) (k : N M) (J : N M → FC M) (a : N M) :=
  gsum m k (fun i => J i * basis m k i a)
def gridAdj (m : Nat) (k : N M) (J : N M → FC M) (a : N M) :=
  gsum m k (fun i => J i * cnj (basis m k a i))

theorem gridFtC (h : Coded J) (m : Nat) (k : N M) : Coded (gridFt m k J) := by
  intro Γ A i u
  apply gsumV m (Num.const _)
  let j := Num.norm (V.last A)
  exact (h j).mul ((basis_matrix m k) j u.up)
theorem gridAdjC (h : Coded J) (m : Nat) (k : N M) : Coded (gridAdj m k J) := by
  intro Γ A i u
  apply gsumV m (Num.const _)
  let j := Num.norm (V.last A)
  exact (h j).mul ((basis_matrix m k) u.up j).conj

theorem grid_inversion (h : Coded J) (e : grid m k a) :
    gridAdj m k (gridFt m k J) a = J a * inc (volume m k) := by
  let U := fun i j => J j * basis m k j i * cnj (basis m k a i)
  have t : Matrix U := fun _ _ _ _ u v =>
    ((h v).mul ((basis_matrix m k) v u)).mul ((basis_matrix m k).row a u).conj
  have v : (fun i => gridFt m k J i * cnj (basis m k a i)) =
      (fun i => gsum m k (U i)) := by
    funext i
    exact (gsum_right _ (h.mul ((basis_matrix m k).col i)) _ _).symm
  rw [gridAdj,v,grid_swap t]
  have g : Coded (fun i => if i = a then J a * inc (volume m k) else 0) :=
    fun _ _ _ u => CV.ite (u.eq (Num.const _)) (CV.const _) (CV.const _)
  refine (gsum_congr (t.gridCols m k) g ?_).trans (grid_spike _ e)
  intro i p
  have w : (fun j => U j i) = (fun j => J i * gpair m k i a j) := by
    funext j; unfold U gpair; exact mul_assoc _ _ _
  rw [w,gsum_mul _ (gpairC _ _ _ _),grid_orthogonal p e]
  by_cases l : i = a
  · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right l,ite_eq_right l]; grind only

theorem grid_adjoint (h : Coded J) (g : Coded K) (m : Nat) (k : N M) :
    gsum m k (fun i => gridFt m k J i * cnj (K i)) =
      gsum m k (fun i => J i * cnj (gridAdj m k K i)) := by
  let U := fun i j => J j * basis m k j i * cnj (K i)
  have t : Matrix U := fun _ _ _ _ u v =>
    ((h v).mul ((basis_matrix m k) v u)).mul (g u).conj
  have v : (fun i => gridFt m k J i * cnj (K i)) =
      (fun i => gsum m k (U i)) := by
    funext i
    exact (gsum_right _ (h.mul ((basis_matrix m k).col i)) _ _).symm
  rw [v,grid_swap t]
  apply gsum_congr (t.gridCols m k) (h.mul (gridAdjC g m k).conj)
  intro j _
  have r := g.mul ((basis_matrix m k).row j).conj
  have w : (fun i => U i j) = (fun i => J j * cnj (K i * cnj (basis m k j i))) := by
    funext i
    have cc : cnj (cnj (basis m k j i)) = basis m k j i := by
      apply FC.ext <;> simp only [cnj]; grind only
    unfold U
    rw [cnj_mul,cc]; grind only
  rw [w,gsum_mul _ r.conj,gsum_cnj r]; rfl

theorem grid_parseval (h : Coded J) (m : Nat) (k : N M) :
    gsum m k (fun i => inc (sq (gridFt m k J i))) =
      gsum m k (fun i => inc (sq (J i))) * inc (volume m k) := by
  have e : (fun i => inc (sq (gridFt m k J i))) = (fun i => gridFt m k J i * cnj (gridFt m k J i)) :=
    funext fun _ => (cnj_sq _).symm
  have y : Coded (fun i => inc (sq (J i))) := fun _ _ _ u => (h u).square.inc
  rw [e,grid_adjoint h (gridFtC h m k),← gsum_right _ y]
  apply gsum_congr (h.mul (gridAdjC (gridFtC h m k) m k).conj) (y.mul (Coded.const _))
  intro i p
  have g : cnj (inc (volume m k)) = inc (volume m k) := by
    apply FC.ext <;> simp only [cnj,inc]; grind only
  rw [grid_inversion h p,cnj_mul,g,← mul_assoc,cnj_sq]

theorem grid_ft_sub (h : Coded J) (g : Coded K) (m : Nat) (k a : N M) :
    gridFt m k (fun i => J i - K i) a = gridFt m k J a - gridFt m k K a := by
  have w := (basis_matrix m k).col a
  have c := (h.sub g).mul w
  have r := g.mul w
  have eq : (fun i => (J i - K i) * basis m k i a + K i * basis m k i a) =
      (fun i => J i * basis m k i a) := by funext i; grind only
  have p := gsum_add c r m k
  rw [eq] at p
  unfold gridFt
  grind only
end IU881.Freeze.Block.Fourier
