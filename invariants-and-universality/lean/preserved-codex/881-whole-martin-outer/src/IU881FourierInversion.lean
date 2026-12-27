import IU881CharacterOrthogonality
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

def ft (k : N M) (J : N M → FC M) (a : N M) :=
  csum (pow k) (fun i => J i * mode k i a)
def adj (k : N M) (J : N M → FC M) (a : N M) :=
  csum (pow k) (fun i => J i * cnj (mode k a i))

theorem ftC (h : Coded J) (k : N M) : Coded (ft k J) := by
  intro Γ A i u
  apply csumV (Num.const _)
  let j := Num.norm (V.last A)
  exact (h j).mul (modeV (Num.const _) j u.up)
theorem adjC (h : Coded J) (k : N M) : Coded (adj k J) := by
  intro Γ A i u
  apply csumV (Num.const _)
  let j := Num.norm (V.last A)
  exact (h j).mul (modeV (Num.const _) u.up j).conj

theorem inversion (h : Coded J) (e : a < pow k) :
    adj k (ft k J) a = J a * inc (period k) := by
  let U := fun i j => J j * mode k j i * cnj (mode k a i)
  have t : Matrix U := fun _ _ _ _ u v =>
    ((h v).mul (modeV (Num.const _) v u)).mul ((mode_matrix k).row a u).conj
  have v : (fun i => ft k J i * cnj (mode k a i)) =
      (fun i => csum (pow k) (U i)) := by
    funext i
    exact (sum_right _ (h.mul ((mode_matrix k).col i)) _).symm
  rw [adj,v,exchange t]
  have g : Coded (fun i => if i = a then J a * inc (period k) else 0) :=
    fun _ _ _ u => CV.ite (u.eq (Num.const _)) (CV.const _) (CV.const _)
  refine (sum_congr (t.cols _) g ?_).trans ((spike _ _ _).trans (ite_eq_left e))
  intro i p
  have w : (fun j => U j i) = (fun j => J i * pairing k i a j) := by
    funext j; unfold U pairing; exact mul_assoc _ _ _
  rw [w,sum_mul _ (pairingC _ _ _),orthogonality p e]
  by_cases l : i = a
  · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right l,ite_eq_right l]; grind only

theorem adjoint (h : Coded J) (g : Coded K) (k : N M) :
    csum (pow k) (fun i => ft k J i * cnj (K i)) =
      csum (pow k) (fun i => J i * cnj (adj k K i)) := by
  let U := fun i j => J j * mode k j i * cnj (K i)
  have t : Matrix U := fun _ _ _ _ u v =>
    ((h v).mul (modeV (Num.const _) v u)).mul (g u).conj
  have v : (fun i => ft k J i * cnj (K i)) =
      (fun i => csum (pow k) (U i)) := by
    funext i
    exact (sum_right _ (h.mul ((mode_matrix k).col i)) _).symm
  rw [v,exchange t]
  apply sum_congr (t.cols _) (h.mul (adjC g k).conj)
  intro j _
  have r := g.mul ((mode_matrix k).row j).conj
  have w : (fun i => U i j) = (fun i => J j * cnj (K i * cnj (mode k j i))) := by
    funext i
    have cc : cnj (cnj (mode k j i)) = mode k j i := by
      apply FC.ext <;> simp only [cnj]; grind only
    unfold U
    rw [cnj_mul,cc]; grind only
  rw [w,sum_mul _ r.conj,sum_cnj r]; rfl

theorem ft_parseval (h : Coded J) (k : N M) :
    csum (pow k) (fun i => inc (sq (ft k J i))) =
      csum (pow k) (fun i => inc (sq (J i))) * inc (period k) := by
  have e : (fun i => inc (sq (ft k J i))) = (fun i => ft k J i * cnj (ft k J i)) :=
    funext fun _ => (cnj_sq _).symm
  have y : Coded (fun i => inc (sq (J i))) := fun _ _ _ u => (h u).square.inc
  rw [e,adjoint h (ftC h k),← sum_right _ y]
  apply sum_congr (h.mul (adjC (ftC h k) k).conj) (y.mul (Coded.const _))
  intro i p
  have g : cnj (inc (period k)) = inc (period k) := by
    apply FC.ext <;> simp only [cnj,inc]; grind only
  rw [inversion h p,cnj_mul,g,← mul_assoc,cnj_sq]

theorem ft_sub (h : Coded J) (g : Coded K) (k a : N M) :
    ft k (fun i => J i - K i) a = ft k J a - ft k K a := by
  have w := (mode_matrix k).col a
  have c := (h.sub g).mul w
  have r := g.mul w
  have eq : (fun i => (J i - K i) * mode k i a + K i * mode k i a) =
      (fun i => J i * mode k i a) := by funext i; grind only
  have p := sum_add c r (pow k)
  rw [eq] at p
  unfold ft
  grind only
end IU881.Freeze.Block.Fourier
