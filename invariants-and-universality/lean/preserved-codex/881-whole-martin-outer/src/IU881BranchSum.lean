import IU881Penalty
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
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

def branch : Nat → N M → (N M → SR M) → SR M
  | 0,a,J => J a
  | m+1,a,J => branch m (extend a 0) J + branch m (extend a 1) J

theorem branch_congr (h : ∀ i, belowWord m a i → J i = K i) : branch m a J = branch m a K := by
  induction m generalizing a with
  | zero => exact h _ rfl
  | succ _ ih =>
    exact congrArg₂ (· + ·) (ih (a:=extend a 0) (fun _ u => h _ (.inl u)))
      (ih (a:=extend a 1) (fun _ u => h _ (.inr u)))

theorem branch_le (h : ∀ i, belowWord m a i → J i ≤ K i) : branch m a J ≤ branch m a K := by
  induction m generalizing a with
  | zero => exact h _ rfl
  | succ _ ih =>
    exact add_le_add (ih (a:=extend a 0) (fun _ u => h _ (.inl u)))
      (ih (a:=extend a 1) (fun _ u => h _ (.inr u)))

theorem branch_const (a : N M) (m : Nat) (t : SR M) :
    branch m a (fun _ => t) = period (width M m) * t := by
  induction m generalizing a with
  | zero =>
    have z : pow (0 : N M) = 1 := pow_zero M
    rw [branch,width,period,z,ord_one, _root_.one_mul]
  | succ m ih =>
    rw [branch,ih,ih,width,period_next]; grind only

theorem branch_zero (a : N M) (m : Nat) : branch m a (fun _ => 0) = 0 := by
  rw [branch_const,mul_zero]

theorem branch_nonneg (h : ∀ i, belowWord m a i → 0 ≤ J i) : 0 ≤ branch m a J :=
  (branch_zero a m).symm.le.trans (branch_le h)

theorem branch_single (p : ∀ i, belowWord m a i → 0 ≤ J i) (v : belowWord m a c) :
    J c ≤ branch m a J := by
  induction m generalizing a with
  | zero => rw [branch,show c = a from v]
  | succ m ih =>
    have h : ∀ i, belowWord m (extend a 0) i → 0 ≤ J i := fun _ u => p _ (.inl u)
    have g : ∀ i, belowWord m (extend a 1) i → 0 ≤ J i := fun _ u => p _ (.inr u)
    rw [branch]
    rcases v with b|b
    · exact (ih h b).trans (le_add_of_nonneg_right (branch_nonneg g))
    exact (ih g b).trans (le_add_of_nonneg_left (branch_nonneg h))

theorem branch_add (m : Nat) (a : N M) (J K : N M → SR M) :
    branch m a (fun c => J c + K c) = branch m a J + branch m a K := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [branch,ih]; grind only

theorem branch_sub (m : Nat) (a : N M) (J K : N M → SR M) :
    branch m a (fun c => J c - K c) = branch m a J - branch m a K := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [branch,ih]; grind only

theorem branch_scale (m : Nat) (a : N M) (s : SR M) (J : N M → SR M) :
    branch m a (fun c => s * J c) = s * branch m a J := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [branch,ih,mul_add]

theorem branch_cut (h : ∀ c, belowWord m a c → 0 ≤ J c) :
    treeSum m a (fun c => (J c).pos.v) = (branch m a J).pos.v := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have r : ∀ i, belowWord m (extend a 0) i → 0 ≤ J i := fun _ u => h _ (.inl u)
    have g : ∀ i, belowWord m (extend a 1) i → 0 ≤ J i := fun _ u => h _ (.inr u)
    rw [treeSum,branch,ih r,ih g,from_sum (branch_nonneg r) (branch_nonneg g)]

theorem branch_code {j' : Γ → N M → SR M} (m : Nat) (a : Num A i)
    (u : ∀ {j : Γ → N M}, Num A j → SV A (fun x => j' x (j x))) :
    SV A (fun x => branch m (i x) (j' x)) := by
  induction m generalizing i with
  | zero => exact u a
  | succ m ih => exact (ih (appendD a (Num.const 0))).add (ih (appendD a (Num.const 1)))

theorem nonneg_ext (h : 0 ≤ r₁) (g : 0 ≤ r₂) (e : r₁.pos.v = r₂.pos.v) : r₁ = r₂ :=
  (from_pos h).symm.trans ((congrArg embed (NN.ext e)).trans (from_pos g))
end IU881.Freeze.Block.Fourier
