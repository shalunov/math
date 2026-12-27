import IU881PenaltyValue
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

def peak : Nat → N M → (N M → SR M) → N M
  | 0,a,_ => a
  | m+1,a,J =>
    let r := peak m (extend a 0) J
    let s := peak m (extend a 1) J
    if J s ≤ J r then r else s

theorem peak_best (a : N M) (m : Nat) (J : N M → SR M) :
    belowWord m a (peak m a J) ∧ ∀ c, belowWord m a c → J c ≤ J (peak m a J) := by
  induction m generalizing a with
  | zero => exact ⟨rfl,fun _ e => (congrArg J (show _ = a from e)).le⟩
  | succ m ih =>
    obtain ⟨u,h⟩ := ih (extend a 0)
    obtain ⟨v,g⟩ := ih (extend a 1)
    rw [peak]
    split
    · rename_i t
      exact ⟨.inl u,fun c w => Or.elim w (h c) (fun j => (g c j).trans t)⟩
    rename_i t
    exact ⟨.inr v,fun c w => Or.elim w (fun j => (h c j).trans (le_of_not_ge t)) (g c)⟩

theorem branch_pair (p : ∀ i, belowWord m a i → 0 ≤ J i)
    (v : belowWord m a c) (w : belowWord m a b) (u : c ≠ b) : J c + J b ≤ branch m a J := by
  induction m generalizing a with
  | zero => exact (u ((show c = a from v).trans (show b = a from w).symm)).elim
  | succ m ih =>
    have h : ∀ i, belowWord m (extend a 0) i → 0 ≤ J i := fun _ y => p _ (.inl y)
    have g : ∀ i, belowWord m (extend a 1) i → 0 ≤ J i := fun _ y => p _ (.inr y)
    rw [branch]
    rcases v with r|r <;> rcases w with t|t
    · exact (ih h r t).trans (le_add_of_nonneg_right (branch_nonneg g))
    · exact add_le_add (branch_single h r) (branch_single g t)
    · rw [add_comm]; exact add_le_add (branch_single h t) (branch_single g r)
    exact (ih g r t).trans (le_add_of_nonneg_left (branch_nonneg h))

theorem sibling_exists (g : Level k a) (p : 0 < width M m) (v : belowWord m a c) :
    ∃ b, belowWord m a b ∧ c ≠ b := by
  cases m with
  | zero => exact (lt0 _ p).elim
  | succ m =>
    let J := fun _ : N M => (0 : SR M)
    rcases v with t|t
    · have z := (peak_best (extend a 1) m J).1
      exact ⟨_,.inr z,fun y => left_right g t (y.symm ▸ z)⟩
    have z := (peak_best (extend a 0) m J).1
    exact ⟨_,.inl z,fun y => left_right g (y.symm ▸ z) t⟩

theorem peak_mean (p : simplex m a J) : density (width M m) ≤ J (peak m a J) := by
  have h := branch_le (J:=J) (K:=fun _ => J (peak m a J)) (peak_best a m J).2
  rw [p.2,branch_const,← density_inverse (width M m)] at h
  exact le_of_mul_le_mul_left h (period_pos _)

theorem density_half (n : N M) : 2*density (S n) = density n := by
  have y : density (S n)+density (S n) = density n := by
    unfold density; rw [← embed_add]; exact congrArg embed (NN.ext (mesh_half _))
  grind only

def margin (M : Model.{u}) (m : Nat) := density (S (S (width M m)))
def revealed (m : Nat) (t : SR M) := t < density (S (width M m))

theorem margin_eq (M : Model.{u}) (m : Nat) :
    2*margin M m = density (S (width M m)) ∧
    4*margin M m = density (width M m) ∧ 4*margin M m ≤ 1 ∧ 0 < margin M m := by
  have h := density_half (S (width M m))
  have u := density_half (width M m)
  have e : density (width M m) ≤ 1 := (from_order (step_nonnegative _) zero_le_one).mp (mesh_unit _)
  unfold margin
  exact ⟨h,by grind only,by grind only,density_pos _⟩

theorem peak_score (p : simplex m a J) (t : revealed m δ) :
    margin M m * margin M m * (1 - J (peak m a J)) ≤ score m a J δ := by
  obtain ⟨e,v,_,w⟩ := margin_eq M m
  have h := peak_mean p
  unfold revealed at t
  have g : margin M m ≤ J (peak m a J) - δ := by grind only
  have u := (peak_best a m J).1
  refine le_trans ?_ (score_term p u δ)
  rw [mul_comm _ (1 - J _)]
  exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self w.le g) (sub_nonneg.mpr (p.1 _ u).2)
end IU881.Freeze.Block.Fourier
