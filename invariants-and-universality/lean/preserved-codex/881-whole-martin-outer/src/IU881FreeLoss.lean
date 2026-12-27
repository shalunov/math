import IU881Peak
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

def lossScale (M : Model.{u}) (m : Nat) := margin M m * margin M m

theorem scale_positive (M : Model.{u}) (m : Nat) : 0 < lossScale M m :=
  mul_pos (density_pos _) (density_pos _)

theorem dist_unit (h : interval r₁) (g : interval r₂) : distSq r₁ r₂ ≤ 1 := by
  have e := mul_nonneg (show 0 ≤ 1 - r₁ + r₂ by unfold interval at *; grind only)
    (show 0 ≤ 1 - r₂ + r₁ by unfold interval at *; grind only)
  unfold distSq; grind only

theorem free_coordinate (e : Level k a) (g : 0 < width M m) (p : simplex m a J)
    (v : belowWord m a c) (h : interval δ) (t : ¬revealed m δ) :
    lossScale M m * distSq (J c) δ ≤ 2 * score m a J δ := by
  obtain ⟨y,_,z,u⟩ := margin_eq M m
  by_cases l : margin M m ≤ 1 - J c
  · have r := mul_le_mul_of_nonneg_left (show margin M m ≤ 1 by grind only) u.le
    have w : lossScale M m ≤ 1-J c := by unfold lossScale; grind only
    exact (mul_le_mul_of_nonneg_right w (show 0 ≤ distSq (J c) δ from mul_self_nonneg _)).trans
      ((score_term p v δ).trans (by have w' := score_nonneg p δ; grind only))
  obtain ⟨b,q,w⟩ := sibling_exists e g v
  have f := branch_pair (J:=J) (fun _ j => (p.1 _ j).1) v q w
  rw [p.2] at f
  unfold revealed at t
  have j : margin M m ≤ δ - J b := by grind only
  have i : lossScale M m ≤ distSq (J b) δ := by
    have d' := mul_self_le_mul_self u.le j
    unfold lossScale distSq; grind only
  have d' := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-J b) by grind only)
    (show 0 ≤ distSq (J b) δ from mul_self_nonneg _)
  have r := score_term p q δ
  have b' := mul_le_mul_of_nonneg_left (dist_unit (p.1 c v) h) (scale_positive M m).le
  grind only

def childVariance (m : Nat) (a : N M) (J : N M → SR M) :=
  branch m a (fun c => distSq (J c) (density (width M m)))

theorem childVariance_nonneg (m : Nat) (a : N M) (J : N M → SR M) : 0 ≤ childVariance m a J :=
  branch_nonneg (J:=fun i => distSq (J i) (density (width M m))) (fun _ _ => mul_self_nonneg _)

theorem childVariance_term (J : N M → SR M) (v : belowWord m a c) :
    distSq (J c) (density (width M m)) ≤ childVariance m a J :=
  branch_single (J:=fun i => distSq (J i) (density (width M m))) (fun _ _ => mul_self_nonneg _) v

theorem childVariance_best (p : simplex m a J) (t : SR M) :
    childVariance m a J ≤ branch m a (fun c => distSq (J c) t) := by
  let u := density (width M m)
  have e : branch m a (fun c => J c - u) = 0 := by
    rw [branch_sub,p.2,branch_const,density_inverse,sub_self]
  have g : branch m a (fun c => distSq (J c) t) =
      branch m a (fun c => distSq (J c) u + (2*(u-t))*(J c-u) + distSq u t) := by
    apply branch_congr
    intro i _
    unfold distSq; grind only
  rw [g,branch_add,branch_add,branch_scale,e,mul_zero,add_zero,branch_const]
  exact le_add_of_nonneg_right (mul_nonneg (period_pos (width M m)).le (show 0 ≤ distSq u t from mul_self_nonneg _))

theorem free_score (e : Level k a) (g : 0 < width M m) (p : simplex m a J)
    (h : interval δ) (t : ¬revealed m δ) :
    lossScale M m * childVariance m a J ≤ 2 * period (width M m) * score m a J δ := by
  refine (mul_le_mul_of_nonneg_left (childVariance_best p δ) (scale_positive _ _).le).trans ?_
  rw [← branch_scale]
  have r := branch_le (J:=fun i => lossScale M m * distSq (J i) δ) (K:=fun _ => 2*score m a J δ)
    (a:=a) (m:=m) (fun _ v => free_coordinate e g p v h t)
  rw [branch_const] at r
  exact r.trans_eq (by grind only)
end IU881.Freeze.Block.Fourier
