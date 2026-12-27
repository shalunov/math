import IU881FreeLoss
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

def lossFactor (M : Model.{u}) (m : Nat) :=
  period (S (S (width M m))) * period (S (S (width M m)))

theorem lossFactor_pos (M : Model.{u}) (m : Nat) : 0 < lossFactor M m :=
  mul_pos (period_pos _) (period_pos _)

theorem loss_inverse (M : Model.{u}) (m : Nat) : lossFactor M m * lossScale M m = 1 := by
  unfold lossFactor lossScale margin
  rw [mul_mul_mul_comm,density_inverse, _root_.one_mul]

theorem series.bound (p : series J) (q : RC K) (t : 0 ≤ δ) (v : ∀ i, K i ≤ δ * J i) :
    series K := by
  obtain ⟨h,b,g⟩ := p
  refine ⟨q,δ * b,fun i => ?_⟩
  have e := fold_mono (n:=i) q ((RC.const δ).mul h) (fun j _ => v j)
  rw [fold_scale h] at e
  exact e.trans (mul_le_mul_of_nonneg_left (g i) t)

variable {S₁ : N M → M.obj}

def isRevealed (m : Nat) (T : N M → M.obj) (n : N M) := revealed m (cutVal M (T n))

theorem isRevealedD (t : realSequence M S₁) (m : Nat) (u : Num A i) :
    D A (fun x => isRevealed m S₁ (i x)) := (cutValV (t.code u)).lt (SV.const _)

def champion (l : N M) (m : Nat) (x : Real M) (n : N M) :=
  peak m (Cyl x (start l m n)) (rowQ d l m x n)

def revealError (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :=
  if isRevealed m T n then 1-rowQ d l m x n (champion d l m x n) else 0

def freeError (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :=
  if isRevealed m T n then 0 else childVariance m (Cyl x (start l m n)) (rowQ d l m x n)

theorem peak_code {j' : Γ → N M → SR M} (m : Nat) (a : Num A i)
    (u : ∀ {j : Γ → N M}, Num A j → SV A (fun x => j' x (j x))) :
    Num A (fun x => peak m (i x) (j' x)) := by
  induction m generalizing i with
  | zero => exact a
  | succ m ih =>
    have b := ih (appendD a (Num.const 0))
    have c := ih (appendD a (Num.const 1))
    exact Num.cond ((u c).le (u b)) b c

theorem rowQV (l : N M) (m : Nat) (x : Real M) (u : Num A i) (v : Num A j) :
    SV A (fun a => rowQ d l m x (i a) (j a)) :=
  cutValV (lawV d m (V.const (IU882.C M)) (cylD (RV.const x) (startV l m u)) v (RV.const (observes d x)))

theorem revealErrorC (l : N M) (m : Nat) (t : realSequence M S₁) (x : Real M) :
    RC (revealError d l m S₁ x) := by
  intro Γ A i u
  have r := peak_code (j':=fun a => rowQ d l m x (i a)) m (cylD (RV.const x) (startV l m u))
    (fun b => rowQV d l m x u b)
  exact SV.ite (isRevealedD t m u) ((SV.const 1).sub (rowQV d l m x u r)) (SV.const 0)

theorem freeErrorC (l : N M) (m : Nat) (t : realSequence M S₁) (x : Real M) :
    RC (freeError d l m S₁ x) := by
  intro Γ A i u
  have r := branch_code (j':=fun a c => distSq (rowQ d l m x (i a) c) (density (width M m)))
    m (cylD (RV.const x) (startV l m u)) (fun b => (rowQV d l m x u b).squared (SV.const _))
  exact SV.ite (isRevealedD t m u) (SV.const 0) r

theorem row_simplex (ad : AD M) (l : N M) (m : Nat) (x : Real M) (n : N M) :
    simplex m (Cyl x (start l m n)) (rowQ d l m x n) :=
  probs_simplex d ad (k:=start l m n) ⟨x,rfl⟩ m _

theorem amplify (h : lossScale M m * δ ≤ ε) : δ ≤ lossFactor M m * ε := by
  have t := mul_le_mul_of_nonneg_left h (lossFactor_pos M m).le
  rwa [← mul_assoc,loss_inverse,_root_.one_mul] at t

theorem two_series (ad : AD M) (g : 0 < width M m) (t : realSequence M S₁) (x : Real M)
    (h : CutSummable M (penaltyPath d l m S₁ x)) :
    series (revealError d l m S₁ x) ∧ series (freeError d l m S₁ x) := by
  have q := loss_series d ad t x h
  have y (i) : 0 ≤ lossRow d l m S₁ x i :=
    score_nonneg (row_simplex d ad l m x i) _
  have u := lossFactor_pos M m
  have v := mul_pos (show (0:SR M) < 2 by grind only) (period_pos (width M m))
  constructor
  · apply q.bound (revealErrorC d l m t x) u.le
    intro i
    unfold revealError
    split
    · exact amplify (peak_score (row_simplex d ad l m x i) ‹_›)
    exact mul_nonneg u.le (y i)
  apply q.bound (freeErrorC d l m t x) (mul_nonneg u.le v.le)
  intro i
  unfold freeError
  split
  · exact mul_nonneg (mul_nonneg u.le v.le) (y i)
  rw [mul_assoc]
  exact amplify (free_score (k:=start l m i) ⟨x,rfl⟩ g (row_simplex d ad l m x i)
    ⟨cutVal_nonnegative _,cv_unit (t.unit i)⟩ ‹_›)
end IU881.Freeze.Block.Fourier
