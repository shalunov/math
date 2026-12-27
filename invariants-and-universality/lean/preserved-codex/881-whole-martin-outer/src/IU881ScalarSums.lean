import IU881GridCoordinates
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

variable {J K : N M → SR M} {L₁ L₂ : N M → FC M}

def RC (J : N M → SR M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄, Num A i → SV A (fun t => J (i t))
theorem RC.lift (h : RC J) : Coded (fun i => inc (J i)) := fun _ _ _ u => (h u).inc
theorem RC.const (z : SR M) : RC (fun _ => z) := fun _ _ _ _ => SV.const _
theorem RC.zero : RC (fun _ : N M => (0 : SR M)) := RC.const _
theorem RC.add (h : RC J) (g : RC K) : RC (fun i => J i + K i) :=
  fun _ _ _ u => (h u).add (g u)
theorem RC.sub (h : RC J) (g : RC K) : RC (fun i => J i - K i) :=
  fun _ _ _ u => (h u).sub (g u)
theorem RC.mul (h : RC J) (g : RC K) : RC (fun i => J i * K i) :=
  fun _ _ _ u => (h u).mul (g u)
theorem RC.pre (h : RC J) (a : N M) : RC (fun i => J (cp a i)) :=
  fun _ _ _ u => h ((Num.const _).cp u)
theorem RC.comp {s : N M → N M} (h : RC J) (g : Numeric s) : RC (fun i => J (s i)) :=
  fun _ _ _ u => h (g u)
theorem Coded.mass (h : Coded L₁) : RC (fun i => sq (L₁ i)) :=
  fun _ _ _ u => (h u).square

def totalMass (m : Nat) (k : N M) (J : N M → SR M) :=
  (gsum m k (fun i => inc (J i))).re

theorem total_congr (h : RC J) (g : RC K) (p : ∀ i, grid m k i → J i = K i) :
    totalMass m k J = totalMass m k K :=
  congrArg FC.re (gsum_congr h.lift g.lift fun i t => congrArg inc (p i t))

theorem total_null (m : Nat) (k : N M) : totalMass m k (fun _ => 0) = 0 := by
  change (gsum m k (fun _ => 0)).re = 0
  rw [gsum_nil,re_zero]

theorem total_const (m : Nat) (k : N M) (z : SR M) :
    totalMass m k (fun _ => z) = z * volume m k := by
  have e : (fun _ : N M => inc z) = fun _ => inc z * 1 := funext fun _ => by grind only
  rw [totalMass,e,gsum_mul _ (Coded.const _),grid_card,← inc_mul]; rfl

theorem total_add (h : RC J) (g : RC K) (m : Nat) (k : N M) :
    totalMass m k (fun i => J i + K i) = totalMass m k J + totalMass m k K := by
  unfold totalMass
  rw [show (fun i => inc (J i + K i)) = (fun i => inc (J i) + inc (K i)) from
    funext fun _ => inc_add _ _,gsum_add h.lift g.lift,re_add]

theorem total_scale (z : SR M) (h : RC J) (m : Nat) (k : N M) :
    totalMass m k (fun i => z * J i) = z * totalMass m k J := by
  unfold totalMass
  rw [show (fun i => inc (z * J i)) = (fun i => inc z * inc (J i)) from
    funext fun _ => inc_mul _ _,gsum_mul _ h.lift,re_mul]
  simp only [inc]; grind only

theorem re_sum_mono (h : Coded L₁) (g : Coded L₂) (p : ∀ i, i < n → (L₁ i).re ≤ (L₂ i).re) :
    (csum n L₁).re ≤ (csum n L₂).re := by
  apply D.ind (r:=fun k => (∀ i, i < k → (L₁ i).re ≤ (L₂ i).re) →
    (csum k L₁).re ≤ (csum k L₂).re) _ _ _ n p
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    exact (D.allN ((j.lt i.up).imp ((h j).re.le (g j).re))).imp ((h.sum i).re.le (g.sum i).re)
  · intro _; rw [sum_zero h,sum_zero g]
  intro i ih v
  rw [sum_step h,sum_step g,re_add,re_add]
  exact add_le_add (ih (fun _ l => v _ (trans l (next _)))) (v _ (next _))

theorem total_mono (h : RC J) (g : RC K) (p : ∀ i, grid m k i → J i ≤ K i) :
    totalMass m k J ≤ totalMass m k K := by
  induction m generalizing J K with
  | zero => exact p _ rfl
  | succ m ih =>
    apply re_sum_mono (h.lift.fibers m k) (g.lift.fibers m k)
    exact fun i l => ih (h.pre i) (g.pre i) fun j y => p _ (grid_cp.mpr ⟨l,y⟩)

theorem total_nonneg (h : RC J) (p : ∀ i, grid m k i → 0 ≤ J i) :
    0 ≤ totalMass m k J :=
  (total_null m k).symm.le.trans (total_mono RC.zero h p)

theorem total_perm (p : GPerm m k) (h : RC J) :
    totalMass m k (fun i => J (p.run i)) = totalMass m k J :=
  congrArg FC.re (reindex p h.lift)

def normSum (m : Nat) (k : N M) (J : N M → FC M) := totalMass m k (fun i => sq (J i))
theorem norm_parseval (h : Coded L₁) (m : Nat) (k : N M) :
    normSum m k (gridFt m k L₁) = normSum m k L₁ * volume m k := by
  unfold normSum totalMass
  rw [grid_parseval h,re_mul]; simp only [inc]; grind only
end IU881.Freeze.Block.Fourier
