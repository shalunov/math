import IU881ComplexSums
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

variable {J K : N M → FC M} {U₁ : N M → N M → FC M}

def Matrix (J : N M → N M → FC M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i j : Γ → N M⦄,
    Num A i → Num A j → CV A (fun t => J (i t) (j t))

theorem Matrix.row (h : Matrix U₁) (a : N M) : Coded (U₁ a) :=
  fun _ _ _ u => h (Num.const _) u
theorem Matrix.col (h : Matrix U₁) (a : N M) : Coded (fun i => U₁ i a) :=
  fun _ _ _ u => h u (Num.const _)
theorem Matrix.rows (h : Matrix U₁) (a : N M) : Coded (fun i => csum a (U₁ i)) :=
  fun _ _ _ u => csumV (Num.const _) (h u.up (Num.norm (V.last _)))
theorem Matrix.cols (h : Matrix U₁) (a : N M) : Coded (fun i => csum a (fun j => U₁ j i)) :=
  fun _ _ _ u => csumV (Num.const _) (h (Num.norm (V.last _)) u.up)

theorem sum_nil (n : N M) : csum n (fun _ => (0 : FC M)) = 0 := by
  have h := Coded.const (0 : FC M)
  apply D.ind (r:=fun k => csum k (fun _ => (0 : FC M)) = 0) _ (sum_zero h) _ n
  · exact (h.sum (Num.norm (V.root M))).eq (CV.const _)
  intro i ih
  rw [sum_step h,ih]; grind only

theorem sum_ones (n : N M) : csum n (fun _ => (1 : FC M)) = inc (ordVal n) := by
  have h := Coded.const (1 : FC M)
  apply D.ind (r:=fun k => csum k (fun _ => (1 : FC M)) = inc (ordVal k)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (h.sum i).eq (ordV i).inc
  · rw [sum_zero h,ord_zero]; rfl
  intro i ih
  rw [sum_step h,ih,ord_succ]
  apply FC.ext <;> simp only [inc,re_add,im_add,re_one,im_one]; grind only

theorem sum_right (z : FC M) (h : Coded J) (n : N M) :
    csum n (fun i => J i * z) = csum n J * z := by
  rw [show (fun i => J i * z) = (fun i => z * J i) from funext fun i => mul_comm _ _,
    sum_mul z h, mul_comm]

theorem exchange (h : Matrix U₁) (a b : N M) :
    csum a (fun i => csum b (U₁ i)) = csum b (fun j => csum a (fun i => U₁ i j)) := by
  apply D.ind (r:=fun a => csum a (fun i => csum b (U₁ i)) =
    csum b (fun j => csum a (fun i => U₁ i j))) _ _ _ a
  · let i := Num.norm (V.root M)
    apply CV.eq ((h.rows b).sum i)
    apply csumV (Num.const _)
    apply csumV i.up
    exact h (Num.norm (V.last _)) (Num.norm (V.last _)).up
  · rw [sum_zero (h.rows b),show (fun j => csum 0 (fun i => U₁ i j)) =
      (fun _ => 0) from funext fun j => sum_zero (h.col j),sum_nil]
  intro i ih
  have eq : (fun j => csum (S i) (fun a => U₁ a j)) =
      (fun j => csum i (fun a => U₁ a j) + U₁ i j) := funext fun j => sum_step (h.col j) _
  rw [sum_step (h.rows b),eq,sum_add (h.cols i) (h.row i),ih]

theorem spike (z : FC M) (a n : N M) :
    csum n (fun i => if i = a then z else 0) = if a < n then z else 0 := by
  have h : Coded (fun i => if i = a then z else 0) :=
    fun _ _ _ u => CV.ite (u.eq (Num.const _)) (CV.const _) (CV.const _)
  apply D.ind (r:=fun n => csum n (fun i => if i = a then z else 0) =
    if a < n then z else 0) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (h.sum i).eq (CV.ite ((Num.const _).lt i) (CV.const _) (CV.const _))
  · rw [sum_zero h,ite_eq_right (lt0 a)]
  intro i ih
  rw [sum_step h,ih]
  by_cases p : i = a
  · subst i
    rw [ite_eq_left rfl,ite_eq_left (next _),ite_eq_right (ir _)]; grind only
  have e : a < S i ↔ a < i := ltS.trans (or_iff_right (Ne.symm p))
  rw [ite_eq_right p,show (if a < S i then z else 0) =
    (if a < i then z else 0) from if_congr e rfl rfl]
  grind only
end IU881.Freeze.Block.Fourier
