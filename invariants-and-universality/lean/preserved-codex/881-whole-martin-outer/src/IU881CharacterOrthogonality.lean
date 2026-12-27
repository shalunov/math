import IU881ComplexExchange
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

def mode (k b x : N M) := wave k (b *ₘ x)
theorem modeV {l : Γ → N M} (u : Num A i) (v : Num A j) (t : Num A l) :
    CV A (fun a => mode (i a) (j a) (l a)) := waveV u (numTimes v t)
theorem mode_matrix (k : N M) : Matrix (mode k) :=
  fun _ _ _ _ u v => modeV (Num.const _) u v
theorem mode_swap (k a b : N M) : mode k a b = mode k b a := by
  rw [mode,mode,IU862.Native.Arithmetic.mul_comm]
theorem mode_unit (k a b : N M) : sq (mode k a b) = 1 := wave_unit _ _
theorem mode_add (k b x y : N M) : mode k b (x +ₘ y) = mode k b x * mode k b y := by
  unfold mode; rw [IU862.Native.Arithmetic.mul_add,wave_add]
theorem mode_period (k b : N M) : mode k b (pow k) = 1 := by
  rw [mode_swap,mode,wave_times,wave_period]
  apply D.ind (r:=fun i => exponential (1 : FC M) i = 1) _ (exp_zero _) _ b
  · exact (expV (CV.const _) (Num.norm (V.root M))).eq (CV.const _)
  intro j ih; rw [exp_succ,ih]; grind only
theorem mode_one (k b : N M) : mode k b 1 = wave k b := by
  rw [mode,IU862.Native.Arithmetic.mul_one]
theorem mode_step (k b x : N M) : mode k b (S x) = mode k b x * wave k b := by
  rw [mode,mul_succ,wave_add]; rfl
theorem mode_zero (k b : N M) : mode k b 0 = 1 := by
  rw [mode,IU862.Native.Arithmetic.mul_zero,wave_zero]

def pairing (k a b i : N M) := mode k a i * cnj (mode k b i)
theorem pairingC (k a b : N M) : Coded (pairing k a b) :=
  ((mode_matrix k).row a).mul ((mode_matrix k).row b).conj

theorem geometric (k a b n : N M) :
    csum n (pairing k a b) * (wave k a * cnj (wave k b) - 1) = pairing k a b n - 1 := by
  apply D.ind (r:=fun i => csum i (pairing k a b) *
    (wave k a * cnj (wave k b) - 1) = pairing k a b i - 1) _ _ _ n
  · let j := Num.norm (V.root M)
    let h := pairingC k a b
    exact ((h.sum j).mul (CV.const _)).eq ((h j).sub (CV.const _))
  · rw [sum_zero (pairingC k a b),pairing,mode_zero,mode_zero,unit_inverse (sq_one _)]
    grind only
  intro i ih
  have h : pairing k a b (S i) = pairing k a b i * (wave k a * cnj (wave k b)) := by
    rw [pairing,mode_step,mode_step,cnj_mul,pairing]; grind only
  rw [sum_step (pairingC k a b),h]
  grind only

theorem orthogonality {k a b : N M} (p : a < pow k) (q : b < pow k) :
    csum (pow k) (pairing k a b) = if a = b then inc (period k) else 0 := by
  by_cases h : a = b
  · subst b
    have e : pairing k a a = fun _ => 1 := funext fun i => unit_inverse (mode_unit k a i)
    rw [ite_eq_left rfl,e,sum_ones]; rfl
  have d : wave k a * cnj (wave k b) - 1 ≠ 0 := by
    intro e
    have g := sub_eq_zero.mp e
    have t := unit_inverse (wave_unit k b)
    apply h
    apply wave_inj k _ _ p q
    calc
      _ = wave k a * (wave k b * cnj (wave k b)) := by rw [t]; grind only
      _ = wave k b * (wave k a * cnj (wave k b)) := by grind only
      _ = _ := by rw [g]; grind only
  rw [ite_eq_right h]
  apply fc_cancel d
  rw [geometric,pairing,mode_period,mode_period,unit_inverse (sq_one _)]
  grind only
end IU881.Freeze.Block.Fourier
