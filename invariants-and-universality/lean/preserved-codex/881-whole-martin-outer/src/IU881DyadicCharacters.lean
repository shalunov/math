import IU881ComplexIteration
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

def exponential (z : FC M) (n : N M) :=
  runAt (fun p _ v => v * asFC M p) z.code 1 n

theorem expUpdate (M : Model.{u}) : Update M (fun p _ v => v * asFC M p) :=
  fun h _ v => v.mul (asFC_V h)

theorem expV {r : Γ → FC M} (u : CV A r) (v : Num A i) :
    CV A (fun t => exponential (r t) (i t)) := runV (expUpdate M) u (CV.const _) v
theorem exp_zero (z : FC M) : exponential z 0 = 1 := run_zero (expUpdate M) _ _
theorem exp_succ (z : FC M) (n : N M) : exponential z (S n) = exponential z n * z := by
  unfold exponential
  rw [run_next (expUpdate M),asFC_code]

theorem exp_add (z : FC M) (a b : N M) :
    exponential z (a +ₘ b) = exponential z a * exponential z b := by
  apply D.ind (r:=fun i => exponential z (a +ₘ i) = exponential z a * exponential z i) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (expV (CV.const _) ((Num.const _).add i)).eq
      ((CV.const _).mul (expV (CV.const _) i))
  · rw [p0,exp_zero]; grind only
  intro i ih
  rw [ps,exp_succ,ih,exp_succ]; grind only

theorem exp_mul (z w : FC M) (a : N M) :
    exponential (z*w) a = exponential z a * exponential w a := by
  apply D.ind (r:=fun i => exponential (z*w) i = exponential z i * exponential w i) _ _ _ a
  · let i := Num.norm (V.root M)
    exact (expV (CV.const _) i).eq ((expV (CV.const _) i).mul (expV (CV.const _) i))
  · rw [exp_zero,exp_zero,exp_zero]; grind only
  intro i ih
  rw [exp_succ,ih,exp_succ,exp_succ]; grind only

theorem exp_times (z : FC M) (a b : N M) :
    exponential z (a *ₘ b) = exponential (exponential z a) b := by
  apply D.ind (r:=fun i => exponential z (a *ₘ i) = exponential (exponential z a) i) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (expV (CV.const _) (numTimes (Num.const _) i)).eq (expV (CV.const _) i)
  · rw [IU862.Native.Arithmetic.mul_zero,exp_zero,exp_zero]
  intro i ih
  rw [mul_succ,exp_add,ih,exp_succ]

theorem exp_sq {z : FC M} (e : sq z = 1) (a : N M) : sq (exponential z a) = 1 := by
  apply D.ind (r:=fun i => sq (exponential z i) = 1) _ _ _ a
  · exact (expV (CV.const _) (Num.norm (V.root M))).square.eq (SV.const _)
  · rw [exp_zero,sq_one]
  intro i ih
  rw [exp_succ,sq_mul,e,ih]; grind only

def phase (n : N M) :=
  runAt (fun _ _ z => bisect z) M.empty (-1) n

theorem halfUpdate (M : Model.{u}) : Update M (fun _ _ z => bisect z) :=
  fun _ _ v => v.bisector

theorem phaseV (u : Num A i) : CV A (fun a => phase (i a)) :=
  runV (halfUpdate M) (V.const _) (CV.const _) u

theorem phase_zero (M : Model.{u}) : phase (0 : N M) = -1 := run_zero (halfUpdate M) _ _
theorem phase_succ (n : N M) : phase (S n) = bisect (phase n) := run_next (halfUpdate M) _ _ _

theorem phase_unit (k : N M) : sq (phase k) = 1 ∧ 0 ≤ (phase k).im := by
  apply D.ind (r:=fun i => sq (phase i) = 1 ∧ 0 ≤ (phase i).im) _ _ _ k
  · let p := phaseV (Num.norm (V.root M))
    exact (p.square.eq (SV.const _)).and ((SV.const _).le p.im)
  · rw [phase_zero,sq_neg,sq_one,im_opp,im_one]; grind only
  intro i ih
  rw [phase_succ]
  exact ⟨(bisect_laws ih.1 ih.2).1,(bisect_sign _).2⟩

theorem phase_double (k : N M) : phase (S k)*phase (S k) = phase k := by
  rw [phase_succ]
  exact (bisect_laws (phase_unit k).1 (phase_unit k).2).2

/-- Character at exponent a for the grid with modulus 2^k. -/
def wave (k a : N M) :=
  if k = 0 then (1 : FC M) else exponential (phase (pred k)) a

theorem waveV (v : Num A i) (u : Num A j) : CV A (fun t => wave (i t) (j t)) :=
  CV.ite (v.eq (Num.const _)) (CV.const _) (expV (phaseV v.pred) u)
theorem wave_step (k a : N M) : wave (S k) a = exponential (phase k) a := by
  rw [wave,ite_eq_right (sn _),pred_s]
theorem wave_start (a : N M) : wave 0 a = 1 := ite_eq_left rfl
theorem wave_zero (k : N M) : wave k 0 = 1 := by
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [wave_start]
  rw [wave_step,exp_zero]

theorem wave_add (k a b : N M) : wave k (a +ₘ b) = wave k a * wave k b := by
  rcases casesN k with rfl|⟨i,rfl⟩
  · simp only [wave_start]; grind only
  simp only [wave_step,exp_add]

theorem wave_unit (k a : N M) : sq (wave k a) = 1 := by
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [wave_start,sq_one]
  rw [wave_step]; exact exp_sq (phase_unit _).1 _

theorem wave_double (k a : N M) : wave (S k) a * wave (S k) a = wave k a := by
  rw [wave_step,← exp_mul]
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [wave_start,phase_zero,show (-1 : FC M)*(-1) = 1 from by grind only]
    apply D.ind (r:=fun j => exponential (1 : FC M) j = 1) _ (exp_zero _) _ a
    · exact (expV (CV.const _) (Num.norm (V.root M))).eq (CV.const _)
    intro j ih; rw [exp_succ,ih]; grind only
  rw [phase_double,wave_step]

theorem dyadicV (h : Num A i) : Num A (fun t => pow (i t)) :=
  stretchD (Num.const _) h

theorem pow_next (k : N M) : pow (S k) = pow k +ₘ pow k := stretch_s _ _
theorem pow_zero (M : Model.{u}) : pow (0 : N M) = 1 := stretch_zero _

theorem wave_antipode (k : N M) : wave (S k) (pow k) = -1 := by
  apply D.ind (r:=fun i => wave (S i) (pow i) = -1) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (waveV i.s (dyadicV i)).eq (CV.const _)
  · rw [pow_zero,wave_step,phase_zero]
    change exponential (-1 : FC M) (S 0) = -1
    rw [exp_succ,exp_zero]; grind only
  intro j ih
  rw [pow_next,wave_add,wave_double,ih]

theorem wave_period (k : N M) : wave k (pow k) = 1 := by
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [wave_start]
  rw [pow_next,wave_add,wave_antipode]; grind only
end IU881.Freeze.Block.Fourier
