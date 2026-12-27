import IU881OrdinalScalar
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

def controlled (M : Model.{u}) (r t : SR M) :=
  ∀ k a : N M, a ≤ pow k → period k ≤ r * ordVal a → 2 ≤ t * defect (S k) a

theorem control_base (M : Model.{u}) : controlled M 2 1 := by
  intro k a h g
  have u : pow k ≤ ev a := by
    apply ord_le.mp
    rw [ev,ord_add]; unfold period at g; grind only
  have := defect_at_quarter h u
  grind only

theorem control_step {r t : SR M} (p : 1 ≤ t) (_z : 0 < r) (c : controlled M r t) :
    controlled M (2*r) (4*t) := by
  intro k a h g
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [pow_zero] at h
    rcases h with h|h
    · rw [h,defect_formula]
      have v := wave_antipode (0 : N M)
      rw [pow_zero] at v
      rw [v,re_opp,re_one]; grind only
    rw [anti (ltS.mp h) (zle _),ord_zero] at g
    have := period_pos (0 : N M); grind only
  apply defect_scale h t _ p
  rcases total a (pow i) with s|s
  · left; apply c _ _ s
    rw [period_next] at g; grind only
  exact .inr (.inr s)

/-- At least 1/128 in squared multiplier error outside the central
open interval of radius 1/64. The constant is independent of k. -/
theorem translation_half {k a : N M} (h : a ≤ pow k) (l : period (S k) ≤ 64 * ordVal a) :
    1 ≤ 128 * defect (S k) a := by
  have b := control_base M
  have c : controlled M 4 4 := by
    convert control_step (by grind only) (by grind only) b using 1 <;> grind only
  have e : controlled M 8 16 := by
    convert control_step (by grind only) (by grind only) c using 1 <;> grind only
  have f : controlled M 16 64 := by
    convert control_step (by grind only) (by grind only) e using 1 <;> grind only
  have g : controlled M 32 256 := by
    convert control_step (by grind only) (by grind only) f using 1 <;> grind only
  rw [period_next] at l
  have := g k a h (by grind only)
  grind only

def center (k a : N M) : SR M :=
  if 2 * ordVal a ≤ period k then ordVal a else ordVal a - period k

theorem centerV (u : Num A i) (v : Num A j) : SV A (fun t => center (i t) (j t)) :=
  SV.ite (((SV.const _).mul (ordV v)).le (dyadicValV u)) (ordV v) ((ordV v).sub (dyadicValV u))

def smallFreq (k a : N M) :=
  -period k < 64 * center k a ∧ 64 * center k a < period k

theorem smallFreqD (u : Num A i) (v : Num A j) : D A (fun t => smallFreq (i t) (j t)) :=
  let w := (SV.const 64).mul (centerV u v)
  ((dyadicValV u).opp.lt w).and (w.lt (dyadicValV u))

theorem center_zero (k : N M) : center k 0 = 0 := by
  unfold center; rw [ord_zero,ite_eq_left (by have := period_pos k; grind only)]

theorem translation_away {k a : N M} (h : a < pow k) (l : ¬ smallFreq k a) :
    1 ≤ 128 * defect k a := by
  have u := period_pos k
  have z := ord_nonneg a
  unfold smallFreq center at l
  rcases casesN k with rfl|⟨i,rfl⟩
  · rw [pow_zero] at h
    rw [anti (ltS.mp h) (zle _),ord_zero] at l
    grind only
  rw [period_next] at l u
  split at l
  · apply translation_half
    · apply ord_le.mp; change ordVal a ≤ period i; grind only
    rw [period_next]; grind only
  obtain ⟨b,e⟩ := decompose_le (.inr h : a ≤ pow (S i))
  have c : 2 * period i = ordVal a + ordVal b := by rw [← period_next,← ord_add,← e]; rfl
  rw [defect_mirror e.symm]
  apply translation_half
  · apply ord_le.mp; change ordVal b ≤ period i; grind only
  have := ord_nonneg b
  rw [period_next]; grind only
end IU881.Freeze.Block.Fourier
