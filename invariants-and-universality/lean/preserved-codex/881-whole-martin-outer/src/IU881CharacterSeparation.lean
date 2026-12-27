import IU881DyadicCharacters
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

theorem decompose_le {a b : N M} (h : a ≤ b) : ∃ c, b = a +ₘ c := by
  have v : b < a +ₘ S b := tll (next _) (leQ _ _)
  obtain ⟨i,_,e⟩ := (split_sum _ _ _ v).resolve_left (nlt h)
  exact ⟨i,e⟩

theorem upper_sign (k a : N M) : wave (S k) (pow k +ₘ a) = -wave (S k) a := by
  rw [wave_add,wave_antipode]; grind only

theorem wave_ne_neg (k a : N M) : wave k a ≠ -wave k a := by
  intro e
  have r := congrArg FC.re e
  have i := congrArg FC.im e
  rw [re_opp] at r
  rw [im_opp] at i
  have u : wave k a = 0 := FC.ext (by rw [re_zero]; grind only) (by rw [im_zero]; grind only)
  have h := sq_zero.mpr u
  rw [wave_unit] at h
  exact one_ne_zero h

theorem wave_inj (k : N M) : ∀ a b, a < pow k → b < pow k → wave k a = wave k b → a = b := by
  apply D.ind (r:=fun k => ∀ a b, a < pow k → b < pow k → wave k a = wave k b → a = b) _ _ _ k
  · apply D.allN; apply D.allN
    let i := (Num.norm (V.root M)).up.up
    let j := (Num.norm (V.last (base M))).up
    let l := Num.norm (V.last (base M).up)
    exact (j.lt (dyadicV i)).imp ((l.lt (dyadicV i)).imp
      (((waveV i j).eq (waveV i l)).imp (j.eq l)))
  · rw [pow_zero]
    intro a b v w _
    exact (anti (ltS.mp v) (zle _)).trans (anti (ltS.mp w) (zle _)).symm
  intro i ih a b v w e
  rw [pow_next] at v w
  have low (u t : N M) (p : u < pow i) (q : t < pow i)
      (f : wave (S i) u = wave (S i) t ∨ wave (S i) u = -wave (S i) t) : u = t := by
    apply ih _ _ p q
    rw [← wave_double,← wave_double i t]
    rcases f with h|h <;> rw [h]; grind only
  rcases split_sum _ _ _ v with l|⟨u,l,rfl⟩ <;> rcases split_sum _ _ _ w with r|⟨t,r,rfl⟩
  · exact low _ _ l r (.inl e)
  · rw [upper_sign] at e
    rw [low _ _ l r (.inr e)] at e
    exact (wave_ne_neg _ _ e).elim
  · rw [upper_sign] at e
    rw [low _ _ r l (.inr e.symm)] at e
    exact (wave_ne_neg _ _ e.symm).elim
  rw [upper_sign,upper_sign] at e
  exact congrArg (plus _) (low _ _ l r (.inl (neg_injective e)))

theorem unit_inverse {z : FC M} (h : sq z = 1) : z*cnj z = 1 := by
  rw [cnj_sq,h]; rfl

theorem conjugate_wave {k a b : N M} (h : a +ₘ b = pow k) :
    wave k b = cnj (wave k a) := by
  apply fc_cancel (z:=wave k a)
  · intro u
    exact one_ne_zero ((wave_unit k a).symm.trans (sq_zero.mpr u))
  rw [mul_comm,← wave_add,h,wave_period,mul_comm,unit_inverse (wave_unit _ _)]

theorem wave_times (k a b : N M) : wave k (a *ₘ b) = exponential (wave k a) b := by
  apply D.ind (r:=fun i => wave k (a *ₘ i) = exponential (wave k a) i) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (waveV (Num.const _) (numTimes (Num.const _) i)).eq (expV (CV.const _) i)
  · rw [IU862.Native.Arithmetic.mul_zero,wave_zero,exp_zero]
  intro i ih
  rw [mul_succ,wave_add,ih,exp_succ]

theorem wave_quarter (k : N M) : wave (S (S k)) (pow k) = phase 1 := by
  apply D.ind (r:=fun i => wave (S (S i)) (pow i) = phase 1) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (waveV i.s.s (dyadicV i)).eq (CV.const _)
  · rw [pow_zero,wave_step]
    change exponential (phase (1 : N M)) (S 0) = _
    rw [exp_succ,exp_zero]; grind only
  intro i ih
  rw [pow_next,wave_add,wave_double,ih]

theorem phase_i (M : Model.{u}) : phase (1 : N M) = ⟨0,1⟩ := by
  have h := phase_double (0 : N M)
  rw [phase_zero] at h
  change phase (1 : N M) * phase 1 = -1 at h
  have e := congrArg FC.re h
  rw [re_mul,re_opp,re_one] at e
  obtain ⟨g,p⟩ := phase_unit (1 : N M)
  rw [sq] at g
  have r : (phase (1 : N M)).re*(phase 1).re = 0 := by grind only
  have t : ((phase (1 : N M)).im-1)*((phase 1).im+1) = 0 := by grind only
  apply FC.ext ((mul_eq_zero.mp r).elim id id)
  change (phase (1 : N M)).im = 1
  rcases mul_eq_zero.mp t with j|j <;> grind only
end IU881.Freeze.Block.Fourier
