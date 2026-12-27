import IU881CharacterSeparation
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

theorem ev_le {a b : N M} (h : ev a ≤ ev b) : a ≤ b :=
  (total a b).resolve_right fun t => nlt h (trans (next _) (evlt t))

theorem wave_even (i a : N M) : wave (S i) (ev a) = wave i a := by
  rw [ev,wave_add,wave_double]

theorem wave_odd (i a : N M) : wave (S i) (S (ev a)) = wave i a * phase i := by
  rw [wave_step,exp_succ,← wave_step,wave_even]

theorem quarter_mirror {i a b : N M} (e : pow i = a +ₘ b) :
    (wave (S (S i)) a).re = (wave (S (S i)) b).im := by
  let z := wave (S (S i)) a
  have c := unit_inverse (wave_unit (S (S i)) a)
  have p := wave_quarter i
  rw [e,wave_add,phase_i] at p
  have g : wave (S (S i)) b = (⟨0,1⟩ : FC M) * cnj z := by
    rw [← p,mul_comm (wave _ a),mul_assoc,c]; grind only
  rw [g,im_mul]
  change z.re = 1*z.re+0*(-z.im)
  grind only

theorem quarter_signs (i : N M) :
    ∀ a, a ≤ pow i → 0 ≤ (wave (S (S i)) a).im ∧ 0 ≤ (wave (S (S i)) a).re := by
  apply D.ind (r:=fun i => ∀ a, a ≤ pow i →
    0 ≤ (wave (S (S i)) a).im ∧ 0 ≤ (wave (S (S i)) a).re) _ _ _ i
  · apply D.allN
    let j := (Num.norm (V.root M)).up
    let l := Num.norm (V.last (base M))
    let p := waveV j.s.s l
    exact (l.le (dyadicV j)).imp (((SV.const _).le p.im).and ((SV.const _).le p.re))
  · intro a h
    rcases h with rfl|h
    · rw [wave_quarter,phase_i]
      change (0 : SR M) ≤ 1 ∧ (0 : SR M) ≤ 0
      grind only
    rw [pow_zero] at h
    rw [anti (ltS.mp h) (zle _),wave_zero,re_one,im_one]; grind only
  intro j ih
  have aux (a : N M) (h : a ≤ pow (S j)) : 0 ≤ (wave (S (S (S j))) a).im := by
    rw [pow_next] at h
    rcases parity a with ⟨b,rfl|rfl⟩
    · rw [wave_even]
      exact (ih _ (ev_le h)).1
    rw [wave_odd,im_mul,phase_succ]
    have q := ih b (ev_le (ll (.inr (next _)) h))
    have p := bisect_sign (phase (S j))
    exact add_nonneg (mul_nonneg q.1 p.1) (mul_nonneg q.2 p.2)
  intro a h
  obtain ⟨b,e⟩ := decompose_le h
  have l := leQ a b
  rw [← e] at l
  exact ⟨aux _ h,(quarter_mirror e).symm ▸ aux _ l⟩

theorem quarter_negative {i a : N M} (l : pow i ≤ a) (h : a ≤ pow (S i)) :
    (wave (S (S i)) a).re ≤ 0 := by
  obtain ⟨b,rfl⟩ := decompose_le l
  rw [pow_next] at h
  have t := (total b (pow i)).resolve_right (fun u => nlt h (strictR _ u))
  rw [wave_add,wave_quarter,phase_i,re_mul]
  change 0*_ - 1*(wave (S (S i)) b).im ≤ 0
  have := (quarter_signs i b t).1
  grind only

def defect (i a : N M) := sq (1 - wave i a)
theorem defect_formula (i a : N M) : defect i a = 2 - 2*(wave i a).re := by
  have h := wave_unit i a
  simp only [defect,sq,sub_eq_add_neg,re_add,im_add,re_opp,im_opp,re_one,im_one] at *
  grind only

theorem defect_double (i a : N M) : defect i a ≤ 4 * defect (S i) a := by
  rw [defect_formula,← wave_double,re_mul,defect_formula]
  have u := wave_unit (S i) a
  rw [sq] at u
  have := mul_self_nonneg (1 - (wave (S i) a).re)
  grind only

theorem defect_mirror {i a b : N M} (e : a +ₘ b = pow i) :
    defect i a = defect i b := by
  rw [defect_formula,defect_formula,conjugate_wave e]
  rfl

theorem defect_half {a k : N M} (l : pow k ≤ a) (h : a ≤ pow k) :
    2 ≤ defect (S k) a := by
  rw [anti h l,defect_formula,wave_antipode,re_opp,re_one]; grind only

theorem defect_at_quarter {k a : N M} (h : a ≤ pow k) (p : pow k ≤ ev a) :
    2 ≤ defect (S k) a := by
  rcases casesN k with rfl|⟨i,rfl⟩
  · apply defect_half _ h
    rcases casesN a with rfl|⟨i,rfl⟩
    · rw [ev0] at p
      exact p
    rw [pow_zero]
    exact monoS (zle _)
  rw [pow_next] at p
  rw [defect_formula]
  have := quarter_negative (ev_le p) h
  grind only

theorem defect_scale {k a : N M} (h : a ≤ pow (S k)) (t : SR M)
    (e : 2 ≤ t * defect (S k) a ∨ pow k ≤ a) (p : 1 ≤ t) :
    2 ≤ (4*t) * defect (S (S k)) a := by
  rcases e with v|v
  · have g := mul_le_mul_of_nonneg_left (defect_double (S k) a) (show 0 ≤ t from by grind only)
    grind only
  have u := quarter_negative v h
  rw [defect_formula]
  have w := mul_nonneg (show 0 ≤ t from by grind only) (show 0 ≤ -(wave (S (S k)) a).re from by grind only)
  grind only
end IU881.Freeze.Block.Fourier
