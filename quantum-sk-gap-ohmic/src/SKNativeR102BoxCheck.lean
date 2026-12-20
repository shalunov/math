module
public import SKNativeR102CertificateEvaluation

@[expose] public section
namespace SKCold.R102Threshold

structure BoxMargins where
  kl : QInterval
  lu : QInterval
  order : QInterval
  zero : QInterval
  two : QInterval

def marginBounds (X : QInterval) : Option BoxMargins := do
  let Qk ← ekLower.box X
  let Ql ← eLUpper.box X
  let Qo ← (ea-ec).box X
  let Q0 ← (eI0-eD0).box X
  let Q2 ← (eI2-eD2).box X
  pure ⟨Qk,Ql,Qo,Q0,Q2⟩

def boxCheck (X : QInterval) : Bool :=
  match marginBounds X with
  | none => false
  | some m => decide (0<m.kl.lo ∧ 0<m.lu.lo ∧ 0<m.order.lo ∧ (0<m.zero.lo ∨ 0<m.two.lo))

def R102Valid (M : ℝ) : Prop :=
  0<kLower M ∧ 0<LUpper M ∧ c M<a M ∧ (D0 M<I0 M ∨ D2 M<I2 M)

/-- Every point of one accepted cell satisfies all domain conditions
and a strict reversal of at least one of the actual two necessary
deficit inequalities. -/
theorem boxCheck_sound {X : QInterval} {M : ℝ} (h : boxCheck X=true)
    (hM : X.Contains M) : R102Valid M := by
  cases hE : marginBounds X with
  | none => simp [boxCheck,hE] at h
  | some m =>
    have hPos : 0<m.kl.lo ∧ 0<m.lu.lo ∧ 0<m.order.lo ∧ (0<m.zero.lo ∨ 0<m.two.lo) := by
      simpa [boxCheck,hE] using h
    change ((ekLower.box X).bind fun Qk=>(eLUpper.box X).bind fun Ql=>
      ((ea-ec).box X).bind fun Qo=>((eI0-eD0).box X).bind fun Q0=>
        ((eI2-eD2).box X).bind fun Q2=>some ⟨Qk,Ql,Qo,Q0,Q2⟩)=some m at hE
    obtain ⟨Qk,hk,hNext⟩ := Option.bind_eq_some_iff.1 hE
    obtain ⟨Ql,hl,hNext⟩ := Option.bind_eq_some_iff.1 hNext
    obtain ⟨Qo,ho,hNext⟩ := Option.bind_eq_some_iff.1 hNext
    obtain ⟨Q0,h0,hNext⟩ := Option.bind_eq_some_iff.1 hNext
    obtain ⟨Q2,h2,hEnd⟩ := Option.bind_eq_some_iff.1 hNext
    have he := Option.some.inj hEnd
    subst m
    have kv := ScalarExpr.box_sound ekLower hM hk
    have lv := ScalarExpr.box_sound eLUpper hM hl
    have ov := ScalarExpr.box_sound (ea-ec) hM ho
    have v0 := ScalarExpr.box_sound (eI0-eD0) hM h0
    have v2 := ScalarExpr.box_sound (eI2-eD2) hM h2
    rw [real_kLower] at kv
    rw [real_LUpper] at lv
    rw [real_order] at ov
    rw [real_margin0] at v0
    rw [real_margin2] at v2
    have raise {P : QInterval} {y : ℝ} (hP : 0<P.lo) (hy : P.Contains y) : 0<y :=
      (show (0:ℝ)<P.lo by exact_mod_cast hP).trans_le hy.1
    refine ⟨raise hPos.1 kv,raise hPos.2.1 lv,sub_pos.mp (raise hPos.2.2.1 ov),?_⟩
    rcases hPos.2.2.2 with hp|hp
    · exact Or.inl (sub_pos.mp (raise hp v0))
    · exact Or.inr (sub_pos.mp (raise hp v2))

def boxRun (l u : ℚ) : List ℚ→Bool
  | [] => boxCheck ⟨l,u⟩
  | z::zs => boxCheck ⟨l,z⟩ && boxRun z u zs

/-- No gaps between the closed cells, checked through their exact
shared rational endpoints. -/
theorem boxRun_sound (cuts : List ℚ) {l u : ℚ} {M : ℝ}
    (h : boxRun l u cuts=true) (hl : (l:ℝ)≤M) (hu : M≤(u:ℝ)) : R102Valid M := by
  induction cuts generalizing l with
  | nil => exact boxCheck_sound h ⟨hl,hu⟩
  | cons z zs ih =>
    rw [boxRun,Bool.and_eq_true] at h
    by_cases hz : M≤(z:ℝ)
    · exact boxCheck_sound h.1 ⟨hl,hz⟩
    · exact ih h.2 (le_of_not_ge hz)

/- The exact 32 interior endpoints from the pinned source script's
33-cell adaptive dyadic subdivision of [5.55165,5.60390]. The Lean
checker accepts them independently, with no trust in Python. -/
def cut (n : ℕ) : ℚ := (n:ℚ)/10000000000000000000000

def r102InteriorCuts : List ℚ :=
  [cut 55581812500000000000000, cut 55647125000000000000000,
   cut 55663453125000000000000, cut 55667535156250000000000,
   cut 55669576171875000000000, cut 55669831298828125000000,
   cut 55669958862304687500000, cut 55670086425781250000000,
   cut 55670213989257812500000, cut 55670341552734375000000,
   cut 55670596679687500000000, cut 55670851806640625000000,
   cut 55671106933593750000000, cut 55671617187500000000000,
   cut 55672127441406250000000, cut 55672637695312500000000,
   cut 55673658203125000000000, cut 55674678710937500000000,
   cut 55675699218750000000000, cut 55677740234375000000000,
   cut 55679781250000000000000, cut 55683863281250000000000,
   cut 55687945312500000000000, cut 55696109375000000000000,
   cut 55704273437500000000000, cut 55712437500000000000000,
   cut 55728765625000000000000, cut 55745093750000000000000,
   cut 55777750000000000000000, cut 55810406250000000000000,
   cut 55843062500000000000000, cut 55908375000000000000000]

theorem r102_cell_count : r102InteriorCuts.length+1=33 := rfl

end SKCold.R102Threshold
end
#print axioms SKCold.R102Threshold.boxCheck_sound
#print axioms SKCold.R102Threshold.boxRun_sound
