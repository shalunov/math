module
public import SKNativeR102CertificateFormulas
public import SKNativeR102IntervalRounding

@[expose] public section
namespace SKCold.R102Threshold
open QInterval

/-- Reified exact source expressions. Fractional powers in R102 are
written only as integer powers of the same single square root r. -/
inductive ScalarExpr where
  | parameter | circle | number (n : ℕ)
  | plus (x y : ScalarExpr) | minus (x y : ScalarExpr)
  | times (x y : ScalarExpr) | quotient (x y : ScalarExpr)
  | power (x : ScalarExpr) (n : ℕ) | root (x : ScalarExpr)

instance (n : ℕ) : OfNat ScalarExpr n := ⟨.number n⟩
instance : Add ScalarExpr := ⟨.plus⟩
instance : Sub ScalarExpr := ⟨.minus⟩
instance : Mul ScalarExpr := ⟨.times⟩
instance : Div ScalarExpr := ⟨.quotient⟩
instance : Pow ScalarExpr ℕ := ⟨.power⟩

namespace ScalarExpr

noncomputable def real (M : ℝ) : ScalarExpr → ℝ
  | .parameter => M
  | .circle => Real.pi
  | .number n => n
  | .plus p q => real M p+real M q
  | .minus p q => real M p-real M q
  | .times p q => real M p*real M q
  | .quotient p q => real M p/real M q
  | .power p n => (real M p)^n
  | .root p => Real.sqrt (real M p)

def boxPow (P : QInterval) : ℕ→QInterval
  | 0 => QInterval.point 1
  | n+1 => ((boxPow P n).mul P).round

theorem boxPow_sound {P : QInterval} {x : ℝ} (h : P.Contains x) (n : ℕ) :
    (boxPow P n).Contains (x^n) := by
  induction n with
  | zero => simp only [boxPow,pow_zero]; exact ⟨by norm_num [QInterval.point],by norm_num [QInterval.point]⟩
  | succ n ih => simpa only [boxPow,pow_succ] using QInterval.round_sound (QInterval.mul_sound ih h)

def box (X : QInterval) : ScalarExpr → Option QInterval
  | .parameter => some X
  | .circle => some QInterval.piBox
  | .number n => some (QInterval.point n)
  | .plus p q => do
      let P ← box X p
      let Q ← box X q
      pure ((P.add Q).round)
  | .minus p q => do
      let P ← box X p
      let Q ← box X q
      pure ((P.sub Q).round)
  | .times p q => do
      let P ← box X p
      let Q ← box X q
      pure ((P.mul Q).round)
  | .quotient p q => do
      let P ← box X p
      let Q ← box X q
      if 0<Q.lo then pure ((P.mul Q.reciprocal).round) else none
  | .power p n => do
      let P ← box X p
      pure (boxPow P n)
  | .root p => do
      let P ← box X p
      if 0≤P.lo then pure P.sqrt.round else none

/-- Soundness is about every real parameter in the cell, not merely
the midpoint or the rational box endpoints. -/
theorem box_sound (E : ScalarExpr) {X B : QInterval} {M : ℝ}
    (hM : X.Contains M) (hB : box X E=some B) : B.Contains (real M E) := by
  induction E generalizing B with
  | parameter => cases hB; exact hM
  | circle => cases hB; exact QInterval.piBox_sound
  | number n =>
    cases hB
    simpa only [real,Rat.cast_natCast] using QInterval.point_sound (n:ℚ)
  | plus p q hp hq =>
    change ((box X p).bind fun P=>(box X q).bind fun Q=>some ((P.add Q).round))=some B at hB
    obtain ⟨P,hP,hTail⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨Q,hQ,hEnd⟩ := Option.bind_eq_some_iff.1 hTail
    have he := Option.some.inj hEnd
    subst B
    exact QInterval.round_sound (QInterval.add_sound (hp hP) (hq hQ))
  | minus p q hp hq =>
    change ((box X p).bind fun P=>(box X q).bind fun Q=>some ((P.sub Q).round))=some B at hB
    obtain ⟨P,hP,hTail⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨Q,hQ,hEnd⟩ := Option.bind_eq_some_iff.1 hTail
    have he := Option.some.inj hEnd
    subst B
    exact QInterval.round_sound (QInterval.sub_sound (hp hP) (hq hQ))
  | times p q hp hq =>
    change ((box X p).bind fun P=>(box X q).bind fun Q=>some ((P.mul Q).round))=some B at hB
    obtain ⟨P,hP,hTail⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨Q,hQ,hEnd⟩ := Option.bind_eq_some_iff.1 hTail
    have he := Option.some.inj hEnd
    subst B
    exact QInterval.round_sound (QInterval.mul_sound (hp hP) (hq hQ))
  | quotient p q hp hq =>
    change ((box X p).bind fun P=>(box X q).bind fun Q=>
      if 0<Q.lo then some ((P.mul Q.reciprocal).round) else none)=some B at hB
    obtain ⟨P,hP,hTail⟩ := Option.bind_eq_some_iff.1 hB
    obtain ⟨Q,hQ,hab⟩ := Option.bind_eq_some_iff.1 hTail
    by_cases hh : 0<Q.lo
    · rw [if_pos hh,Option.some.injEq] at hab
      subst B
      change (P.mul Q.reciprocal).round.Contains (real M p/real M q)
      rw [div_eq_mul_inv]
      exact QInterval.round_sound (QInterval.mul_sound (hp hP) (QInterval.reciprocal_sound hh (hq hQ)))
    · simp [hh] at hab
  | power p n hp =>
    change ((box X p).bind fun P=>some (boxPow P n))=some B at hB
    obtain ⟨P,hP,hEnd⟩ := Option.bind_eq_some_iff.1 hB
    have he := Option.some.inj hEnd
    subst B
    exact boxPow_sound (hp hP) n
  | root p hp =>
    change ((box X p).bind fun P=>if 0≤P.lo then some P.sqrt.round else none)=some B at hB
    obtain ⟨P,hP,hab⟩ := Option.bind_eq_some_iff.1 hB
    by_cases hh : 0≤P.lo
    · rw [if_pos hh,Option.some.injEq] at hab
      subst B
      exact QInterval.round_sound (QInterval.sqrt_sound hh (hp hP))
    · simp [hh] at hab

end ScalarExpr

def eM : ScalarExpr := .parameter
def ePi : ScalarExpr := .circle
def eg : ScalarExpr := (150069:ScalarExpr)/100000
def eG : ScalarExpr := eg^2
def er : ScalarExpr := .root eM
def eA : ScalarExpr := 4*eG
def eB : ScalarExpr := 512*eG/(15*ePi)
def eC0 : ScalarExpr := 32*eG
def eU : ScalarExpr := (128*eG^2+192*eG)*8/(15*ePi)+768*eG/(35*ePi)
def ekLower : ScalarExpr := eA/er^2+eC0/er^4-eB/er^3-2
def ekUpper : ScalarExpr := eA/er^2+128*eG/(15*ePi*er^3)-2
def eLUpper : ScalarExpr :=
  16*eG/er^2+(eU+2*eA*eB)/er^3-(eB^2+2*eA*eC0)/er^4+
    2*eB*eC0/er^5-eC0^2/er^6-er^2
def ea : ScalarExpr := .root (eLUpper/ekLower)
def eb : ScalarExpr := .root (2*eM)
def ec : ScalarExpr := .root ((2+ekUpper)*eM)
def ed : ScalarExpr := ea+ec
def eB0 : ScalarExpr := ePi*ekLower*eM^2/(2*(ea+eb)*(eb+ec)*(ea+ec))
def eB2 : ScalarExpr := eB0*(ea*eb+ea*ec+eb*ec)
def eJ0 : ScalarExpr := ePi/(32*ec^5*ed^2)+ePi/(16*ec^4*ed^3)+ePi/(16*ec^3*ed^4)
def eJ2 : ScalarExpr := ePi/(32*ec^3*ed^2)+ePi*ea/(16*ec^2*ed^4)
def eI0 : ScalarExpr := eB0+3*ekLower*eM^4*eJ0
def eI2 : ScalarExpr := eB2+3*ekLower*eM^4*eJ2
def eD0 : ScalarExpr := 4*er/3-ePi
def eD2 : ScalarExpr := 4*ePi*eG-32*er^3/15

theorem real_kLower (M : ℝ) : ekLower.real M=kLower M := rfl
theorem real_LUpper (M : ℝ) : eLUpper.real M=LUpper M := rfl
theorem real_order (M : ℝ) : (ea-ec).real M=a M-c M := rfl
theorem real_margin0 (M : ℝ) : (eI0-eD0).real M=I0 M-D0 M := rfl
theorem real_margin2 (M : ℝ) : (eI2-eD2).real M=I2 M-D2 M := rfl

end SKCold.R102Threshold
end
#print axioms SKCold.R102Threshold.ScalarExpr.box_sound
