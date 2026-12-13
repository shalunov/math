module

public import Minkowski50.Hermite

@[expose] public section

namespace Inhomogeneous.Cert
open Real

def oddProd : ℕ → ℕ
 | 0 => 1
 | m+1 => (2*m+1)*oddProd m

def energyPower (m : ℕ) : ℕ := 2*m+2
def turn (m : ℕ) : ℕ := m*(m-1)

def ratio {K : Type} [Field K] (p : K) (m : ℕ) (z c : K) : K :=
  4*p^2*(2*(m:K)+1)*z*c

def wave {K : Type} [Field K] (m : ℕ) (X : K) : K :=
  X^(2*m-1)*(X-(turn m:K))

def crossing {K : Type} [Field K] [LT K] [LE K] (p : K) (d m : ℕ) (E z c u : K) : Prop :=
  (turn m:K) < ratio p m z c ∧
  wave m (ratio p m z c) * (p^2*c*((d:K)-u-12*d*z)^2)^2 ≥
    (12*((d:K)-u)*E*(oddProd m:K)^2)^2

def waveOK (d m z cut delta E : ℕ) : Bool :=
  let r := (z:ℚ)/1000
  let a := (cut:ℚ)/H
  let u := (delta:ℚ)/W
  let X := ratio piLo m r a
  decide (0 < z ∧ 0 < cut ∧ 22 ≤ d ∧ d < energyPower m ∧
    12*d*r < (d:ℚ)-u ∧ (turn m:ℚ) < X ∧
    wave m X * (piLo^2*a*((d:ℚ)-u-12*d*r)^2)^2 ≥
      (12*((d:ℚ)-u)*E*(oddProd m:ℚ)^2)^2)

noncomputable def stepZ (z : ℕ) : ℝ := (z:ℝ)/1000

lemma wave_sound {d m z cut delta E : ℕ} {c : ℝ}
    (h : waveOK d m z cut delta E = true) (hc : grad cut ≤ c) :
    0 < stepZ z ∧ 0 < c ∧ 22 ≤ d ∧ d < energyPower m ∧
    12*(d:ℝ)*stepZ z < d-unit delta ∧
    crossing π d m (E:ℝ) (stepZ z) c (unit delta) := by
  simp only [waveOK,decide_eq_true_eq] at h
  obtain ⟨hz,ha,hd,hk,hu,hx,hw⟩ := h
  have hz' : 0 < stepZ z := by unfold stepZ; positivity
  have ha' := grad_pos ha
  have hc' := ha'.trans_le hc
  have hπ := piLo_pos
  have hpi := piLo_lt.le
  have hu' : 12*(d:ℝ)*stepZ z < d-unit delta := by
    have hq := (Rat.cast_lt (K:=ℝ)).mpr hu
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
      stepZ,unit] using hq
  let A := ratio (piLo:ℝ) m (stepZ z) (grad cut)
  have hx' : (turn m:ℝ) < A := by
    have hq := (Rat.cast_lt (K:=ℝ)).mpr hx
    simpa only [A,ratio,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,stepZ,grad] using hq
  have hw' : (12*((d:ℝ)-unit delta)*E*(oddProd m:ℝ)^2)^2 ≤
      wave m A * ((piLo:ℝ)^2*grad cut*((d:ℝ)-unit delta-12*d*stepZ z)^2)^2 := by
    have hq := (Rat.cast_le (K:=ℝ)).mpr hw
    simpa only [A,ratio,wave,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,stepZ,grad,unit] using hq
  have hinc : A ≤ ratio π m (stepZ z) c := by unfold A ratio; gcongr
  refine ⟨hz',hc',hd,hk,hu',hx'.trans_le hinc,hw'.trans ?_⟩
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hx'.le
  have hA' : 0 ≤ A - (turn m:ℝ) := sub_nonneg.mpr hx'.le
  have hx0 := hA.trans hinc
  have hx1 := sub_nonneg.mpr (hx'.le.trans hinc)
  unfold wave
  gcongr

end Inhomogeneous.Cert
