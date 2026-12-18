module

public import QuantumLocal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace FiniteOrderHelper.QuantumLocal

/-- Supplies the physical correlation conditions of integrated_taylor_bound
from one Bernoulli KL observation and lower/upper bounds on the free
mismatch probability. Eq. (7) supplies only the separate time integral. -/
theorem correlation_controls {d u D k κ r : ℝ}
    (hd : 0≤d) (hd1 : d≤1) (hu : 0<u) (hu2 : u≤1/2)
    (hD : 0≤D) (hKL : binaryKL d u≤D)
    (hk : 0≤k) (hκ : 0≤κ) (hr : 0≤r)
    (huL : k*r≤u) (huU : u≤κ*r) :
    |1-2*d|≤1 ∧ |1-2*u|≤1 ∧
    |(1-2*d)-(1-2*u)|≤(2+4*Real.sqrt κ)*(Real.sqrt r*Real.sqrt D+D) ∧
    (16*D < k*r → max |1-2*d| |1-2*u| ≤ Real.exp (-k*r)) := by
  refine ⟨abs_le.2 ⟨by linarith,by linarith⟩,abs_le.2 ⟨by linarith,by linarith⟩,?_,?_⟩
  · have h := deviation_of_binaryKL hd hd1 hu (by linarith) hKL
    have he : (1-2*d)-(1-2*u) = -2*(d-u) := by ring
    rw [he,abs_mul,show |(-2:ℝ)|=2 by norm_num]
    have hs := Real.sqrt_le_sqrt huU
    rw [Real.sqrt_mul hκ] at hs
    have h2 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg D)
    have h3 : 0≤Real.sqrt r*Real.sqrt D := by positivity
    have h4 : 0≤Real.sqrt κ*D := by positivity
    nlinarith only [h,h2,h3,h4]
  · intro h
    have hh := interior_of_small_entropy hd hd1 hu hu2 hKL (h.le.trans huL)
    have h1 : |1-2*d|≤1-u := abs_le.2 ⟨by linarith [hh.2],by linarith [hh.1]⟩
    have h2 : |1-2*u|≤1-u := abs_le.2 ⟨by linarith,by linarith⟩
    have h3 := Real.add_one_le_exp (-k*r)
    exact (max_le h1 h2).trans (by linarith only [huL,h3])

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.correlation_controls
