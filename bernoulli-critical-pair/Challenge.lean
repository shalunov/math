module

public import Mathlib

public section

/-!
# Two strict-tail bounds for weighted Bernoulli sums

Let nonnegative weights sum to one. Let X be their sum after choosing each
weight independently with probability p. If two distinct weights A ≥ B sum to
p, the following theorems give Pr[X > p] ≥ p under two different hypotheses:

* 1/4 ≤ p ≤ 2/7 and a third weight C satisfies A < C < p (with B > 0);
* 1/4 ≤ p < 1 and 2p − 1/2 < B < 1 − 3p, regardless of exterior weights.

The finite probability below is the sum of product masses of the winning
Boolean outcomes. The strict event excludes ties. This does not settle the
full Milojević–Sudakov conjecture (arXiv:2606.30287).
-/

namespace BernoulliCriticalPair

open Finset

/-- Probability of strict exceedance for independent Bernoulli(p) bits. -/
@[expose] noncomputable def strictTail {m : ℕ} (w : Fin m → ℝ) (p : ℝ) : ℝ :=
  ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
    (if p < ∑ i, if x i then w i else 0 then 1 else 0)

/-- A heavier third weight gives the strict bound throughout [1/4, 2/7]. -/
theorem heavy_through_two_sevenths {m : ℕ} (w : Fin m → ℝ) (a b c : Fin m)
    (hab : a ≠ b) (hca' : c ≠ a) (hcb : c ≠ b) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hr : p ≤ 2/7) : p ≤ strictTail w p := by
  sorry

/-- A strict bound in the interior region, with no exterior-weight restriction. -/
theorem critical_pair_region {m : ℕ} (w : Fin m → ℝ) (a b : Fin m)
    (hab : a ≠ b) (hw : ∀ i, 0 ≤ w i) (hba : w b ≤ w a)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b)
    (hp : 1/4 ≤ p) (hp' : p < 1) (lower : 2*p-1/2 < w b) (upper : w b < 1-3*p) :
    p ≤ strictTail w p := by
  sorry

end BernoulliCriticalPair
