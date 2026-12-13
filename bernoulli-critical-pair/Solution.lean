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

/-!
# A weighted Bernoulli sum exceeds its mean with probability at least `p` (for `p ≤ 1/3`)

Source: https://arxiv.org/abs/2606.30287
Credit: @tox5tox5

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
The conjecture is retained only as a proposition, not assumed or proved here.

A. Milojević and B. Sudakov, "On the Probability a Weighted Bernoulli Sum Exceeds Its Mean"
(arXiv:2606.30287), Conjecture 1: let `m ≥ 1`, let `w = (w₁, …, w_m)` be positive weights with
`∑ wᵢ = 1`, and let `v₁, …, v_m` be i.i.d. Bernoulli(`p`) random variables. If `X = ∑ wᵢ vᵢ`, then
for all `0 ≤ p ≤ 1/3` we have `P[X ≥ E[X]] ≥ p`. (Here `E[X] = p`; the bound is tight for `m = 1`.
The paper shows it fails for every `p ∈ (1/3, 1)` except `p = 1/2`, and proves it for very small
`p`.) This file states Conjecture 1.

Modelling choices:
* The outcome `v ∈ {0,1}^m` is a function `Fin m → Bool`, with probability
  `∏ᵢ (p if vᵢ else 1 - p)`; the probability of the event is the sum of these weights over the
  outcomes with `∑ wᵢ vᵢ ≥ p` (using `E[X] = p` since `∑ wᵢ = 1`).
-/

namespace OMA.S_arxiv_2606_30287

open Classical

/-- `P[⟨w, v⟩ ≥ p]` for `v` with i.i.d. Bernoulli(`p`) coordinates. -/
noncomputable def probAboveMean (m : ℕ) (w : Fin m → ℝ) (p : ℝ) : ℝ :=
  ∑ v : Fin m → Bool,
    (∏ i, if v i then p else 1 - p) *
      (if p ≤ ∑ i, w i * (if v i then 1 else 0) then 1 else 0)

/-- **Milojević–Sudakov, Conjecture 1.** -/
def conjecture : Prop :=
    ∀ (p : ℝ), 0 ≤ p → p ≤ 1 / 3 →
      ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        p ≤ probAboveMean m w p

end OMA.S_arxiv_2606_30287

/-!
Reduction for Milojević and Sudakov's weighted Bernoulli conjecture.
Credit: @Ico-NLE

The bias can be taken to equal the weight of a designated subset. At this
bias the selected weight outside the subset must strictly exceed the omitted
weight inside it. The two remaining steps have respectively two and at least
three coordinates in the designated subset. Four-colour packings, a bound near
1/3, and an upper bound on the weight of all winning partners restrict both steps.
The comparison is strict because it records the event immediately to the right
of a subset sum. The original conjecture counts ties as successes. The file
also proves the strict bound on dimension-dependent right neighbourhoods of
every reciprocal bias 1/n for n ≥ 4. Exponential tilting also gives a
strict inequality event of probability at least the bias when one coordinate
dominates the sum of squares of the remaining weights.
-/

namespace OMA.R_arxiv_2606_30287_R2

open Finset OMA.S_arxiv_2606_30287

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        S.card = 2 →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

set_option maxHeartbeats 2400000 in
open Filter Topology in
theorem strict_of_coordinate {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
    (hvar : (1-p)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*p)^3*(w i)^2) :
    p ≤ ∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if p < (∑ j, w j * (if x j then 1 else 0)) then 1 else 0) := by
  classical
  let atom {m : ℕ} (r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∏ i, if x i then r i else 1-r i
  let E {m : ℕ} (r : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, atom r x * f x
  let z {m : ℕ} (w r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * ((if x i then 1 else 0) - r i)
  have splitE {m : ℕ} (r : Fin (m+1) → ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      E r f = (1-r 0)*E (fun i => r i.succ) (fun x => f (Fin.cons false x)) +
        r 0*E (fun i => r i.succ) (fun x => f (Fin.cons true x)) := by
    unfold E atom
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _
  have Ec {m : ℕ} (r : Fin m → ℝ) (c : ℝ) : E r (fun _ => c) = c := by
    induction m with
    | zero => simp [E, atom, Finset.univ_unique]
    | succ m ih => rw [splitE, ih]; ring
  have Ea {m : ℕ} (r : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
      E r (fun x => f x + g x) = E r f + E r g := by simp [E, mul_add, Finset.sum_add_distrib]
  have Em {m : ℕ} (r : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
      E r (fun x => c*f x) = c*E r f := by
    unfold E
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have zcons {m : ℕ} (w r : Fin (m+1) → ℝ) (v : Bool) (x : Fin m → Bool) :
      z w r (Fin.cons v x) = w 0*((if v then 1 else 0)-r 0) +
        z (fun i => w i.succ) (fun i => r i.succ) x := by simp [z, Fin.sum_univ_succ]
  have moments {m : ℕ} (w r : Fin m → ℝ) :
      E r (z w r) = 0 ∧ E r (fun x => (z w r x)^2) = ∑ i, (w i)^2*r i*(1-r i) := by
    induction m with
    | zero => simp [E, z]
    | succ m ih =>
      let W := fun i : Fin m => w i.succ
      let R := fun i : Fin m => r i.succ
      obtain ⟨mean,var⟩ := ih W R
      have lin (c : ℝ) : E R (fun x => c+z W R x) = c := by rw [Ea, Ec,mean,add_zero]
      have quad (c : ℝ) : E R (fun x => (c+z W R x)^2) = c^2 + ∑ i, (W i)^2*R i*(1-R i) := by
        simp_rw [show ∀ y : ℝ, (c+y)^2 = c^2+(2*c)*y+y^2 by intro; ring]
        rw [Ea, Ea, Ec, Em, mean, var]; ring
      constructor
      · rw [splitE]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => _+z W R x) + r 0*E R (fun x => _+z W R x) = 0
        rw [lin,lin]; ring
      · rw [splitE, Fin.sum_univ_succ]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => (_+z W R x)^2) + r 0*E R (fun x => (_+z W R x)^2) = _
        rw [quad,quad]; dsimp only [R,W]; ring
  let fac (p t : ℝ) := (1-p)*Real.exp (-(p*t)) + p*Real.exp ((1-p)*t)
  have fac_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) : 0 < fac p t := by
    unfold fac
    positivity [show 0 ≤ 1-p by linarith]
  have reflect {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) :
      fac p (-t) ≤ fac p t := by
    let F := fun u : ℝ => p*Real.sinh ((1-p)*u) - (1-p)*Real.sinh (p*u)
    have deriv (u : ℝ) : HasDerivAt F
        (p*(1-p)*(Real.cosh ((1-p)*u)-Real.cosh (p*u))) u := by
      dsimp [F]
      convert (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul (1-p))).const_mul p).sub
        (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul p)).const_mul (1-p)) using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have mono : MonotoneOn F (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u _ => (deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (deriv u).differentiableAt.differentiableWithinAt)
      intro u hu
      have u0 : 0 ≤ u := interior_subset hu
      rw [(deriv u).deriv]
      have cu : Real.cosh (p*u) ≤ Real.cosh ((1-p)*u) := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg (mul_nonneg hp u0), abs_of_nonneg (mul_nonneg (by linarith) u0)]
        exact mul_le_mul_of_nonneg_right (by linarith) u0
      positivity [sub_nonneg.mpr cu, show 0 ≤ 1-p by linarith]
    have res := mono (show 0 ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _)) ht ht
    simp [F, Real.sinh_eq, fac] at res ⊢
    linarith
  let bias (p u : ℝ) := p*Real.exp ((1-p)*u) / fac p u
  have bias_cases {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) (v : Bool) :
      fac p u * (if v then bias p u else 1-bias p u) =
      (if v then p else 1-p) * Real.exp (u*((if v then 1 else 0)-p)) := by
    have nz := (fac_pos hp hp' u).ne'
    cases v <;> simp only [Bool.false_eq_true, if_false, if_true, zero_sub, bias]
    · field_simp [nz]
      unfold fac
      ring
    · field_simp [nz]
  have bias_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
      0 ≤ bias p u ∧ bias p u ≤ 1 := by
    constructor
    · exact div_nonneg (mul_nonneg hp.le (Real.exp_pos _).le) (fac_pos hp hp' u).le
    · apply (div_le_one (fac_pos hp hp' u)).mpr
      unfold fac
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(p*u))).le]
  have bias_alt {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
      bias p u = p/(p + (1-p)*Real.exp (-u)) := by
    have pos : 0 < p + (1-p)*Real.exp (-u) := by
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-u)).le]
    unfold bias
    apply (div_eq_div_iff (fac_pos hp hp' u).ne' pos.ne').mpr
    unfold fac
    rw [show -(p*u) = (1-p)*u + (-u) by ring, Real.exp_add]; ring
  have set_mean {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
      {p d : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ d) (hmax : d < ∑ i, w i*(1-p)) :
      ∃ t : ℝ, 0 ≤ t ∧ ∑ i, w i*(bias p (t*w i)-p) = d := by
    let F (t : ℝ) := ∑ i, w i*(p/(p+(1-p)*Real.exp (-(t*w i)))-p)
    have pos (i : Fin m) (t : ℝ) : 0 < p+(1-p)*Real.exp (-(t*w i)) := by
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(t*w i))).le]
    have cont : Continuous F := by
      unfold F
      fun_prop (disch := intro t; exact (pos _ t).ne')
    have lim : Tendsto F atTop (𝓝 (∑ i, w i*(1-p))) := by
      apply tendsto_finsetSum
      intro i _
      have ex : Tendsto (fun t : ℝ => Real.exp (-(t*w i))) atTop (𝓝 0) := by
        simpa only [mul_comm (w i),Function.comp_def,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (hw i))
      have den := (tendsto_const_nhds (x := p)).add (ex.const_mul (1-p))
      have den' : Tendsto (fun t : ℝ => p+(1-p)*Real.exp (-(t*w i))) atTop (𝓝 p) := by simpa using den
      have ratio := (tendsto_const_nhds (x := p)).div den' hp.ne'
      simpa [hp.ne'] using (ratio.sub_const p).const_mul (w i)
    obtain ⟨b,hb,hFb⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually_const_lt hmax)).exists
    have start : F 0 = 0 := by simp [F]
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hb cont.continuousOn
      (show d ∈ Set.Icc (F 0) (F b) from ⟨by rwa [start],hFb.le⟩)
    exact ⟨t,ht.1,by simpa only [bias_alt hp hp'] using eq⟩
  let M {m : ℕ} (w : Fin m → ℝ) (p t : ℝ) := ∏ i, fac p (t*w i)
  have change_atom {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
      (t : ℝ) (x : Fin m → Bool) :
      M w p t * atom (fun i => bias p (t*w i)) x =
        atom (fun _ => p) x * Real.exp (t*z w (fun _ => p) x) := by
    unfold M atom z
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [bias_cases hp hp']
    ring_nf
  have mgf {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) :
      E (fun _ => p) (fun x => Real.exp (t*z w (fun _ => p) x)) = M w p t := by
    unfold E
    simp_rw [← change_atom w hp hp' t, ← Finset.mul_sum]
    have prob := Ec (fun i => bias p (t*w i)) 1
    simp only [E, mul_one] at prob
    rw [prob, mul_one]
  have mass_nonneg {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      (x : Fin m → Bool) : 0 ≤ atom r x :=
    Finset.prod_nonneg fun i _ => by split <;> linarith [(hr i).1,(hr i).2]
  have E_le {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E r f ≤ E r g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nonneg hr x)
  have middle {m : ℕ} (w r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
      {p d : ℝ} (hp' : p ≤ 1/2) (hd : 0 < d)
      (hv : (1-p)*(∑ i, (w i)^2) ≤ 4*(1-2*p)*d^2) :
      p ≤ (1-p)*E r (fun x => if |z w r x| < d then 1 else 0) := by
    let I := fun x => if |z w r x| < d then (1:ℝ) else 0
    have point (x) : d^2 + (-d^2)*I x ≤ (z w r x)^2 := by
      by_cases h : |z w r x| < d
      · simp [I,h,sq_nonneg]
      · simp only [I,if_neg h,mul_zero,add_zero]
        nlinarith only [sq_abs (z w r x), mul_nonneg
          (show 0 ≤ |z w r x|-d by linarith) (show 0 ≤ |z w r x|+d by positivity)]
    have ch := E_le hr point
    rw [Ea, Ec, Em, (moments w r).2] at ch
    have var : (∑ i, (w i)^2*r i*(1-r i)) ≤ (∑ i, (w i)^2)/4 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_nonneg (sq_nonneg (w i)) (sq_nonneg (r i-1/2))]
    change p ≤ (1-p)*E r I
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    nlinarith only [hv, mul_le_mul_of_nonneg_left (ch.trans var) (show 0 ≤ 1-p by linarith)]
  let strictProb {m : ℕ} (w : Fin m → ℝ) (p : ℝ) : ℝ :=
    E (fun _ => p) (fun x => if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0)
  have strictProb_eq_sum {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
      strictProb w p = ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
        (if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0) := rfl
  have strict_of_dominant_coordinate {m : ℕ} (w : Fin m → ℝ) (a p : ℝ)
      (hp : 0 < p) (hp' : p ≤ 1/3) (ha : 0 < a) (hw : ∀ i, 0 < w i)
      (hs : a + ∑ i, w i = 1)
      (hvar : (1-p)*(∑ i, (w i)^2) ≤ (1-2*p)^3*a^2) :
      p ≤ strictProb (Fin.cons a w) p := by
    unfold strictProb
    let P := fun _ : Fin m => p
    let Y := z w P
    let H := fun x => if p*a < Y x then (1:ℝ) else 0
    let L := fun x => if Y x ≤ -((1-p)*a) then (1:ℝ) else 0
    have p1 : p ≤ 1 := by linarith
    have pe (x : Fin m → Bool) :
        Y x = (∑ i, w i*(if x i then 1 else 0)) - p*(∑ i,w i) := by
      simp only [Y,z,P,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_comm p]
    have split : E (fun _ => p) (fun x => if p < (∑ i, Fin.cons a w i * (if x i then 1 else 0)) then 1 else 0) =
        (1-p)*E P H + p*(1-E P L) := by
      change E (fun _ => p) (fun x => if p < ∑ i, Fin.cons a w i*(if x i then 1 else 0) then 1 else 0) = _
      rw [splitE]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
        if_true, mul_zero, zero_add, mul_one]
      have hi (x : Fin m → Bool) : (p < ∑ i, w i*(if x i then 1 else 0)) ↔ p*a < Y x := by
        rw [pe, show (∑ i,w i) = 1-a by linarith]; constructor <;> intro h <;> linarith
      simp_rw [hi]
      have lo (x : Fin m → Bool) : (if p < a + ∑ i,w i*(if x i then 1 else 0) then (1:ℝ) else 0) =
          1 + (-1)*L x := by
        dsimp only [L]; rw [pe,show (∑ i,w i) = 1-a by linarith]
        split_ifs <;> norm_num <;> linarith
      simp_rw [lo]
      rw [Ea, Ec, Em]
      dsimp only [P,H]; ring
    by_cases heavy : p < a
    · have eq : L = fun _ => 0 := by
        funext x
        have pos : 0 ≤ ∑ i, w i*(if x i then 1 else 0) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by split <;> norm_num)
        simp only [L,pe,show (∑ i,w i) = 1-a by linarith]
        rw [if_neg (by linarith)]
      have h0 : 0 ≤ E P H := by
        rw [← Ec P 0]
        apply E_le (fun i => ⟨hp.le,p1⟩)
        intro x; dsimp only [H]; split <;> norm_num
      rw [split,eq,Ec]
      nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) h0]
    have cap : a/2 < ∑ i, w i * (1-p) := by
      rw [← Finset.sum_mul,show (∑ i,w i) = 1-a by linarith]
      nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1/3-a by linarith),
        mul_nonneg (show 0 ≤ 1/3-p by linarith) (show (0:ℝ) ≤ 2/3 by norm_num), show a ≤ 1/3 by linarith]
    obtain ⟨t,ht,center⟩ := set_mean w hw hp p1 (show 0 ≤ a/2 by positivity) cap
    let r := fun i => bias p (t*w i)
    let d := (1-2*p)*a/2
    let I := fun x => if |z w r x| < d then (1:ℝ) else 0
    let B := Real.exp (t*((1-p)*a))
    have shift (x : Fin m → Bool) : Y x = z w r x + a/2 := by
      dsimp only [Y,z]
      rw [← center, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [P,r]; ring
    have coverage : p ≤ (1-p)*E r I := by
      apply middle w r (fun i => bias_bounds hp p1 _) (by linarith)
        (show 0 < d from div_pos (mul_pos (by linarith) ha) (by norm_num))
      dsimp [d]; nlinarith only [hvar]
    have high (x : Fin m → Bool) : M w p t*(atom r x*I x) ≤ B*(atom P x*H x) := by
      have pos := mass_nonneg (r := P) (fun i => ⟨hp.le,p1⟩) x
      rw [← mul_assoc,change_atom w hp p1]
      by_cases h : |z w r x| < d
      · obtain ⟨l,u⟩ := abs_lt.mp h
        have yl : p*a < Y x := by rw [shift]; dsimp [d] at l; linarith
        have yu : Y x ≤ (1-p)*a := by rw [shift]; dsimp [d] at u; linarith
        simp only [I,H,if_pos h,if_pos yl,mul_one]
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left yu ht)) pos
      · simp only [I,if_neg h,mul_zero]
        apply mul_nonneg (Real.exp_pos _).le (mul_nonneg pos _)
        dsimp only [H]; split <;> norm_num
    have upper : M w p t*E r I ≤ B*E P H := by
      simpa only [E, Finset.mul_sum] using Finset.sum_le_sum (s := univ) (fun x _ => high x)
    have low (x : Fin m → Bool) : B*L x ≤ Real.exp ((-t)*Y x) := by
      by_cases h : Y x ≤ -((1-p)*a)
      · simp only [L,if_pos h,mul_one]
        apply Real.exp_le_exp.mpr
        calc t*((1-p)*a) ≤ t*(-Y x) := mul_le_mul_of_nonneg_left (by linarith) ht
             _ = (-t)*Y x := by ring
      · simpa [L,h] using (Real.exp_pos ((-t)*Y x)).le
    have lower := E_le (r := P) (fun i => ⟨hp.le,p1⟩) low
    rw [Em,mgf w hp p1] at lower
    have refl : M w p (-t) ≤ M w p t := by
      apply Finset.prod_le_prod₀ (fun i _ => (fac_pos hp p1 _).le)
      intro i _
      rw [neg_mul]; exact reflect hp.le (by linarith) (mul_nonneg ht (hw i).le)
    have mm : 0 ≤ M w p t := Finset.prod_nonneg fun i _ => (fac_pos hp p1 _).le
    have cost : p*(B*E P L) ≤ (1-p)*(B*E P H) := by
      nlinarith only [mul_le_mul_of_nonneg_left (lower.trans refl) hp.le,
        mul_le_mul_of_nonneg_left coverage mm,
        mul_le_mul_of_nonneg_left upper (show 0 ≤ 1-p by linarith)]
    have odds : p*E P L ≤ (1-p)*E P H := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (t*((1-p)*a)))
      change B*_ ≤ B*_; linarith only [show B*(p*E P L) = p*(B*E P L) by ring,
        show B*((1-p)*E P H) = (1-p)*(B*E P H) by ring, cost]
    rw [split]; linarith
  have strict_of_coordinate {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
      (hp : 0 < p) (hp' : p ≤ 1/3) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
      (hvar : (1-p)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*p)^3*(w i)^2) :
      p ≤ strictProb w p := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      have shuffle : strictProb w p = strictProb (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
        unfold strictProb E atom
        conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
        conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
        conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
        conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]
      rw [shuffle]
      rw [Fin.sum_univ_succAbove _ i] at hs
      rw [Fin.sum_univ_succAbove _ i] at hvar
      apply strict_of_dominant_coordinate _ _ _ hp hp' (hw i) (fun j => hw _) hs
      simpa only [if_true, Fin.succAbove_ne, if_false, zero_add] using hvar
  simpa only [strictProb_eq_sum] using strict_of_coordinate w i p hp hp' hw hs hvar

lemma product_pushforward {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq B] (f : A → B) (d : A → ℝ) (g : (I → B) → ℝ) :
    ∑ y : I → B, (∏ i, ∑ a, if f a = y i then d a else 0) * g y =
      ∑ x : I → A, (∏ i, d (x i)) * g (f ∘ x) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f ∘ x)]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h
      exact hy (funext (fun i => (h i).symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  · simp

lemma colouring_law {A : Type*} [Fintype A] (f : A → Bool) (d : A → ℝ)
    (p : ℝ) (hf : ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ) :
    probAboveMean m w p =
      ∑ x : Fin m → A, (∏ i, d (x i)) *
        (if p ≤ ∑ i, w i * (if f (x i) then 1 else 0) then 1 else 0) := by
  classical
  unfold probAboveMean
  simpa only [hf, Function.comp_apply] using
    product_pushforward (I := Fin m) f d
      (fun y => if p ≤ ∑ i, w i * (if y i then 1 else 0) then 1 else 0)

theorem test_family {A T : Type*} [Fintype A] [Fintype T] [Nonempty T]
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a) (hd₁ : ∑ a, d a = 1)
    (test : T → A → Bool) (p : ℝ)
    (hbal : ∀ t (b : Bool), (∑ a, if test t a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ)
    (hgood : ∀ x : Fin m → A, (Fintype.card T : ℝ) * p ≤
      ∑ t, (if p ≤ ∑ i, w i * (if test t (x i) then 1 else 0) then (1 : ℝ) else 0)) :
    p ≤ probAboveMean m w p := by
  classical
  have total : (∑ x : Fin m → A, ∏ i, d (x i)) = 1 := by
    rw [← Fintype.prod_sum, hd₁]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hgood x) (Finset.prod_nonneg (s := Finset.univ) (fun i _ => hd (x i)))
  simp_rw [Finset.mul_sum] at h
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at h
  simp_rw [← colouring_law _ _ _ (hbal _) m w] at h
  simpa using (le_of_mul_le_mul_left (by simpa using h) (Nat.cast_pos.mpr (Fintype.card_pos (α := T)) : (0 : ℝ) < Fintype.card T))

lemma balanced_of_true {A : Type*} [Fintype A] (d : A → ℝ) (f : A → Bool)
    (p : ℝ) (hs : ∑ a, d a = 1) (ht : (∑ a, if f a = true then d a else 0) = p) :
    ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p := by
  intro b
  cases b with
  | true => exact ht
  | false =>
    have h : (∑ a, if f a = false then d a else 0) + p = 1 := by
      rw [← ht, ← Finset.sum_add_distrib, ← hs]
      apply Finset.sum_congr rfl
      intro a _
      cases f a <;> simp
    simpa using eq_sub_of_add_eq h

theorem erase_zero {m : ℕ} (i : Fin (m+1)) (w : Fin (m+1) → ℝ) (hi : w i = 0)
    (p : ℝ) : probAboveMean (m+1) w p = probAboveMean m (fun j => w (i.succAbove j)) p := by
  classical
  unfold probAboveMean
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply]
  conv_lhs =>
    enter [2,b,2,x]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hi, zero_mul, zero_add,
      mul_assoc]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum]
  ring

theorem allow_zero (p : ℝ)
    (h : ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    p ≤ probAboveMean m w p := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    by_cases pos : ∀ i, 0 < w i
    · exact h _ w (by omega) pos hsum
    · push Not at pos
      obtain ⟨i, hi⟩ := pos
      have hzero := le_antisymm hi (hw i)
      rw [erase_zero i w hzero]
      apply ih _ (fun j => hw (i.succAbove j))
      simpa only [Fin.sum_univ_succAbove w i, hzero, zero_add] using hsum

theorem reciprocal (n : ℕ) (hn : 0 < n) (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    1 / (n : ℝ) ≤ probAboveMean m w (1 / n) := by
  classical
  let bucket {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

  have bucket_sum {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (s : Finset A) :
      ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
    unfold bucket
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, mul_ite]
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn.ne']
  apply test_family (fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) hd
    (fun t a : Fin n => decide (a = t))
  · intro t
    apply balanced_of_true _ _ _ hd
    simp
  · intro x
    have hs : ∑ t, bucket x w t = 1 := by simpa [hw] using bucket_sum x w univ
    obtain ⟨t, ht⟩ : ∃ t, 1 / (n : ℝ) ≤ bucket x w t := by
      by_contra! contra
      have hlt := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun a _ => contra a)
      linarith
    simp [bucket, mul_ite, hn.ne'] at ht ⊢
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

theorem upper_strip_iff :
    (∀ p : ℝ, 1/4 < p → p ≤ 1/3 →
        ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          p ≤ probAboveMean m w p) ↔ OMA.S_arxiv_2606_30287.conjecture := by
  classical
  let coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

  let outcomeMass {m : ℕ} (r : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, coin r (x i)

  let selected {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * (if x i then 1 else 0)

  let remaining {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) : ℝ :=
    if x i then 0 else w i

  have disjoint_sample (p r : ℝ) (he : (1-r)*p = r) (m : ℕ) (w : Fin m → ℝ) :
      probAboveMean m w r =
        ∑ x : Fin m → Bool, outcomeMass r x * ∑ y : Fin m → Bool, outcomeMass p y *
          (if r ≤ selected (remaining w x) y then 1 else 0) := by
    classical
    let d (a : Bool × Bool) := coin r a.1 * coin p a.2
    let f (a : Bool × Bool) := !a.1 && a.2
    have hd : ∑ a, d a = 1 := by
      simp [Fintype.sum_prod_type, d, coin]
      ring
    rw [colouring_law f d r (balanced_of_true d f r hd (by
      simpa [Fintype.sum_prod_type, f, d, coin] using he)) m w]
    let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (∏ i, coin r (x i) * coin p (y i)) *
      (if r ≤ ∑ i, w i * (if (!x i && y i) then 1 else 0) then 1 else 0) = _
    rw [Finset.prod_mul_distrib, mul_assoc]
    have h : (∑ i, w i * (if (!x i && y i) then 1 else 0)) = selected (remaining w x) y := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> simp [remaining, h]
    rw [h]

  have lift_remainder {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
      (good : ∀ x : Fin m → Bool, let v := remaining w x
        let s := ∑ i, v i
        0 < s → p ≤ probAboveMean m (fun i => v i / s) p) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    classical
    let r := p / (1+p)
    have hd : 0 < 1+p := by linarith
    have hr : 0 < r := div_pos hp hd
    have hr₁ : r < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let P := probAboveMean m w r
    let second (x : Fin m → Bool) := ∑ y : Fin m → Bool, outcomeMass p y *
      (if r ≤ selected (remaining w x) y then (1 : ℝ) else 0)
    have nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Fin m → Bool) : 0 ≤ outcomeMass a x :=
      Finset.prod_nonneg (fun i _ => by unfold coin; split <;> linarith)
    have bound (x : Fin m → Bool) : (if r ≤ selected w x then 0 else p) ≤ second x := by
      split_ifs with hx
      · apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (nonneg hp.le hp₁ y) (by split <;> norm_num)
      · let v := remaining w x
        let s := ∑ i, v i
        have hs : s + selected w x = 1 := by
          dsimp only [s, selected]
          refine Eq.trans ?_ hw
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          cases h : x i <;> simp [v, remaining, h]
        have hs₀ : 0 < s := by linarith
        apply (good x hs₀).trans
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (nonneg hp.le hp₁ y)
        have hy : selected (fun i => v i / s) y = selected v y / s := by
          unfold selected
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
        change (if p ≤ selected (fun i => v i / s) y then (1 : ℝ) else 0) ≤
          (if r ≤ selected v y then 1 else 0)
        rw [hy]
        by_cases h : p ≤ selected v y / s
        · have h₁ := (le_div_iff₀ hs₀).mp h
          have h₂ := mul_le_mul_of_nonneg_left (show 1-r ≤ s by linarith) hp.le
          have : r ≤ selected v y := by linarith
          simp [h, this]
        · simp only [if_neg h]
          split <;> norm_num
    have mass_one : (∑ x : Fin m → Bool, outcomeMass r x) = 1 := by
      unfold outcomeMass
      rw [← Fintype.prod_sum (fun (_ : Fin m) b => coin r b)]
      simp [coin]
    have split_mass : ∑ x : Fin m → Bool, outcomeMass r x *
        (if r ≤ selected w x then 0 else p) = p * (1-P) := by
      rw [← mass_one]
      dsimp only [P, probAboveMean]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change outcomeMass r x * (if r ≤ selected w x then 0 else p) =
        p * (outcomeMass r x - outcomeMass r x * if r ≤ selected w x then 1 else 0)
      split <;> ring
    have h : p * (1-P) ≤ P := by
      rw [← split_mass]
      change _ ≤ probAboveMean m w r
      rw [disjoint_sample p r he]
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg hr.le hr₁.le x))
    apply (div_le_iff₀ hd).mpr
    change p ≤ P * (1+p)
    linarith

  have lift_nonnegative {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ probAboveMean m w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    apply lift_remainder hp hp₁ m w hsum
    intro x
    dsimp only
    intro hs
    apply good
    · intro i
      apply div_nonneg _ hs.le
      unfold remaining
      split <;> simp [hw i]
    · rw [← Finset.sum_div, div_self hs.ne']
  constructor
  · intro strip p hp hp₃ m w hm hw hsum
    rcases eq_or_lt_of_le hp with he | hp
    · subst p
      unfold probAboveMean
      apply Finset.sum_nonneg
      intro v _
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => by split <;> norm_num))
        (by split <;> norm_num)
    have hrec : 3 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
    let n := ⌊1/p-3⌋₊
    let a := 1/p-(n : ℝ)
    have ha : 3 ≤ a := by
      have h : (n : ℝ) ≤ 1/p-3 := Nat.floor_le (by linarith)
      dsimp [a]; linarith
    have ha' : a < 4 := by
      have h : 1/p-3 < (n : ℝ)+1 := Nat.lt_floor_add_one _
      dsimp [a]; linarith
    have ha₀ : 0 < a := by linarith
    have iter (j : ℕ) : ∀ (m : ℕ) (u : Fin m → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
        1/(a+j) ≤ probAboveMean m u (1/(a+j)) := by
      induction j with
      | zero =>
        simpa only [Nat.cast_zero, add_zero] using
          allow_zero (1/a) (strip (1/a) ((div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) ha₀).mpr (by linarith))
            ((one_div_le_one_div_of_le (by norm_num) ha)))
      | succ j ih =>
        intro m u hu hs
        have hd : 0 < a+j := by positivity
        have h₁ : 1/(a+(j:ℝ)) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg j (α := ℝ)])
        have hh := lift_nonnegative (one_div_pos.mpr hd) h₁ ih m u hu hs
        have eq : (1/(a+(j:ℝ)))/(1+1/(a+j)) = 1/(a+(j+1)) := by
          field_simp
          ring
        simpa only [Nat.cast_succ, eq] using hh
    have he : 1/(a+(n:ℝ)) = p := by simp [a]
    simpa only [he] using iter n m w (fun i => (hw i).le) hsum
  · intro full p hp
    exact full p (by linarith)

/-- If an increasing event has probability at least p under bias p, it has probability
at least q under any larger bias q below one. -/
theorem increasing_event_bound {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * (if f x then (1:ℝ) else 0))) :
    q ≤ (∑ x : Fin m → Bool, (∏ i, if x i then q else 1-q) * (if f x then (1:ℝ) else 0)) := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have event_bounds {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (f : (Fin m → Bool) → Bool) : eventProb p f ∈ Set.Icc 0 1 := by
    constructor
    · rw [← average_const (m := m) p 0]
      exact average_mono hp hp' fun x => by split <;> norm_num
    · rw [← average_const (m := m) p 1]
      exact average_mono hp hp' fun x => by split <;> norm_num

  let boost (c x : ℝ) := (1+c)*x/(1+c*x)

  have boost_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
      boost c a ≤ boost c b := by
    have hb := ha.trans hab
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1+c by linarith) (sub_nonneg.mpr hab)]

  have boost_mix {p q c a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : p ≤ q)
      (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      boost c ((1-p)*a+p*b) ≤ (1-q)*boost c a+q*boost c b := by
    let x := (1-p)*a+p*b
    have hb₀ := ha.trans hab
    have hx : 0 ≤ x := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') ha) (mul_nonneg hp hb₀)
    have hqp := sub_nonneg.mpr hq
    have hqb := hp.trans hq
    have hp1 := sub_nonneg.mpr hp'
    have hb1 := sub_nonneg.mpr hb
    have hcross : 0 ≤ q*(1+c*x)-p*(1+c*b) := by
      calc 0 ≤ (q-p)*(1-b) + c*q*(1-p)*a := by positivity
           _ = q*(1+c*x)-p*(1+c*b) := by dsimp [x]; linear_combination -b*hrel
    have da : 0 < 1+c*a := by positivity
    have db : 0 < 1+c*b := by positivity
    have dx : 0 < 1+c*x := by positivity
    apply sub_nonneg.mp
    change 0 ≤ (1-q)*boost c a+q*boost c b-boost c x
    calc 0 ≤ (1+c)*(b-a)*(q*(1+c*x)-p*(1+c*b))/((1+c*a)*(1+c*b)*(1+c*x)) := by positivity
         _ = _ := by
           unfold boost
           field_simp
           dsimp [x]
           ring

  have bias_comparison {p q c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
      (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (m : ℕ) (f : (Fin m → Bool) → Bool)
      (hf : Monotone f) : boost c (eventProb p f) ≤ eventProb q f := by
    induction m with
    | zero =>
      have h0 (r : ℝ) : eventProb r f = (if f default then 1 else 0) := by
        calc eventProb r f = average r (fun _ : Fin 0 → Bool => if f default then 1 else 0) := by
               unfold eventProb
               congr 1
               funext x
               rw [Subsingleton.elim x (default : Fin 0 → Bool)]
             _ = _ := average_const _ _
      simp only [h0]
      cases f default <;> simp [boost, (show (1+c) ≠ 0 by positivity)]
    | succ m ih =>
      let f₀ (x : Fin m → Bool) := f (Fin.cons false x)
      let f₁ (x : Fin m → Bool) := f (Fin.cons true x)
      have hcons {b b' : Bool} {x x' : Fin m → Bool} (h₁ : b ≤ b') (h₂ : x ≤ x') :
          Fin.cons (α := fun _ : Fin (m+1) => Bool) b x ≤ Fin.cons b' x' :=
        (Fin.consOrderIso (fun _ : Fin (m+1) => Bool)).monotone (show (b,x) ≤ (b',x') from ⟨h₁,h₂⟩)
      have h₀ := ih f₀ (fun _ _ h => hf (hcons le_rfl h))
      have h₁ := ih f₁ (fun _ _ h => hf (hcons le_rfl h))
      have hab : eventProb p f₀ ≤ eventProb p f₁ := by
        apply average_mono hp (hpq.trans hq)
        intro x
        have h : f₀ x ≤ f₁ x := hf (hcons (by decide : false ≤ true) (le_refl x))
        cases h0 : f₀ x <;> cases h1 : f₁ x <;> simp_all
        exact False.elim ((by decide : ¬true ≤ false) h)
      have hsplit (r : ℝ) : eventProb r f = (1-r)*eventProb r f₀ + r*eventProb r f₁ :=
        split_average r _
      rw [hsplit, hsplit]
      apply (boost_mix hp (hpq.trans hq) hpq hc hrel (event_bounds hp (hpq.trans hq) f₀).1
        hab (event_bounds hp (hpq.trans hq) f₁).2).trans
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left h₁ (hp.trans hpq))

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := by
    let c := (q-p)/(p*(1-q))
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hpq) (by positivity)
    have hrel : q-p = c*p*(1-q) := by dsimp [c]; field_simp [sub_ne_zero.mpr hq.ne']
    have hfix : boost c p = q := by
      unfold boost
      apply (div_eq_iff (by positivity : 1+c*p ≠ 0)).mpr
      linarith
    exact hfix.ge.trans ((boost_mono hc hp.le h).trans (bias_comparison hp.le hpq hq.le hc hrel m f hf))
  exact propagate hp hpq hq f hf h

/-- In each fixed dimension, all normalized nonnegative weight vectors satisfy the
strict-tail inequality on a common right neighbourhood of every reciprocal 1/n, n ≥ 4. -/
theorem reciprocal_right_band {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1/n ≤ p → p ≤ 1/n+ε →
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0)) := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have avg_add {m : ℕ} (p : ℝ) (f g : (Fin m → Bool) → ℝ) :
      average p (fun x => f x + g x) = average p f + average p g := by
    simp [average, mul_add, Finset.sum_add_distrib]

  have avg_scale {m : ℕ} (p a : ℝ) (f : (Fin m → Bool) → ℝ) :
      average p (fun x => a * f x) = a * average p f := by
    unfold average
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)

  let strictTail {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u < load w x then 1 else 0)

  have strictTail_split {m : ℕ} (p a : ℝ) (w : Fin m → ℝ) (u : ℝ) :
      strictTail p (Fin.cons a w) u = (1-p)*strictTail p w u + p*strictTail p w (u-a) := by
    have e (v : ℝ) : u < a+v ↔ u-a < v := by constructor <;> intro h <;> linarith
    unfold strictTail
    rw [split_average]
    simp only [load, Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, Bool.false_eq_true,
      if_false, if_true, zero_add, e]

  have fair_two_cuts (m : ℕ) (w : Fin m → ℝ) (u v : ℝ)
      (h : u+v < ∑ i, w i) :
      1 ≤ strictTail (1/2) w u + strictTail (1/2) w v := by
    induction m generalizing u v with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
      simp [strictTail, average, load]
      split_ifs <;> norm_num at *
      linarith
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      rw [Fin.sum_univ_succ] at h
      have A := ih z (u-w 0) v (by dsimp [z]; linarith)
      have B := ih z u (v-w 0) (by dsimp [z]; linarith)
      rw [E, strictTail_split, strictTail_split]
      linarith

  have fair_half_cut {m : ℕ} (w : Fin m → ℝ) (u : ℝ) (h : 2*u < ∑ i, w i) :
      1/2 ≤ strictTail (1/2) w u := by
    linarith [fair_two_cuts m w u u (by linarith)]

  have strictTail_nonneg {m : ℕ} (w : Fin m → ℝ) (u p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
      0 ≤ strictTail p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hq fun x => by split <;> norm_num

  have fair_half_tie (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (u : ℝ) (hu : 0 < u) (ht : ∑ i, w i = 2*u) : 1/4 ≤ strictTail (1/2) w u := by
    induction m with
    | zero => simp at ht; linarith
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      rw [Fin.sum_univ_succ] at ht
      rw [E, strictTail_split]
      by_cases h0 : 0 < w 0
      · have H := fair_half_cut z (u-w 0) (by dsimp [z]; linarith)
        linarith [strictTail_nonneg z u (1/2) (by norm_num) (by norm_num)]
      · have eq := le_antisymm (le_of_not_gt h0) (hw 0)
        rw [eq, sub_zero]
        have H := ih z (fun j => hw j.succ) (by dsimp [z]; linarith)
        linarith

  let masked {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) :=
    if x i then w i else 0

  have strict_thinning (r p : ℝ) (m : ℕ) (w : Fin m → ℝ) (u : ℝ) :
      strictTail (r*p) w u = average r (fun x => strictTail p (masked w x) u) := by
    induction m generalizing u with
    | zero => simp [strictTail, average, load]
    | succ m ih =>
      let z (i : Fin m) := w i.succ
      have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      have M (b : Bool) (x : Fin m → Bool) : masked w (Fin.cons b x) =
          Fin.cons (if b then w 0 else 0) (masked z x) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [masked, z]
      conv_lhs => rw [E, strictTail_split]
      conv_rhs => rw [split_average]
      simp only [M, strictTail_split, Bool.false_eq_true, if_false, if_true, sub_zero, avg_add, avg_scale]
      rw [ih z u, ih z (u-w 0)]
      ring

  have average_flip {m : ℕ} (r : ℝ) (f : (Fin m → Bool) → ℝ) :
      average r (fun x => f (fun i => !(x i))) = average (1-r) f := by
    classical
    let e := (Equiv.refl (Fin m)).arrowCongr Equiv.boolNot
    have E (x : Fin m → Bool) : e x = fun i => !(x i) := rfl
    let mass (x : Fin m → Bool) := ∏ i, if x i then 1-r else 1-(1-r)
    have weight (x : Fin m → Bool) : (∏ i, if x i then r else 1-r) = mass (e x) := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : x i <;> simp [E, h]
    unfold average
    simpa only [weight, E, mass] using (e.sum_comp (fun x => mass x * f x))

  have fair_flip {m : ℕ} (f : (Fin m → Bool) → ℝ) :
      average (1/2) (fun x => f (fun i => !(x i))) = average (1/2) f := by
    convert average_flip (1/2) f using 1
    norm_num

  have strict_one_quarter {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (ht : ∑ i, w i = 1) :
      1/4 ≤ eventProb (1/4) (fun x => decide ((1/4:ℝ) < ∑ i, if x i then w i else 0)) := by
    simp only [eventProb, decide_eq_true_eq]
    change 1/4 ≤ strictTail (1/4) w (1/4)
    rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, strict_thinning]
    norm_num1
    let F (x : Fin m → Bool) := strictTail (1/2) (masked w x) (1/4)
    have point (x : Fin m → Bool) : 1/2 ≤ F x + F (fun i => !(x i)) := by
      let y (i : Fin m) := !(x i)
      have total : (∑ i, masked w x i) + (∑ i, masked w y i) = 1 := by
        rw [← ht, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases h : x i <;> simp [masked, y, h]
      have pos (v : Fin m → Bool) (i : Fin m) : 0 ≤ masked w v i := by
        unfold masked
        split <;> simp [hw]
      change 1/2 ≤ strictTail (1/2) (masked w x) (1/4) + strictTail (1/2) (masked w y) (1/4)
      rcases lt_trichotomy (∑ i, masked w x i) (1/2) with small | same | big
      · linarith [fair_half_cut (masked w y) (1/4) (by linarith),
          strictTail_nonneg (masked w x) (1/4) (1/2) (by norm_num) (by norm_num)]
      · linarith [fair_half_tie m (masked w x) (pos x) (1/4) (by norm_num) (by linarith),
          fair_half_tie m (masked w y) (pos y) (1/4) (by norm_num) (by linarith)]
      · linarith [fair_half_cut (masked w x) (1/4) (by linarith),
          strictTail_nonneg (masked w y) (1/4) (1/2) (by norm_num) (by norm_num)]
    have avg := average_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) point
    rw [average_const, avg_add, fair_flip F] at avg
    change 1/4 ≤ average (1/2) F
    linarith

  have strict_lift {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ strictTail p w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
      p/(1+p) ≤ strictTail (p/(1+p)) w (p/(1+p)) := by
    let r := p/(1+p)
    have D : 0 < 1+p := by linarith
    have R : 0 < r := div_pos hp D
    have R' : r < 1 := (div_lt_one D).mpr (by linarith)
    have coeff : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let rest (x : Fin m → Bool) := masked w (fun i => !(x i))
    let P := strictTail r w r
    let F (x : Fin m → Bool) : ℝ := if r < load w x then 1 else 0
    have point (x : Fin m → Bool) :
        p + (-p)*F x ≤ strictTail p (rest x) r := by
      by_cases hit : r < load w x
      · simpa [F, hit] using strictTail_nonneg (rest x) r p hp.le hp'
      let s := ∑ i, rest x i
      have total : s+load w x = 1 := by
        unfold s load
        rw [← ht, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases b : x i <;> simp [rest, masked, b]
      have S : 0 < s := by linarith
      have nonneg (i) : 0 ≤ rest x i := by
        cases b : x i <;> simp [rest, masked, b, hw]
      have H := good m (fun i => rest x i / s) (fun i => div_nonneg (nonneg i) S.le)
        (by rw [← Finset.sum_div]; exact div_self (ne_of_gt S))
      simp only [F, if_neg hit, mul_zero, add_zero]
      apply H.trans
      apply average_mono hp.le hp'
      intro y
      have scale : load (fun i => rest x i / s) y = load (rest x) y / s := by
        unfold load
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        cases y i <;> simp
      have inc (h : p < load (fun i => rest x i / s) y) : r < load (rest x) y := by
        rw [scale, lt_div_iff₀ S] at h
        have bound := mul_le_mul_of_nonneg_right (show 1-r ≤ s by linarith) hp.le
        linarith
      by_cases h : p < load (fun i => rest x i / s) y
      · simp only [h, inc h, if_true, le_refl]
      · simp only [if_neg h]; split <;> norm_num
    have lower := average_mono R.le R'.le point
    rw [avg_add, average_const, avg_scale] at lower
    have second : average r (fun x => strictTail p (rest x) r) = P := by
      calc _ = average (1-r) (fun x => strictTail p (masked w x) r) :=
             average_flip r (fun x => strictTail p (masked w x) r)
           _ = strictTail ((1-r)*p) w r := (strict_thinning _ _ _ _ _).symm
           _ = _ := by rw [coeff]
    rw [second] at lower
    change p + (-p)*P ≤ P at lower
    change p/(1+p) ≤ P
    apply (div_le_iff₀ D).mpr
    linarith

  have strict_reciprocal {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (w : Fin m → ℝ)
      (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
      1/(n:ℝ) ≤ eventProb (1/n) (fun x => decide (1/(n:ℝ) < ∑ i, if x i then w i else 0)) := by
    have aux (k : ℕ) (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
        1/(4+(k:ℝ)) ≤ strictTail (1/(4+k)) w (1/(4+k)) := by
      induction k generalizing m with
      | zero =>
        have Q := strict_one_quarter w hw ht
        simpa only [Nat.cast_zero, add_zero, eventProb, decide_eq_true_eq, strictTail, load] using Q
      | succ k ih =>
        have K : (0:ℝ) < 4+k := by positivity
        have H := strict_lift (p := 1/(4+(k:ℝ))) (by positivity) (by rw [div_le_one K]; linarith [Nat.cast_nonneg (α := ℝ) k])
          ih m w hw ht
        have e : (1/(4+(k:ℝ)))/(1+1/(4+k)) = 1/(4+(k+1)) := by field_simp; ring
        simpa only [Nat.cast_succ, e] using H
    obtain ⟨k,hk⟩ : ∃ k, n=4+k := ⟨n-4, by omega⟩
    subst n
    simp only [Nat.cast_add, Nat.cast_ofNat, eventProb, decide_eq_true_eq]
    exact aux k m w hw ht

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h
  have right_band_of_strict (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
      (good : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        r ≤ eventProb r (fun x => decide (r < ∑ i, if x i then w i else 0))) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℝ), r ≤ p → p ≤ r+ε →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
    classical
    let K : Set (Fin m → ℝ) := Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}
    have compact : IsCompact K := isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    let C (f : (Fin m → Bool) → Bool) : Set (ℝ × (Fin m → ℝ)) :=
      {z | ∀ x, f x = true → z.1 < load z.2 x}
    have Copen (f : (Fin m → Bool) → Bool) : IsOpen (C f) := by
      have eq : C f = ⋂ x : {x // f x = true}, {z : ℝ × (Fin m → ℝ) | z.1 < load z.2 x.val} := by
        ext z
        simp [C]
      rw [eq]
      apply isOpen_iInter_of_finite
      intro x
      apply isOpen_lt continuous_fst
      unfold load
      apply continuous_finsetSum
      intro i _
      cases x.val i <;> simp <;> fun_prop
    let methods := {f : (Fin m → Bool) → Bool // Monotone f ∧ r ≤ eventProb r f}
    let U := ⋃ f : methods, C f.val
    have subset : ({r} : Set ℝ) ×ˢ K ⊆ U := by
      intro z hz
      obtain ⟨rfl, hz⟩ : z.1 = r ∧ z.2 ∈ K := hz
      let f (x : Fin m → Bool) := decide (z.1 < load z.2 x)
      have mono : Monotone f := by
        intro x y h
        by_cases h' : z.1 < load z.2 x
        · simp [f, h', h'.trans_le (load_monotone z.2 hz.1.1 h)]
        · simp [f, h']
      apply Set.mem_iUnion.mpr
      refine ⟨⟨f,mono,good z.2 hz.1.1 hz.2⟩,?_⟩
      intro x hx
      exact of_decide_eq_true hx
    obtain ⟨v, W, Vo, _, rv, KW, rect⟩ := generalized_tube_lemma isCompact_singleton compact
      (isOpen_iUnion fun f : methods => Copen f.val) subset
    obtain ⟨d, dpos, ball⟩ := Metric.isOpen_iff.mp Vo r (rv (Set.mem_singleton r))
    refine ⟨min (d/2) ((1-r)/2), lt_min (by positivity) (by linarith), ?_⟩
    intro p rp pp w hw ht
    have pd : p-r < d := by linarith [min_le_left (d/2) ((1-r)/2)]
    have p1 : p < 1 := by linarith [min_le_right (d/2) ((1-r)/2)]
    have pv : p ∈ v := ball (by simpa only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr rp)] using pd)
    have wk : w ∈ K := ⟨⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans_eq ht⟩,ht⟩
    obtain ⟨f, member⟩ := Set.mem_iUnion.mp (rect (show (p,w) ∈ v ×ˢ W from ⟨pv,KW wk⟩))
    have lower := propagate hr rp p1 f.val f.property.1 f.property.2
    apply lower.trans
    apply average_mono (hr.le.trans rp) p1.le
    intro x
    by_cases h : f.val x = true
    · have e : p < ∑ i, if x i then w i else 0 := member x h
      simp only [decide_eq_true_eq, if_pos e, if_pos h, le_refl]
    · simp only [decide_eq_true_eq, if_neg h]
      split_ifs <;> norm_num

  have reciprocal_right_band {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1/n ≤ p → p ≤ 1/n+ε →
        ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
    have N : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact right_band_of_strict m (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
      (strict_reciprocal hn m)
  obtain ⟨ε,hε,H⟩ := reciprocal_right_band hn m
  refine ⟨ε,hε,?_⟩
  intro p hp hp' w hw ht
  simpa only [eventProb, average, decide_eq_true_eq] using H p hp hp' w hw ht

theorem forced_colour {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ)
    (hp : 1/4 ≤ p) (hp' : p < 1)
    (h : ∀ x : Fin m → Fin 4, ∃ c : Fin 4, p ≤ ∑ i, if x i = c then w i else 0) :
    p ≤ probAboveMean m w p := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)
  classical
  let f (v : Fin m → Bool) := decide (p ≤ load w v)
  have hf : Monotone f := by
    intro x y hxy
    by_cases hwin : p ≤ load w x
    · simp [f, hwin, hwin.trans (load_monotone w hw hxy)]
    · simp [f, hwin]
  have scalePos : 0 < (1/4 : ℝ)/p := by apply div_pos (by norm_num) (by linarith)
  let z (i : Fin m) := ((1/4 : ℝ)/p)*w i
  have scale (v : Fin m → Bool) :
      (1/4 : ℝ) ≤ ∑ i, z i * (if v i then 1 else 0) ↔ p ≤ load w v := by
    have eq : (∑ i, z i * (if v i then 1 else 0)) = ((1/4 : ℝ)/p)*load w v := by
      unfold load
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases v i <;> simp [z]
    rw [eq, ← mul_le_mul_iff_right₀ scalePos]
    field_simp [show p ≠ 0 by linarith]
  have base : (1/4 : ℝ) ≤ probAboveMean m z (1/4) := by
    have hd : (∑ _ : Fin 4, (1/4 : ℝ)) = 1 := by norm_num
    apply test_family (fun _ : Fin 4 => (1/4 : ℝ)) (fun _ => by norm_num) hd
      (fun t a : Fin 4 => decide (a = t))
    · intro t
      apply balanced_of_true _ _ _ hd
      simp
    · intro x
      obtain ⟨t, ht⟩ := h x
      have won : (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = t) then 1 else 0) :=
        (scale _).mpr (by simpa [load] using ht)
      have term := Finset.single_le_sum (f := fun c : Fin 4 =>
        if (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = c) then 1 else 0) then (1:ℝ) else 0)
        (fun c _ => by split <;> norm_num) (Finset.mem_univ t)
      rw [if_pos won] at term
      rw [show (Fintype.card (Fin 4) : ℝ)*(1/4) = 1 by norm_num]
      exact term
  have eql : probAboveMean m z (1/4) = eventProb (1/4) f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    simp only [scale, f, decide_eq_true_eq]
  have eqp : probAboveMean m w p = eventProb p f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    have hs : (∑ i, w i * (if v i then 1 else 0)) = load w v := by simp [load, mul_ite]
    rw [hs]
    by_cases hc : p ≤ load w v <;> simp [f, hc]
  rw [eqp]
  exact propagate (by norm_num) hp hp' f hf (base.trans_eq eql)

theorem four_class_reduction :
    (∀ (p : ℝ), 1/4 < p → p < 1/3 →
      ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p) →
          p ≤ probAboveMean m w p) ↔ OMA.S_arxiv_2606_30287.conjecture := by
  constructor
  · intro packed
    apply upper_strip_iff.mp
    intro p hp hthird m w hm hw hsum
    rcases hthird.eq_or_lt with h | h
    · subst p
      simpa using reciprocal 3 (by decide) m w hsum
    by_cases small : ∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p
    · exact packed p hp h m w hm hw hsum small
    · push Not at small
      exact forced_colour w (fun i => (hw i).le) p hp.le (by linarith) small
  · intro full p hp hp' m w hm hw hsum _
    exact full p (by linarith) hp'.le m w hm hw hsum

theorem of_large_weight {m : ℕ} (w : Fin m → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (a : Fin m) (ha : p ≤ w a) : p ≤ probAboveMean m w p := by
  classical
  let d (i : Fin m) (b : Bool) : ℝ := if b then p else if i = a then 0 else 1-p
  have marg : (∑ v : Fin m → Bool, ∏ i, d i (v i)) = p := by
    rw [← Fintype.prod_sum]
    calc ∏ i, ∑ b, d i b = ∏ i : Fin m, (if i = a then p else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : i = a <;> simp [d, h]
         _ = p := by simp
  apply marg.ge.trans
  unfold probAboveMean
  apply Finset.sum_le_sum
  intro v _
  by_cases hva : v a = true
  · have hsum : p ≤ ∑ i, w i * (if v i then 1 else 0) := ha.trans (by
      have hh := Finset.single_le_sum (f := fun i => w i * (if v i then 1 else 0))
        (fun i _ => mul_nonneg (hw i) (by split <;> norm_num)) (Finset.mem_univ a)
      simpa [hva] using hh)
    rw [if_pos hsum, mul_one]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = a
    · subst i
      simp [d, hva]
    · simp [d, h]
  · have h0 : d a (v a) = 0 := by simp [d, hva]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) h0]
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i _
      split <;> linarith
    · split <;> norm_num

lemma disjoint_winners {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∑ i, w i = 1) (light : ∀ i, w i < p) :
    ∃ S : Finset (Fin m), p ≤ ∑ i ∈ S, w i ∧ p ≤ ∑ i ∈ Sᶜ, w i := by
  classical
  let wins : Finset (Finset (Fin m)) := univ.filter (fun S => p ≤ ∑ i ∈ S, w i)
  have U : univ ∈ wins := mem_filter.mpr ⟨mem_univ _, by rw [hw]; linarith⟩
  obtain ⟨S, Sw, least⟩ := exists_min_image wins Finset.card ⟨_,U⟩
  have hS := (mem_filter.mp Sw).2
  have hne : S.Nonempty := by
    by_contra! e
    simp [e] at hS
    linarith
  obtain ⟨i,hi⟩ := hne
  have small : (∑ j ∈ S.erase i, w j) < p := by
    by_contra! h
    have bound := least _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_lt_of_ge bound) (card_erase_lt_of_mem hi)
  have add := Finset.add_sum_erase S w hi
  have comp := Finset.sum_add_sum_compl S w
  exact ⟨S, hS, by linarith [light i]⟩

theorem near_one_third {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hband : 3*p ≤ ((3:ℝ)^m+1)*p^m) : p ≤ probAboveMean m w p := by
  classical
  let bucket {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

  have bucket_sum {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (s : Finset A) :
      ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
    unfold bucket
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, mul_ite]

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0
  by_cases heavy : ∃ i, p ≤ w i
  · obtain ⟨i,hi⟩ := heavy
    exact of_large_weight w p hp.le (by linarith) hw i hi
  push Not at heavy
  obtain ⟨S, hs, hcompl⟩ := disjoint_winners w hp hp' ht heavy
  let W (x : Fin m → Fin 3) (c : Fin 3) : ℝ := if p ≤ bucket x w c then 1 else 0
  have cover (x : Fin m → Fin 3) : 1 ≤ ∑ c, W x c := by
    have sum : ∑ c, bucket x w c = 1 := by simpa [ht] using bucket_sum x w univ
    obtain ⟨j,hj⟩ : ∃ j, p ≤ bucket x w j := by
      by_contra! h
      have hsum := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun c _ => h c)
      simp [sum] at hsum
      linarith
    have h := Finset.single_le_sum (f := W x) (fun i _ => by dsimp [W]; split <;> norm_num)
      (mem_univ j)
    simpa only [W, if_pos hj] using h
  let xstar (i : Fin m) : Fin 3 := if i ∈ S then 0 else 1
  have h0 : bucket xstar w 0 = ∑ i ∈ S, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have h1 : bucket xstar w 1 = ∑ i ∈ Sᶜ, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have star : 2 ≤ ∑ c, W xstar c := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    change 2 ≤ W xstar 0 + (W xstar 1 + (W xstar 2 + 0))
    have h2 : 0 ≤ W xstar 2 := by dsimp [W]; split <;> norm_num
    have h₀ : W xstar 0 = 1 := if_pos (hs.trans_eq h0.symm)
    have h₁ : W xstar 1 = 1 := if_pos (hcompl.trans_eq h1.symm)
    linarith
  have all : (3:ℝ)^m+1 ≤ ∑ x, ∑ c, W x c := by
    have hh := Finset.sum_le_sum (s := univ) (f := fun x => (1:ℝ) + if x = xstar then 1 else 0)
      (g := fun x => ∑ c, W x c) (fun x _ => by
        by_cases h : x=xstar
        · subst x; norm_num; exact star
        · simpa [h] using cover x)
    simpa [Finset.sum_add_distrib] using hh
  have per (c : Fin 3) : p^m * (∑ x, W x c) ≤ probAboveMean m w p := by
    let f (a : Fin 3) := decide (a=c)
    have marg (b : Bool) : (∑ a : Fin 3, if f a = b then p else 0) = if b then p else 2*p := by
      have one : (∑ a : Fin 3, if f a=true then p else 0) = p := by simp [f]
      cases b with
      | true => exact one
      | false =>
        have h : (∑ a : Fin 3, if f a=false then p else 0)+p = 3*p := by
          conv_lhs => rhs; rw [← one]
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _ : Fin 3, p := by
                 apply Finset.sum_congr rfl
                 intro i _
                 cases f i <;> simp
               _ = _ := by simp
        simp only [Bool.false_eq_true, if_false]; linarith
    let G (y : Fin m → Bool) : ℝ := if p ≤ load w y then 1 else 0
    have push := product_pushforward (I := Fin m) f (fun _ => p) G
    have equals : p^m * (∑ x, W x c) =
        ∑ y : Fin m → Bool, (∏ i, if y i then p else 2*p)*G y := by
      calc _ = ∑ x, (∏ _ : Fin m, p) * G (f ∘ x) := by
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro x _
             apply congrArg₂ (· * ·)
             · simp
             · by_cases win : p ≤ ∑ i, if x i = c then w i else 0 <;>
                 simp [G, W, bucket, load, f, Function.comp_def, win]
           _ = _ := by simpa only [marg] using push.symm
    rw [equals]
    unfold probAboveMean
    apply Finset.sum_le_sum
    intro y _
    have eq : (∑ i, w i * (if y i then 1 else 0)) = load w y := by simp [load, mul_ite]
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ G y by dsimp [G]; split <;> norm_num)
    apply Finset.prod_le_prod₀
    · intro i _
      split <;> linarith
    · intro i _
      cases y i <;> simp
      linarith
  have lower := mul_le_mul_of_nonneg_left all (pow_nonneg hp.le m)
  have both := Finset.sum_le_sum (s := univ) (fun c _ => per c)
  rw [← Finset.mul_sum, Finset.sum_comm] at both
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at both
  rw [mul_comm _ (p^m)] at hband
  linarith

lemma move_to_front {m : ℕ} (w : Fin (m+1) → ℝ) (i : Fin (m+1)) (p : ℝ) :
    probAboveMean (m+1) w p =
      probAboveMean (m+1) (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
  classical
  unfold probAboveMean
  conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
  conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
  conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]

theorem of_partner_weight {m : ℕ} (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) (i : Fin m)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (weight : 2*p ≤ ∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0) :
    p ≤ probAboveMean m w p := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u ≤ load w x then 1 else 0)

  have tailAt_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (u : ℝ) :
      tailAt p w u = (1-p)*tailAt p (fun i => w i.succ) u +
        p*tailAt p (fun i => w i.succ) (u-w 0) := by
    unfold tailAt
    rw [split_average]
    have eq (x : Fin m → Bool) : u ≤ w 0 + load (fun i => w i.succ) x ↔
        u-w 0 ≤ load (fun i => w i.succ) x := by constructor <;> intro h <;> linarith
    simp only [load] at eq ⊢
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
      if_true, zero_add, eq]

  have tailAt_nonneg {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) (u : ℝ) : 0 ≤ tailAt p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hp' fun x => by split <;> norm_num

  have tailAt_antitone {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) : Antitone (tailAt p w) := by
    intro u v huv
    apply average_mono hp hp'
    intro x
    by_cases h : v ≤ load w x
    · simp [h, huv.trans h]
    · simp [h]; split <;> norm_num

  have tailAt_full {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (p : ℝ) {u : ℝ} (hu : u ≤ 0) : tailAt p w u = 1 := by
    have h (x : Fin m → Bool) : u ≤ load w x :=
      hu.trans (Finset.sum_nonneg (fun i _ => by split <;> simp [hw i]))
    simp only [tailAt, h, if_true, average_const]

  let pairCost (t : ℝ) (i j : ℕ) : ℝ :=
    if i = j then 2*t^(i+1) else t^(max i j)

  have pairCost_symm (t : ℝ) (i j : ℕ) : pairCost t i j = pairCost t j i := by
    by_cases h : i=j
    · subst i; rfl
    · simp [pairCost, h, Ne.symm h, max_comm]

  have pairCost_le_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i j : ℕ) :
      pairCost t i j ≤ t^i := by
    by_cases h : i=j
    · simp only [pairCost, if_pos h, pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg ht i) (show 0 ≤ 1-2*t by linarith)]
    · simp only [pairCost, if_neg h]
      exact pow_le_pow_of_le_one ht (by linarith) (le_max_left _ _)

  have pairCost_split {t : ℝ} (ht : 1/3 ≤ t) (i j : ℕ) :
      pairCost t i j ≤ pairCost t (i+1) j + pairCost t i (j+1) := by
    have ht0 : 0 ≤ t := by linarith
    wlog hij : i ≤ j generalizing i j
    · rw [pairCost_symm t i j, pairCost_symm t (i+1) j, pairCost_symm t i (j+1), add_comm]
      exact this j i (by omega)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [pairCost, two_mul]
    · by_cases adj : i+1=j
      · subst j
        simp only [pairCost, Nat.ne_of_lt hlt, if_false, if_true,
          max_eq_right hlt.le, show i ≠ i+1+1 by omega, max_eq_right (show i ≤ i+1+1 by omega)]
        rw [pow_succ t (i+1)]
        nlinarith only [mul_nonneg (pow_nonneg ht0 (i+1)) (show 0 ≤ 3*t-1 by linarith)]
      · have gap : i+1 < j := by omega
        simp only [pairCost, Nat.ne_of_lt hlt, Nat.ne_of_lt gap, show i ≠ j+1 by omega,
          if_false, max_eq_right hlt.le, max_eq_right gap.le, max_eq_right (show i ≤ j+1 by omega)]
        linarith [pow_nonneg ht0 (j+1)]

  let markedCount {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 1 else 0

  have two_tail_lower {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) (hrel : (1-p)*t=p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u v : ℝ) (i j : ℕ) (hs : u+v ≤ ∑ k, if b k then w k else 0) :
      (1-p)^(markedCount b) * pairCost t i j ≤ t^i*tailAt p w u + t^j*tailAt p w v := by
    have P : 0 ≤ p := by linarith
    have Q : 0 ≤ 1-p := by linarith
    have T : 0 ≤ t := by linarith
    induction m generalizing u v i j with
    | zero =>
      simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul] at hs ⊢
      by_cases U : u ≤ 0
      · rw [tailAt_full w hw p U, mul_one]
        exact (pairCost_le_left T ht' i j).trans (le_add_of_nonneg_right
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) v)))
      · rw [tailAt_full w hw p (show v ≤ 0 by linarith), mul_one, pairCost_symm t i j]
        exact (pairCost_le_left T ht' j i).trans (le_add_of_nonneg_left
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) u)))
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let c (k : Fin m) := b k.succ
      have hz (k) : 0 ≤ z k := hw _
      rw [Fin.sum_univ_succ] at hs
      have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
        simp only [markedCount, Fin.sum_univ_succ, c]
      rw [hc, tailAt_split p w u, tailAt_split p w v]
      change _ ≤ t^i*((1-p)*tailAt p z u+p*tailAt p z (u-w 0)) +
        t^j*((1-p)*tailAt p z v+p*tailAt p z (v-w 0))
      cases h : b 0 with
      | false =>
        simp only [h, Bool.false_eq_true, if_false, zero_add] at hs ⊢
        have H := ih z hz c u v i j hs
        have A := tailAt_antitone z P (by linarith) (show u-w 0 ≤ u by linarith [hw 0])
        have B := tailAt_antitone z P (by linarith) (show v-w 0 ≤ v by linarith [hw 0])
        nlinarith only [H, mul_nonneg (mul_nonneg (pow_nonneg T i) P) (sub_nonneg.mpr A),
          mul_nonneg (mul_nonneg (pow_nonneg T j) P) (sub_nonneg.mpr B)]
      | true =>
        simp only [h, if_true] at hs ⊢
        have A := ih z hz c (u-w 0) v (i+1) j (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
        have B := ih z hz c u (v-w 0) i (j+1) (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
        have H := mul_le_mul_of_nonneg_left (pairCost_split ht i j) (pow_nonneg Q (markedCount c))
        rw [mul_add] at H
        have C := mul_le_mul_of_nonneg_left (H.trans (add_le_add A B)) Q
        rw [Nat.add_comm 1, pow_succ]
        simp only [pow_succ] at C
        linear_combination C + (t^i*tailAt p z (u-w 0)+t^j*tailAt p z (v-w 0))*hrel

  have half_total_tail {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u : ℝ) (h : 2*u ≤ ∑ i, if b i then w i else 0) :
      p/(1-p) * (1-p)^(∑ i, if b i then 1 else 0 : ℕ) ≤
        average p (fun x => if u ≤ ∑ i, (if x i then w i else 0) then 1 else 0) := by
    let t := p/(1-p)
    have hq : 0 < 1-p := by linarith
    have ht : 1/3 ≤ t := (le_div_iff₀ hq).mpr (by linarith)
    have ht' : t ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
    have hrel : (1-p)*t=p := by dsimp [t]; field_simp
    have L := two_tail_lower hp hp' ht ht' hrel m w hw b u u 0 0 (by linarith)
    simp only [pairCost, if_true, Nat.zero_add, pow_one, pow_zero, one_mul] at L
    change t*(1-p)^(markedCount b) ≤ tailAt p w u
    linarith

  have one_marked_suffices {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (u : ℝ) (h : ∀ i, b i = true → u ≤ w i) :
      1-(1-p)^(markedCount b) ≤ tailAt p w u := by
    induction m with
    | zero =>
      simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self]
      exact tailAt_nonneg w hp hp' u
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let c (k : Fin m) := b k.succ
      have hz (k) : 0 ≤ z k := hw _
      have ih' := ih z hz c (fun k => h k.succ)
      have A := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hp')
      have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
        simp only [markedCount, Fin.sum_univ_succ, c]
      rw [hc, tailAt_split]
      change _ ≤ (1-p)*tailAt p z u+p*tailAt p z (u-w 0)
      cases H : b 0 with
      | true =>
        simp only [if_true, Nat.add_comm 1, pow_succ]
        rw [tailAt_full z hz p (show u-w 0 ≤ 0 by linarith [h 0 H])]
        linarith
      | false =>
        simp only [Bool.false_eq_true, if_false, zero_add]
        have hh := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith [hw 0])
        nlinarith only [ih', mul_nonneg hp (sub_nonneg.mpr hh)]

  have partners_of_total {m : ℕ} {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
      (partners : ∀ i, b i = true → p ≤ a+w i)
      (weight : 2*p ≤ ∑ i, if b i then w i else 0) :
      p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
    have qpos : 0 < 1-p := by linarith
    have miss := one_marked_suffices (by linarith : 0 ≤ p) (by linarith : p ≤ 1) m w hw b (p-a)
      (fun i hi => by linarith [partners i hi])
    have win := half_total_tail hp hp' m w hw b p weight
    change p/(1-p)*(1-p)^(markedCount b) ≤ tailAt p w p at win
    have wcomp := mul_le_mul_of_nonneg_left win qpos.le
    rw [← mul_assoc, show (1-p)*(p/(1-p))=p by field_simp] at wcomp
    have mcomp := mul_le_mul_of_nonneg_left miss (show 0 ≤ p by linarith)
    have eq : probAboveMean (m+1) (Fin.cons a w) p = tailAt p (Fin.cons a w) p := by
      unfold probAboveMean tailAt average load
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_ite]
    rw [eq, tailAt_split]
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      (show p ≤ (1-p)*tailAt p w p + p*tailAt p w (p-a) by linarith)
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [move_to_front w i p]
    let b (k : Fin m) := decide (p ≤ w i + w (i.succAbove k))
    apply partners_of_total hp hp' (w i) (fun k => w (i.succAbove k)) (fun k => hw _) b
    · intro k hk
      exact of_decide_eq_true hk
    · rw [Fin.sum_univ_succAbove _ i] at weight
      simpa [b, Fin.succAbove_ne] using weight

theorem of_critical_subsets :
    (∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ↔
        OMA.S_arxiv_2606_30287.conjecture := by
  classical
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
    average p (fun x => if f x then 1 else 0)

  have propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
      {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
      q ≤ eventProb q f := increasing_event_bound hp hpq hq f hf h

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  have load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
      Monotone (load w) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp_all
    exact False.elim ((by decide : ¬true ≤ false) hi)

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u ≤ load w x then 1 else 0)

  have target_tail {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
      probAboveMean m w p = tailAt p w p := by
    unfold probAboveMean tailAt average load
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_ite]

  have selected_sum {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) :
      load w (fun i => decide (i ∈ s)) = ∑ i ∈ s, w i := by
    simp only [load, decide_eq_true_eq, ← Finset.sum_filter]
    have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [h]

  have exchange_event {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) (x : Fin m → Bool) :
      ((∑ i ∈ s, if x i then 0 else w i) < ∑ i ∈ sᶜ, if x i then w i else 0) ↔
        (∑ i ∈ s, w i) < load w x := by
    have hs : (∑ i ∈ s, if x i then w i else 0) + (∑ i ∈ s, if x i then 0 else w i) = ∑ i ∈ s, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases x i <;> simp
    have ht := Finset.sum_add_sum_compl s (fun i => if x i then w i else (0:ℝ))
    unfold load
    constructor <;> intro h <;> linarith

  have continuous_event {m : ℕ} (f : (Fin m → Bool) → Bool) :
      Continuous (fun p : ℝ => eventProb p f) := by
    unfold eventProb average
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    cases x i <;> simp <;> fun_prop

  have critical_subset_reduction :
      (∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
          1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
          (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
          (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
          (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
          s ≤ eventProb s (fun x => decide
            ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0))) ↔
          OMA.S_arxiv_2606_30287.conjecture := by
    classical
    constructor
    · intro critical
      apply four_class_reduction.mp
      intro p hp hthird m w hm hw ht packed
      let losses := univ.filter (fun v : Fin m → Bool => load w v < p)
      have hloss : losses.Nonempty := by
        refine ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simp [load]
        linarith
      obtain ⟨z, hz, maxz⟩ := Finset.exists_max_image losses (load w) hloss
      let s := load w z
      let S := univ.filter (fun i => z i = true)
      have hS : ∑ i ∈ S, w i = s := by simp [S, s, load, Finset.sum_filter]
      have sp : s < p := (Finset.mem_filter.mp hz).2
      have highest {x : Fin m → Bool} (hx : load w x < p) : load w x ≤ s :=
        maxz _ (Finset.mem_filter.mpr ⟨mem_univ _,hx⟩)
      have same (x : Fin m → Bool) : s < load w x ↔ p ≤ load w x := by
        constructor
        · intro h
          exact le_of_not_gt (fun hn => (highest hn).not_gt h)
        · exact fun h => sp.trans_le h
      let f (x : Fin m → Bool) := decide (s < load w x)
      have hf : Monotone f := by
        intro x y h
        by_cases a : s < load w x
        · simp [f, a, a.trans_le (load_monotone w (fun i => (hw i).le) h)]
        · simp [f, a]
      have eq : probAboveMean m w p = eventProb p f := by
        rw [target_tail]
        unfold tailAt eventProb
        apply congrArg (average p)
        funext x
        simp only [f, decide_eq_true_eq, same]
      rw [eq]
      by_cases lo : s ≤ 1/4
      · apply propagate (by norm_num : (0:ℝ) < 1/4) hp.le (by linarith) f hf
        obtain ⟨ε,hε,B⟩ := reciprocal_right_band (n := 4) (by decide) m
        have h := B (1/4) (by norm_num) (by norm_num; linarith) w (fun i => (hw i).le) ht
        apply h.trans
        apply average_mono (by norm_num) (by norm_num)
        intro x
        change (if 1/4 < load w x then (1:ℝ) else 0) ≤ (if f x then 1 else 0)
        by_cases hx : 1/4 < load w x
        · simp only [f, hx, lo.trans_lt hx, decide_true, if_true, le_refl]
        · simp only [if_neg hx]; split <;> norm_num
      by_cases heavy : ∃ i, s ≤ w i
      · obtain ⟨i,hi⟩ := heavy
        rw [← eq]
        by_cases solo : p ≤ w i
        · exact of_large_weight w p (by linarith) (by linarith) (fun k => (hw k).le) i solo
        apply of_partner_weight w (fun k => (hw k).le) i hp.le hthird.le
        have wins (j) (hj : j ≠ i) : p ≤ w i+w j := by
          let U : Finset (Fin m) := {i,j}
          have hU : load w (fun l => decide (l ∈ U)) = w i+w j := by
            rw [selected_sum]; simp [U, Ne.symm hj]
          rw [← hU]
          apply (same _).mp
          rw [hU]; linarith [hw j]
        have weight : (∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0)+w i = 1 := by
          have onlyI : (∑ j, if j=i then w j else 0) = w i := by simp
          rw [← ht, ← onlyI, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=i <;> simp [hj, wins]
        linarith
      push Not at heavy
      by_cases near : 3*p ≤ ((3:ℝ)^m+1)*p^m
      · rw [← eq]
        exact near_one_third w (by linarith) hthird.le (fun k => (hw k).le) ht near
      have s0 : 0 < s := by linarith
      have far : ((3:ℝ)^m+1)*s^m < 3*s := by
        obtain ⟨k,hk⟩ : ∃ k, m=k+1 := ⟨m-1, by omega⟩
        rw [hk, pow_succ p, ← mul_assoc, not_le] at near
        have E := lt_of_mul_lt_mul_right near (by linarith : 0 ≤ p)
        rw [hk, pow_succ s, ← mul_assoc]
        apply mul_lt_mul_of_pos_right _ s0
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le sp.le k) (by positivity)).trans_lt E
      by_cases high : ∃ i, 2*s < ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
      · obtain ⟨i,hi⟩ := high
        let M := ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
        let r := min p ((2*s+M)/4)
        have sr : s < r := lt_min sp (by change s < (2*s+M)/4; change 2*s < M at hi; linarith)
        have rp : r ≤ p := min_le_left _ _
        have cap : 2*r ≤ M := by
          have h : r ≤ (2*s+M)/4 := min_le_right _ _
          change 2*s < M at hi
          linarith
        have sameR (x : Fin m → Bool) : s < load w x ↔ r ≤ load w x :=
          ⟨fun h => rp.trans ((same x).mp h), fun h => sr.trans_le h⟩
        have pairEq (j : Fin m) (hj : j ≠ i) : s < w i+w j ↔ r ≤ w i+w j := by
          have e := sameR (fun l => decide (l ∈ ({i,j} : Finset (Fin m))))
          simpa only [selected_sum, Finset.sum_pair (Ne.symm hj)] using e
        have mass : (∑ j, if j ≠ i ∧ r ≤ w i+w j then w j else 0) = M := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=i
          · simp [hj]
          · simp [hj, pairEq j hj]
        have lower := of_partner_weight w (fun k => (hw k).le) i
          (show 1/4 ≤ r by linarith) (rp.trans hthird.le) (cap.trans_eq mass.symm)
        apply propagate (s0.trans sr) rp (by linarith) f hf
        rw [target_tail] at lower
        apply lower.trans_eq
        unfold tailAt eventProb
        apply congrArg (average r)
        funext x
        simp only [f, decide_eq_true_eq, sameR]
      push Not at high
      by_cases exceptional : ∃ i, (1-s)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*s)^3*(w i)^2
      · obtain ⟨i,hi⟩ := exceptional
        have tilted := strict_of_coordinate w i s s0 (sp.le.trans hthird.le) hw ht hi
        apply propagate s0 sp.le (by linarith) f hf
        simpa only [eventProb, average, f, load, decide_eq_true_eq,
          mul_ite, mul_one, mul_zero] using tilted
      push Not at exceptional
      apply propagate (by linarith : 0 < s) sp.le (by linarith) f hf
      have packS : ∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s := by
        obtain ⟨y,hy⟩ := packed
        refine ⟨y, fun c => ?_⟩
        have e : load w (fun i => decide (y i=c)) = ∑ i, if y i=c then w i else 0 := by simp [load]
        rw [← e]
        exact highest (by rw [e]; exact hy c)
      have hc := critical m w hm hw ht S
      dsimp only at hc
      rw [hS] at hc
      have he (x : Fin m → Bool) := exchange_event w S x
      simp only [hS] at he
      simpa only [he, f] using hc (lt_of_not_ge lo) (sp.trans hthird) far heavy exceptional high packS
    · intro full m w hm hw ht S
      dsimp only
      let s := ∑ i ∈ S, w i
      intro lo hi _ _ _ _ _
      let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0)
      change s ≤ eventProb s f
      have closed : IsClosed {r : ℝ | r ≤ eventProb r f} := isClosed_le continuous_id (continuous_event f)
      have incl : Set.Ioc s (1/3 : ℝ) ⊆ {r : ℝ | r ≤ eventProb r f} := by
        intro r hr
        obtain ⟨sr, hr'⟩ := hr
        have h := full r (by dsimp [s] at sr; linarith) hr' m w hm hw ht
        rw [target_tail] at h
        apply h.trans
        apply average_mono (by dsimp [s] at sr; linarith) (by linarith)
        intro x
        have E := exchange_event w S x
        change _ ↔ s < load w x at E
        by_cases h' : r ≤ load w x
        · simp [f, h', E, sr.trans_le h']
        · simp [f, h']; split <;> norm_num
      apply closed.closure_subset_iff.mpr incl
      rw [closure_Ioc (show s ≠ 1/3 from ne_of_lt hi)]
      exact ⟨le_rfl, le_of_lt hi⟩
  simpa only [eventProb, average, decide_eq_true_eq] using critical_subset_reduction

theorem main : H1 → H2 → OMA.S_arxiv_2606_30287.conjecture := by
  intro pairs larger
  apply of_critical_subsets.mp
  intro m w hm hw ht S
  dsimp only
  intro lo hi far light spread partners packed
  have size : 2 ≤ S.card := by
    by_contra! h
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with zero | one
    · have hS := Finset.card_eq_zero.mp zero
      norm_num [hS] at lo
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      simpa using light i
  by_cases two : S.card = 2
  · exact pairs m w hm hw ht S lo hi far light spread partners packed two
  · exact larger m w hm hw ht S lo hi far light spread partners packed (by omega)

end OMA.R_arxiv_2606_30287_R2

/-!
Reduction of the two-element critical subset step of Milojević and Sudakov's
weighted Bernoulli conjecture.

Write `S = {a, b}` with `w b ≤ w a` and `s = w a + w b`. The file proves the step in
three cases and leaves two.

* `peel_units`: counting bounds. Fix a unit `c > 0` and an integer `r` with
  `w a < r c`. A coordinate outside `S` counts one unit when its weight is in
  `[c, 2c)` and two units when it is at least `2c`; `r` selected units beat `w a`.
  Do the same for `w b` and for `s`, each with its own unit. With `n` coordinates
  outside `S` the probability of the event is then at least

    `s^2 (1 - (1-s)^n) + s (1-s) (F ka la ra + F kb lb rb) + (1-s)^2 F ks ls rs`,

  where `k`, `l` count the coordinates of the two kinds and `F k l r` is the
  probability that `k` units and `l` pairs, each selected with probability `s`, give
  at least `r` units. The step holds when this is at least `s` for some choice of
  units. The function `F` enters through its recursion. For seven equal weights the
  bound is the exact probability.
* `peel`, used when no coordinate is heavier than `w a`: the coordinates outside `S`
  heavier than `w b` weigh more than `s + w a` in total, and this stays true without
  one of them or the other coordinates outside `S` weigh more than `2 * w b`. The
  merged reduction has the bound `2 s` for this total (the partner bound at `a`).
* `peel_heavy`: some coordinate `c` outside `S` is heavier than `w a`, and
  `(1-s) * ((1-s)^ka + 2 * (1-s)^kb) + s * (1-s)^n ≤ (1-s) * (2-s)`, where `ka` and
  `kb` count the coordinates outside `S` heavier than `w a` and than `w b`. With
  `ka ≥ 1` this holds as soon as `kb ≥ 3`.

What remains, in both steps with every counting bound of `peel_units` below `s`:

* `H1`: no coordinate is heavier than `w a`, so `S` contains a heaviest coordinate,
  and the case `peel` is excluded.
* `H2`: some coordinate is heavier than `w a` and the inequality of `peel_heavy` fails
  (then at most two coordinates outside `S` are heavier than `w b`).

The proofs condition on the two coordinates of `S` (`pair_split`) and bound the
four tails of the weight selected outside `S` with `tail_bounds`. Its first three
parts are an induction over the coordinates in the style of the partner lemma of the
merged reduction: coordinates marked `β` exceed both thresholds, coordinates marked
`γ` carry more weight than the two thresholds together, and each `γ` coordinate is
given to one of the two tails. Its last part counts units.
-/

namespace OMA.R_arxiv_2606_30287_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∃ i, w a < w i) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

/-- Integrate out one coordinate `c` against a function that does not depend on it. -/
theorem integrate_coord {m : ℕ} (s : ℝ) (c : Fin m)
    (G : (Fin m → Bool) → ℝ)
    (hG : ∀ (x : Fin m → Bool) (v : Bool), G (Function.update x c v) = G x) :
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x ∧
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
        (1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
  have hσ : Function.Involutive
      (fun x : Fin m → Bool => Function.update x c (!(x c))) := by
    intro x
    funext i
    by_cases h : i = c <;> simp [h]
  have wt : ∀ x : Fin m → Bool, x c = true →
      s * (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (1-s) * ∏ i, if x i then s else 1-s := by
    intro x hx
    have e1 : (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (if Function.update x c (!(x c)) c then s else 1-s) *
          ∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if Function.update x c (!(x c)) i then s else 1-s) (Finset.mem_univ c)).symm
    have e2 : (∏ i, if x i then s else 1-s) =
        (if x c then s else 1-s) * ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if x i then s else 1-s) (Finset.mem_univ c)).symm
    have h2 : (∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s) =
        ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ c := Finset.ne_of_mem_erase hi
      rw [Function.update_apply, if_neg hne]
    have f1 : (if Function.update x c (!(x c)) c then s else 1-s) = 1-s := by
      simp [hx]
    have f2 : (if x c then s else 1-s) = s := by
      simp [hx]
    rw [e1, e2, h2, f1, f2]
    ring
  have hB : (∑ x : Fin m → Bool,
        s * ((∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x))) =
      ∑ x : Fin m → Bool,
        (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) := by
    symm
    apply Fintype.sum_bijective (fun x : Fin m → Bool => Function.update x c (!(x c)))
      hσ.bijective
    intro x
    have hGx : G (Function.update x c (!(x c))) = G x := hG x _
    by_cases hx : x c = true
    · have h1 : Function.update x c (!(x c)) c = false := by simp [hx]
      have e := wt x hx
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [hGx, h1, if_pos hx, if_neg Bool.false_ne_true]
      linear_combination (-(G x)) * e
    · have hx0 : x c = false := by simpa using hx
      have h1 : Function.update x c (!(x c)) c = true := by simp [hx0]
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [h1, if_neg hx, if_pos rfl]
      ring
  have hsum : (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) +
      (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
      ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x c = true
    · rw [if_pos hx, if_pos hx]
      ring
    · rw [if_neg hx, if_neg hx]
      ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hB
  constructor
  · linear_combination s * hsum - hB
  · linear_combination (1-s) * hsum + hB

/-- Conditioning on the two coordinates of `S = {a, b}`. -/
theorem pair_split (m : ℕ) (w : Fin m → ℝ) (s : ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) :
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
    s^2 * (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      s*(1-s) * ((∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
        (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))) +
      (1-s)^2 * (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
  have haS : a ∈ S := by rw [hS]; simp
  have hbS : b ∈ S := by rw [hS]; simp
  have inv : ∀ c : Fin m, c ∈ S → ∀ (x : Fin m → Bool) (v : Bool),
      (∑ i ∈ Sᶜ, if Function.update x c v i then w i else 0) =
        ∑ i ∈ Sᶜ, if x i then w i else 0 := by
    intro c hc x v
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ c := by
      intro h
      rw [h] at hi
      exact (Finset.mem_compl.mp hi) hc
    rw [Function.update_apply, if_neg hne]
  have two : ∀ t : ℝ,
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        s * (s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        s * ((1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        (1-s) * (s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        (1-s) * ((1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
    intro t
    have hb := integrate_coord s b
      (fun x => if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
      (fun x v => by
        show (if t < ∑ i ∈ Sᶜ, if Function.update x b v i then w i else 0 then (1:ℝ) else 0) =
          if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0
        rw [inv b hbS x v])
    have ha1 := integrate_coord s a
      (fun x => (if x b then 1 else 0) *
        (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))
      (fun x v => by
        show (if Function.update x a v b then (1:ℝ) else 0) *
            (if t < ∑ i ∈ Sᶜ, if Function.update x a v i then w i else 0 then 1 else 0) =
          (if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
        rw [inv a haS x v, Function.update_apply, if_neg (Ne.symm hab)])
    have ha0 := integrate_coord s a
      (fun x => (if x b then 0 else 1) *
        (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))
      (fun x v => by
        show (if Function.update x a v b then (0:ℝ) else 1) *
            (if t < ∑ i ∈ Sᶜ, if Function.update x a v i then w i else 0 then 1 else 0) =
          (if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
        rw [inv a haS x v, Function.update_apply, if_neg (Ne.symm hab)])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha1.1, hb.1]
    · rw [ha0.1, hb.2]
    · rw [ha1.2, hb.1]
    · rw [ha0.2, hb.2]
  have cell : ∀ x : Fin m → Bool,
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0
        then (1:ℝ) else 0) =
      (if x a then 1 else 0) * ((if x b then 1 else 0) *
        (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 1 else 0) * ((if x b then 0 else 1) *
        (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 0 else 1) * ((if x b then 1 else 0) *
        (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 0 else 1) * ((if x b then 0 else 1) *
        (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
    intro x
    have hL : (∑ i ∈ S, if x i then 0 else w i) =
        (if x a then 0 else w a) + (if x b then 0 else w b) := by
      rw [hS, Finset.sum_pair hab]
    have hW : (∑ i ∈ S, w i) = w a + w b := by
      rw [hS, Finset.sum_pair hab]
    rw [hL, hW]
    cases x a <;> cases x b <;> simp
  obtain ⟨c11, -, -, -⟩ := two 0
  obtain ⟨-, c10, -, -⟩ := two (w b)
  obtain ⟨-, -, c01, -⟩ := two (w a)
  obtain ⟨-, -, -, c00⟩ := two (∑ i ∈ S, w i)
  have expand : (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0
        then 1 else 0)) =
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 1 else 0) * (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 0 else 1) *
          (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 1 else 0) *
          (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 0 else 1) *
          (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [cell x]
    ring
  rw [expand, c11, c10, c01, c00]
  ring

/-- Lower bounds for strict tails of a weighted Bernoulli sum with bias `p ∈ [1/4, 1/3]`,
`t = p/(1-p)`. In the first three parts coordinates marked `β` exceed the thresholds and
coordinates marked `γ` together weigh more than the two thresholds. In the last part a
coordinate marked `β` weighs at least `c` and counts one unit, a coordinate marked `γ` weighs
at least `2 c` and counts two; `r` selected units exceed any threshold below `r * c`, and
`F k l r` is the probability that `k` units of the first kind and `l` pairs of the second
kind, each selected with probability `p`, give at least `r` units. -/
theorem tail_bounds {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hrel : (1-p)*t = p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (∀ (γ : Fin m → Bool) (u v : ℝ), u + v < (∑ k, if γ k then w k else 0) →
      t * (1-p)^(∑ k, if γ k then 1 else 0 : ℕ) ≤
        (∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) +
        t * (∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if v < ∑ k, (if x k then w k else 0) then 1 else 0))) ∧
    (∀ (β γ : Fin m → Bool) (u : ℝ), (∀ k, β k = true → γ k = false) →
      (∀ k, β k = true → u < w k) → u + u < (∑ k, if γ k then w k else 0) →
      1 - (1-p)^(∑ k, if β k then 1 else 0 : ℕ) +
          t * (1-p)^((∑ k, if β k then 1 else 0 : ℕ) + (∑ k, if γ k then 1 else 0 : ℕ)) ≤
        ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) ∧
    (∀ (β : Fin m → Bool) (u : ℝ), (∀ k, β k = true → u < w k) →
      1 - (1-p)^(∑ k, if β k then 1 else 0 : ℕ) ≤
        ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) ∧
    (∀ (F : ℕ → ℕ → ℕ → ℝ), (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
      (∀ k l r, F (k+1) l (r+1) = (1-p)*F k l (r+1) + p*F k l r) →
      (∀ k l r, F k (l+1) (r+1) = (1-p)*F k l (r+1) + p*F k l (r-1)) →
      ∀ (β γ : Fin m → Bool) (c : ℝ) (r : ℕ) (u : ℝ), 0 < c →
        (∀ k, γ k = true → β k = false) → (∀ k, β k = true → c ≤ w k) →
        (∀ k, γ k = true → 2*c ≤ w k) → u < r * c →
        F (∑ k, if β k then 1 else 0) (∑ k, if γ k then 1 else 0) r ≤
          ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
            (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) := by
  classical
  have ht : 1/3 ≤ t := by
    by_contra h
    have h' := not_le.mp h
    nlinarith [mul_pos (show (0:ℝ) < 1-p by linarith) (show (0:ℝ) < 1/3 - t by linarith)]
  have ht' : t ≤ 1/2 := by
    by_contra h
    have h' := not_le.mp h
    nlinarith [mul_pos (show (0:ℝ) < 1-p by linarith) (show (0:ℝ) < t - 1/2 by linarith)]
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u < load w x then 1 else 0)

  have tailAt_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (u : ℝ) :
      tailAt p w u = (1-p)*tailAt p (fun i => w i.succ) u +
        p*tailAt p (fun i => w i.succ) (u-w 0) := by
    unfold tailAt
    rw [split_average]
    have eq (x : Fin m → Bool) : u < w 0 + load (fun i => w i.succ) x ↔
        u-w 0 < load (fun i => w i.succ) x := by constructor <;> intro h <;> linarith
    simp only [load] at eq ⊢
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
      if_true, zero_add, eq]

  have tailAt_nonneg {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) (u : ℝ) : 0 ≤ tailAt p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hp' fun x => by split <;> norm_num

  have tailAt_antitone {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) : Antitone (tailAt p w) := by
    intro u v huv
    apply average_mono hp hp'
    intro x
    by_cases h : v < load w x
    · simp [h, lt_of_le_of_lt huv h]
    · simp [h]; split <;> norm_num

  have tailAt_full {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (p : ℝ) {u : ℝ} (hu : u < 0) : tailAt p w u = 1 := by
    have h (x : Fin m → Bool) : u < load w x :=
      lt_of_lt_of_le hu (Finset.sum_nonneg (fun i _ => by split <;> simp [hw i]))
    simp only [tailAt, h, if_true, average_const]

  let pairCost (t : ℝ) (i j : ℕ) : ℝ :=
    if i = j then 2*t^(i+1) else t^(max i j)

  have pairCost_symm (t : ℝ) (i j : ℕ) : pairCost t i j = pairCost t j i := by
    by_cases h : i=j
    · subst i; rfl
    · simp [pairCost, h, Ne.symm h, max_comm]

  have pairCost_le_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i j : ℕ) :
      pairCost t i j ≤ t^i := by
    by_cases h : i=j
    · simp only [pairCost, if_pos h, pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg ht i) (show 0 ≤ 1-2*t by linarith)]
    · simp only [pairCost, if_neg h]
      exact pow_le_pow_of_le_one ht (by linarith) (le_max_left _ _)

  have pairCost_split {t : ℝ} (ht : 1/3 ≤ t) (i j : ℕ) :
      pairCost t i j ≤ pairCost t (i+1) j + pairCost t i (j+1) := by
    have ht0 : 0 ≤ t := by linarith
    wlog hij : i ≤ j generalizing i j
    · rw [pairCost_symm t i j, pairCost_symm t (i+1) j, pairCost_symm t i (j+1), add_comm]
      exact this j i (by omega)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [pairCost, two_mul]
    · by_cases adj : i+1=j
      · subst j
        simp only [pairCost, Nat.ne_of_lt hlt, if_false, if_true,
          max_eq_right hlt.le, show i ≠ i+1+1 by omega, max_eq_right (show i ≤ i+1+1 by omega)]
        rw [pow_succ t (i+1)]
        nlinarith only [mul_nonneg (pow_nonneg ht0 (i+1)) (show 0 ≤ 3*t-1 by linarith)]
      · have gap : i+1 < j := by omega
        simp only [pairCost, Nat.ne_of_lt hlt, Nat.ne_of_lt gap, show i ≠ j+1 by omega,
          if_false, max_eq_right hlt.le, max_eq_right gap.le, max_eq_right (show i ≤ j+1 by omega)]
        linarith [pow_nonneg ht0 (j+1)]

  let cnt {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 1 else 0

  have key {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) (hrel : (1-p)*t=p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (β γ : Fin m → Bool)
      (hdisj : ∀ k, β k = true → γ k = false)
      (u v : ℝ) (i j : ℕ)
      (hbig : ∀ k, β k = true → u < w k ∧ v < w k)
      (hs : u+v < ∑ k, if γ k then w k else 0) :
      (t^i+t^j)*(1-(1-p)^(cnt β)) + (1-p)^(cnt β + cnt γ) * pairCost t i j ≤
        t^i*tailAt p w u + t^j*tailAt p w v := by
    have P : 0 ≤ p := by linarith
    have Q : 0 ≤ 1-p := by linarith
    have T : 0 ≤ t := by linarith
    induction m generalizing u v i j with
    | zero =>
      simp only [cnt, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self, mul_zero,
        zero_add, add_zero, one_mul] at hs ⊢
      by_cases U : u < 0
      · rw [tailAt_full w hw p U, mul_one]
        exact (pairCost_le_left T ht' i j).trans (le_add_of_nonneg_right
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) v)))
      · rw [tailAt_full w hw p (show v < 0 by linarith), mul_one, pairCost_symm t i j]
        exact (pairCost_le_left T ht' j i).trans (le_add_of_nonneg_left
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) u)))
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let β' (k : Fin m) := β k.succ
      let γ' (k : Fin m) := γ k.succ
      have hz (k) : 0 ≤ z k := hw _
      have hd' : ∀ k, β' k = true → γ' k = false := fun k hk => hdisj k.succ hk
      rw [Fin.sum_univ_succ] at hs
      have hcβ : cnt β = (if β 0 then 1 else 0)+cnt β' := by
        simp only [cnt, Fin.sum_univ_succ, β']
      have hcγ : cnt γ = (if γ 0 then 1 else 0)+cnt γ' := by
        simp only [cnt, Fin.sum_univ_succ, γ']
      rw [hcβ, hcγ, tailAt_split p w u, tailAt_split p w v]
      change _ ≤ t^i*((1-p)*tailAt p z u+p*tailAt p z (u-w 0)) +
        t^j*((1-p)*tailAt p z v+p*tailAt p z (v-w 0))
      have w0 := hw 0
      cases hβ0 : β 0 with
      | true =>
        have hγ0 : γ 0 = false := hdisj 0 hβ0
        obtain ⟨hu0, hv0⟩ := hbig 0 hβ0
        simp only [hγ0, Bool.false_eq_true, if_false, if_true, zero_add] at hs ⊢
        have H := ih z hz β' γ' hd' u v i j (fun k hk => hbig k.succ hk) hs
        rw [tailAt_full z hz p (show u - w 0 < 0 by linarith),
          tailAt_full z hz p (show v - w 0 < 0 by linarith)]
        have C := mul_le_mul_of_nonneg_left H Q
        linear_combination C
      | false =>
        cases hγ0 : γ 0 with
        | true =>
          simp only [hγ0, Bool.false_eq_true, if_false, if_true, zero_add] at hs ⊢
          have A := ih z hz β' γ' hd' (u-w 0) v (i+1) j
            (fun k hk => by
              obtain ⟨h1, h2⟩ := hbig k.succ hk
              exact ⟨by show u - w 0 < w k.succ; linarith, h2⟩)
            (by change _ < ∑ k : Fin m, if γ k.succ then w k.succ else 0; linarith)
          have B := ih z hz β' γ' hd' u (v-w 0) i (j+1)
            (fun k hk => by
              obtain ⟨h1, h2⟩ := hbig k.succ hk
              exact ⟨h1, by show v - w 0 < w k.succ; linarith⟩)
            (by change _ < ∑ k : Fin m, if γ k.succ then w k.succ else 0; linarith)
          have H := mul_le_mul_of_nonneg_left (pairCost_split ht i j)
            (pow_nonneg Q (cnt β' + cnt γ'))
          rw [mul_add] at H
          have C1 := mul_le_mul_of_nonneg_left (add_le_add A B) Q
          have C2 := mul_le_mul_of_nonneg_left H Q
          linear_combination C1 + C2 +
            ((t^i*tailAt p z (u-w 0)+t^j*tailAt p z (v-w 0)) -
              (t^i+t^j)*(1-(1-p)^(cnt β'))) * hrel
        | false =>
          simp only [hγ0, Bool.false_eq_true, if_false, zero_add] at hs ⊢
          have H := ih z hz β' γ' hd' u v i j (fun k hk => hbig k.succ hk) hs
          have A := tailAt_antitone z P (by linarith) (show u-w 0 ≤ u by linarith)
          have B := tailAt_antitone z P (by linarith) (show v-w 0 ≤ v by linarith)
          nlinarith only [H, mul_nonneg (mul_nonneg (pow_nonneg T i) P) (sub_nonneg.mpr A),
            mul_nonneg (mul_nonneg (pow_nonneg T j) P) (sub_nonneg.mpr B)]

  have units {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (F : ℕ → ℕ → ℕ → ℝ)
      (F0 : ∀ k l, F k l 0 = 1) (F1 : ∀ r, F 0 0 (r+1) = 0)
      (F2 : ∀ k l r, F (k+1) l (r+1) = (1-p)*F k l (r+1) + p*F k l r)
      (F3 : ∀ k l r, F k (l+1) (r+1) = (1-p)*F k l (r+1) + p*F k l (r-1))
      (c : ℝ) (hc : 0 < c)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (β γ : Fin m → Bool)
      (hd : ∀ k, γ k = true → β k = false)
      (h1 : ∀ k, β k = true → c ≤ w k) (h2 : ∀ k, γ k = true → 2*c ≤ w k)
      (r : ℕ) (u : ℝ) (hu : u < r * c) :
      F (cnt β) (cnt γ) r ≤ tailAt p w u := by
    have Q : 0 ≤ 1-p := by linarith
    induction m generalizing r u with
    | zero =>
      have zb : cnt β = 0 := by simp [cnt]
      have zg : cnt γ = 0 := by simp [cnt]
      rw [zb, zg]
      cases r with
      | zero =>
        have hu0 : u < 0 := by simpa using hu
        rw [F0, tailAt_full w hw p hu0]
      | succ r =>
        rw [F1]
        exact tailAt_nonneg w hp hp' u
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let β' (k : Fin m) := β k.succ
      let γ' (k : Fin m) := γ k.succ
      have hz (k) : 0 ≤ z k := hw _
      have hd' : ∀ k, γ' k = true → β' k = false := fun k hk => hd k.succ hk
      have h1' : ∀ k, β' k = true → c ≤ z k := fun k hk => h1 k.succ hk
      have h2' : ∀ k, γ' k = true → 2*c ≤ z k := fun k hk => h2 k.succ hk
      have hcβ : cnt β = (if β 0 then 1 else 0)+cnt β' := by
        simp only [cnt, Fin.sum_univ_succ, β']
      have hcγ : cnt γ = (if γ 0 then 1 else 0)+cnt γ' := by
        simp only [cnt, Fin.sum_univ_succ, γ']
      have w0 := hw 0
      rw [hcβ, hcγ, tailAt_split p w u]
      change _ ≤ (1-p)*tailAt p z u + p*tailAt p z (u-w 0)
      cases hγ0 : γ 0 with
      | true =>
        have hβ0 : β 0 = false := hd 0 hγ0
        have hc0 : 2*c ≤ w 0 := h2 0 hγ0
        simp only [hβ0, Bool.false_eq_true, if_false, if_true, zero_add]
        cases r with
        | zero =>
          have hu0 : u < 0 := by simpa using hu
          rw [F0, tailAt_full z hz p hu0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
          linarith
        | succ r =>
          rw [Nat.add_comm 1 (cnt γ'), F3]
          have i1 := ih z hz β' γ' hd' h1' h2' (r+1) u hu
          have C1 := mul_le_mul_of_nonneg_left i1 Q
          cases r with
          | zero =>
            have hu1 : u < c := by simpa using hu
            rw [Nat.zero_sub, F0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
            linear_combination C1
          | succ r =>
            have hu2 : u - w 0 < r * c := by
              have h := hu
              push_cast at h
              linarith
            have i2 := ih z hz β' γ' hd' h1' h2' r (u - w 0) hu2
            have C2 := mul_le_mul_of_nonneg_left i2 hp
            rw [Nat.add_sub_cancel]
            linear_combination C1 + C2
      | false =>
        cases hβ0 : β 0 with
        | true =>
          have hc0 : c ≤ w 0 := h1 0 hβ0
          simp only [Bool.false_eq_true, if_false, if_true, zero_add]
          cases r with
          | zero =>
            have hu0 : u < 0 := by simpa using hu
            rw [F0, tailAt_full z hz p hu0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
            linarith
          | succ r =>
            rw [Nat.add_comm 1 (cnt β'), F2]
            have i1 := ih z hz β' γ' hd' h1' h2' (r+1) u hu
            have hu2 : u - w 0 < r * c := by
              have h := hu
              push_cast at h
              linarith
            have i2 := ih z hz β' γ' hd' h1' h2' r (u - w 0) hu2
            have C1 := mul_le_mul_of_nonneg_left i1 Q
            have C2 := mul_le_mul_of_nonneg_left i2 hp
            linear_combination C1 + C2
        | false =>
          simp only [Bool.false_eq_true, if_false, zero_add]
          have i1 := ih z hz β' γ' hd' h1' h2' r u hu
          have A := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith)
          have M := mul_nonneg hp (sub_nonneg.mpr A)
          linear_combination i1 + M

  have cnt_false : cnt (fun _ : Fin m => false) = 0 := by simp [cnt]
  have sum_false : (∑ k : Fin m, if (fun _ : Fin m => false) k then w k else 0) = 0 := by simp
  have pc01 : pairCost t 0 1 = t := by simp [pairCost]
  have pc00 : pairCost t 0 0 = 2*t := by simp [pairCost]
  refine ⟨fun γ u v h => ?_, fun β γ u hd hb h => ?_, fun β u hb => ?_,
    fun F F0 F1 F2 F3 β γ c r u hc hd h1 h2 hu => ?_⟩
  · have L := key hp hp' ht ht' hrel m w hw (fun _ => false) γ
      (fun _ hk => absurd hk Bool.false_ne_true) u v 0 1
      (fun k hk => absurd hk Bool.false_ne_true) h
    rw [cnt_false, pc01] at L
    simp only [pow_zero, pow_one, sub_self, mul_zero, zero_add, one_mul] at L
    show t * (1-p)^(cnt γ) ≤ tailAt p w u + t * tailAt p w v
    linarith
  · have L := key hp hp' ht ht' hrel m w hw β γ hd u u 0 0 (fun k hk => ⟨hb k hk, hb k hk⟩) h
    rw [pc00] at L
    simp only [pow_zero, one_mul] at L
    show 1 - (1-p)^(cnt β) + t * (1-p)^(cnt β + cnt γ) ≤ tailAt p w u
    linarith
  · have neg : -(|u| + 1) < 0 := by linarith [abs_nonneg u]
    have L := key hp hp' ht ht' hrel m w hw β (fun _ => false) (fun _ _ => rfl) u (-(|u|+1)) 0 1
      (fun k hk => ⟨hb k hk, lt_of_lt_of_le neg (hw k)⟩)
      (by rw [sum_false]; linarith [le_abs_self u])
    rw [cnt_false, pc01, tailAt_full w hw p neg] at L
    simp only [pow_zero, pow_one, add_zero, one_mul, mul_one] at L
    show 1 - (1-p)^(cnt β) ≤ tailAt p w u
    linarith
  · exact units (by linarith : (0:ℝ) ≤ p) (by linarith : p ≤ 1) F F0 F1 F2 F3 c hc m w hw β γ
      hd h1 h2 r u hu

/-- The step for a pair whose heavy outside coordinates carry more than `s + w a`. -/
theorem peel (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i) (s : ℝ) (hs : s = w a + w b)
    (lo : 1/4 < s) (hi : s < 1/3)
    (hβ : s + w a < ∑ i, if i ∉ S ∧ w b < w i then w i else 0)
    (halt : 2 * w b < (∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ∨
      ∃ e, e ∉ S ∧ w b < w e ∧
        s + w a < (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨B1, B2, B3, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ c : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if c < ∑ k, (if x k then u k else 0) then 1 else 0)) = T c :=
    ⟨fun c => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if c < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B1 B2 B3 ⊢
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  obtain ⟨big, hbig⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k), fun k => by simp⟩
  obtain ⟨small, hsmall⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w k ≤ w b) :=
    ⟨fun k => decide (k ∉ S ∧ w k ≤ w b), fun k => by simp⟩
  have sum_big : (∑ k, if big k then u k else 0) =
      ∑ i, if i ∉ S ∧ w b < w i then w i else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w b < w k
    · rw [if_pos ((hbig k).mpr h), if_pos h, hu_def k, if_neg h.1]
    · rw [if_neg (fun hb => h ((hbig k).mp hb)), if_neg h]
  have sum_small : (∑ k, if small k then u k else 0) =
      ∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w k ≤ w b
    · rw [if_pos ((hsmall k).mpr h), if_pos h, hu_def k, if_neg h.1]
    · rw [if_neg (fun hb => h ((hsmall k).mp hb)), if_neg h]
  have hbigw : ∀ k, big k = true → w b < u k := by
    intro k hk
    have h := (hbig k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  rcases halt with h2 | ⟨e, heS, hbe, hbe2⟩
  · have hdisj : ∀ k, big k = true → small k = false := by
      intro k hk
      have h := (hbig k).mp hk
      apply Bool.eq_false_iff.mpr
      intro hc
      exact absurd ((hsmall k).mp hc).2 (not_le.mpr h.2)
    have hcount : (∑ k, if big k then 1 else 0 : ℕ) + (∑ k, if small k then 1 else 0 : ℕ) =
        (∑ k, if inC k then 1 else 0 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : k ∈ S
      · have a1 : ¬ (big k = true) := fun hb => ((hbig k).mp hb).1 h1
        have a2 : ¬ (small k = true) := fun hb => ((hsmall k).mp hb).1 h1
        have a3 : ¬ (inC k = true) := fun hb => ((hinC k).mp hb) h1
        rw [if_neg a1, if_neg a2, if_neg a3]
      · by_cases h3 : w b < w k
        · have a1 : big k = true := (hbig k).mpr ⟨h1, h3⟩
          have a2 : ¬ (small k = true) := fun hb => absurd ((hsmall k).mp hb).2 (not_le.mpr h3)
          have a3 : inC k = true := (hinC k).mpr h1
          rw [if_pos a1, if_neg a2, if_pos a3]
        · have a1 : ¬ (big k = true) := fun hb => h3 ((hbig k).mp hb).2
          have a2 : small k = true := (hsmall k).mpr ⟨h1, not_lt.mp h3⟩
          have a3 : inC k = true := (hinC k).mpr h1
          rw [if_neg a1, if_pos a2, if_pos a3]
    have A1 := B1 big s (w a) (by rw [sum_big]; exact hβ)
    have A2 := B2 big small (w b) hdisj hbigw (by rw [sum_small]; linarith)
    rw [hcount] at A2
    have c1 := mul_le_mul_of_nonneg_left A1 (sq_nonneg (1-s))
    have c2 := mul_le_mul_of_nonneg_left A2 (mul_nonneg hs0.le hq.le)
    linear_combination c0 + c1 + c2 +
      ((1-s) * T (w a) - s * (1-s)^(∑ k, if inC k then 1 else 0 : ℕ) -
        (1-s) * (1-s)^(∑ k, if big k then 1 else 0 : ℕ)) * hrel
  · obtain ⟨bigE, hbigE⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k ∧ k ≠ e) :=
      ⟨fun k => decide (k ∉ S ∧ w b < w k ∧ k ≠ e), fun k => by simp⟩
    have hbige : big e = true := (hbig e).mpr ⟨heS, hbe⟩
    have hnE : ¬ (bigE e = true) := fun hb => ((hbigE e).mp hb).2.2 rfl
    have sum_bigE : (∑ k, if bigE k then u k else 0) + w e =
        ∑ i, if i ∉ S ∧ w b < w i then w i else 0 := by
      rw [← sum_big]
      have he : (∑ k : Fin m, if k = e then w e else 0) = w e := by simp
      rw [← he, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : k = e
      · rw [h1, if_neg hnE, if_pos rfl, if_pos hbige, hu_def e, if_neg heS, zero_add]
      · by_cases h3 : big k = true
        · have h4 : bigE k = true :=
            (hbigE k).mpr ⟨((hbig k).mp h3).1, ((hbig k).mp h3).2, h1⟩
          rw [if_pos h4, if_neg h1, if_pos h3, add_zero]
        · have h4 : ¬ (bigE k = true) := fun hb =>
            h3 ((hbig k).mpr ⟨((hbigE k).mp hb).1, ((hbigE k).mp hb).2.1⟩)
          rw [if_neg h4, if_neg h1, if_neg h3, add_zero]
    have hk1 : (∑ k, if bigE k then 1 else 0 : ℕ) + 1 ≤ (∑ k, if big k then 1 else 0 : ℕ) := by
      have he : (∑ k : Fin m, if k = e then 1 else 0 : ℕ) = 1 := by simp
      have hle : (∑ k, ((if bigE k then 1 else 0) + (if k = e then 1 else 0)) : ℕ) ≤
          (∑ k, if big k then 1 else 0 : ℕ) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h1 : k = e
        · rw [h1, if_neg hnE, if_pos rfl, if_pos hbige]
        · by_cases h3 : bigE k = true
          · have h4 : big k = true :=
              (hbig k).mpr ⟨((hbigE k).mp h3).1, ((hbigE k).mp h3).2.1⟩
            rw [if_pos h3, if_neg h1, if_pos h4]
          · rw [if_neg h3, if_neg h1]
            exact Nat.zero_le _
      rw [Finset.sum_add_distrib, he] at hle
      exact hle
    have hk2 : (∑ k, if big k then 1 else 0 : ℕ) ≤ (∑ k, if inC k then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h3 : big k = true
      · have h4 : inC k = true := (hinC k).mpr ((hbig k).mp h3).1
        rw [if_pos h3, if_pos h4]
      · rw [if_neg h3]
        exact Nat.zero_le _
    have m1 := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hk1
    have m2 := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hk2
    rw [pow_succ] at m1
    have A1 := B1 bigE s (w a) (by linarith [sum_bigE])
    have A2 := B3 big (w b) hbigw
    have c1 := mul_le_mul_of_nonneg_left A1 (sq_nonneg (1-s))
    have c2 := mul_le_mul_of_nonneg_left A2 (mul_nonneg hs0.le hq.le)
    have c3 := mul_le_mul_of_nonneg_left m1 hs0.le
    have c4 := mul_le_mul_of_nonneg_left m2 (sq_nonneg s)
    linear_combination c0 + c1 + c2 + c3 + c4 +
      ((1-s) * (T (w a) - (1-s)^(∑ k, if bigE k then 1 else 0 : ℕ))) * hrel

/-- The step when a coordinate `c` outside `S` is heavier than `w a` and enough coordinates
outside `S` are heavier than `w a` and than `w b`. The coordinate `c` together with any
other outside coordinate heavier than `w b` already exceeds `s`. -/
theorem peel_heavy (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i)
    (s : ℝ) (hs : s = w a + w b) (lo : 1/4 < s) (hi : s < 1/3)
    (hcS : c ∉ S) (hca : w a < w c)
    (hcnt : (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
        2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
      s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) ≤ (1-s) * (2-s)) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨-, -, B3, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  -- the same weights with the coordinate `c` removed
  obtain ⟨v, hv_def⟩ : ∃ v : Fin m → ℝ, ∀ k, v k = if k = c then 0 else u k :=
    ⟨fun k => if k = c then 0 else u k, fun _ => rfl⟩
  have hv : ∀ k, 0 ≤ v k := by
    intro k
    rw [hv_def k]
    split
    · exact le_rfl
    · exact hu k
  have hvc : v c = 0 := by rw [hv_def c, if_pos rfl]
  have huc : u c = w c := by rw [hu_def c, if_neg hcS]
  obtain ⟨-, -, B3v, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m v hv
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  obtain ⟨bigA, hbigA⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w a < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w a < w k), fun k => by simp⟩
  obtain ⟨bigB, hbigB⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k), fun k => by simp⟩
  obtain ⟨bigE, hbigE⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k ∧ k ≠ c) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k ∧ k ≠ c), fun k => by simp⟩
  have cntC : (∑ k, if inC k then 1 else 0 : ℕ) = (∑ i, if i ∉ S then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S
    · rw [if_pos ((hinC k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hinC k).mp hb)), if_neg h]
  have cntA : (∑ k, if bigA k then 1 else 0 : ℕ) =
      (∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w a < w k
    · rw [if_pos ((hbigA k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hbigA k).mp hb)), if_neg h]
  have cntB : (∑ k, if bigB k then 1 else 0 : ℕ) =
      (∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w b < w k
    · rw [if_pos ((hbigB k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hbigB k).mp hb)), if_neg h]
  have hnE : ¬ (bigE c = true) := fun hb => ((hbigE c).mp hb).2.2 rfl
  have hle : (∑ k, if bigB k then 1 else 0 : ℕ) ≤ (∑ k, if bigE k then 1 else 0 : ℕ) + 1 := by
    have he : (∑ k : Fin m, if k = c then 1 else 0 : ℕ) = 1 := by simp
    have h0 : (∑ k, if bigB k then 1 else 0 : ℕ) ≤
        (∑ k, ((if bigE k then 1 else 0) + (if k = c then 1 else 0)) : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h1 : k = c
      · have e1 : (if k = c then 1 else 0 : ℕ) = 1 := if_pos h1
        have e2 : (if bigB k = true then 1 else 0 : ℕ) ≤ 1 := by split <;> norm_num
        rw [e1]
        exact le_trans e2 (Nat.le_add_left 1 _)
      · by_cases h3 : bigB k = true
        · have h4 : bigE k = true :=
            (hbigE k).mpr ⟨((hbigB k).mp h3).1, ((hbigB k).mp h3).2, h1⟩
          simp [h3, h4, h1]
        · rw [if_neg h3]
          exact Nat.zero_le _
    rw [Finset.sum_add_distrib, he] at h0
    exact h0
  have mE := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hle
  rw [pow_succ] at mE
  -- the tail at `s` is at least `s` times the tail of `v` at `s - w c`
  have hG : ∀ (x : Fin m → Bool) (b' : Bool),
      (if s - w c < ∑ k, (if Function.update x c b' k then v k else 0) then (1:ℝ) else 0) =
        (if s - w c < ∑ k, (if x k then v k else 0) then 1 else 0) := by
    intro x b'
    have e : ∀ k, (if Function.update x c b' k then v k else 0) = (if x k then v k else 0) := by
      intro k
      by_cases hk : k = c
      · rw [hk, hvc]
        simp
      · rw [Function.update_apply, if_neg hk]
    simp only [e]
  have I := (integrate_coord s c
    (fun x => if s - w c < ∑ k, (if x k then v k else 0) then (1:ℝ) else 0) hG).1
  have split_c : ∀ x : Fin m → Bool, x c = true →
      (∑ k, (if x k then u k else 0)) = (∑ k, (if x k then v k else 0)) + w c := by
    intro x hx
    have he : (∑ k : Fin m, if k = c then w c else 0) = w c := by simp
    rw [← he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = c
    · rw [hk, if_pos hx, if_pos hx, if_pos rfl, hvc, huc, zero_add]
    · rw [hv_def k, if_neg hk, if_neg hk, add_zero]
  have hmono : (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) *
        (if s - w c < ∑ k, (if x k then v k else 0) then (1:ℝ) else 0))) ≤
      ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if s < ∑ k, (if x k then u k else 0) then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by split <;> linarith))
    by_cases hx : x c = true
    · by_cases hg : s - w c < ∑ k, (if x k then v k else 0)
      · have hwin : s < ∑ k, (if x k then u k else 0) := by rw [split_c x hx]; linarith
        rw [if_pos hx, if_pos hg, if_pos hwin]
        norm_num
      · rw [if_neg hg, mul_zero]
        split <;> norm_num
    · rw [if_neg hx, zero_mul]
      split <;> norm_num
  have Av := B3v bigE (s - w c) (fun k hk => by
    have h := (hbigE k).mp hk
    rw [hv_def k, if_neg h.2.2, hu_def k, if_neg h.1]
    linarith [h.2.1])
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ θ : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0)) = T θ :=
    ⟨fun θ => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B3 hmono ⊢
  have hTs : s * (1 - (1-s)^(∑ k, if bigE k then 1 else 0 : ℕ)) ≤ T s := by
    have h1 := mul_le_mul_of_nonneg_left Av hs0.le
    linarith [I, hmono]
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  have Aa := B3 bigA (w a) (fun k hk => by
    have h := (hbigA k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2)
  have Ab := B3 bigB (w b) (fun k hk => by
    have h := (hbigB k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2)
  rw [cntC] at A0
  rw [cntA] at Aa
  rw [cntB] at Ab mE
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  have ca := mul_le_mul_of_nonneg_left Aa (mul_nonneg hs0.le hq.le)
  have cb := mul_le_mul_of_nonneg_left Ab (mul_nonneg hs0.le hq.le)
  have cs := mul_le_mul_of_nonneg_left hTs (sq_nonneg (1-s))
  have cq := mul_le_mul_of_nonneg_left mE (mul_nonneg hs0.le hq.le)
  have ch := mul_le_mul_of_nonneg_left hcnt hs0.le
  linear_combination c0 + ca + cb + cs + cq + ch

/-- The step when a counting bound is at least `s`. For each of the thresholds `w a`, `w b`,
`s` a unit `c` and a number `r` of units with threshold `< r * c`; a coordinate outside `S`
counts one unit in `[c, 2c)` and two from `2c` on. -/
theorem peel_units (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i)
    (s : ℝ) (hs : s = w a + w b) (lo : 1/4 < s) (hi : s < 1/3)
    (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ)
    (F0 : ∀ k l, F k l 0 = 1) (F1 : ∀ r, F 0 0 (r+1) = 0)
    (F2 : ∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r)
    (F3 : ∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1))
    (pa : 0 < ca) (pb : 0 < cb) (ps : 0 < cs)
    (qa : w a < ra*ca) (qb : w b < rb*cb) (qs : s < rs*cs)
    (hcond : s ≤ s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨-, -, B3, B4⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ θ : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0)) = T θ :=
    ⟨fun θ => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B3 B4 ⊢
  -- `r` selected units of size `c` beat `θ`
  have unit : ∀ (θ c : ℝ) (r : ℕ), 0 < c → θ < r * c →
      F (∑ i, if i ∉ S ∧ c ≤ w i ∧ w i < 2*c then 1 else 0)
        (∑ i, if i ∉ S ∧ 2*c ≤ w i then 1 else 0) r ≤ T θ := by
    intro θ c r hc hθ
    obtain ⟨g1, hg1⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ c ≤ w k ∧ w k < 2*c) :=
      ⟨fun k => decide (k ∉ S ∧ c ≤ w k ∧ w k < 2*c), fun k => by simp⟩
    obtain ⟨g2, hg2⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ 2*c ≤ w k) :=
      ⟨fun k => decide (k ∉ S ∧ 2*c ≤ w k), fun k => by simp⟩
    have hd : ∀ k, g2 k = true → g1 k = false := by
      intro k hk
      apply Bool.eq_false_iff.mpr
      intro hk1
      exact absurd ((hg1 k).mp hk1).2.2 (not_lt.mpr ((hg2 k).mp hk).2)
    have h1 : ∀ k, g1 k = true → c ≤ u k := by
      intro k hk
      have h := (hg1 k).mp hk
      rw [hu_def k, if_neg h.1]
      exact h.2.1
    have h2 : ∀ k, g2 k = true → 2*c ≤ u k := by
      intro k hk
      have h := (hg2 k).mp hk
      rw [hu_def k, if_neg h.1]
      exact h.2
    have c1 : (∑ k, if g1 k then 1 else 0 : ℕ) =
        ∑ i, if i ∉ S ∧ c ≤ w i ∧ w i < 2*c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k ∉ S ∧ c ≤ w k ∧ w k < 2*c
      · rw [if_pos ((hg1 k).mpr h), if_pos h]
      · rw [if_neg (fun hb => h ((hg1 k).mp hb)), if_neg h]
    have c2 : (∑ k, if g2 k then 1 else 0 : ℕ) = ∑ i, if i ∉ S ∧ 2*c ≤ w i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k ∉ S ∧ 2*c ≤ w k
      · rw [if_pos ((hg2 k).mpr h), if_pos h]
      · rw [if_neg (fun hb => h ((hg2 k).mp hb)), if_neg h]
    have h := B4 F F0 F1 F2 F3 g1 g2 c r θ hc hd h1 h2 hθ
    rw [c1, c2] at h
    exact h
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  have cntC : (∑ k, if inC k then 1 else 0 : ℕ) = (∑ i, if i ∉ S then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S
    · rw [if_pos ((hinC k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hinC k).mp hb)), if_neg h]
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  rw [cntC] at A0
  have Aa := unit (w a) ca ra pa qa
  have Ab := unit (w b) cb rb pb qb
  have As := unit s cs rs ps qs
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  have ca' := mul_le_mul_of_nonneg_left Aa (mul_nonneg hs0.le hq.le)
  have cb' := mul_le_mul_of_nonneg_left Ab (mul_nonneg hs0.le hq.le)
  have cs' := mul_le_mul_of_nonneg_left As (sq_nonneg (1-s))
  linear_combination hcond + c0 + ca' + cb' + cs'

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H1 := by
  intro top heavier m w hm hw ht S
  dsimp only
  intro lo hi far light spread partners packed two
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp two
  wlog hba : w b ≤ w a generalizing a b
  · exact this b a hab.symm (hS.trans (Finset.pair_comm a b)) (le_of_lt (not_le.mp hba))
  have hsum : (∑ i ∈ S, w i) = w a + w b := by rw [hS, Finset.sum_pair hab]
  generalize hs : (∑ i ∈ S, w i) = s at *
  by_cases hU : ∃ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
      (∀ k l, F k l 0 = 1) ∧ (∀ r, F 0 0 (r+1) = 0) ∧
      (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) ∧
      (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) ∧
      0 < ca ∧ 0 < cb ∧ 0 < cs ∧ w a < ra*ca ∧ w b < rb*cb ∧ s < rs*cs ∧
      s ≤ s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs
  · obtain ⟨F, ca, cb, cs, ra, rb, rs, F0, F1, F2, F3, pa, pb, ps, qa, qb, qs, hle⟩ := hU
    exact peel_units m w S a b hab hS hw s hsum lo hi F ca cb cs ra rb rs F0 F1 F2 F3
      pa pb ps qa qb qs hle
  have hU' : ∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
      (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
      (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
      (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
      0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
      s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s :=
    fun F ca cb cs ra rb rs F0 F1 F2 F3 pa pb ps qa qb qs =>
      not_le.mp (fun hle =>
        hU ⟨F, ca, cb, cs, ra, rb, rs, F0, F1, F2, F3, pa, pb, ps, qa, qb, qs, hle⟩)
  by_cases tp : ∀ i, w i ≤ w a
  · by_cases d1 : (∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)
    · subst hs
      exact top m w S a b hab hS hba hm hw ht lo hi far light spread partners packed tp d1 hU'
    · obtain ⟨n1, n2⟩ := not_or.mp d1
      refine peel m w S a b hab hS hw s hsum lo hi (not_le.mp n1) ?_
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.mp hcon
      exact n2 ⟨not_lt.mp h1, fun e he hbe => not_lt.mp (fun h => h2 ⟨e, he, hbe, h⟩)⟩
  obtain ⟨c, hc⟩ := not_forall.mp tp
  have hca : w a < w c := not_le.mp hc
  have hcS : c ∉ S := by
    rw [hS]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h] at hca
      exact lt_irrefl _ hca
    · rw [Finset.mem_singleton.mp h] at hca
      exact lt_irrefl _ (lt_of_lt_of_le hca hba)
  by_cases hh : (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
        2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
      s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) ≤ (1-s) * (2-s)
  · exact peel_heavy m w S a b c hab hS hw s hsum lo hi hcS hca hh
  subst hs
  exact heavier m w S a b hab hS hba hm hw ht lo hi far light spread partners packed
    ⟨c, hca⟩ (not_le.mp hh) hU'

end OMA.R_arxiv_2606_30287_R2_H1_R1

/-!
# A simultaneous four-bin test for two critical weights

Consider the no-heavier-exterior step of #170243, with critical weights
A ≥ B and p = A+B. Color the exterior coordinates independently and uniformly
with four colors. For a bin of load z, integrate the two critical coordinates
at bias 1/4. Sixteen times its conditional probability of success takes
values 0, 1, 4, 7, 16 as z crosses the strict thresholds 0, B, A, p.

If every coloring has total score at least 16, averaging the four bins gives
success probability at least 1/4. The merged increasing-event inequality then
gives the result at bias p, with the event fixed. A coloring with score below
16 fits one of four maximal capacity profiles. The remaining steps impose
these profiles on the original exterior coordinates and retain every
hypothesis of the merged step. In particular, their capacity sums rule out
any counterexample when 2p−1/2 < B < 1−3p, for any number of coordinates.
-/

noncomputable section

open Finset

namespace OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![w b,w a,w a,w a] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![w b,w b,w a,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H3 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![0,w a,w a,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H4 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if y i = c then w i else 0) ≤
        ![0,w b,s,s] c) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

/-- A uniform four-colouring gives the product Bernoulli(1/4) law in each bin. -/
theorem four_colour_average {m : ℕ} (g : (Fin m → Bool) → ℝ)
    (h : ∀ y : Fin m → Fin 4,
      16 ≤ ∑ c : Fin 4, g (fun i => decide (y i = c))) :
    4 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x := by
  classical
  let d := fun _ : Fin 4 => (1/4:ℝ)
  have total : (∑ y : Fin m → Fin 4, ∏ i, d (y i)) = 1 := by
    rw [← Fintype.prod_sum]
    norm_num [d]
  have balance (c : Fin 4) : ∀ b : Bool,
      (∑ j : Fin 4, if decide (j = c) = b then d j else 0) =
        if b then (1/4:ℝ) else 1-1/4 := by
    apply OMA.R_arxiv_2606_30287_R2.balanced_of_true
    · norm_num [d]
    · simp [d]
  have marginal (c : Fin 4) :
      (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x) =
      ∑ y : Fin m → Fin 4, (∏ i, d (y i)) * g (fun i => decide (y i = c)) := by
    simpa only [balance c, Function.comp_def] using
      OMA.R_arxiv_2606_30287_R2.product_pushforward (I := Fin m)
        (fun j : Fin 4 => decide (j=c)) d g
  have dnonneg (y : Fin m → Fin 4) : 0 ≤ ∏ i, d (y i) :=
    Finset.prod_nonneg fun i _ => by norm_num [d]
  have bound := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (h y)
      (dnonneg y)
  simp_rw [Finset.mul_sum] at bound
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at bound
  simp_rw [← marginal] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at bound
  linarith only [bound]

/-- A deterministic bound for the four outside bins gives the exact strict-event bound
at every bias from one quarter up to one. -/
theorem quarter_pair_bound (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : 1/4 ≤ p) (hp' : p < 1)
    (hscore : ∀ y : Fin m → Fin 4,
      16 ≤ ∑ c : Fin 4, (let z := ∑ i ∈ Sᶜ, if y i = c then w i else 0
        (if 0 < z then (1:ℝ) else 0) + 3*(if w a < z then (1:ℝ) else 0) +
          3*(if w b < z then (1:ℝ) else 0) + 9*(if w a+w b < z then (1:ℝ) else 0))) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  let z (x : Fin m → Bool) := ∑ i ∈ Sᶜ, if x i then w i else 0
  let t (u : ℝ) (x : Fin m → Bool) := if u < z x then (1:ℝ) else 0
  let g (x : Fin m → Bool) := t 0 x + 3 * t (w a) x + 3 * t (w b) x + 9 * t (w a+w b) x
  have score := four_colour_average g (by simpa only [g,t,z,decide_eq_true_eq] using hscore)
  let q := (1/4:ℝ)
  let B (x : Fin m → Bool) := ∏ i, if x i then q else 1-q
  have score' : 4 ≤ (∑ x, B x * t 0 x) + 3*(∑ x, B x * t (w a) x) +
      3*(∑ x, B x * t (w b) x) + 9*(∑ x, B x * t (w a+w b) x) := by
    change 4 ≤ ∑ x, B x * (t 0 x + 3*t (w a) x + 3*t (w b) x + 9*t (w a+w b) x) at score
    simpa only [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum] using score
  have sab : ∑ i ∈ S, w i = w a + w b := by rw [hS]; simp [hab]
  let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) < z x)
  have base : q ≤ ∑ x : Fin m → Bool, B x * (if f x then (1:ℝ) else 0) := by
    simp only [f,decide_eq_true_eq,z,B]
    rw [OMA.R_arxiv_2606_30287_R2_H1_R1.pair_split m w q S a b hab hS, sab]
    change q ≤ q^2*(∑ x, B x * t 0 x) + q*(1-q)*((∑ x, B x*t (w a) x) +
      (∑ x, B x*t (w b) x)) + (1-q)^2*(∑ x, B x*t (w a+w b) x)
    dsimp only [q]
    linarith only [score']
  have mono : Monotone f := by
    intro x y hxy
    have hle (i : Fin m) : (if x i then w i else 0) ≤ (if y i then w i else 0) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    have hanti (i : Fin m) : (if y i then 0 else w i) ≤ (if x i then 0 else w i) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    by_cases won : (∑ i ∈ S, if x i then 0 else w i) < z x
    · have hy := lt_of_le_of_lt (Finset.sum_le_sum (s := S) (fun i _ => hanti i)) won
      have hz : z x ≤ z y := Finset.sum_le_sum (fun i _ => hle i)
      simp [f,won,hy.trans_le hz]
    · simp [f,won]
  simpa only [f,z,decide_eq_true_eq] using
    OMA.R_arxiv_2606_30287_R2.increasing_event_bound (p := q) (by norm_num [q]) hp hp' f mono base

/-- The score jumps only at the four strict thresholds. An upper bound on the
level of a bin therefore gives a closed upper bound on its load. -/
theorem score_levels (a b : ℝ) (y : Fin 4 → ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (bad : (∑ c, ((if 0 < y c then (1:ℝ) else 0) + 3*(if a < y c then (1:ℝ) else 0) +
      3*(if b < y c then (1:ℝ) else 0) + 9*(if a+b < y c then (1:ℝ) else 0))) < 16) :
    ∃ s : Fin 4 → Fin 5, (∑ j, (![0,1,4,7,16] (s j) : ℕ)) < 16 ∧
      ∀ (j : Fin 4) (k : Fin 5), k < 4 → s j ≤ k → y j ≤ ![0,b,a,a+b,a+b] k := by
  classical
  let s (j : Fin 4) : Fin 5 :=
    if a+b < y j then 4 else if a < y j then 3 else if b < y j then 2 else if 0 < y j then 1 else 0
  have hab : a ≤ a+b := by linarith
  have scores (j : Fin 4) : ((![0,1,4,7,16] (s j) : ℕ) : ℝ) =
      (if 0 < y j then (1:ℝ) else 0) + 3*(if a < y j then (1:ℝ) else 0) +
      3*(if b < y j then (1:ℝ) else 0) + 9*(if a+b < y j then (1:ℝ) else 0) := by
    have table : ∀ k : Fin 5, ((![0,1,4,7,16] k : ℕ) : ℝ) = (![0,1,4,7,16] k : ℝ) := by
      intro k
      fin_cases k <;> first | rfl | exact Nat.cast_zero | exact Nat.cast_one
    have h0 : (![0,1,4,7,16] (0:Fin 5) : ℝ) = 0 := rfl
    have h1 : (![0,1,4,7,16] (1:Fin 5) : ℝ) = 1 := rfl
    have h2 : (![0,1,4,7,16] (2:Fin 5) : ℝ) = 4 := rfl
    have h3 : (![0,1,4,7,16] (3:Fin 5) : ℝ) = 7 := rfl
    have h4 : (![0,1,4,7,16] (4:Fin 5) : ℝ) = 16 := rfl
    rw [table]
    dsimp only [s]
    split_ifs <;> simp only [h0,h1,h2,h3,h4] <;> linarith
  refine ⟨s, ?_, ?_⟩
  · simp_rw [← scores] at bad
    exact_mod_cast bad
  · intro j k hk hl
    dsimp only [s] at hl
    fin_cases k
    · change y j ≤ 0
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ b
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ a
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · change y j ≤ a+b
      split_ifs at hl <;> first | (exfalso; revert hl; decide) | linarith
    · exact False.elim ((by decide : ¬ (4 : Fin 5) < 4) hk)

/-- A permutation of the four bins converts an ordered list of capacity bounds
into a coloring with the corresponding capacity at each prescribed label. -/
theorem recolor_four_bins {m : ℕ} {w : Fin m → ℝ} {S : Finset (Fin m)}
    {y : Fin m → Fin 4} {cap : Fin 4 → ℝ} (e : Equiv.Perm (Fin 4))
    (h : ∀ j, (∑ i ∈ Sᶜ, if y i = j then w i else 0) ≤ cap (e j)) :
    ∀ c, (∑ i ∈ Sᶜ, if e (y i) = c then w i else 0) ≤ cap c := by
  intro c
  have h' := h (e.symm c)
  simpa only [Equiv.apply_symm_apply, e.eq_symm_apply] using h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sortedTable : ∀ i j k l : Fin 5, i≤j → j≤k → k≤l →
    (![0,1,4,7,16] : Fin 5 → ℕ) i + (![0,1,4,7,16] : Fin 5 → ℕ) j + (![0,1,4,7,16] : Fin 5 → ℕ) k + (![0,1,4,7,16] : Fin 5 → ℕ) l < 16 →
    (i≤1 ∧ j≤2 ∧ k≤2 ∧ l≤2) ∨ (i≤1 ∧ j≤1 ∧ k≤2 ∧ l≤3) ∨
    (i≤0 ∧ j≤2 ∧ k≤2 ∧ l≤3) ∨ (i≤0 ∧ j≤1 ∧ k≤3 ∧ l≤3) := by decide

/-- Four ordered capacities cover every subcritical score, up to relabeling colors. -/
theorem capacity_classes (s : Fin 4 → Fin 5) (hs : ∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (s j) < 16) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, s j ≤ (![1,2,2,2] : Fin 4 → Fin 5) (e j)) ∨ (∀ j, s j ≤ (![1,1,2,3] : Fin 4 → Fin 5) (e j)) ∨
      (∀ j, s j ≤ (![0,2,2,3] : Fin 4 → Fin 5) (e j)) ∨ (∀ j, s j ≤ (![0,1,3,3] : Fin 4 → Fin 5) (e j)) := by
  let e := Tuple.sort s
  let v := s ∘ e
  have hm : Monotone v := Tuple.monotone_sort s
  have he : (∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (v j)) = ∑ j, (![0,1,4,7,16] : Fin 5 → ℕ) (s j) := Equiv.sum_comp e (fun k => (![0,1,4,7,16] : Fin 5 → ℕ) (s k))
  have hh := he.trans_lt hs
  rw [Fin.sum_univ_four] at hh
  have hc := sortedTable (v 0) (v 1) (v 2) (v 3) (hm (by decide : (0:Fin 4)≤1))
    (hm (by decide : (1:Fin 4)≤2)) (hm (by decide : (2:Fin 4)≤3)) hh
  have transfer (c : Fin 4 → Fin 5) (h : ∀ j, v j ≤ c j) (j : Fin 4) : s j ≤ c (e.symm j) := by
    simpa [v] using h (e.symm j)
  refine ⟨e.symm, ?_⟩
  rcases hc with h | h | h | h
  · left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; right; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- Four loads whose total exceeds both possible losing capacities have
at least one full unit of conditional winning probability in aggregate. -/
theorem four_bin_score (a b : ℝ) (y : Fin 4 → ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (h₁ : 3*a+b < ∑ i, y i) (h₂ : 2*a+3*b < ∑ i, y i) :
    16 ≤ ∑ i, ((if 0 < y i then (1:ℝ) else 0) +
      3*(if a < y i then (1:ℝ) else 0) + 3*(if b < y i then (1:ℝ) else 0) +
      9*(if a+b < y i then (1:ℝ) else 0)) := by
  classical
  let hit (t : ℝ) (i : Fin 4) : ℕ := if t < y i then 1 else 0
  let count (t : ℝ) := ∑ i, hit t i
  have cast_hit (t : ℝ) (i : Fin 4) :
      (if t < y i then (1 : ℝ) else 0) = (hit t i : ℝ) := by
    by_cases h : t < y i <;> simp [hit, h]
  have count_cast (t : ℝ) : ∑ i, (hit t i : ℝ) = (count t : ℝ) := by
    simp [count]
  simp_rw [cast_hit, Finset.sum_add_distrib, ← Finset.mul_sum, count_cast]
  suffices H : 16 ≤ count 0 + 3 * count a + 3 * count b + 9 * count (a+b) by
    exact_mod_cast H
  by_contra! bad
  have anti {s t : ℝ} (h : s ≤ t) : count t ≤ count s := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [hit]
    split_ifs <;> (first | omega | linarith)
  have hA := anti hba
  have hB := anti hb
  have hP := anti (show a ≤ a+b by linarith)
  have h4 : count 0 ≤ 4 := by
    calc count 0 ≤ ∑ _i : Fin 4, 1 := by
          apply Finset.sum_le_sum
          intro i _
          dsimp [hit]
          split_ifs <;> omega
         _ = 4 := by simp
  have no_win : count (a+b) = 0 := by omega
  have bounded (i : Fin 4) : y i ≤ a+b := by
    by_contra! hi
    have one : hit (a+b) i = 1 := by simp [hit, hi]
    have le : hit (a+b) i ≤ count (a+b) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (hit (a+b) j)) (Finset.mem_univ i)
    omega
  have key : ∑ i, y i ≤ (a-b) * (count b : ℝ) + b * ((count 0 : ℝ) + (count a : ℝ)) := by
    calc ∑ i, y i ≤ ∑ i, ((a-b) * (hit b i : ℝ) + b * ((hit 0 i : ℝ) + (hit a i : ℝ))) := by
          apply Finset.sum_le_sum
          intro i _
          have := bounded i
          simp only [← cast_hit]
          split_ifs <;> linarith
         _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count_cast]
  have alternatives : (count b ≤ 2 ∧ count 0 + count a ≤ 5) ∨
      (count b ≤ 3 ∧ count 0 + count a ≤ 4) := by omega
  rcases alternatives with ⟨h,k⟩ | ⟨h,k⟩
  · have h' : (count b : ℝ) ≤ 2 := by exact_mod_cast h
    have k' : (count 0 : ℝ) + (count a : ℝ) ≤ 5 := by exact_mod_cast k
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left k' hb]
  · have h' : (count b : ℝ) ≤ 3 := by exact_mod_cast h
    have k' : (count 0 : ℝ) + (count a : ℝ) ≤ 4 := by exact_mod_cast k
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left k' hb]

/-- The total exterior mass rules out all four deficient profiles in this open region. -/
theorem two_weight_region {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hw : ∀ i, 0 ≤ w i) (hba : w b ≤ w a)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b)
    (hp : 1/4 ≤ p) (hp' : p < 1) (lower : 2*p-1/2 < w b) (upper : w b < 1-3*p) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  apply quarter_pair_bound m w S a b hab hS hw p hp hp'
  intro y
  let z (c : Fin 4) := ∑ i ∈ Sᶜ, if y i = c then w i else 0
  have hload : ∑ c, z c = 1-p := by
    have hsum : (∑ i ∈ S, w i) + ∑ i ∈ Sᶜ, w i = 1 :=
      (Finset.sum_add_sum_compl S w).trans htotal
    have hpS : ∑ i ∈ S, w i = p := by simp [hS, hab, hs]
    rw [hpS] at hsum
    calc
      ∑ c, z c = ∑ i ∈ Sᶜ, w i := by
        dsimp [z]
        rw [Finset.sum_comm]
        simp
      _ = 1-p := by linarith
  exact four_bin_score (w a) (w b) z (hw b) hba (by linarith) (by linarith)


theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2606_30287_R2_H1_R1.H1 := by
  classical
  intro h₁ h₂ h₃ h₄ m w S a b hab hS hba hm hw htotal p hp hp'
     hfar hsmall hspread hpartner hpack hmax hpeel hunits
  have sab : p = w a + w b := by simp [p,hS,hab]
  let load (y : Fin m → Fin 4) (j : Fin 4) := ∑ i ∈ Sᶜ, if y i = j then w i else 0
  let score (u : ℝ) := (if 0 < u then (1:ℝ) else 0) +
    3*(if w a < u then (1:ℝ) else 0) + 3*(if w b < u then (1:ℝ) else 0) +
    9*(if w a+w b < u then (1:ℝ) else 0)
  by_cases good : ∀ y : Fin m → Fin 4, 16 ≤ ∑ j, score (load y j)
  · exact quarter_pair_bound m w S a b hab hS (fun i => (hw i).le) p hp.le
        (lt_trans hp' (by norm_num)) good
  push Not at good
  obtain ⟨y, bad⟩ := good
  obtain ⟨s, hs, bound⟩ := score_levels (w a) (w b) (load y) (hw b).le hba bad
  let cap : Fin 5 → ℝ := ![0, w b, w a, w a+w b, w a+w b]
  have fit (K : Fin 4 → Fin 5) (V : Fin 4 → ℝ) (ceiling : ∀ j, K j < 4)
      (value : ∀ j, cap (K j) = V j)
      (perm : ∃ e : Equiv.Perm (Fin 4), ∀ j, s j ≤ K (e j)) :
      ∃ z : Fin m → Fin 4, ∀ c, (∑ i ∈ Sᶜ, if z i = c then w i else 0) ≤ V c := by
    obtain ⟨e, he⟩ := perm
    refine ⟨fun i => e (y i), recolor_four_bins e ?_⟩
    intro j
    rw [← value]
    exact bound j (K (e j)) (ceiling _) (he j)
  obtain ⟨e, h | h | h | h⟩ := capacity_classes s hs
  · apply h₁ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![1,2,2,2] ![w b,w a,w a,w a] (by decide) (by intro j; fin_cases j <;> rfl) ⟨e, h⟩
  · apply h₂ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![1,1,2,3] ![w b,w b,w a,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩
  · apply h₃ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![0,2,2,3] ![0,w a,w a,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩
  · apply h₄ m w S a b hab hS hba hm hw htotal hp hp' hfar hsmall hspread hpartner hpack hmax hpeel hunits
    exact fit ![0,1,3,3] ![0,w b,p,p] (by decide) (by intro j; fin_cases j <;> first | rfl | exact sab.symm) ⟨e, h⟩


end OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R1

end

/-!
# A revealed heavy exterior weight in the two-critical Bernoulli step

Let the critical weights be A ≥ B, with p = A+B. Expose a heaviest
coordinate C > A together with the two critical coordinates, and put D = p−C.
At bias 1/4, conditional on the remaining selected load z, the exact success
probability is (7+3g(z))/64. The six values of g are 0,1,4,7,10,19 at the
successive strict thresholds 0,D,B,A,p.

Color the remaining coordinates independently and uniformly in four colors.
A total score of at least 12 in every coloring proves the desired probability
bound, by averaging at 1/4 and applying the merged increasing-event theorem.
A deficient coloring fits one of four capacity vectors. Total mass excludes
two, leaving (D,D,D,A) and (D,D,B,B). In either case p > 2/7 and B > 1−3p.
The theorem heavy_through_two_sevenths proves the whole lower range without
using the merged partner, unit-count, or four-bin packing assumptions.
-/

noncomputable section

open Finset

namespace OMA.R_arxiv_2606_30287_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      2/7 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      c ∉ S → w a < w c → (∀ i, w i ≤ w c) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      1-3*s < w b → 2*w c ≤ 5*s-1-w b →
      (∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤
        ![s-w c,s-w c,s-w c,w a] j) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      2/7 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      c ∉ S → w a < w c → (∀ i, w i ≤ w c) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      1-3*s < w b → w c ≤ 3*s-1+2*w b →
      (∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤
        ![s-w c,s-w c,w b,w b] j) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

open Finset OMA.R_arxiv_2606_30287_R2_H1_R1

/-- Exact score at bias one quarter after revealing the marked pair and a
heavier exterior coordinate. All thresholds use strict exceedance. -/
theorem triple_quarter (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hba : w b ≤ w a) (hca : w a < w c) :
    64 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
      7 + 3 * ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
        (let z := ∑ i ∈ Sᶜ.erase c, if x i then w i else 0;
          (if 0 < z then (1:ℝ) else 0) +
          3 * ((if w a+w b-w c < z then (1:ℝ) else 0) + (if w b < z then (1:ℝ) else 0) +
            (if w a < z then (1:ℝ) else 0)) + 9 * (if w a+w b < z then (1:ℝ) else 0)) := by
  classical
  let outsideLoad (n : ℕ) (v : Fin n → ℝ) (A : Finset (Fin n)) (k : Fin n) (y : Fin n → Bool) : ℝ :=
    ∑ i ∈ Aᶜ.erase k, if y i then v i else 0
  let selectorScore (u v h z : ℝ) : ℝ :=
    (if 0 < z then (1:ℝ) else 0) +
    3 * ((if u+v-h < z then (1:ℝ) else 0) + (if v < z then (1:ℝ) else 0) +
      (if u < z then (1:ℝ) else 0)) + 9 * (if u+v < z then (1:ℝ) else 0)
  let s : ℝ := 1/4
  let B (x : Fin m → Bool) := ∏ i, if x i then s else 1-s
  let I (u : ℝ) (x : Fin m → Bool) := if u < outsideLoad m w S c x then (1:ℝ) else 0
  let T (u : ℝ) := ∑ x : Fin m → Bool, B x * I u x
  let U (u : ℝ) := ∑ x : Fin m → Bool, B x *
    (if u < ∑ i ∈ Sᶜ, if x i then w i else 0 then (1:ℝ) else 0)
  have inv (u : ℝ) (x : Fin m → Bool) (v : Bool) :
      I u (Function.update x c v) = I u x := by
    have same : outsideLoad m w S c (Function.update x c v) = outsideLoad m w S c x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [I, same]
  have split_tail (u : ℝ) : U u = (1-s)*T u + s*T (u-w c) := by
    have neg := (integrate_coord s c (I u) (inv u)).2
    have pos := (integrate_coord s c (I (u-w c)) (inv (u-w c))).1
    change (∑ x, B x * ((if x c then 0 else 1) * I u x)) = (1-s)*T u at neg
    change (∑ x, B x * ((if x c then 1 else 0) * I (u-w c) x)) = s*T (u-w c) at pos
    rw [← neg, ← pos, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have whole : (∑ i ∈ Sᶜ, if x i then w i else 0) =
        (if x c then w c else 0) + outsideLoad m w S c x :=
      (Finset.add_sum_erase Sᶜ _ (Finset.mem_compl.mpr hc)).symm
    rw [whole]
    have shifted : u < w c + outsideLoad m w S c x ↔ u-w c < outsideLoad m w S c x := by
      constructor <;> intro h <;> linarith
    cases x c <;> simp [I, shifted]
  have normalized : ∑ x : Fin m → Bool, B x = 1 := by
    change (∑ x : Fin m → Bool, ∏ i, if x i then s else 1-s) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Bool) => if v then s else 1-s)]
    simp
  have below (u : ℝ) (hu : u < 0) : T u = 1 := by
    have hit (x : Fin m → Bool) : I u x = 1 := by
      apply if_pos
      apply hu.trans_le
      exact Finset.sum_nonneg (fun i _ => by split <;> simp [hw i])
    simpa only [T, hit, mul_one] using normalized
  have collect : (∑ x : Fin m → Bool, B x *
      selectorScore (w a) (w b) (w c) (outsideLoad m w S c x)) =
      T 0 + 3*(T (w a+w b-w c)+T (w b)+T (w a)) + 9*T (w a+w b) := by
    dsimp only [selectorScore, T, I]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsum : ∑ i ∈ S, w i = w a + w b := by rw [hS, Finset.sum_pair hab]
  rw [pair_split m w s S a b hab hS, hsum]
  change 64*(s^2*U 0 + s*(1-s)*(U (w a)+U (w b))+(1-s)^2*U (w a+w b)) =
      7 + 3*(∑ x : Fin m → Bool, B x *
        selectorScore (w a) (w b) (w c) (outsideLoad m w S c x))
  rw [collect, split_tail, split_tail, split_tail, split_tail,
    below (0-w c) (by linarith [hw a]), below (w a-w c) (by linarith),
    below (w b-w c) (by linarith)]
  dsimp only [s]
  ring

open Finset

/-- A uniform four-colouring gives the product Bernoulli(1/4) law in each bin. -/
theorem quarter_colour_average {m : ℕ} (g : (Fin m → Bool) → ℝ)
    (h : ∀ y : Fin m → Fin 4,
      12 ≤ ∑ c : Fin 4, g (fun i => decide (y i = c))) :
    3 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x := by
  classical
  let d := fun _ : Fin 4 => (1/4:ℝ)
  have total : (∑ y : Fin m → Fin 4, ∏ i, d (y i)) = 1 := by
    rw [← Fintype.prod_sum]
    norm_num [d]
  have balance (c : Fin 4) : ∀ b : Bool,
      (∑ j : Fin 4, if decide (j = c) = b then d j else 0) =
        if b then (1/4:ℝ) else 1-1/4 := by
    apply OMA.R_arxiv_2606_30287_R2.balanced_of_true
    · norm_num [d]
    · simp [d]
  have marginal (c : Fin 4) :
      (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) * g x) =
      ∑ y : Fin m → Fin 4, (∏ i, d (y i)) * g (fun i => decide (y i = c)) := by
    simpa only [balance c, Function.comp_def] using
      OMA.R_arxiv_2606_30287_R2.product_pushforward (I := Fin m)
        (fun j : Fin 4 => decide (j=c)) d g
  have dnonneg (y : Fin m → Fin 4) : 0 ≤ ∏ i, d (y i) :=
    Finset.prod_nonneg fun i _ => by norm_num [d]
  have bound := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (h y)
      (dnonneg y)
  simp_rw [Finset.mul_sum] at bound
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at bound
  simp_rw [← marginal] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at bound
  linarith only [bound]


/-- The three marked coordinates are integrated against the quarter-biased product law.
The residual colour-score criterion propagates to each larger target bias. -/
theorem heavy_colour_transfer (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m))
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 1/4 ≤ p) (hp' : p < 1)
    (g : (Fin m → Bool) → ℝ)
    (hid : 64 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
      7 + 3 * (∑ x : Fin m → Bool, (∏ i, if x i then (1/4:ℝ) else 1-1/4) *
        g x))
    (hscore : ∀ y : Fin m → Fin 4, 12 ≤ ∑ j : Fin 4,
      g (fun i => decide (y i = j))) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  let q := (1/4:ℝ)
  let z (x : Fin m → Bool) := ∑ i ∈ Sᶜ, if x i then w i else 0
  let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) < z x)
  have score := quarter_colour_average g hscore
  have base : q ≤ ∑ x : Fin m → Bool, (∏ i, if x i then q else 1-q) *
      (if f x then (1:ℝ) else 0) := by
    simp only [q, f, z, decide_eq_true_eq]
    linarith only [hid, score]
  have mono : Monotone f := by
    intro x y hxy
    have hle (i : Fin m) : (if x i then w i else 0) ≤ (if y i then w i else 0) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    have hanti (i : Fin m) : (if y i then 0 else w i) ≤ (if x i then 0 else w i) := by
      have hi := hxy i
      cases hx : x i <;> cases hy : y i <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) hi)
    by_cases won : (∑ i ∈ S, if x i then 0 else w i) < z x
    · have hy := lt_of_le_of_lt (Finset.sum_le_sum (s := S) (fun i _ => hanti i)) won
      have hz : z x ≤ z y := Finset.sum_le_sum (fun i _ => hle i)
      simp [f,won,hy.trans_le hz]
    · simp [f,won]
  simpa only [f,z,decide_eq_true_eq] using
    OMA.R_arxiv_2606_30287_R2.increasing_event_bound (p := q) (by norm_num [q]) hp hp' f mono base

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem sortedTable : ∀ i j k l : Fin 6, i≤j → j≤k → k≤l →
    (![0,1,4,7,10,19] : Fin 6 → ℕ) i + (![0,1,4,7,10,19] : Fin 6 → ℕ) j + (![0,1,4,7,10,19] : Fin 6 → ℕ) k + (![0,1,4,7,10,19] : Fin 6 → ℕ) l < 12 →
    (i≤0 ∧ j≤0 ∧ k≤1 ∧ l≤4) ∨ (i≤0 ∧ j≤0 ∧ k≤2 ∧ l≤3) ∨
    (i≤1 ∧ j≤1 ∧ k≤1 ∧ l≤3) ∨ (i≤1 ∧ j≤1 ∧ k≤2 ∧ l≤2) := by decide

/-- Four ordered capacities cover every subcritical score, up to relabeling colors. -/
private theorem heavyCapacityClasses (s : Fin 4 → Fin 6) (hs : ∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (s j) < 12) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, s j ≤ (![0,0,1,4] : Fin 4 → Fin 6) (e j)) ∨ (∀ j, s j ≤ (![0,0,2,3] : Fin 4 → Fin 6) (e j)) ∨
      (∀ j, s j ≤ (![1,1,1,3] : Fin 4 → Fin 6) (e j)) ∨ (∀ j, s j ≤ (![1,1,2,2] : Fin 4 → Fin 6) (e j)) := by
  let e := Tuple.sort s
  let v := s ∘ e
  have hm : Monotone v := Tuple.monotone_sort s
  have he : (∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (v j)) = ∑ j, (![0,1,4,7,10,19] : Fin 6 → ℕ) (s j) := Equiv.sum_comp e (fun k => (![0,1,4,7,10,19] : Fin 6 → ℕ) (s k))
  have hh := he.trans_lt hs
  rw [Fin.sum_univ_four] at hh
  have hc := sortedTable (v 0) (v 1) (v 2) (v 3) (hm (by decide : (0:Fin 4)≤1))
    (hm (by decide : (1:Fin 4)≤2)) (hm (by decide : (2:Fin 4)≤3)) hh
  have transfer (c : Fin 4 → Fin 6) (h : ∀ j, v j ≤ c j) (j : Fin 4) : s j ≤ c (e.symm j) := by
    simpa [v] using h (e.symm j)
  refine ⟨e.symm, ?_⟩
  rcases hc with h | h | h | h
  · left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; left; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · right; right; right; apply transfer; intro j; fin_cases j; exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]

set_option maxHeartbeats 1200000 in
/-- Pointwise four-bin obstruction after exposing the two critical weights and one heavy
exterior weight. The threshold comparisons in the score are all strict, so the
capacities in the conclusion are closed. -/
theorem bad_heavy_profiles (a b d p : ℝ) (y : Fin 4 → ℝ)
    (hd : 0 ≤ d) (hdb : d ≤ b) (hba : b ≤ a) (hap : a ≤ p)
    (bad : (∑ j, ((if 0 < y j then (1:ℝ) else 0) +
      3*((if d < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0))) < 12) :
    ∃ e : Equiv.Perm (Fin 4), (∀ j, y j ≤ ![0,0,d,p] (e j)) ∨
      (∀ j, y j ≤ ![0,0,b,a] (e j)) ∨ (∀ j, y j ≤ ![d,d,d,a] (e j)) ∨
      (∀ j, y j ≤ ![d,d,b,b] (e j)) := by
  let s (j : Fin 4) : Fin 6 := if p < y j then 5 else if a < y j then 4 else
    if b < y j then 3 else if d < y j then 2 else if 0 < y j then 1 else 0
  have step (j : Fin 4) : ((![0,1,4,7,10,19] (s j) : ℕ) : ℝ) =
      (if 0 < y j then (1:ℝ) else 0) +
      3*((if d < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0) := by
    have cast (k : Fin 6) : ((![0,1,4,7,10,19] k : ℕ) : ℝ) = (![0,1,4,7,10,19] k : ℝ) := by
      fin_cases k <;> first | rfl | exact Nat.cast_zero | exact Nat.cast_one
    have t0 : (![0,1,4,7,10,19] (0:Fin 6) : ℝ) = 0 := rfl
    have t1 : (![0,1,4,7,10,19] (1:Fin 6) : ℝ) = 1 := rfl
    have t2 : (![0,1,4,7,10,19] (2:Fin 6) : ℝ) = 4 := rfl
    have t3 : (![0,1,4,7,10,19] (3:Fin 6) : ℝ) = 7 := rfl
    have t4 : (![0,1,4,7,10,19] (4:Fin 6) : ℝ) = 10 := rfl
    have t5 : (![0,1,4,7,10,19] (5:Fin 6) : ℝ) = 19 := rfl
    rw [cast]
    dsimp only [s]
    split_ifs <;> simp only [t0,t1,t2,t3,t4,t5] <;> linarith
  have bound (j : Fin 4) (k : Fin 6) (hk : k<5) (hjk : s j ≤ k) : y j ≤ ![0,d,b,a,p,p] k := by
    dsimp only [s] at hjk
    fin_cases k
    · change y j ≤ 0
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ d
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ b
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ a
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · change y j ≤ p
      split_ifs at hjk <;> first | (exfalso; revert hjk; decide) | linarith
    · exact False.elim ((by decide : ¬ (5 : Fin 6) < 5) hk)
  simp_rw [← step] at bad
  have hn : (∑ j, (![0,1,4,7,10,19] (s j) : ℕ)) < 12 := by exact_mod_cast bad
  obtain ⟨e,h⟩ := heavyCapacityClasses s hn
  refine ⟨e, ?_⟩
  rcases h with h | h | h | h
  · left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 0,0,1,4 ] : Fin 4 → Fin 6) k) : y j ≤ ![0,0,d,p] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 0,0,2,3 ] : Fin 4 → Fin 6) k) : y j ≤ ![0,0,b,a] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; right; left
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 1,1,1,3 ] : Fin 4 → Fin 6) k) : y j ≤ ![d,d,d,a] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H
  · right; right; right
    intro j
    have H := h j
    have lifting (k : Fin 4) (hjk : s j ≤ (![ 1,1,2,2 ] : Fin 4 → Fin 6) k) : y j ≤ ![d,d,b,b] k := by
      fin_cases k <;> exact bound j _ (by decide) hjk
    exact lifting (e j) H

open Finset

/-- A deficient conditional score forces one of two explicit packings of the
remaining coordinates and a bias strictly above two sevenths. -/
theorem heavy_deficient (a b c p : ℝ) (y : Fin 4 → ℝ)
    (hs : a+b=p) (hb : 0<b) (hba : b≤a) (hac : a<c) (hcp : c<p) (hp : p<1/3)
    (ht : ∑ j, y j=1-p-c)
    (bad : (∑ j, ((if 0 < y j then (1:ℝ) else 0) +
      3*((if p-c < y j then 1 else 0)+(if b < y j then 1 else 0)+(if a < y j then 1 else 0)) +
      9*(if p < y j then 1 else 0))) < 12) :
    2/7 < p ∧ 1-3*p < b ∧
      ((2*c ≤ 5*p-1-b ∧ ∃ e : Equiv.Perm (Fin 4), ∀ j, y j ≤ ![p-c,p-c,p-c,a] (e j)) ∨
       (c ≤ 3*p-1+2*b ∧ ∃ e : Equiv.Perm (Fin 4), ∀ j, y j ≤ ![p-c,p-c,b,b] (e j))) := by
  obtain ⟨e,h⟩ := bad_heavy_profiles a b (p-c) p y (by linarith) (by linarith) hba (by linarith only [hs,hb]) bad
  have total (v : Fin 4 → ℝ) (h : ∀ j, y j ≤ v (e j)) : 1-p-c ≤ v 0 + v 1 + v 2 + v 3 := by
    have u := sum_le_sum (s := univ) (fun j _ => h j)
    rw [ht, Equiv.sum_comp e v, Fin.sum_univ_four] at u
    exact u
  rcases h with h | h | h | h
  · have u := total _ h
    change 1-p-c ≤ 0+0+(p-c)+p at u
    linarith
  · have u := total _ h
    change 1-p-c ≤ 0+0+b+a at u
    linarith
  · have u := total _ h
    change 1-p-c ≤ (p-c)+(p-c)+(p-c)+a at u
    refine ⟨by linarith, by linarith, Or.inl ⟨by linarith, e, h⟩⟩
  · have u := total _ h
    change 1-p-c ≤ (p-c)+(p-c)+b+b at u
    refine ⟨by linarith, by linarith, Or.inr ⟨by linarith, e, h⟩⟩


open Finset

/-- Removing both marked coordinates and the revealed exterior one leaves total mass 1-p-C. -/
theorem residual_load_sum {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (c : Fin m)
    (hc : c ∉ S) (htotal : ∑ i, w i = 1) (p : ℝ) (hs : ∑ i ∈ S, w i = p)
    (y : Fin m → Fin 4) :
    (∑ j : Fin 4, ∑ i ∈ Sᶜ.erase c, if y i = j then w i else 0) = 1-p-w c := by
  classical
  have hcomp := (Finset.sum_add_sum_compl S w).trans htotal
  have herase := Finset.sum_erase_add Sᶜ w (Finset.mem_compl.mpr hc)
  rw [hs] at hcomp
  rw [Finset.sum_comm]
  simpa using (show ∑ i ∈ Sᶜ.erase c, w i = 1 - p - w c by linarith)

/-- Reassigning bin labels realizes ordered capacities on the remaining coordinates. -/
theorem relabel_bins {m : ℕ} {w : Fin m → ℝ} {R : Finset (Fin m)} {y : Fin m → Fin 4}
    {cap : Fin 4 → ℝ} (e : Equiv.Perm (Fin 4))
    (h : ∀ j, (∑ i ∈ R, if y i = j then w i else 0) ≤ cap (e j)) :
    ∃ z : Fin m → Fin 4, ∀ j, (∑ i ∈ R, if z i = j then w i else 0) ≤ cap j := by
  refine ⟨fun i => e (y i), ?_⟩
  intro j
  simpa only [Equiv.apply_symm_apply, e.eq_symm_apply] using h (e.symm j)

/-- Any weight strictly above the critical pair's maximum gives a heaviest exterior witness. -/
theorem max_heavy {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hS : S = {a,b}) (hba : w b ≤ w a) (hheavy : ∃ i, w a < w i) :
    ∃ c, c ∉ S ∧ w a < w c ∧ ∀ i, w i ≤ w c := by
  classical
  obtain ⟨k, hk⟩ := hheavy
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image Finset.univ w ⟨k, Finset.mem_univ _⟩
  have hbig := hk.trans_le (hmax k (Finset.mem_univ _))
  refine ⟨c, ?_, hbig, fun i => hmax i (Finset.mem_univ _)⟩
  rw [hS]
  intro hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact (lt_irrefl _ hbig)
  · have hcb := Finset.mem_singleton.mp hc
    exact (not_lt_of_ge hba) (hcb ▸ hbig)

/-- At any bias in the merged range, failure forces these two explicit packing
problems for every chosen heavy exterior coordinate. -/
theorem heavy_obstruction {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a+w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hp' : p < 1/3)
    (fail : ¬ p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) :
    2/7 < p ∧ 1-3*p < w b ∧
      ((2*w c ≤ 5*p-1-w b ∧ ∃ z : Fin m → Fin 4, ∀ j,
          (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤ ![p-w c,p-w c,p-w c,w a] j) ∨
       (w c ≤ 3*p-1+2*w b ∧ ∃ z : Fin m → Fin 4, ∀ j,
          (∑ i ∈ Sᶜ.erase c, if z i = j then w i else 0) ≤ ![p-w c,p-w c,w b,w b] j)) := by
  classical
  let score (z : ℝ) := (if 0 < z then (1:ℝ) else 0) +
    3*((if p-w c < z then 1 else 0)+(if w b < z then 1 else 0)+(if w a < z then 1 else 0)) +
    9*(if p < z then 1 else 0)
  let load (y : Fin m → Fin 4) (j : Fin 4) := ∑ i ∈ Sᶜ.erase c, if y i = j then w i else 0
  have ng : ¬ ∀ y : Fin m → Fin 4, 12 ≤ ∑ j, score (load y j) := by
    intro good
    apply fail
    let g (x : Fin m → Bool) := score (∑ i ∈ Sᶜ.erase c, if x i then w i else 0)
    apply heavy_colour_transfer m w S hw p hp (lt_trans hp' (by norm_num)) g
    · simpa only [g, score, hs] using triple_quarter m w S a b c hab hS hc hw hba hca
    · simpa only [g, load, decide_eq_true_eq] using good
  push Not at ng
  obtain ⟨y, bad⟩ := ng
  have hsum := residual_load_sum w S c hc htotal p (by simp [hS, hab, hs]) y
  obtain ⟨hr, hb', h | h⟩ :=
    heavy_deficient (w a) (w b) (w c) p (load y) hs.symm hb hba hca hcp hp' hsum bad
  · obtain ⟨hcut,e,he⟩ := h
    exact ⟨hr, hb', Or.inl ⟨hcut, relabel_bins (R := Sᶜ.erase c) (y := y) e he⟩⟩
  · obtain ⟨hcut,e,he⟩ := h
    exact ⟨hr, hb', Or.inr ⟨hcut, relabel_bins (R := Sᶜ.erase c) (y := y) e he⟩⟩

/-- The entire heavy-exterior case through bias 2/7. Only the ordering, total
mass, and a heavy exterior coordinate of weight below p are needed. -/
theorem heavy_through_two_sevenths {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a,b}) (hc : c ∉ S) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a+w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hr : p ≤ 2/7) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  by_contra fail
  have obstruction := heavy_obstruction w S a b c hab hS hc hw hb hba hca htotal p hs hcp hp
    (lt_of_le_of_lt hr (by norm_num)) fail
  exact (not_lt_of_ge hr) obstruction.1

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ m w S a b hab hS hba hm hw htotal p hp hp' hfar hsmall hspread hpartner
    hpack hheavy hcount hunits
  obtain ⟨c, hc, hca, hmax⟩ := max_heavy w S a b hS hba hheavy
  have hs : p = w a+w b := by simp [p,hS,hab]
  by_contra fail
  obtain ⟨hr,hb',h | h⟩ := heavy_obstruction w S a b c hab hS hc (fun i => (hw i).le)
    (hw b) hba hca htotal p hs (hsmall c) hp.le hp' fail
  · exact fail (h₁ m w S a b c hab hS hba hm hw htotal hr hp' hfar hsmall hspread hpartner
      hpack hc hca hmax hcount hunits hb' h.1 h.2)
  · exact fail (h₂ m w S a b c hab hS hba hm hw htotal hr hp' hfar hsmall hspread hpartner
      hpack hc hca hmax hcount hunits hb' h.1 h.2)

end OMA.R_arxiv_2606_30287_R2_H1_R1_H2_R1

end

namespace BernoulliCriticalPair

open Finset

/-- Probability of strict exceedance for independent Bernoulli(p) bits. -/
@[expose] noncomputable def strictTail {m : ℕ} (w : Fin m → ℝ) (p : ℝ) : ℝ :=
  ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
    (if p < ∑ i, if x i then w i else 0 then 1 else 0)

private theorem strictTail_critical {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (S : Finset (Fin m)) (hs : ∑ i ∈ S, w i = p) :
    strictTail w p = ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  unfold strictTail
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  have hsplit := Finset.sum_add_sum_compl S (fun i => if x i then w i else 0)
  have hcrit : (∑ i ∈ S, if x i then 0 else w i) + (∑ i ∈ S, if x i then w i else 0) = p := by
    rw [← Finset.sum_add_distrib, ← hs]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  have hev : (p < ∑ i, if x i then w i else 0) ↔
      (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 := by
    constructor <;> intro h <;> linarith only [hsplit, hcrit, h]
  by_cases h : p < ∑ i, if x i then w i else 0
  · simp only [if_pos h, if_pos (hev.mp h)]
  · simp only [if_neg h, if_neg (mt hev.mpr h)]

/-- A heavier third weight gives the strict bound throughout [1/4, 2/7]. -/
theorem heavy_through_two_sevenths {m : ℕ} (w : Fin m → ℝ) (a b c : Fin m)
    (hab : a ≠ b) (hca' : c ≠ a) (hcb : c ≠ b) (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < w b) (hba : w b ≤ w a) (hca : w a < w c)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b) (hcp : w c < p)
    (hp : 1/4 ≤ p) (hr : p ≤ 2/7) : p ≤ strictTail w p := by
  classical
  let S : Finset (Fin m) := {a,b}
  have hm : c ∉ S := by simp [S, hca', hcb]
  have hs' : ∑ i ∈ S, w i = p := by simp [S, hab, hs]
  rw [strictTail_critical w p S hs']
  exact OMA.R_arxiv_2606_30287_R2_H1_R1_H2_R1.heavy_through_two_sevenths
    w S a b c hab rfl hm hw hb hba hca htotal p hs hcp hp hr

/-- A strict bound in the interior region, with no exterior-weight restriction. -/
theorem critical_pair_region {m : ℕ} (w : Fin m → ℝ) (a b : Fin m)
    (hab : a ≠ b) (hw : ∀ i, 0 ≤ w i) (hba : w b ≤ w a)
    (htotal : ∑ i, w i = 1) (p : ℝ) (hs : p = w a + w b)
    (hp : 1/4 ≤ p) (hp' : p < 1) (lower : 2*p-1/2 < w b) (upper : w b < 1-3*p) :
    p ≤ strictTail w p := by
  classical
  let S : Finset (Fin m) := {a,b}
  have hs' : ∑ i ∈ S, w i = p := by simp [S, hab, hs]
  rw [strictTail_critical w p S hs']
  exact OMA.R_arxiv_2606_30287_R2_H1_R1_H1_R1.two_weight_region
    w S a b hab rfl hw hba htotal p hs hp hp' lower upper

end BernoulliCriticalPair
