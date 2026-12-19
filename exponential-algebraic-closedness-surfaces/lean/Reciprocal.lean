module
public import Lifting
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

variable {P : Eqn} {m : ℕ}

def reverseBase (P : Eqn) (m : ℕ) : Eqn :=
  P.sum fun i p => monomial i (reflect (m * (P.natDegree-i)) p)

theorem rev_coeff (P : Eqn) (m i : ℕ) :
    (reverseBase P m).coeff i = reflect (m * (P.natDegree-i)) (P.coeff i) := by
  classical
  simp [reverseBase,coeff_monomial,Polynomial.sum_def]
  intro h
  rw [h,reflect_zero]

theorem rev_monic (hm : P.Monic) (m : ℕ) : (reverseBase P m).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one P.natDegree
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [rev_coeff,coeff_eq_zero_of_natDegree_lt hN,reflect_zero]
  · rw [rev_coeff,tsub_self,mul_zero,hm.coeff_natDegree]
    simp

def weight (P : Eqn) := P.support.sup fun i => (P.coeff i).natDegree

theorem bounded_coeff (hm : P.Monic) (i : ℕ) :
    (P.coeff i).natDegree ≤ weight P * (P.natDegree-i) := by
  by_cases he : i = P.natDegree
  · simp [he,hm.coeff_natDegree]
  by_cases h : P.coeff i = 0
  · simp [h]
  have hi : i < P.natDegree := lt_of_le_of_ne (le_natDegree_of_ne_zero h) he
  exact le_trans (Finset.le_sup (f := fun i => (P.coeff i).natDegree) (mem_support_iff.mpr h))
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi))

theorem eval_reflected (p : ℂ[X]) (h : p.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (reflect m p).eval z = p.eval z⁻¹ * z^m := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ m p h
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,inv_pow,← div_eq_mul_inv] at he
  exact (div_eq_iff (pow_ne_zero _ hz)).mp he

theorem spec_rev (hm : P.Monic) {z : ℂ} (hz : z ≠ 0) :
    spec (reverseBase P (weight P)) z = (spec P z⁻¹).scaleRoots (z ^ weight P) := by
  ext i
  rw [coeff_scaleRoots,spec,spec,coeff_map,rev_coeff,coeff_map,coe_evalRingHom,coe_evalRingHom,
    hm.natDegree_map,eval_reflected _ (bounded_coeff hm i) hz,pow_mul]

theorem scale_deriv (Q : ℂ[X]) (s w : ℂ) :
    (Q.scaleRoots s).derivative.eval (s*w) * s = s ^ Q.natDegree * Q.derivative.eval w := by
  have h : HasDerivAt (fun x : ℂ => (Q.scaleRoots s).eval (s*x))
      (((Q.scaleRoots s).derivative.eval (s*w)) * s) w := by
    simpa using! ((Q.scaleRoots s).hasDerivAt (s*w)).comp (h := fun x => s*x) w
      ((hasDerivAt_id' w).const_mul s)
  simp only [scaleRoots_eval_mul] at h
  exact h.unique ((Q.hasDerivAt w).const_mul _)

def move (P : Eqn) (a : ℂ) := P.map (compRingHom (X + C a))

theorem spec_move (P : Eqn) (a z : ℂ) : spec (move P a) z = spec P (z+a) := by
  ext i
  simp [spec,move,coeff_map,eval_comp]


open scoped OnePoint
abbrev Sphere := OnePoint ℂ
def base (a : Sphere) : ℂ → ℂ := a.elim (·⁻¹) (fun c z => z+c)
def scale (P : Eqn) (a : Sphere) : ℂ → ℂ := a.elim (· ^ weight P) (fun _ _ => 1)
def eqn (P : Eqn) (a : Sphere) : Eqn := a.elim (reverseBase P (weight P)) (move P)

theorem base_inj (a : Sphere) : Function.Injective (base a) := by
  cases a using OnePoint.rec with
  | infty => exact inv_injective
  | coe c => exact fun _ _ he => add_right_cancel he

theorem scale_nz (P : Eqn) (a : Sphere) {z : ℂ} (hz : z ≠ 0) : scale P a z ≠ 0 := by
  cases a using OnePoint.rec with
  | infty => exact pow_ne_zero _ hz
  | coe c => exact one_ne_zero

theorem eqn_monic (hm : P.Monic) (a : Sphere) : (eqn P a).Monic := by
  cases a using OnePoint.rec with
  | infty => exact rev_monic hm _
  | coe c => exact hm.map _

theorem spec_chart (hm : P.Monic) (a : Sphere) {z : ℂ} (hz : z ≠ 0) :
    spec (eqn P a) z = (spec P (base a z)).scaleRoots (scale P a z) := by
  cases a using OnePoint.rec with
  | infty => exact spec_rev hm hz
  | coe c =>
    change spec (move P c) z = (spec P (z+c)).scaleRoots 1
    rw [spec_move]
    ext i
    simp

theorem root_chart (hm : P.Monic) (a : Sphere) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    val (eqn P a) z (scale P a z * w) = 0 ↔ val P (base a z) w = 0 := by
  rw [val,spec_chart hm a hz,scaleRoots_eval_mul]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (scale_nz _ _ hz)))

theorem regular_chart (hm : P.Monic) (a : Sphere) {z : ℂ} (hz : z ≠ 0)
    (h : Regular P (base a z)) : Regular (eqn P a) z := by
  intro y hy hd
  let s := scale P a z
  have hs : s ≠ 0 := scale_nz _ _ hz
  let w := y / s
  have he : s * w = y := mul_div_cancel₀ _ hs
  have hr := h w ((root_chart hm a hz w).mp (by rw [show scale P a z * w = y from he]; exact hy))
  let Q := spec P (base a z)
  have hd' : (Q.scaleRoots s).derivative.eval y = 0 := by
    rw [val,spec,← derivative_map] at hd
    change (spec (eqn P a) z).derivative.eval y = 0 at hd
    rwa [spec_chart hm a hz] at hd
  have ht := scale_deriv Q s w
  rw [he,hd',zero_mul] at ht
  apply hr
  rw [val,spec,← derivative_map]
  exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hs)


theorem shifted_val (P : Eqn) (c z w : ℂ) : val (eqn P c) z w = val P (z+c) w := by
  change (spec (move P c) z).eval w = _
  rw [spec_move]
  rfl

structure System (P : Eqn) where
  hm : P.Monic
  hd : 0 < P.natDegree
  r : Sphere → ℝ
  pos : ∀ a, 0 < r a
  reg : ∀ a, ∀ z ∈ disk (r a), Regular P (base a z)
  A : ∀ a, Atlas (eqn P a) (r a)

theorem make_system (hm : P.Monic) (hd : 0 < P.natDegree)
    (hi : Irreducible P) : Nonempty (System P) := by
  have h : ∀ a : Sphere, ∃ r > 0, ∀ z ∈ disk r, Regular P (base a z) := by
    intro a
    exact Metric.mem_nhdsWithin_iff.mp (((base_inj a).tendsto_cofinite.mono_left
      (nhdsNE_le_cofinite 0)).eventually (regular_cofinite hm hi))
  choose r hr reg using h
  have hc (a : Sphere) : Nonempty (Atlas (eqn P a) (r a)) := by
    have hreg : ∀ z ∈ disk (r a), Regular (eqn P a) z :=
      fun z hz => regular_chart hm a hz.2 (reg a z hz)
    exact build_atlas (eqn_monic hm a) (hr a) hreg (complete_lifts (eqn_monic hm a) (hr a) hreg)
  exact ⟨⟨hm,hd,r,hr,reg,fun a => Classical.choice (hc a)⟩⟩


/-- At a regular finite base value a root determines its chart uniquely.
The two parameters are compared after a common ramification. -/
theorem System.distinct (S : System P) {c : ℂ} (hr : Regular P c)
    {i j : (S.A c).Index} (he : (S.A c).g i 0 = (S.A c).g j 0) : i = j := by
  let A := S.A c
  have h (i : A.Index) : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ inside (A.e i) (S.r c) :=
    around (A.charts i).pos (S.pos _)
  have root (i : A.Index) (z : ℂ) (hz : z ∈ inside (A.e i) (S.r c)) :
      val P (z ^ A.e i + c) (A.g i z) = 0 := by
    rw [← shifted_val]
    exact (A.charts i).root z hz
  have h₀ := root i 0 (h i).self_of_nhds
  rw [zero_pow (A.charts i).pos.ne',zero_add] at h₀
  have pow (i : A.Index) : Tendsto (fun z : ℂ => z ^ A.e i) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (A.charts i).pos.ne'] using
      (continuousAt_id (x := (0:ℂ))).tendsto.pow (A.e i)
  have cont (i j : A.Index) : Tendsto (fun z : ℂ => A.g i (z ^ A.e j)) (𝓝 0) (𝓝 (A.g i 0)) :=
    ((A.charts i).analytic 0 (h i).self_of_nhds).continuousAt.tendsto.comp (pow j)
  have tend : Tendsto (fun z : ℂ => (z ^ A.e j) ^ A.e i + c) (𝓝 0) (𝓝 c) := by
    simpa using (((pow i).comp (pow j)).add_const c)
  have temp := cont j i
  change A.g i 0 = A.g j 0 at he
  rw [← he] at temp
  have hu := (tend.prodMk_nhds ((cont i j).prodMk_nhds temp)).eventually (unique_local (hr _ h₀))
  have h₁ := (pow j).eventually (h i)
  have h₂ := (pow i).eventually (h j)
  obtain ⟨z,⟨hu',h₁',h₂'⟩,hne⟩ := (((hu.and (h₁.and h₂)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have eq : (z ^ A.e j) ^ A.e i = (z ^ A.e i) ^ A.e j := by rw [← pow_mul,← pow_mul,mul_comm]
  exact A.disjoint i j _ _ (pow_ne_zero _ hne) (pow_ne_zero _ hne) h₂' eq
    (hu' (root _ _ h₁') (by dsimp only; rw [eq]; exact root _ _ h₂'))

end Branch
end EAC.ResultI
end
