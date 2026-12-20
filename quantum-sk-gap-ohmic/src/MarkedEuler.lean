module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MarkedNoise


/-! Partials -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

def partials (f : Field n → ℝ) (x : Field n) (i : Fin (n+1)) :=
  fderiv ℝ f x (Pi.single i 1)

theorem shifted (x : Field n) (i : Fin (n+1)) :
    HasDerivAt (shift x i) (Pi.single i 1) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases l : j = i
  · subst j
    simpa [shift] using (hasDerivAt_id (0:ℝ)).const_add (x i)
  · simp [shift,l,hasDerivAt_const]

theorem partial_deriv {f : Field n → ℝ} (d : Differentiable ℝ f)
    (x : Field n) (i : Fin (n+1)) :
    HasDerivAt (fun t => f (shift x i t)) (partials f x i) 0 := by
  have h := (d _).hasFDerivAt.comp_hasDerivAt 0 (shifted x i)
  have e : shift x i 0 = x := by ext; simp [shift]
  rw [e] at h
  exact h

theorem along {f : Field n → ℝ} (d : Differentiable ℝ f)
    {v : ℝ → Field n} {v' : Field n} {t : ℝ} (h : HasDerivAt v v' t) :
    HasDerivAt (fun r => f (v r)) (∑ i, partials f (v t) i * v' i) t := by
  have e (w : Field n) : w = ∑ i, w i • (Pi.single i 1 : Field n) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have q := (d _).hasFDerivAt.comp_hasDerivAt t h
  rw [e v',map_sum] at q
  simp only [map_smul,smul_eq_mul] at q
  convert! q using 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem mk_jet {f : Field n → ℝ} (d : Differentiable ℝ f)
    (b : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) {B : ℝ} (h : ∀ x i, |partials f x i| ≤ B) :
    ∃ w : Jet n, w.f = f ∧ w.grad = partials f := by
  refine ⟨⟨f,partials f,max 1 B,le_sup_of_le_left zero_le_one,d.continuous.measurable,
    fun i => ?_,fun x => ?_,fun x i => (h x i).trans (le_max_right _ _),fun l => along d l⟩,rfl,rfl⟩
  · exact (ContinuousLinearMap.measurable_apply (Pi.single i 1 : Field n)).comp
      (measurable_fderiv ℝ f)
  · rw [abs_of_nonneg (b x).1]
    exact (b x).2.trans (le_max_left _ _)

theorem differentiable_law {Γ δ : ℝ} (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (b : Spins n) :
    Differentiable ℝ (fun x : Field n => law Γ δ h x b) := by
  have pos (x : Field n) : 0 < ∑ c, chain (rho Γ δ) (fields δ h x) c :=
    sum_pos (fun _ _ => chain_pos (rho_range a d) (fun _ _ => Real.exp_pos _) _) univ_nonempty
  have s (c : Spins n) : Differentiable ℝ (fun x : Field n =>
      chain (rho Γ δ) (fields δ h x) c) := by
    unfold chain fields
    fun_prop
  intro x
  have z := DifferentiableAt.fun_sum (u:=Finset.univ) (fun i _ => s i x)
  simp only [law,prob,div_eq_mul_inv]
  exact (s b x).fun_mul (z.fun_inv (pos x).ne')

end Marked
end
end

/-! Force -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

def force (Γ δ h : ℝ) (g : Field n) (i : Fin (n+1)) :=
  Real.sqrt δ * mean (law Γ δ h g) i

def responseAt (Γ δ h : ℝ) (g : Field n) : Sq n :=
  Matrix.of fun i j => δ * cov (law Γ δ h g) i j

theorem force_diff (a : 0 < Γ) (b : 0 < δ) (h : ℝ) (i : Fin (n+1)) :
    Differentiable ℝ (fun z : Field n => force Γ δ h z i) := by
  have q := differentiable_law (n:=n) a b h
  unfold force mean av
  fun_prop

theorem link_diff (a : 0 < Γ) (b : 0 < δ) (h : ℝ) (x : Field n) (i j : Fin (n+1)) :
    Differentiable ℝ (fun g => link Γ δ h x g i j) := by
  have q := differentiable_law (n:=n) a b h
  unfold link cov av centered
  simp only [div_eq_mul_inv]
  fun_prop

theorem force_partial (a : 0 < Γ) (b : 0 < δ) (h : ℝ) (g : Field n) (i j : Fin (n+1)) :
    partials (fun z => force Γ δ h z i) g j = responseAt Γ δ h g i j := by
  have w := partial_deriv (force_diff a b h i) g j
  simp only [force,mean,av,shift_law a b] at w
  have l : ∑ y, law Γ δ h g y = 1 :=
    (chain_prob (rho_range a b) (v:=fields δ h g) (fun _ _ => Real.exp_pos _)).2
  have v := (HasDerivAt.fun_sum (u:=Finset.univ) (fun y _ =>
    (score l j (Real.sqrt δ) y).mul_const (spin y i))).const_mul (Real.sqrt δ)
  apply (w.unique v).trans
  let p := law Γ δ h g
  change Real.sqrt δ * (∑ y, Real.sqrt δ * p y * centered p y j * spin y i) =
    δ * cov p i j
  have z := centered_zero (p:=p) l j
  calc
    _ = δ * cov p i j + δ * mean p i * (∑ y, p y * centered p y j) := by
      unfold cov av
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      change _ = δ * (p y * ((spin y i - mean p i)*centered p y j)) + _
      linear_combination (p y*centered p y j*spin y i) * Real.sq_sqrt b.le
    _ = _ := by rw [z,mul_zero,add_zero]

theorem response_bounds (a : 0 < Γ) (b : 0 < δ) (m : regular δ x) (h : ℝ) (g : Field n) :
    nn (responseAt Γ δ h g) ∧ below (responseAt Γ δ h g) (freeMatrix Γ δ x) := by
  have c := conditional_cov a b m (v:=fields δ h g) (fun _ _ => Real.exp_pos _)
  refine ⟨fun i j => mul_nonneg b.le (c i j).1,fun i j => ?_⟩
  rw [responseAt,of_apply,cov_symm]
  exact mul_le_mul_of_nonneg_left (c j i).2 b.le

theorem along_force (a : 0 < Γ) (b : 0 < δ) (h : ℝ) {v : ℝ → Field n}
    {w : Field n} (q : HasDerivAt v w 0) (i : Fin (n+1)) :
    HasDerivAt (fun r => force Γ δ h (v r) i) ((responseAt Γ δ h (v 0)).mulVec w i) 0 := by
  have z := along (force_diff a b h i) q
  simp_rw [force_partial a b] at z
  exact z

end Marked
end
end

/-! Dynamics -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

/-- Explicit Euler approximation in physical coordinates, from a deterministic start. -/
structure Scheme (n N L : ℕ) where
  Γ : ℝ
  δ : ℝ
  d : ℝ
  h : ℝ
  x : Field n
  K : ℝ → ℝ
  σ : Fin L × Fin (n+1) ≃ Fin (N+1)
  init : Field n
  a : 0 < Γ
  b : 0 < δ
  sk : Spectral K
  mesh : regular δ x
  dt : d ∈ Set.Icc (0:ℝ) 1

namespace Scheme
variable (p : Scheme n N L)
def B := bathMatrix p.x p.δ p.K
def E := freeMatrix p.Γ p.δ p.x
def W := root p.x p.δ p.K
def D := evolve (p.B*p.E) p.d
def draw (r : ℕ) (u : Field N) : Field n :=
  if h : r < L then fun i => u (p.σ (⟨r,h⟩,i)) else 0

def drift (z : Field n) (i : Fin (n+1)) :=
  (1-p.d)*z i + p.d * p.B.mulVec (force p.Γ p.δ p.h z) i

def state (r : ℕ) (u : Field N) : Field n :=
  Nat.rec (motive:=fun _ => Field n) p.init
    (fun t z i => p.drift z i + Real.sqrt (2*p.d) * p.W.mulVec (p.draw t u) i) r

def jac (r : ℕ) (u : Field N) :=
  evolve (p.B * responseAt p.Γ p.δ p.h (p.state r u)) p.d

def tangent (u : Field N) (m r : ℕ) : Sq n :=
  Nat.rec (motive:=fun _ => Sq n) 0
    (fun k z => p.jac k u * z + if k = m then 1 else 0) r

end Scheme
variable (p : Scheme n N L)

theorem bath_positive : nn p.B :=
  fun _ _ => mul_nonneg p.b.le ((spectral_basic p.sk).2 _)

theorem free_positive : nn p.E := fun _ _ => mul_nonneg p.b.le (Real.exp_pos _).le

theorem jac_bounds (u : Field N) (t : ℕ) : nn (p.jac t u) ∧ below (p.jac t u) p.D := by
  have r := response_bounds p.a p.b p.mesh p.h (p.state t u)
  exact ⟨evolve_nn (mat_nonneg (bath_positive p) r.1) p.dt,
    evolve_le (mat_left (bath_positive p) r.2) p.dt.1⟩

theorem tangent_bound (u : Field N) (m r : ℕ) :
    nn (p.tangent u m r) ∧ below (p.tangent u m r) (influence p.D r m) := by
  induction r with
  | zero =>
    simp [influence,Scheme.tangent,nn,below]
  | succ r ih =>
    have t : p.tangent u m (r+1) = p.jac r u * p.tangent u m r + if r = m then 1 else 0 := rfl
    rw [t]
    by_cases l : m < r
    · rw [if_neg (ne_of_gt l),add_zero,influence,if_pos (by omega),
        show r+1-1-m = r-1-m+1 by omega,pow_succ']
      have q := ih.2
      rw [influence,if_pos l] at q
      have b := jac_bounds p u r
      exact ⟨mat_nonneg b.1 ih.1,fun i j => (mat_right b.2 ih.1 i j).trans
        (mat_left (evolve_nn (mat_nonneg (bath_positive p) (free_positive p)) p.dt) q i j)⟩
    have z : p.tangent u m r = 0 := by
      have q := ih.2
      rw [influence,if_neg l] at q
      ext i j
      exact le_antisymm (q i j) (ih.1 i j)
    rw [z,mul_zero,zero_add]
    by_cases e : r = m
    · subst r
      simp only [if_true,influence,lt_add_one,add_tsub_cancel_right,tsub_self,pow_zero]
      exact ⟨id_nn _,fun _ _ => le_rfl⟩
    rw [if_neg e,influence,if_neg (by omega)]
    exact ⟨fun _ _ => le_rfl,fun _ _ => le_rfl⟩

end Marked
end
end

/-! FlowDerivative -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L)

theorem state_succ (u : Field N) (r : ℕ) (i : Fin (n+1)) :
    p.state (r+1) u i = p.drift (p.state r u) i +
      Real.sqrt (2*p.d) * p.W.mulVec (p.draw r u) i := rfl

theorem draw_diff (r : ℕ) : Differentiable ℝ (p.draw r) := by
  unfold Scheme.draw
  by_cases h : r < L
  · simp only [dif_pos h]
    fun_prop
  · simp only [dif_neg h]
    fun_prop

theorem state_diff (r : ℕ) : Differentiable ℝ (p.state r) := by
  induction r with
  | zero => exact differentiable_const _
  | succ r ih =>
    have b (i) := (force_diff p.a p.b p.h i).comp ih
    have l := draw_diff p r
    apply differentiable_pi.mpr
    intro i
    simp_rw [state_succ]
    unfold Scheme.drift mulVec dotProduct
    simp only [Function.comp_def] at b
    fun_prop

theorem matrix_deriv (A : Sq n) {v : ℝ → Field n} {w : Field n}
    (h : ∀ i, HasDerivAt (fun t => v t i) (w i) 0) (i : Fin (n+1)) :
    HasDerivAt (fun t => A.mulVec (v t) i) (A.mulVec w i) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (h j).const_mul (A i j))

theorem drift_diff {v : ℝ → Field n} {w : Field n} (q : HasDerivAt v w 0) (i : Fin (n+1)) :
    HasDerivAt (fun t => p.drift (v t) i)
      ((evolve (p.B * responseAt p.Γ p.δ p.h (v 0)) p.d).mulVec w i) 0 := by
  have r := matrix_deriv p.B (v:=fun t => force p.Γ p.δ p.h (v t))
    (w:=(responseAt p.Γ p.δ p.h (v 0)).mulVec w) (along_force p.a p.b p.h q) i
  rw [evolve,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec]
  exact ((hasDerivAt_pi.mp q i).const_mul _).fun_add (r.const_mul _)

theorem draw_deriv (r : ℕ) (u : Field N) (m : Fin L) (j : Fin (n+1)) :
    HasDerivAt (fun s => p.draw r (shift u (p.σ (m,j)) s))
      (if r = m.val then Pi.single j 1 else 0) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases e : r = m.val
  · subst r
    simp only [Scheme.draw,dif_pos m.isLt,Fin.eta,if_true]
    simpa [Pi.single_apply] using hasDerivAt_pi.mp (shifted u (p.σ (m,j))) (p.σ (m,k))
  rw [if_neg e]
  by_cases h : r < L
  · have z : (⟨r,h⟩ : Fin L) ≠ m := fun q => e (congrArg Fin.val q)
    simp [Scheme.draw,h,shift,z,hasDerivAt_const]
  · simp [Scheme.draw,h,hasDerivAt_const]

end Marked
end
end

/-! StateD -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L)
theorem state_deriv (u : Field N) (r : ℕ) (m : Fin L) (j : Fin (n+1)) :
    HasDerivAt (fun t => p.state r (shift u (p.σ (m,j)) t))
      (Real.sqrt (2*p.d) • (p.tangent u m.val r).mulVec (p.W.col j)) 0 := by
  induction r with
  | zero =>
    change HasDerivAt (fun _ : ℝ => p.init) (Real.sqrt (2*p.d) • (0 : Sq n).mulVec (p.W.col j)) 0
    rw [zero_mulVec,smul_zero]
    exact hasDerivAt_const _ _
  | succ r ih =>
    have z : shift u (p.σ (m,j)) 0 = u := by ext; simp [shift]
    have v : p.tangent u m.val (r+1) =
        p.jac r u * p.tangent u m.val r + if r = m.val then 1 else 0 := rfl
    apply hasDerivAt_pi.mpr
    intro i
    have a := drift_diff p ih i
    rw [z,mulVec_smul] at a
    have b := matrix_deriv p.W (v:=fun s => p.draw r (shift u (p.σ (m,j)) s))
      (hasDerivAt_pi.mp (draw_deriv p r u m j)) i
    simp_rw [state_succ]
    rw [v,add_mulVec,← mulVec_mulVec,smul_add,Pi.add_apply]
    refine a.fun_add ?_
    by_cases e : r = m.val
    · rw [if_pos e,one_mulVec]
      rw [if_pos e,mulVec_single_one] at b
      exact b.const_mul _
    · rw [if_neg e,zero_mulVec]
      rw [if_neg e,mulVec_zero] at b
      exact b.const_mul _

end Marked
end
end

/-! Observed -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L)
def observe (i j : Fin (n+1)) (t : ℕ) (u : Field N) :=
  link p.Γ p.δ p.h p.x (p.state t u) i j

def weightMark (i j k : Fin (n+1)) :=
  Real.sqrt p.δ * smear p.Γ (p.x j-p.x i) (p.x k-p.x i)

def fieldGrad (i j : Fin (n+1)) (t : ℕ) (u : Field N) :=
  partials (fun z => link p.Γ p.δ p.h p.x z i j) (p.state t u)

theorem observed_diff (i j : Fin (n+1)) (t : ℕ) : Differentiable ℝ (observe p i j t) :=
  (link_diff p.a p.b p.h p.x i j).comp (state_diff p t)

theorem observed_unit (i j : Fin (n+1)) (t : ℕ) (u : Field N) :
    observe p i j t u ∈ Set.Icc (0:ℝ) 1 :=
  link_unit p.a p.b p.mesh p.h _ _ _

theorem grad_bound (i j : Fin (n+1)) (t : ℕ) (u : Field N) (k : Fin (n+1)) :
    |fieldGrad p i j t u k| ≤ weightMark p i j k := by
  obtain ⟨w,q,l⟩ := normalized_mark p.a p.b p.mesh p.h (p.state t u) i j k
  unfold fieldGrad
  rw [(partial_deriv (link_diff p.a p.b p.h p.x i j) (p.state t u) k).unique q]
  exact l

theorem observed_grad (i j : Fin (n+1)) (t : ℕ) (u : Field N) (m : Fin L) (k : Fin (n+1)) :
    partials (observe p i j t) u (p.σ (m,k)) = Real.sqrt (2*p.d) *
    p.Wᵀ.mulVec ((p.tangent u m.val t)ᵀ.mulVec (fieldGrad p i j t u)) k := by
  have q := along (link_diff p.a p.b p.h p.x i j) (state_deriv p u t m k)
  have a := (partial_deriv (observed_diff p i j t) u (p.σ (m,k))).unique q
  have z : shift u (p.σ (m,k)) 0 = u := by ext; simp [shift]
  rw [z] at a
  rw [a]
  change dotProduct (fieldGrad p i j t u) (Real.sqrt (2*p.d) • _) = _
  rw [dotProduct_smul,smul_eq_mul,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]
  rfl

end Marked
end
end

/-! LinkRule -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L)

def pull (i j : Fin (n+1)) (t : ℕ) (z : Field N) (m : ℕ) :=
  (p.tangent z m t)ᵀ.mulVec (fieldGrad p i j t z)

theorem pull_bound (i j : Fin (n+1)) (t : ℕ) (z : Field N) (m : ℕ) (k : Fin (n+1)) :
    |pull p i j t z m k| ≤ back p.D t m (weightMark p i j) k :=
  flow_pull (tangent_bound p z m t).1 (tangent_bound p z m t).2
    (grad_bound p i j t z) k

theorem observed_bounded (i j : Fin (n+1)) (t : ℕ) :
    ∃ C : ℝ, ∀ z k, |partials (observe p i j t) z k| ≤ C := by
  let b (u : Fin L × Fin (n+1)) := Real.sqrt (2*p.d) *
    ∑ r, |p.W r u.2| * back p.D t u.1.val (weightMark p i j) r
  have l (z : Field N) (u : Fin L × Fin (n+1)) :
      |partials (observe p i j t) z (p.σ u)| ≤ b u := by
    rcases u with ⟨m,k⟩
    rw [observed_grad,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    unfold mulVec dotProduct
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro r _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (pull_bound p i j t z m.val r) (abs_nonneg _)
  refine ⟨∑ u, b u,?_⟩
  intro z k
  obtain ⟨v,rfl⟩ := p.σ.surjective k
  exact (l z v).trans (single_le_sum (f:=b) (fun u _ => (abs_nonneg _).trans (l z u)) (mem_univ v))

def markWeights (i j : ℕ → Fin (n+1)) (r : ℕ) := weightMark p (i r) (j r)

theorem link_rule (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ) (r : ℕ) :
    ∃ f : Jet N, f.f = observe p (i r) (j r) (t r) ∧
      kickRule p.σ p.W p.D p.d t (markWeights p i j) {r} f := by
  obtain ⟨_,h⟩ := observed_bounded p (i r) (j r) (t r)
  obtain ⟨f,l,q⟩ := mk_jet (observed_diff p _ _ _) (observed_unit p _ _ _) h
  refine ⟨f,l,fun z => ⟨pull p (i r) (j r) (t r) z,fun m k => ?_,fun m k => ?_⟩⟩
  · rw [q]
    exact observed_grad p _ _ _ _ m k
  · rw [marks,sum_singleton]
    exact pull_bound p _ _ _ _ _ _

end Marked
end
end

/-! ProductJet -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

def jetOne (N : ℕ) : Jet N where
  f _ := 1
  grad _ _ := 0
  C := 1
  pos := zero_le_one
  meas := measurable_const
  dm _ := measurable_const
  bound _ := abs_one.le
  dbound _ _ := by simp
  chain := by
    intros
    simp [hasDerivAt_const]

def jetMul (f g : Jet N) : Jet N where
  f z := f.f z * g.f z
  grad z i := f.grad z i * g.f z + f.f z * g.grad z i
  C := f.C*g.C + f.C*g.C
  pos := add_nonneg (mul_nonneg f.pos g.pos) (mul_nonneg f.pos g.pos)
  meas := f.meas.mul g.meas
  dm i := ((f.dm i).mul g.meas).add (f.meas.mul (g.dm i))
  bound z := by
    rw [abs_mul]
    exact (mul_le_mul (f.bound _) (g.bound _) (abs_nonneg _) f.pos).trans
      (le_add_of_nonneg_right (mul_nonneg f.pos g.pos))
  dbound z i := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (f.dbound _ _) (g.bound _) (abs_nonneg _) f.pos)
      (mul_le_mul (f.bound _) (g.dbound _ _) (abs_nonneg _) f.pos)
  chain := by
    intro v w t h
    convert! (f.chain h).fun_mul (g.chain h) using 1
    rw [Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

variable {t : ℕ → ℕ} {u : ℕ → Field n} {σ : Fin L × Fin (n+1) ≃ Fin (N+1)}
  {W D : Sq n} {I : Finset ℕ} {r : ℕ} {f g : Jet N}

theorem empty_rule :
    kickRule σ W D d t u ∅ (jetOne N) := by
  intro z
  refine ⟨fun _ => 0,?_,?_⟩
  · simp [jetOne]
  · simp [marks]

theorem insert_rule (l : kickRule σ W D d t u {r} f) (q : kickRule σ W D d t u I g)
    (e : r ∉ I) (hf : ∀ z, |f.f z| ≤ 1) (hg : ∀ z, |g.f z| ≤ 1) :
    kickRule σ W D d t u (insert r I) (jetMul f g) := by
  intro z
  obtain ⟨α,a,b⟩ := l z
  obtain ⟨β,c,k⟩ := q z
  refine ⟨fun m => g.f z • α m + f.f z • β m,fun m i => ?_,fun m i => ?_⟩
  · simp only [jetMul,a,c,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · have w := b m i
    rw [marks,sum_singleton] at w
    simp only [marks,sum_insert e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hg z)).trans w)
      ((mul_le_of_le_one_left (abs_nonneg _) (hf z)).trans (k m i))

end Marked
end
end

/-! Blocks -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L) (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ)
def observations (r : ℕ) := observe p (i r) (j r) (t r)
def observable (I : Finset ℕ) (z : Field N) := ∏ r ∈ I, observations p i j t r z

theorem joint_rule (I : Finset ℕ) :
    ∃ f : Jet N, f.f = observable p i j t I ∧ (∀ z, |f.f z| ≤ 1) ∧
      kickRule p.σ p.W p.D p.d t (markWeights p i j) I f := by
  induction I using Finset.induction_on with
  | empty => exact ⟨jetOne N,by ext; simp [jetOne,observable],fun _ => abs_one.le, empty_rule⟩
  | @insert r I e ih =>
    obtain ⟨f,l,u⟩ := link_rule p i j t r
    obtain ⟨g,h,v,w⟩ := ih
    have s (z) : |f.f z| ≤ 1 := by
      have q := observed_unit p (i r) (j r) (t r) z
      rw [l,abs_of_nonneg q.1]
      exact q.2
    refine ⟨jetMul f g,?_,?_,insert_rule u w e s v⟩
    · ext z
      simp [jetMul,l,h,observable,prod_insert e,observations]
    · intro z
      simp only [jetMul,abs_mul]
      exact mul_le_one₀ (s z) (abs_nonneg _) (v z)

theorem scheme_symmetry : p.Bᵀ = p.B ∧ p.Eᵀ = p.E := by
  constructor
  · ext s r
    simp only [Scheme.B,bathMatrix,transpose_apply,of_apply,kernel_even p.sk (p.x r) (p.x s)]
  · ext s r
    simp only [Scheme.E,freeMatrix,bathMatrix,transpose_apply,of_apply,free,abs_sub_comm (p.x r) (p.x s)]

def noise (p : Scheme n N L) := (1+p.d) • cutKernel (p.B*p.E) p.B (2*L)

theorem weight_positive (r : ℕ) (k : Fin (n+1)) : 0 ≤ markWeights p i j r k := by
  unfold markWeights weightMark smear
  positivity

theorem euler_cov (l : ∀ i, t i ≤ L) (I J : Finset ℕ) :
    |(∫ z, observable p i j t I z * observable p i j t J z ∂gaussian N) -
      (∫ z, observable p i j t I z ∂gaussian N)*(∫ z, observable p i j t J z ∂gaussian N)| ≤
      ∑ r ∈ I, ∑ s ∈ J, tariff (noise p) (markWeights p i j) r s := by
  obtain ⟨f,y,_,h⟩ := joint_rule p i j t I
  obtain ⟨g,z,_,v⟩ := joint_rule p i j t J
  rw [← y,← z]
  exact gaussian_cut (bath_positive p) (free_positive p) (scheme_symmetry p).1
    (scheme_symmetry p).2 p.dt (factor p.x p.b p.sk) l (weight_positive p i j) h v

end Marked
end
end

/-! SignedTable -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Finset

def table (F : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive:=fun _ => ℕ → ℝ) (fun _ => 0) (fun j A i =>
    if i = j then F 0 j - ∑ r ∈ range j, A r * F (r+1) j else A i) n

def coefficient (F : ℕ → ℕ → ℝ) (i : ℕ) := table F (i+1) i

theorem table_old (F : ℕ → ℕ → ℝ) {i n : ℕ} (l : i < n) :
    table F n i = coefficient F i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; rfl
    have e : table F (n+1) i =
        if i = n then F 0 n - ∑ r ∈ range n, table F n r * F (r+1) n else table F n i := rfl
    rw [e,if_neg h]
    exact ih (by omega)

theorem table_residual (F : ℕ → ℕ → ℝ) (j : ℕ) :
    Transfer.residual (coefficient F) F j = F 0 j := by
  have e : coefficient F j = F 0 j - ∑ i ∈ range j, table F j i * F (i+1) j := by
    change (if j = j then _ else table F j j) = _
    exact if_pos rfl
  unfold Transfer.residual
  rw [e,sum_congr rfl (show ∀ i ∈ range j, table F j i * F (i+1) j =
    coefficient F i * F (i+1) j from fun i h => by rw [table_old F (Finset.mem_range.mp h)]),
    sub_add_cancel]

theorem unique_coefficient {F : ℕ → ℕ → ℝ} {I : ℕ → ℝ}
    (e : ∀ j, Transfer.residual I F j = F 0 j) : I = coefficient F := by
  ext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have w := (e j).trans (table_residual F j).symm
    unfold Transfer.residual at w
    rw [sum_congr rfl (show ∀ i ∈ range j, I i * F (i+1) j = coefficient F i * F (i+1) j
      from fun i h => by rw [ih i (Finset.mem_range.mp h)])] at w
    exact add_right_cancel w

end Marked
end
end

/-! EulerCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L) (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ)

def moments (r s : ℕ) := ∫ z, observable p i j t (Finset.Ico r (s+1)) z ∂gaussian N

theorem block_system :
    Transfer.Blocks (moments p i j t) (coefficient (moments p i j t)) := by
  have := gaussian_prob N
  apply link_blocks (ρ:=gaussian N) (A:=observations p i j t)
  · exact fun r => (observed_diff p _ _ _).continuous.measurable
  · exact fun _ _ => observed_unit p _ _ _ _
  · exact table_residual _

theorem noise_nn : nn (noise p) := by
  have a := bath_positive p
  have b := free_positive p
  have u : nn (cutKernel (p.B*p.E) p.B (2*L)) := fun r s =>
    (tower_nn (mat_nonneg a b) a _ r s).trans (tower_cut (mat_nonneg a b) a _ r s)
  exact fun r s => mul_nonneg (add_nonneg zero_le_one p.dt.1) (u r s)

theorem tariff_nn (r s : ℕ) : 0 ≤ tariff (noise p) (markWeights p i j) r s := by
  have t := weight_positive p i j
  simp only [tariff,mulVec,dotProduct]
  exact sum_nonneg fun a _ => mul_nonneg (t r a) (sum_nonneg fun b _ =>
    mul_nonneg (noise_nn p a b) (t s b))

theorem euler_cut (l : ∀ a, t a ≤ L) {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    |coefficient (moments p i j t) q| ≤
      min 1 (2*((q:ℝ)+1)^2*straddle q k (tariff (noise p) (markWeights p i j))) := by
  have b := block_system p i j t
  apply le_min (interval_unit b q)
  have u := tariff_nn p i j
  apply cut_bound b hk h (sum_nonneg fun _ _ => sum_nonneg fun _ _ => u _ _)
  intro r s hr hs hq
  have e (z) : observable p i j t (Finset.Ico r k) z *
      observable p i j t (Finset.Ico k (s+1)) z =
      observable p i j t (Finset.Ico r (s+1)) z :=
    prod_Ico_consecutive _ hr.le (by omega)
  have w := euler_cov p i j t l (Finset.Ico r k) (Finset.Ico k (s+1))
  simp_rw [e] at w
  unfold moments
  rw [Nat.sub_add_cancel hk]
  apply w.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico r k ⊆ Finset.range k from fun _ v => Finset.mem_range.mpr (mem_Ico.mp v).2)
    (fun _ _ _ => sum_nonneg fun _ _ => u _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico le_rfl (Nat.succ_le_succ hq)) (fun _ _ _ => u _ _)

end Marked
end
end

/-! Infinite -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def scalarClock : Clock ℝ where
  φ := LinearMap.id
  D := 1
  T := 1
  ok a := a ∈ Set.Icc (0:ℝ) 1
  split := by simp
  norm := rfl
  unit := ⟨zero_le_one,le_rfl⟩
  join := by
    intro x y u v
    rw [mul_one]
    exact ⟨mul_nonneg u.1 v.1,mul_le_one₀ u.2 v.1 v.2⟩
  drop := by
    intro x y u v
    rw [mul_one]
    exact mul_le_of_le_one_left v.1 u.2
  nn := fun a => a.1
  small := fun a => a.2

def noiseTerm (E K : Matrix ι ι ℝ) (n : ℕ) :=
  ((n:ℝ)+1) • envelope K E n
def noiseKernel (E K : Matrix ι ι ℝ) :=
  Matrix.of (fun i j => ∑' n, noiseTerm E K n i j)

variable {e b : ℝ}

theorem noise_positive (a : nn E) (k : nn K) (n : ℕ) : nn (noiseTerm E K n) :=
  fun _ _ => mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1)
    (mat_nonneg (power_nn (mat_nonneg k a) n) k _ _)

theorem noise_row (a : nn E) (k : nn K) (m : Margin E K e b) (n : ℕ) (i : ι) :
    ∑ j, noiseTerm E K n i j ≤ b * (((n:ℝ)+1) * (e*b)^n) := by
  have u : Normalized scalarClock (fun (_ _ : ι) => 1) K E :=
    ⟨fun _ _ => scalarClock.unit,k,a⟩
  have r := row_order u (e:=b) (b:=e)
    ⟨m.b0,m.e0,m.br,m.er,by rw [mul_comm]; exact m.strict⟩ n i
  simp only [noiseTerm,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
  rw [mul_comm b e,mul_left_comm]

theorem budget_sum (z : 0 ≤ e*b) (l : e*b < 1) :
    HasSum (fun n : ℕ => b * (((n:ℝ)+1) * (e*b)^n)) (b/(1-e*b)^2) := by
  have r : ‖e*b‖ < 1 := by rwa [Real.norm_of_nonneg z]
  have s := ((hasSum_coe_mul_geometric_of_norm_lt_one r).add
    (hasSum_geometric_of_lt_one z l)).mul_left b
  have h : 0 < 1-e*b := sub_pos.mpr l
  rw [show b/(1-e*b)^2 = b * (e*b/(1-e*b)^2 + (1-e*b)⁻¹) by field_simp;ring]
  exact s.congr_fun fun _ => by ring

theorem noise_series (a : nn E) (k : nn K) (m : Margin E K e b) (i j : ι) :
    Summable fun n => noiseTerm E K n i j :=
  Summable.of_nonneg_of_le (fun n => noise_positive a k n i j)
    (fun n => (single_le_sum (f:=fun j => noiseTerm E K n i j) (fun _ _ =>
      noise_positive a k n _ _) (mem_univ j)).trans (noise_row a k m n i))
    (budget_sum (mul_nonneg m.e0 m.b0) m.strict).summable

theorem noise_cap (a : nn E) (k : nn K) (m : Margin E K e b) (i : ι) :
    ∑ j, noiseKernel E K i j ≤ b/(1-e*b)^2 := by
  have z (j : ι) := noise_series a k m i j
  simp only [noiseKernel,of_apply]
  rw [← Summable.tsum_finsetSum (fun j _ => z j)]
  have t := budget_sum (mul_nonneg m.e0 m.b0) m.strict
  rw [← t.tsum_eq]
  exact (summable_sum (fun j _ => z j)).tsum_le_tsum (fun n => noise_row a k m n i) t.summable

theorem cut_to_full (a : nn E) (k : nn K) (m : Margin E K e b) (n : ℕ) :
    below (cutKernel (K*E) K n) (noiseKernel E K) := by
  intro i j
  rw [cutKernel,Matrix.sum_apply]
  exact (noise_series a k m i j).sum_le_tsum _ fun l _ => noise_positive a k l _ _

end Marked
end
end

/-! FineCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable (p : Scheme n N L) (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ)
def cutCost (k q : ℕ) :=
  2*((q:ℝ)+1)^2 * straddle q k (tariff (noiseKernel p.E p.B) (markWeights p i j))

theorem fine_cut (l : ∀ r, t r ≤ L) {k q : ℕ} (hk : 0 < k) (h : k ≤ q)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) (hi : Integrable p.K) :
    |coefficient (moments p i j t) q| ≤ min 1 ((1+p.d) * cutCost p i j k q) := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh fine
  have z := cut_to_full (free_positive p) (bath_positive p) m (2*L)
  have v (r s) : tariff (noise p) (markWeights p i j) r s ≤
      (1+p.d) * tariff (noiseKernel p.E p.B) (markWeights p i j) r s := by
    have b := pairing_mono z (weight_positive p i j r) (weight_positive p i j s)
    rw [noise,tariff,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left b (add_nonneg zero_le_one p.dt.1)
  apply (euler_cut p i j t l hk h).trans
  apply min_le_min_left
  rw [cutCost,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [straddle,straddle,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  rw [Finset.mul_sum]
  exact sum_le_sum fun s _ => v r s

theorem table_cont {F : ℕ → ℕ → ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (h : ∀ i j, Tendsto (fun n => F n i j) atTop (𝓝 (G i j))) (k r : ℕ) :
    Tendsto (fun n => table (F n) k r) atTop (𝓝 (table G k r)) := by
  induction k generalizing r with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have e (A : ℕ → ℕ → ℝ) : table A (k+1) r =
        if r = k then A 0 k - ∑ u ∈ range k, table A k u * A (u+1) k else table A k r := rfl
    simp_rw [e]
    by_cases l : r = k
    · simp only [if_pos l]
      exact (h 0 k).sub (tendsto_finsetSum _ fun u _ => (ih u).mul (h _ _))
    · simp only [if_neg l]
      exact ih r

theorem coefficient_cont {F : ℕ → ℕ → ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (h : ∀ i j, Tendsto (fun n => F n i j) atTop (𝓝 (G i j))) (q : ℕ) :
    Tendsto (fun n => coefficient (F n) q) atTop (𝓝 (coefficient G q)) := table_cont h _ _

end Marked
end
end

/-! PassCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ} {Γ δ d : ℝ} {x : Field n} {K : ℝ → ℝ}

variable {U R : ℕ → ℕ} (P : ∀ a, Scheme n (U a) (R a))
    (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ → ℕ)

theorem cost_fixed (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (a k q : ℕ) : cutCost (P a) i j k q = cutCost (P 0) i j k q := by
  unfold cutCost Scheme.E Scheme.B markWeights weightMark
  rw [y a,f a,g a,m a]

theorem limit_cut (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (dt : Tendsto (fun a => (P a).d) atTop (𝓝 0))
    (b : ∀ a r, t a r ≤ R a)
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K) {G : ℕ → ℕ → ℝ}
    (z : ∀ r s, Tendsto (fun a => moments (P a) i j (t a) r s) atTop (𝓝 (G r s)))
    {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    |coefficient G q| ≤ min 1 (cutCost (P 0) i j k q) := by
  have e (a) := fine_cut (P a) i j (t a) (b a) hk h
    (by rw [g a,m a,f a];exact fine) (by rw [f a];exact hi)
  have l := (coefficient_cont z q).abs
  have w := tendsto_const_nhds (x:=(1:ℝ)) |>.min
    ((dt.const_add 1).mul_const (cutCost (P 0) i j k q))
  simp only [add_zero,one_mul] at w
  apply le_of_tendsto_of_tendsto l w
  filter_upwards with a
  simpa only [cost_fixed P i j y f g m a] using e a

theorem clock_cut_limit {S : Type*} [Ring S] [Algebra ℝ S] (c : Clock S) (A : ℕ → S)
    (o : ∀ r, c.ok (A r))
    (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (dt : Tendsto (fun a => (P a).d) atTop (𝓝 0))
    (b : ∀ a r, t a r ≤ R a)
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K)
    (z : ∀ r s, Tendsto (fun a => moments (P a) i j (t a) r s) atTop (𝓝 (block c A r s)))
    {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    |signed c A q| ≤ min 1 (cutCost (P 0) i j k q) := by
  rw [unique_coefficient (signed_blocks c o).eqn]
  exact limit_cut P i j t y f g m dt b fine hi z hk h

end Marked
end
end

#print Marked.Scheme
#check Marked.shifted
#print axioms Marked.shifted
#check Marked.partial_deriv
#print axioms Marked.partial_deriv
#check Marked.along
#print axioms Marked.along
#check Marked.mk_jet
#print axioms Marked.mk_jet
#check Marked.differentiable_law
#print axioms Marked.differentiable_law
#check Marked.force_diff
#print axioms Marked.force_diff
#check Marked.link_diff
#print axioms Marked.link_diff
#check Marked.force_partial
#print axioms Marked.force_partial
#check Marked.response_bounds
#print axioms Marked.response_bounds
#check Marked.along_force
#print axioms Marked.along_force
#check Marked.bath_positive
#print axioms Marked.bath_positive
#check Marked.free_positive
#print axioms Marked.free_positive
#check Marked.jac_bounds
#print axioms Marked.jac_bounds
#check Marked.tangent_bound
#print axioms Marked.tangent_bound
#check Marked.state_succ
#print axioms Marked.state_succ
#check Marked.draw_diff
#print axioms Marked.draw_diff
#check Marked.state_diff
#print axioms Marked.state_diff
#check Marked.matrix_deriv
#print axioms Marked.matrix_deriv
#check Marked.drift_diff
#print axioms Marked.drift_diff
#check Marked.draw_deriv
#print axioms Marked.draw_deriv
#check Marked.state_deriv
#print axioms Marked.state_deriv
#check Marked.observed_diff
#print axioms Marked.observed_diff
#check Marked.observed_unit
#print axioms Marked.observed_unit
#check Marked.grad_bound
#print axioms Marked.grad_bound
#check Marked.observed_grad
#print axioms Marked.observed_grad
#check Marked.pull_bound
#print axioms Marked.pull_bound
#check Marked.observed_bounded
#print axioms Marked.observed_bounded
#check Marked.link_rule
#print axioms Marked.link_rule
#check Marked.empty_rule
#print axioms Marked.empty_rule
#check Marked.insert_rule
#print axioms Marked.insert_rule
#check Marked.joint_rule
#print axioms Marked.joint_rule
#check Marked.scheme_symmetry
#print axioms Marked.scheme_symmetry
#check Marked.weight_positive
#print axioms Marked.weight_positive
#check Marked.euler_cov
#print axioms Marked.euler_cov
#check Marked.table_old
#print axioms Marked.table_old
#check Marked.table_residual
#print axioms Marked.table_residual
#check Marked.unique_coefficient
#print axioms Marked.unique_coefficient
#check Marked.block_system
#print axioms Marked.block_system
#check Marked.noise_nn
#print axioms Marked.noise_nn
#check Marked.tariff_nn
#print axioms Marked.tariff_nn
#check Marked.euler_cut
#print axioms Marked.euler_cut
#check Marked.noise_positive
#print axioms Marked.noise_positive
#check Marked.noise_row
#print axioms Marked.noise_row
#check Marked.budget_sum
#print axioms Marked.budget_sum
#check Marked.noise_series
#print axioms Marked.noise_series
#check Marked.noise_cap
#print axioms Marked.noise_cap
#check Marked.cut_to_full
#print axioms Marked.cut_to_full
#check Marked.fine_cut
#print axioms Marked.fine_cut
#check Marked.table_cont
#print axioms Marked.table_cont
#check Marked.coefficient_cont
#print axioms Marked.coefficient_cont
#check Marked.cost_fixed
#print axioms Marked.cost_fixed
#check Marked.limit_cut
#print axioms Marked.limit_cut
#check Marked.clock_cut_limit
#print axioms Marked.clock_cut_limit
