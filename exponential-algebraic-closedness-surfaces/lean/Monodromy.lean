module
public import Regular
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open Complex
def τ : ℂ := 2 * Real.pi * I
def H (r : ℝ) := exp ⁻¹' (ball (0:ℂ) r)
theorem open_H (r : ℝ) : IsOpen (H r) := isOpen_ball.preimage continuous_exp
theorem convex_H {r : ℝ} (hr : 0 < r) : Convex ℝ (H r) := by
  have eq : H r = {v : ℂ | v.re < Real.log r} := by
    ext v
    simp only [H,mem_preimage,mem_ball_zero_iff,norm_exp,mem_ofPred_eq,Real.lt_log_iff_exp_lt hr]
  rw [eq]
  exact convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) _

variable {r : ℝ} {P : Eqn} {f g : ℂ → ℂ}

theorem shift_mem (v : ℂ) (k : ℤ) : v + k * τ ∈ H r ↔ v ∈ H r := by
  simp only [H,mem_preimage,τ,exp_periodic.int_mul k v]

structure Sheet (P : Eqn) (r : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (H r)
  root : ∀ v ∈ H r, val P (exp v) (f v) = 0
  out : ∀ v ∉ H r, f v = 0

theorem Sheet.shift (s : Sheet P r f) (k : ℤ) : Sheet P r (fun v => f (v + k * τ)) where
  diff := s.diff.comp (differentiable_id.add_const _).differentiableOn
    (fun v h => (shift_mem v k).mpr h)
  root v hv := by
    have h := s.root _ ((shift_mem v k).mpr hv)
    rwa [show exp (v+k*τ) = exp v from exp_periodic.int_mul k v] at h
  out v hv := s.out _ (mt (shift_mem v k).mp hv)

theorem Sheet.det (s : Sheet P r f) (t : Sheet P r g) (hr : 0 < r)
    (reg : ∀ z ∈ disk r, Regular P z) {v : ℂ} (hv : v ∈ H r) (h : f v = g v) : f = g := by
  have he : f =ᶠ[𝓝 v] g := by
    have hu := unique_local (reg (exp v) ⟨hv,exp_ne_zero _⟩ _ (s.root v hv))
    have hf := (s.diff.differentiableAt ((open_H r).mem_nhds hv)).continuousAt
    have hg := (t.diff.differentiableAt ((open_H r).mem_nhds hv)).continuousAt
    have ht := continuous_exp.continuousAt.prodMk_nhds (hf.prodMk_nhds hg)
    rw [← h] at ht
    filter_upwards [ht.eventually hu,(open_H r).mem_nhds hv] with w hw hw'
    exact hw (s.root _ hw') (t.root _ hw')
  have hd := (s.diff.analyticOnNhd (open_H _)).eqOn_of_preconnected_of_eventuallyEq
    (t.diff.analyticOnNhd (open_H _)) (convex_H hr).isPreconnected hv he
  funext w
  by_cases hw : w ∈ H r
  · exact hd hw
  · rw [s.out w hw,t.out w hw]

theorem finite_sheets (hm : P.Monic) (hr : 0 < r)
    (reg : ∀ z ∈ disk r, Regular P z) {v : ℂ} (hv : v ∈ H r) :
    {f | Sheet P r f}.Finite := by
  have hf : {y | val P (exp v) y = 0}.Finite :=
    finite_setOfPred_isRoot (hm.map (evalRingHom (exp v))).ne_zero
  refine (hf.subset (show (fun f => f v) '' {f | Sheet P r f} ⊆ _ from ?_)).of_finite_image ?_
  · rintro _ ⟨f,hf,rfl⟩
    exact Sheet.root hf v hv
  · exact fun _ s _ t he => Sheet.det s t hr reg hv he

def turns (f : ℂ → ℂ) : AddSubgroup ℤ where
  carrier := {k | Function.Periodic f ((k:ℂ)*τ)}
  zero_mem' := by change Function.Periodic f (((0:ℤ):ℂ)*τ); simp [Function.Periodic]
  add_mem' := by
    intro m n hm hn
    change Function.Periodic f ((↑(m+n):ℂ)*τ)
    rw [Int.cast_add,add_mul]
    exact Function.Periodic.add_period hm hn
  neg_mem' := by
    intro m hm
    change Function.Periodic f ((↑(-m):ℂ)*τ)
    rw [Int.cast_neg,neg_mul]
    exact Function.Periodic.neg hm


def Primitive (f : ℂ → ℂ) (e : ℕ) := 0 < e ∧ ∀ k : ℤ, k ∈ turns f ↔ (e:ℤ) ∣ k

theorem Sheet.period (s : Sheet P r f) (hm : P.Monic) (hr : 0 < r)
    (reg : ∀ z ∈ disk r, Regular P z) {v : ℂ} (hv : v ∈ H r) : ∃ e, Primitive f e := by
  let F := fun k : ℤ => fun x : ℂ => f (x + k * τ)
  have hf : (range F).Finite := (finite_sheets hm hr reg hv).subset (by
    rintro _ ⟨k,rfl⟩
    exact s.shift k)
  obtain ⟨m,n,he,hn⟩ := Function.not_injective_iff.mp
    (show ¬ Function.Injective F from fun hi => infinite_range_of_injective hi hf)
  have hm' : m - n ∈ turns f := by
    intro x
    have h := congrFun he (x - n * τ)
    dsimp only [F] at h
    rw [sub_add_cancel] at h
    rw [show x + (↑(m-n):ℂ)*τ = x - n * τ + m * τ by push_cast; ring]
    exact h
  obtain ⟨k,hk⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).mp
    (AddSubgroup.isAddCyclic (turns f))
  refine ⟨k.natAbs,?_,fun a => ?_⟩
  · rw [← hk,Int.mem_zmultiples_iff] at hm'
    by_contra! he
    have eq : k = 0 := by omega
    rw [eq,zero_dvd_iff] at hm'
    exact hn (sub_eq_zero.mp hm')
  · rw [← hk,← Int.mem_zmultiples_iff,Int.zmultiples_natAbs]

variable {e : ℕ}
def descend (f : ℂ → ℂ) (e : ℕ) (z : ℂ) := f (e * log z)

theorem Primitive.descend_exp (h : Primitive f e) (v : ℂ) :
    descend f e (exp v) = f (e * v) := by
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero v))
  have ht : Function.Periodic f ((↑((e:ℤ)*k):ℂ) * τ) := (h.2 _).mpr (dvd_mul_right _ _)
  rw [descend,hk,mul_add,show (e:ℂ) * (k * (2 * (Real.pi:ℂ) * I)) =
    (↑((e:ℤ)*k):ℂ) * τ by simp [τ,mul_assoc]]
  exact ht _

theorem Sheet.inject (s : Sheet P r f) (hr : 0 < r)
    (reg : ∀ z ∈ disk r, Regular P z) (h : Primitive f e) :
    InjOn (fun z : ℂ => (z^e,descend f e z)) {z | z^e ∈ disk r} := by
  intro z hz y hy he
  have hz0 : z ≠ 0 := fun he => hz.2 (by simp [he,zero_pow h.1.ne'])
  have hy0 : y ≠ 0 := fun he => hy.2 (by simp [he,zero_pow h.1.ne'])
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  have ez : exp (e * log z) = z ^ e := by rw [exp_nat_mul,exp_log hz0]
  have ey : exp (e * log y) = y ^ e := by rw [exp_nat_mul,exp_log hy0]
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp (ez.trans (he₁.trans ey.symm))
  have hv : (e:ℂ) * log y ∈ H r := by
    rw [H,mem_preimage,ey]
    exact hy.1
  have he' : (fun v => f (v+k*τ)) = f := (s.shift k).det s hr reg hv (by
    change f (e * log y + k * (2 * (Real.pi:ℂ) * I)) = _
    rw [← hk]
    exact he₂)
  have hd : k ∈ turns f := fun v => congrFun he' v
  obtain ⟨j,hj⟩ := (h.2 k).mp hd
  have hh : log z = log y + j * (2 * (Real.pi:ℂ) * I) := by
    apply mul_left_cancel₀ (show (e:ℂ) ≠ 0 by exact_mod_cast h.1.ne')
    rw [hk]
    rw [hj]
    push_cast
    ring
  exact (exp_log hz0).symm.trans ((exp_eq_exp_iff_exists_int.mpr ⟨j,hh⟩).trans (exp_log hy0))

end Branch
end EAC.ResultI
end
