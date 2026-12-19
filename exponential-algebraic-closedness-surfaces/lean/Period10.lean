module
public import Exclude10
@[expose] public section
noncomputable section
open Set Filter Topology Cardinal MvPolynomial
namespace EAC.ResultI.Count.HP.Path
open Local

variable {a : ℝ} {n : ℕ}
abbrev PlanePoly := MvPolynomial Bool ℂ
def pt (t y : ℝ) (i : Bool) : ℂ := if i then y else t
def Signed (Q : PlanePoly) (t y : ℝ) := (eval (pt t y) Q).re

/-- Specialized real polynomial sign description. Only vertical comparisons
on graphs of coordinates of the original pure ordered-field arcs. -/
def Signs (f : ℝ → ℝ) :=
  ∃ s : Finset PlanePoly,
    (∀ Q ∈ s, Q ≠ 0 ∧ ∀ t y, (eval (pt t y) Q).im = 0) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ y : ℝ,
      (∀ Q ∈ s, (0 < Signed Q t (f t) ↔ 0 < Signed Q t y) ∧
        (Signed Q t (f t) < 0 ↔ Signed Q t y < 0)) → y = f t

def PeriodSigns :=
  ∀ (n : ℕ) (r : ℝ → Space n), intervalGraph false (vars n) r →
    AnalyticOnNhd ℝ r (Ioo (0:ℝ) 1) → ∀ j, Signs (fun t => r t j)

theorem signed_cont (Q : PlanePoly) (t : ℝ) : Continuous (Signed Q t) := by
  apply Complex.continuous_re.comp
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X Q i h =>
    simp only [map_mul,eval_X]
    apply h.mul
    cases i
    · exact continuous_const
    exact Complex.continuous_ofReal

theorem hits {f : ℝ → ℝ} {s : Finset PlanePoly}
    (h : ∀ Q ∈ s, Q ≠ 0 ∧ ∀ t y, (eval (pt t y) Q).im = 0)
    (t : ℝ) (hu : ∀ y : ℝ,
      (∀ Q ∈ s, (0 < Signed Q t (f t) ↔ 0 < Signed Q t y) ∧
        (Signed Q t (f t) < 0 ↔ Signed Q t y < 0)) → y = f t) :
    ∃ Q ∈ s, eval (pt t (f t)) Q = 0 := by
  by_contra! hn
  have hall : ∀ᶠ y in 𝓝[>] (f t), ∀ i : ↥s,
      (0 < Signed i.val t (f t) ↔ 0 < Signed i.val t y) ∧
      (Signed i.val t (f t) < 0 ↔ Signed i.val t y < 0) := by
    apply eventually_all.mpr
    intro i
    have ne : Signed i.val t (f t) ≠ 0 := fun e => hn i i.property
      (Complex.ext e ((h i i.property).2 _ _))
    have hc := (signed_cont i.val t).continuousWithinAt (x := f t) (s := Ioi (f t))
    rcases ne.lt_or_gt with hi|hi
    · filter_upwards [hc.tendsto.eventually_lt_const hi] with y hy
      exact ⟨iff_of_false hi.not_gt hy.not_gt,iff_of_true hi hy⟩
    filter_upwards [hc.tendsto.eventually_const_lt hi] with y hy
    exact ⟨iff_of_true hi hy,iff_of_false hi.not_gt hy.not_gt⟩
  obtain ⟨y,hy,hlt⟩ := (hall.and self_mem_nhdsWithin).exists
  exact (show f t < y from hlt).ne' (hu y fun Q hQ => hy ⟨Q,hQ⟩)

def clock (a : ℝ) : H a :=
  ⟨raw a (fun t => t),_,show Read (fun t => t) by intro α U t z ht hz; exact Form.eq ht hz,rfl⟩

variable [Tame]
theorem clock_trans (a : ℝ) : Transcendental ℂ (clock a) := by
  apply transc
  have h : Rep (clock a) (fun t => (t:ℂ)) := rfl
  have he : ordinary a (clock a) = 1 :=
    (h.dx.eq (show Rep (1 : H a) (fun _ => 1) from rfl)).mpr
      (Eventually.of_forall fun t => by simpa using (hasDerivAt_id' t).ofReal_comp.deriv)
  exact he ▸ one_ne_zero

theorem Rep.nz {x : H a} {f : ℝ → ℂ} (hx : Rep x f) (hn : x ≠ 0) :
    ∀ᶠ t in 𝓝[>] a, f t ≠ 0 := by
  have h : Rep x⁻¹ (fun t => (f t)⁻¹) := congrArg Inv.inv hx
  have he := ((hx.mul h).eq (show Rep (1:H a) (fun _ => 1) from rfl)).mp (mul_inv_cancel₀ hn)
  filter_upwards [he] with t ht h0
  change f t * (f t)⁻¹ = 1 at ht
  simp [h0] at ht

theorem clock_closure {x : H a} {f : ℝ → ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hf : Signs f) (hx : Rep x (fun t => (f t:ℂ))) :
    x ∈ hull {clock a} := by
  classical
  obtain ⟨s,hs,hu⟩ := hf
  by_contra hn
  let v : Bool → H a := fun i => if i then x else clock a
  have hi : AlgebraicIndependent ℂ (fun _ : Unit => clock a) :=
    algebraicIndependent_unique_type_iff.mpr (clock_trans a)
  have hI : (geom (H a)).Indep {clock a} := by
    simpa only [range_const] using (show (geom (H a)).Indep (range (fun _ : Unit => clock a))
      from hi.to_subtype_range)
  rw [← SetLike.mem_coe,hull_eq] at hn
  obtain ⟨hI',hne⟩ := (hI.notMem_closure_iff (by simp [geom])).mp hn
  have hne' : x ≠ clock a := hne
  have hv : AlgebraicIndependent ℂ v := by
    apply AlgebraicIndependent.of_subtype_range
    · intro i j hij
      cases i <;> cases j <;> simp [v,hne',hne'.symm] at *
    apply hI'.subset
    rintro _ ⟨(_|_),rfl⟩ <;> simp [v]
  have he : ∀ᶠ t in 𝓝[>] a, ∀ i : ↥s, eval (pt t (f t)) i.val ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have h : ∀ j, Rep (v j) (fun t => pt t (f t) j) := by
      rintro (_|_)
      · rfl
      exact hx
    apply (rep_eval (f := fun t => pt t (f t)) h i.val).nz
    exact fun e => (hs i i.property).1
      ((algebraicIndependent_iff_injective_aeval.mp hv) (e.trans (map_zero _).symm))
  obtain ⟨t,ht,hb⟩ := (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ha.2))).exists
  obtain ⟨Q,hQ,h0⟩ := hits (f := f) hs t (hu t ⟨(ha.1.trans hb.1).le,hb.2.le⟩)
  exact ht ⟨Q,hQ⟩ h0

theorem period_rank (h : PeriodSigns) (ha : a ∈ Ioo (0:ℝ) 1)
    {r : ℝ → Space n} (hg : intervalGraph false (vars n) r)
    (hr : AnalyticOnNhd ℝ r (Ioo (0:ℝ) 1)) {M : Fin n → H a}
    (hm : ∀ j, Rep (M j) (fun t => (r t j:ℂ))) :
    (geom (H a)).cRk (range M) ≤ 1 := by
  have he : range M ⊆ hull {clock a} := by
    rintro _ ⟨j,rfl⟩
    exact clock_closure ha (h _ _ hg hr j) (hm j)
  rw [hull_eq] at he
  refine ((geom (H a)).cRk_mono he).trans ?_
  rw [Matroid.cRk_closure]
  exact ((geom (H a)).cRk_le_cardinalMk _).trans (mk_singleton _).le
end EAC.ResultI.Count.HP.Path
end
