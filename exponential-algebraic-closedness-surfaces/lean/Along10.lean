module
public import Branch10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local

variable {n : ℕ} {a : ℝ} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {E : Set (Point n)}
  {D : Display (q := q) F} {P : Pattern (ExpIndex n)}

theorem Rep.sum {ι : Type} (s : Finset ι) {x : ι → H a} {f : ι → ℝ → ℂ}
    (h : ∀ j, Rep (x j) (f j)) :
    Rep (∑ j ∈ s, x j) (fun t => ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Rep.prod {ι : Type} (s : Finset ι) {x : ι → H a} {f : ι → ℝ → ℂ}
    (h : ∀ j, Rep (x j) (f j)) :
    Rep (∏ j ∈ s, x j) (fun t => ∏ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem Rep.pow {x : H a} {f : ℝ → ℂ} (hx : Rep x f) (k : ℕ) :
    Rep (x^k) (fun t => f t ^ k) := by
  induction k with
  | zero => simp; rfl
  | succ k ih => simp_rw [pow_succ]; exact ih.mul hx

namespace Lift
variable (L : Lift D P E a)
def W (l : Fin n) := L.X l - L.M l * algebraMap ℂ (H a) turn
def w (l : Fin n) (t : ℝ) := (L.p t).1 l - (L.r t l:ℂ) * turn
theorem rwG (l : Fin n) : Rep (L.W l) (L.w l) :=
  (L.rx l).sub ((L.rm l).mul (constRep a turn))

include L in
theorem near : Icc (0:ℝ) 1 ∈ 𝓝 a := Icc_mem_nhds L.ha.1 L.ha.2
theorem expw (hc : ClosedG E) (l : Fin n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Complex.exp (L.w l t) = (L.p t).2 l := by
  rw [w,L.logeq _ ht,add_sub_cancel_right,Complex.exp_log (hc.1 _ (L.star _ ht).1 l)]

theorem local_branch (hc : ClosedG E) (l : Fin n) :
    AnalyticAt ℂ (branch ((L.p a).2 l)) ((L.p a).2 l) ∧
    HasDerivAt (branch ((L.p a).2 l)) ((L.p a).2 l)⁻¹ ((L.p a).2 l) ∧
    ∀ᶠ t in 𝓝 a, L.w l t = branch ((L.p a).2 l) ((L.p t).2 l) := by
  have ha := Ioo_subset_Icc_self L.ha
  have hb := branch_at (hc.1 _ (L.star _ ha).1 l)
  have hr := (continuous_apply l).continuousAt.comp (L.an a L.ha).continuousAt
  have hx := (continuous_apply l).continuousAt.comp (L.cont.continuousAt L.near).fst
  refine ⟨hb.1,hb.2,branch_near (f := L.w l) (g := fun t => (L.p t).2 l)
    (hx.sub ((Complex.continuous_ofReal.continuousAt.comp hr).mul continuousAt_const))
    (mem_of_superset L.near (fun _ ht => L.expw hc l _ ht)) ?_⟩
  rw [w,L.logeq _ ha,add_sub_cancel_right]

theorem ynz (hc : ClosedG E) (j : Fin n) : L.Y j ≠ 0 := by
  intro e
  have he := ((L.ry j).eq (show Rep (0 : H a) (fun _ => 0) from rfl)).mp e
  obtain ⟨t,ht,h⟩ := (he.and (eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds L.near))).exists
  exact hc.1 _ (L.star t h).1 j ht

variable [Tame]
theorem log_derivative (hc : ClosedG E) (j : Fin n) :
    ordinary a (L.Y j) = L.Y j * ordinary a (L.W j) := by
  have hb := (L.local_branch hc j).2.2.filter_mono (nhdsWithin_le_nhds (s := Ioi a))
  have hw : Rep (L.W j) (fun t => branch ((L.p a).2 j) ((L.p t).2 j)) :=
    (L.rwG j).trans (raw_eq.mpr hb)
  apply logarithmic hw (L.ry j)
  filter_upwards [mem_nhdsWithin_of_mem_nhds L.near,hb] with t ht he
  exact (L.expw hc j t ht).symm.trans (congrArg Complex.exp he)

theorem mon_rep (i : ExpIndex n) :
    Rep (mon L.Y i) (fun t => mon (L.p t).2 i) :=
  Rep.prod Finset.univ (x := fun j => L.Y j ^ i j)
    (f := fun j t => (L.p t).2 j ^ i j) fun j => (L.ry j).pow _

theorem varying :
    ordinary a (mon L.Y L.i.val / mon L.Y L.j.val) ≠ 0 := by
  intro h
  obtain ⟨c,he⟩ := (constants_exact _).mp h
  exact L.moves c ((((L.mon_rep _).div (L.mon_rep _)).eq (constRep a c)).mp he)
end Lift
end EAC.ResultI.Count.HP.Path
end
