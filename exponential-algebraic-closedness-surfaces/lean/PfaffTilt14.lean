module
public import PfaffTwoTemplate14
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
variable {d : ℕ}
def tilt (E : Space d→ℝ) (a z: Space d) := E z-∑i,a i*z i
def grad (E : Space d→ℝ) (z:Space d) : Space d := fun i=>fderiv ℝ E z (Pi.single i 1)

theorem tilt_cont (E : Space d→ℝ) (h : Continuous E) :
    Continuous (fun p : Space d×Space d=>tilt E p.1 p.2) := by
  unfold tilt;fun_prop

theorem tilt_min_grad (E : Space d→ℝ) (a z:Space d) (hd : DifferentiableAt ℝ E z)
    (hm : IsLocalMin (tilt E a) z) : grad E z=a := by
  let A : Space d→L[ℝ] ℝ := ∑i,a i • ContinuousLinearMap.proj (R:=ℝ) i
  have eq : ∀u,tilt E a u=E u-A u := by
    intro u;simp [tilt,A,smul_eq_mul]
  have der : HasFDerivAt (tilt E a) (fderiv ℝ E z-A) z := (funext eq).symm ▸ hd.hasFDerivAt.sub A.hasFDerivAt
  have same := sub_eq_zero.mp (der.fderiv.symm.trans hm.fderiv_eq_zero)
  funext i;change fderiv ℝ E z _=_;rw [same]
  simp [A,Pi.single_apply]

theorem persist_min (E : Space d→ℝ) (hE : Differentiable ℝ E) (x:Space d) {r:ℝ}
    (hr:0<r) (hs:∀z∈sphere x r,E x<E z) :
    ∀ᶠ a in 𝓝 (0:Space d),∃z∈ball x r,grad E z=a := by
  have hc := tilt_cont E hE.continuous
  have stable : ∀ᶠ a in 𝓝 (0:Space d),∀z∈sphere x r,tilt E a x < tilt E a z := by
    apply (isCompact_sphere x r).eventually_forall_of_forall_eventually
    intro z hz
    have h1 : Continuous (fun p : Space d×Space d=>tilt E p.1 x) := hc.comp (continuous_fst.prodMk continuous_const)
    exact (isOpen_lt h1 hc).mem_nhds (by simpa [tilt] using hs z hz)
  filter_upwards [stable] with a ha
  have hv : Continuous (tilt E a) := hc.comp (continuous_const.prodMk continuous_id)
  have center : x∈closedBall x r := mem_closedBall_self hr.le
  obtain ⟨z,hz,lo⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,center⟩ hv.continuousOn
  have hin : z∈ball x r := lt_of_le_of_ne hz (fun eq=>not_lt_of_ge (lo center) (ha z eq))
  exact ⟨z,hin,tilt_min_grad E a z (hE z) (lo.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall))⟩

theorem frequent_regular (G : Space d→Space d) (hG:Differentiable ℝ G) (a:Space d) :
    ∃ᶠ b in 𝓝 a,∀z,G z=b→(fderiv ℝ G z).det≠0 := by
  let S := {z : Space d | (fderiv ℝ G z).det=0}
  have null : volume (G '' S)=0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun z _=>(hG z).hasFDerivAt.hasFDerivWithinAt) (fun _ h=>h)
  intro bad
  have big : G '' S∈𝓝 a := by
    filter_upwards [bad] with b hb
    push Not at hb
    obtain ⟨z,eq,zero⟩ := hb
    exact ⟨z,zero,eq⟩
  exact (MeasureTheory.Measure.measure_pos_of_mem_nhds volume big).ne' null

/-- An arbitrary isolated strict minimum persists as a genuine transverse
critical point under a single common small tilt; no nonsingularity of the
unperturbed zeros and no global isolation of all other zeros is required. -/
theorem minima_of_regular (E : Space d→ℝ) (hE:Differentiable ℝ E) (hg:Differentiable ℝ (grad E))
    {K} (count : ∀a,Size (fun z=>grad E z=a ∧ (fderiv ℝ (grad E) z).det≠0) K) :
    Size (fun x=>∀ᶠ z in 𝓝 x,z≠x→E x<E z) K := by
  classical
  intro s hs
  obtain ⟨U,op,dis⟩ := s.finite_toSet.t2_separation
  have each (x:s) : ∀ᶠ a in 𝓝 (0:Space d),∃z∈U x,grad E z=a := by
    have hood : {z|z∈U x ∧ (z≠x.val→E x<E z)}∈𝓝 x.val := inter_mem ((op x).2.mem_nhds (op x).1) (hs x x.prop)
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hood
    have hhalf : 0<r/2 := by positivity
    have pers := persist_min E hE x hhalf (fun z hz=>
      (sub (show z∈ball x.val r by change dist z x.val<r;rw [mem_sphere.mp hz];linarith)).2
        (fun eq=>by rw [eq,mem_sphere,dist_self] at hz;linarith))
    filter_upwards [pers] with a ha
    obtain ⟨z,hz,eq⟩ := ha
    exact ⟨z,(sub ((ball_subset_ball (by linarith : r/2≤r)) hz)).1,eq⟩
  obtain ⟨a,regular,allz⟩ := ((frequent_regular (grad E) hg 0).and_eventually (Filter.eventually_all.mpr each)).exists
  choose z mem eq using allz
  have inj : Function.Injective z := by
    intro i j e
    by_contra neq
    exact Set.disjoint_left.mp (dis i.prop j.prop (fun h=>neq (Subtype.ext h))) (mem i) (e ▸ mem j)
  have bound := count a (Finset.univ.image z) (by
    intro w hw;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw;exact ⟨eq i,regular _ (eq i)⟩)
  simpa [Finset.card_image_of_injective _ inj] using bound
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
