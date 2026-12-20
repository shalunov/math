module
public import SKHankel
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section
noncomputable section
open Filter Topology Set Finset BigOperators
open scoped Classical
namespace SK

/-- Full two-replica reflected panel after the other block has become
    a static scalar: the distinct diagonal profiles are retained. -/
def TwoReplicaReflected (β : ℝ) (H₀ H₁ : ℝ→ℝ) (r : ℝ) : Prop :=
  ∀ (m : ℕ) (u a b : Fin m→ℝ), (∀ i,u i∈Icc 0 (β/2)) →
    0 ≤ hankel H₀ u a + hankel H₁ u b + 2*r*(∑ i,a i)*(∑ j,b j)

theorem hankel_neg_coeff (H : ℝ→ℝ) {m : ℕ} (u a : Fin m→ℝ) :
    hankel H u (fun i=> -a i)=hankel H u a := by
  unfold hankel
  simp [neg_mul, mul_neg]

theorem hankel_sub_const (H : ℝ→ℝ) (r : ℝ) {m : ℕ} (u a : Fin m→ℝ) :
    hankel (fun t=>H t-r) u a = hankel H u a-r*(∑ i,a i)^2 := by
  unfold hankel
  simp_rw [mul_sub,sum_sub_distrib]
  have hprod : (∑ i,∑ j,a i*a j*r)=r*(∑ i,a i)^2 := by
    calc
      _ = ∑ i,(a i*(∑ j,a j))*r := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul,← mul_sum]
      _ = _ := by
        rw [← sum_mul,← sum_mul]
        ring
  rw [hprod]

theorem hankel_tendsto_pointwise {ι : Type*} {l : Filter ι}
    {H : ι→ℝ→ℝ} {G : ℝ→ℝ} {m : ℕ} (u a : Fin m→ℝ)
    (h : ∀ i j,Tendsto (fun n=>H n (u i+u j)) l (𝓝 (G (u i+u j)))) :
    Tendsto (fun n=>hankel (H n) u a) l (𝓝 (hankel G u a)) := by
  unfold hankel
  exact tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>
    (tendsto_const_nhds (x:=a i*a j)).mul (h i j)))

/-- Take a genuinely reflected neighboring marked replica to the
    same profile. Opposite test coefficients subtract its static
    overlap, not the diagonal average. -/
theorem reflected_clone_radius_residual {ι : Type*} {l : Filter ι} [NeBot l]
    {β s : ℝ} {H : ℝ→ℝ} {near : ι→ℝ→ℝ} {r : ι→ℝ}
    (hpair : ∀ᶠ k in l,TwoReplicaReflected β H (near k) (r k))
    (hnear : ∀ t∈Icc 0 β,Tendsto (fun k=>near k t) l (𝓝 (H t)))
    (hr : Tendsto r l (𝓝 s)) : HankelPositive β (fun t=>H t-s) := by
  intro m u a hu
  have hw := hankel_tendsto_pointwise u a (fun i j=>hnear (u i+u j)
    ⟨add_nonneg (hu i).1 (hu j).1,by have h₁ := (hu i).2; have h₂ := (hu j).2; linarith⟩)
  have ht :
      Tendsto (fun k=>hankel H u a+hankel (near k) u a-2*r k*(∑ i,a i)^2) l
        (𝓝 (hankel H u a+hankel H u a-2*s*(∑ i,a i)^2)) :=
    ((tendsto_const_nhds (x:=hankel H u a)).add hw).sub
      (((tendsto_const_nhds (x:=(2:ℝ))).mul hr).mul (tendsto_const_nhds (x:=(∑ i,a i)^2)))
  have hn : 0≤hankel H u a+hankel H u a-2*s*(∑ i,a i)^2 :=
    ge_of_tendsto ht (hpair.mono (fun k hk=>by
      have hh := hk m u a (fun i=> -a i) hu
      rw [hankel_neg_coeff,Finset.sum_neg_distrib] at hh
      linarith only [hh,show 2*r k*(∑ i,a i)*(-(∑ i,a i)) =
        -(2*r k*(∑ i,a i)^2) from by ring]))
  rw [hankel_sub_const]
  linarith only [hn]

/-- A one-point reflected minor at pin β/4 probes the actual
    empirical midpoint β/2. -/
theorem reflected_midpoint_from_residual {β s : ℝ} (hb : 0≤β) {H : ℝ→ℝ}
    (h : HankelPositive β (fun t=>H t-s)) : s≤H (β/2) := by
  have ht : β/4∈Icc 0 (β/2) := ⟨by positivity, by linarith⟩
  have hc := h 1 (fun _=>β/4) (fun _=>1) (fun _=>ht)
  unfold hankel at hc
  simpa [show β/4+β/4=β/2 by ring,sub_nonneg] using hc

theorem HankelPositive.lower_static {β q s : ℝ} {H : ℝ→ℝ} (hqs : q≤s)
    (h : HankelPositive β (fun t=>H t-s)) : HankelPositive β (fun t=>H t-q) := by
  intro m u a hu
  have hh := h m u a hu
  rw [hankel_sub_const] at hh ⊢
  exact hh.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hqs (sq_nonneg _)) _)

/-- Physical sign from reflected clone radius and the same-mark
    midpoint minimum. The separate pressure/clone prediction must
    still furnish q≤s for its genuine scalar support top. -/
theorem actual_residual_from_clone_top {β q s : ℝ} (hb : 0≤β) {H : ℝ→ℝ}
    (hqs : q≤s) (hmid : ∀ t∈Icc 0 β,H (β/2)≤H t)
    (h : HankelPositive β (fun t=>H t-s)) :
    q≤H (β/2) ∧ (∀ t∈Icc 0 β,0≤H t-q) ∧ HankelPositive β (fun t=>H t-q) := by
  have hm := hqs.trans (reflected_midpoint_from_residual hb h)
  exact ⟨hm,fun t ht=>sub_nonneg.mpr (hm.trans (hmid t ht)),h.lower_static hqs⟩

theorem HankelPositive.pointwise_on_circle {β : ℝ} {H : ℝ→ℝ}
    (h : HankelPositive β H) {t : ℝ} (ht : t∈Icc 0 β) : 0≤H t := by
  have hp : t/2∈Icc 0 (β/2) :=
    ⟨div_nonneg ht.1 (by norm_num),div_le_div_of_nonneg_right ht.2 (by norm_num)⟩
  have hc := h 1 (fun _=>t/2) (fun _=>1) (fun _=>hp)
  unfold hankel at hc
  simpa [show t/2+t/2=t by ring] using hc

/-- Every lag in the circle is itself a one-point reflected minor.
    The pointwise ferromagnetic sign needs no additional independently
    assumed midpoint-minimum property once the reflected residual holds. -/
theorem actual_residual_without_minimum_assumption {β q s : ℝ} (hb : 0≤β) {H : ℝ→ℝ}
    (hqs : q≤s) (h : HankelPositive β (fun t=>H t-s)) :
    q≤H (β/2) ∧ (∀ t∈Icc 0 β,0≤H t-q) ∧ HankelPositive β (fun t=>H t-q) := by
  have hr := h.lower_static hqs
  exact ⟨hqs.trans (reflected_midpoint_from_residual hb h),fun t ht=>hr.pointwise_on_circle ht,hr⟩

/-- For a symmetric physical lag, a two-pin antisymmetric test
    recovers the midpoint minimum without a separate convexity proof. -/
theorem midpoint_minimum_of_reflection_symm {β : ℝ} {H : ℝ→ℝ}
    (h : HankelPositive β H) (hs : ∀ t∈Icc 0 β,H (β-t)=H t)
    {t : ℝ} (ht : t∈Icc 0 β) : H (β/2)≤H t := by
  let v : Fin 2→ℝ := ![t/2,(β-t)/2]
  let a : Fin 2→ℝ := ![1,-1]
  have hv (i : Fin 2) : v i∈Icc 0 (β/2) := by
    have h1 := ht.1
    have h2 := ht.2
    fin_cases i <;> simp [v] <;> constructor <;> linarith
  have hn := h 2 v a hv
  have h₁ : t/2+t/2=t := by ring
  have h₂ : t/2+(β-t)/2=β/2 := by ring
  have h₃ : (β-t)/2+t/2=β/2 := by ring
  have h₄ : (β-t)/2+(β-t)/2=β-t := by ring
  simp [hankel,v,a,Fin.sum_univ_two,h₁,h₂,h₃,h₄,hs t ht] at hn
  linarith

theorem selected_ferromagnetic_from_reflected_radius {β q s ell c : ℝ} {H B : ℝ→ℝ}
    (hb : 0≤β) (hq : 0≤q) (hqs : q≤s) (hc : 0≤c)
    (hB : ∀t∈Icc 0 β,0≤B t)
    (h : HankelPositive β (fun t=>H t-s)) :
    ∀ t∈Icc 0 β,0≤ell^2*(H t-q)+c*H t+B t := by
  intro t ht
  have hres := (actual_residual_without_minimum_assumption hb hqs h).2.1 t ht
  have hH : 0≤H t := hq.trans (sub_nonneg.mp hres)
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hres) (mul_nonneg hc hH)) (hB t ht)

theorem reflected_residual_closed {ι : Type*} {l : Filter ι} [NeBot l]
    {β : ℝ} {q qStar : ℝ} {H : ℝ→ℝ} {Hs : ι→ℝ→ℝ} {qs : ι→ℝ}
    (hq : q≤qStar) (hHt : ∀ t∈Icc 0 β,Tendsto (fun k=>Hs k t) l (𝓝 (H t)))
    (hqt : Tendsto qs l (𝓝 qStar))
    (h : ∀ᶠ k in l,HankelPositive β (fun t=>Hs k t-qs k)) :
    HankelPositive β (fun t=>H t-q) := by
  apply HankelPositive.lower_static hq
  intro m u a hu
  apply ge_of_tendsto (hankel_tendsto_pointwise (H:=fun k t=>Hs k t-qs k)
    (G:=fun t=>H t-qStar) (l:=l) u a (fun i j=>
    (hHt _ ⟨add_nonneg (hu i).1 (hu j).1,by have h₁ := (hu i).2; have h₂ := (hu j).2; linarith⟩).sub hqt))
  exact h.mono (fun k hk=>hk m u a hu)

end SK
end
end
#print axioms SK.reflected_clone_radius_residual
#print axioms SK.reflected_midpoint_from_residual
#print axioms SK.actual_residual_from_clone_top
#print axioms SK.reflected_residual_closed
