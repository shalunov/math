module
public import SKCloneMarkedReflectedLimit
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology Classical
namespace SK

set_option maxHeartbeats 1300000

/-- Use the *same* even stationary circle representative, converted to
ordinary time; this is not a replacement with an averaged row. -/
def r102MarkedOrdinaryLag (β : ℝ) (F : C(AddCircle (1:ℝ),ℝ)) (t : ℝ) :=
  F ((t/β : ℝ) : AddCircle (1:ℝ))

theorem r102_marked_ordinary_lag_cont (β : ℝ) (F : C(AddCircle (1:ℝ),ℝ)) :
    Continuous (r102MarkedOrdinaryLag β F) :=
  F.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const β))

theorem r102_marked_ordinary_lag_fold {β : ℝ} (hb : 0<β) (F : C(AddCircle (1:ℝ),ℝ))
    (hEven : ∀ v,F (-v)=F v) (t : ℝ) :
    r102MarkedOrdinaryLag β F (β-t)=r102MarkedOrdinaryLag β F t := by
  unfold r102MarkedOrdinaryLag
  rw [show (β-t)/β=1-(t/β) by rw [sub_div,div_self hb.ne'],
    AddCircle.coe_sub,AddCircle.coe_period,zero_sub,hEven]

theorem r102_marked_circle_lag_on_square {β : ℝ} (hb : 0<β) (F : C(AddCircle (1:ℝ),ℝ))
    (hEven : ∀ v,F (-v)=F v) (u v : ℝ) :
    r102MarkedOrdinaryLag β F |β*u-β*v|=
      F ((v:AddCircle (1:ℝ))-(u:AddCircle (1:ℝ))) := by
  unfold r102MarkedOrdinaryLag
  have e : |β*u-β*v|/β=|v-u| := by
    rw [←mul_sub,abs_mul,abs_of_pos hb,mul_comm β,mul_div_cancel_right₀ _ hb.ne',abs_sub_comm]
  rw [e,← AddCircle.coe_sub]
  rcases le_total 0 (v-u) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,AddCircle.coe_neg,hEven]

/-- Exact clock on the literal retained marked law. A single *original*
strongly selected diagonal supplies every label; the separately proved
static-off-diagonal property is the only input on different labels. -/
theorem r102_original_marked_retained_clock_of_singleton
    {β : ℝ} (hb : 0<β) {ρ : ProbabilityMeasure CloneRetained} {D : Kern}
    (F : C(AddCircle (1:ℝ),ℝ)) (hEven : ∀ v,F (-v)=F v)
    (hF : (fun v:ℝ×ℝ=>F ((v.2:AddCircle (1:ℝ))-(v.1:AddCircle (1:ℝ))))=ᵐ[clock2] D)
    (hBound : ∀ t∈Icc (0:ℝ) 1,|F (t:AddCircle (1:ℝ))|≤1)
    (hDiag : ∀ᵐ x ∂ρ.toMeasure,∀ j : ℕ,x.1 (j,j)=D)
    (hStatic : ∀ᵐ x ∂ρ.toMeasure,∀ j l : ℕ,j≠l→x.1 (j,l)=cloneStaticProjection hb (x.1 (j,l))) :
    ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>r102MarkedOrdinaryLag β F) := by
  filter_upwards [hDiag,hStatic] with x dx sx
  refine ⟨?_,fun _=>r102_marked_ordinary_lag_cont β F,?_,?_,sx⟩
  · intro j
    rw [dx j]
    filter_upwards [hF] with v hv
    exact (r102_marked_circle_lag_on_square hb F hEven v.1 v.2).trans hv
  · intro _ t ht
    exact hBound (t/β) ⟨div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  · intro _ t _
    exact r102_marked_ordinary_lag_fold hb F hEven t

theorem r102_abs_clock_sub {β x y : ℝ} (hx : x∈Icc (0:ℝ) β) (hy : y∈Icc (0:ℝ) β) :
    |x-y|∈Icc (0:ℝ) β :=
  ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨by linarith only [hx.2,hy.1],by linarith only [hy.2,hx.1]⟩⟩

/-- The literal existing GridGood, using actual spin pins of the
specified living lag. Its sharp 2Γ condition is a separate model
estimate: no continuous profile is silently declared Lipschitz. -/
def r102MarkedGrid {β : ℝ} (H : ℝ→ℝ) (b : ∀ t∈Icc (0:ℝ) β,|H t|≤1) : GridSpace β :=
  fun p=>⟨H |p.1.val-p.2.val|,abs_le.mp (b _ (r102_abs_clock_sub p.1.property.1 p.2.property.1))⟩

theorem r102_marked_grid_good {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (H : ℝ→ℝ) (b : ∀ t∈Icc (0:ℝ) β,|H t|≤1)
    (one : H 0=1) (fold : ∀ t∈Icc (0:ℝ) β,H (β-t)=H t)
    (lip : ∀ s t : ℝ,t∈Icc (0:ℝ) β → s∈Icc (0:ℝ) β → |H s-H t|≤2*Γ*|s-t|) :
    GridGood Γ hb (r102MarkedGrid H b) := by
  constructor
  · intro a t
    change H |a.val-t.val|=H |t.val-a.val|
    rw [abs_sub_comm]
  · intro a
    change H |a.val-a.val|=1
    rwa [sub_self,abs_zero]
  · intro v
    change H |β-v.val|=H |0-v.val|
    rw [abs_of_nonneg (sub_nonneg.mpr v.property.1.2),zero_sub,abs_neg,abs_of_nonneg v.property.1.1]
    exact fold _ v.property.1
  · intro a t v
    change abs (H (abs (a.val-v.val))-H (abs (t.val-v.val)))≤2*Γ*|a.val-t.val|
    refine (lip _ _ (r102_abs_clock_sub t.property.1 v.property.1) (r102_abs_clock_sub a.property.1 v.property.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have p := abs_abs_sub_abs_le_abs_sub (a.val-v.val) (t.val-v.val)
    convert p using 1; ring
  · intro a v d hd hsum _
    change H |a.val-v.val|=H |0-d.val|
    rw [← hsum,show a.val-(a.val+d.val)= -d.val by ring,zero_sub]

theorem r102_marked_profile_grid_eq {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (H : ℝ→ℝ) (b : ∀ t∈Icc (0:ℝ) β,|H t|≤1) (hC : Continuous H)
    (lip : ∀ s t : ℝ,t∈Icc (0:ℝ) β → s∈Icc (0:ℝ) β → |H s-H t|≤2*Γ*|s-t|) :
    EqOn (profile Γ hb (r102MarkedGrid H b)) H (Icc 0 β) := by
  intro t ht
  have sample (a : Tick β) : readQ (r102MarkedGrid H b) (origin hb) a=H a.val := by
    change H |0-a.val|=H a.val
    rw [zero_sub,abs_neg,abs_of_nonneg a.property.1.1]
  apply le_antisymm
  · have hV : Tendsto (fun k=>H (lowerTick hb k t).val+2*Γ*|t-(lowerTick hb k t).val|)
      atTop (𝓝 (H t)) := by
      have h := lower_tendsto hb ht
      simpa only [Function.comp_apply,sub_self,abs_zero,mul_zero,add_zero] using
        ((hC.continuousAt.tendsto.comp h).add (((tendsto_const_nhds (x:=t)).sub h).abs.const_mul (2*Γ)))
    exact ge_of_tendsto' hV (fun k=>by
      rw [← sample]
      exact profile_upper hg hb (r102MarkedGrid H b) t (lowerTick hb k t))
  · have hNE : Nonempty (Tick β) := ⟨origin hb⟩
    unfold profile
    apply le_ciInf
    intro a
    rw [sample a]
    have e := (le_abs_self (H t-H a.val)).trans (lip _ _ a.property.1 ht)
    linarith

theorem r102_marked_grid_unit_profile {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (H : ℝ→ℝ) (b : ∀ t∈Icc (0:ℝ) β,|H t|≤1) (hc : Continuous H)
    (lip : ∀ s t : ℝ,t∈Icc (0:ℝ) β → s∈Icc (0:ℝ) β → |H s-H t|≤2*Γ*|s-t|)
    {D : Kern} (rep : (fun v:ℝ×ℝ=>H |β*v.1-β*v.2|)=ᵐ[clock2] D) :
    unitProfile Γ hb (r102MarkedGrid H b)=ᵐ[clock2] D := by
  filter_upwards [rep,ae_clock] with v e hv
  have he : |β*v.1-β*v.2|∈Icc (0:ℝ) β :=
    r102_unit_clock_abs_lag hb hv
  change profile Γ hb (r102MarkedGrid H b) |β*v.1-β*v.2|=D v
  exact (r102_marked_profile_grid_eq hg hb H b hc lip he).trans e

end SK
end
end
#print axioms SK.r102_original_marked_retained_clock_of_singleton
#print axioms SK.r102_marked_grid_good
#print axioms SK.r102_marked_grid_unit_profile
