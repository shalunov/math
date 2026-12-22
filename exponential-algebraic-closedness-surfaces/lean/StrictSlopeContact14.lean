module
public import StrictPhysicalContact14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {W : Set (Point n)} {A : Rows 2 n}

theorem closed_flat_smul {w : Fin n → ℝ} (h : w ∈ closure (RegularFlat W A)) {c : ℝ} (pos : 0 < c) :
    c • w ∈ closure (RegularFlat W A) := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z => c • z
  have ct : Continuous f := by unfold f; fun_prop
  exact (closure_mono (show f '' RegularFlat W A ⊆ RegularFlat W A from
    fun _ ⟨u,hu,eq⟩ => eq ▸ regular_smul hu pos)) (mem_closure_image ct.continuousAt h)

theorem physical_smul (cone : ∀ x ∈ X, ∀ c : ℂ, c ≠ 0 → c • x ∈ X)
    {v} (h : v ∈ physicalContact W X A) {c : ℝ} (pos : 0 < c) :
    c • v ∈ physicalContact W X A := by
  obtain ⟨x,xh,eq,hit⟩ := h
  refine ⟨(c:ℂ) • x,cone x xh _ (by exact_mod_cast pos.ne'),?_,?_⟩
  · rw [← integralRows_apply,map_smul,integralRows_apply,eq]
    ext j <;> simp [imaginaryBase,mul_left_comm]
  · have re : realVector ((c:ℂ) • x) = c • realVector x := by
      funext i; simp [realVector,Complex.mul_re]
    rw [re]
    exact closed_flat_smul hit pos

/-- For a positively conical subset of the real quotient plane, a real
two-dimensional open patch is equivalent to a single nondegenerate
interval of slopes on a line away from the origin. -/
theorem cone_open_iff_interval {C : Set (Fin 2 → ℝ)} (cone : ∀ x ∈ C, ∀ c : ℝ, 0<c → c • x ∈ C) :
    (interior C).Nonempty ↔ ∃ a : ℝ, a ≠ 0 ∧ ∃ b c : ℝ, b<c ∧
        ∀ t ∈ Ioo b c, (![a,t] : Fin 2 → ℝ) ∈ C := by
  constructor
  · intro op
    obtain ⟨x,hx,gen⟩ := (dense_genericRates 2).inter_open_nonempty (interior C) isOpen_interior op
    have rowNe : ((1 : Rows 2 2) 0) ≠ 0 := by intro e; have he := congrFun e 0; simpa using he
    have non : x 0 ≠ 0 := (wt_one x 0) ▸ gen _ rowNe
    let f (t : ℝ) : Fin 2 → ℝ := ![x 0,t]
    have ct : Continuous f := continuous_pi (fun i => by
      fin_cases i; exact continuous_const; exact continuous_id)
    have e : f (x 1) = x := by funext j; fin_cases j <;> rfl
    have U : IsOpen (f ⁻¹' interior C) := isOpen_interior.preimage ct
    obtain ⟨b,c,bc,sub⟩ := U.exists_Ioo_subset (show (f ⁻¹' interior C).Nonempty from ⟨x 1,e ▸ hx⟩)
    exact ⟨x 0,non,b,c,bc,fun t ht => interior_subset (sub ht)⟩
  · rintro ⟨a,an,b,c,bc,interval⟩
    let k (v : Fin 2 → ℝ) := v 0 / a
    have ct : Continuous k := (continuous_apply _).div_const _
    let O := {v : Fin 2 → ℝ | 0 < k v ∧ b*k v < v 1 ∧ v 1 < c*k v}
    have op : IsOpen O := (isOpen_lt continuous_const ct).inter
      ((isOpen_lt (continuous_const.mul ct) (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) (continuous_const.mul ct)))
    obtain ⟨t,th⟩ := nonempty_Ioo.mpr bc
    have ne : O.Nonempty := ⟨![a,t],by
      change 0 < a/a ∧ b*(a/a)<t ∧ t<c*(a/a)
      simpa [an] using th⟩
    apply ne.mono (op.subset_interior_iff.mpr ?_)
    intro y hy
    have pos := hy.1
    let t := y 1 / k y
    have h : t ∈ Ioo b c := ⟨(lt_div_iff₀ pos).mpr hy.2.1,(div_lt_iff₀ pos).mpr hy.2.2⟩
    have equal : k y • (![a,t] : Fin 2 → ℝ) = y := by
      funext j
      fin_cases j
      · change y 0/a*a=y 0; field_simp
      · change k y*(y 1/k y)=y 1; field_simp
    exact equal ▸ cone _ (interval t h) _ pos

/-- Sharp scalar reduction of the genuine OrdinaryContact gate in every
ambient rank. Different points may witness different slopes; no analytic
branch, parametrized selector, sign strictness, or 2D patch is assumed. -/
theorem ordinary_iff_slope_interval (hx : ClosedPrime X) (dim : ¬AtLeast X id 3)
    (conic : ∀ x ∈ X, ∀ c : ℂ, c ≠ 0 → c • x ∈ X) :
    OrdinarySheet W X ↔ ∃ A : Rows 2 n, Indep A ∧ Dominant X (addMap A) ∧
      ∃ a : ℝ, a ≠ 0 ∧ ∃ b c : ℝ, b<c ∧ ∀ t ∈ Ioo b c,
        ∃ x ∈ X, addMap A x = imaginaryBase ![a,t] ∧ realVector x ∈ closure (RegularFlat W A) := by
  rw [ordinary_iff_physical_interior hx dim]
  apply exists_congr
  intro A
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact cone_open_iff_interval (fun _ h _ pos => physical_smul conic h pos)

end EAC.ResultI.StrictCone
end
