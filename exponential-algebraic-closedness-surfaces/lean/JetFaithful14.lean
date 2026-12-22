module
public import StrongJet14
public import ImplicitMixed14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo
open Uniform.SurfaceSigns

/-- The repaired segment condition forces the literal coordinate derivative,
    including at a face of the order box where another index is already r. -/
theorem StrongCoherent.partial {p r : ℕ} {D : Data p} (h : StrongCoherent r D)
    {a : Index p} (ha : ∀ i, a i ≤ r) {j : Fin p} (hj : a j < r)
    {x : Space p} (hx : cube x) :
    HasDerivAt (fun t => D a (Function.update x j t)) (D (bump a j) x) (x j) := by
  classical
  let v := (x j + 1)/2
  let y := Function.update x j v
  have hv : x j < v := by unfold v;linarith [(hx j).2]
  have hy : cube y := by
    intro i
    by_cases e : i = j
    · subst i
      simp only [y,Function.update_self]
      exact ⟨(hx j).1.trans hv,by unfold v;linarith [(hx j).2]⟩
    simpa [y,Function.update_of_ne e] using hx i
  have HS : ∀ i, x i ≠ y i → a i < r := by
    intro i hn
    by_cases e : i = j
    · simpa [e] using hj
    exact False.elim (hn (by simp [y,Function.update_of_ne e]))
  have H := h a ha x y hx hy HS 0 (by constructor <;> norm_num)
  have m0 : mix x y 0 = x := by funext i;simp [mix]
  have e : (∑ i, (y i - x i)*D (bump a i) (mix x y 0)) = (v-x j)*D (bump a j) x := by
    rw [Finset.sum_eq_single j,m0]
    · simp [y]
    · intro i _ hn;simp [y,Function.update_of_ne hn]
    simp
  rw [e] at H
  let T := fun t : ℝ => (t-x j)/(v-x j)
  have ht : HasDerivAt T (1/(v-x j)) (x j) := ((hasDerivAt_id' _).sub_const (x j)).div_const _
  have tz : T (x j) = 0 := by simp [T]
  rw [←tz] at H
  have J := H.comp (x j) ht
  have em (t : ℝ) : mix x y (T t) = Function.update x j t := by
    funext i
    by_cases e' : i = j
    · subst i
      simp only [mix,y,T,Function.update_self]
      field_simp [(sub_pos.mpr hv).ne'];ring
    simp [mix,y,Function.update_of_ne e']
  simp only [Function.comp_def,em] at J
  convert J using 1
  field_simp [(sub_pos.mpr hv).ne']

def orderOf {p : ℕ} : List (Fin p) → Index p
  | [] => 0
  | j::w => bump (orderOf w) j

theorem cube_open (p : ℕ) : IsOpen {u : Space p | cube u} := by
  change IsOpen {u : Space p | ∀ i, u i ∈ Ioo 0 1}
  rw [show {u : Space p | ∀ i, u i ∈ Ioo (0:ℝ) 1} =
      ⋂ i : Fin p, ((fun u : Space p => u i) ⁻¹' Ioo 0 1) by ext;simp]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

/-- Every legal mixed derivative word agrees with the actual stored entry,
    not just first-order derivatives or the table's numerical bounds. -/
theorem StrongCoherent.mixed_eq {p r : ℕ} {D : Data p} (h : StrongCoherent r D)
    (w : List (Fin p)) (hw : ∀ i, orderOf w i ≤ r)
    {u : Space p} (hu : cube u) : Uniform.SurfaceSigns.mixed (D 0) w u = D (orderOf w) u := by
  induction w generalizing u with
  | nil => rfl
  | cons j w ih =>
    have hw' (i : Fin p) : orderOf w i ≤ r := by
      have e := hw i; simp only [orderOf,bump] at e;split at e <;> omega
    have hj : orderOf w j < r := by
      have e := hw j; simpa [orderOf,bump] using e
    have he : Uniform.SurfaceSigns.mixed (D 0) w =ᶠ[𝓝 u] D (orderOf w) := by
      filter_upwards [(cube_open p).mem_nhds hu] with z hz
      exact ih hw' hz
    have hc : Continuous (fun t : ℝ => Function.update u j t) := continuous_const.update _ continuous_id
    have ht : Tendsto (fun t : ℝ => Function.update u j t) (𝓝 (u j)) (𝓝 u) := by
      simpa only [Function.update_eq_self] using (hc.continuousAt (x := u j)).tendsto
    exact (he.comp_tendsto ht).deriv_eq.trans (h.partial hw' hj hu).deriv

end EAC.ResultI.Count.HP.Geo
end
