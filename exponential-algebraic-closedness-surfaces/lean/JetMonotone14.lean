module
public import JetSigns14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {n : ℕ} {I : Type}

theorem update_deriv (z : Space n) (i : Fin n) (t : ℝ) :
    HasDerivAt (Function.update z i) (axis i) t := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases h : k = i
  · subst k
    simpa [axis] using hasDerivAt_id' t
  simpa [axis,Function.update_of_ne h,Pi.single_eq_of_ne h] using hasDerivAt_const t (z k)

theorem delta_eq_part {f : Space n → ℝ} {z : Space n} (h : DifferentiableAt ℝ f z) (i : Fin n) :
    delta i f z = part f z i := by
  have he : Function.update z i (z i) = z := Function.update_eq_self _ _
  have hd := (he.symm ▸ h.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (Function.update z i (z i))).comp_hasDerivAt (z i) (update_deriv z i _)
  exact hd.deriv

theorem mixed_analytic {g : Space n → ℝ} {z : Space n} (ha : AnalyticAt ℝ g z) (w : List (Fin n)) :
    AnalyticAt ℝ (mixed g w) z := by
  induction w with
  | nil => exact ha
  | cons i w h =>
    let L := ContinuousLinearMap.apply ℝ ℝ (axis i)
    have hh := (L.analyticAt _).comp (f := fderiv ℝ (mixed g w)) (g := L) h.fderiv
    apply hh.congr
    filter_upwards [h.eventually_analyticAt] with v hv
    exact (delta_eq_part hv.differentiableAt i).symm

/-- An actual univariate derivative along a coordinate interval. -/
theorem along_mixed {g : Space n → ℝ} {z : Space n} {i : Fin n} {t : ℝ} (w : List (Fin n))
    (ha : AnalyticAt ℝ g (Function.update z i t)) :
    HasDerivAt (fun u => mixed g w (Function.update z i u))
      (mixed g (i::w) (Function.update z i t)) t := by
  have H := (mixed_analytic ha w).differentiableAt
  have he := H.hasFDerivAt.comp_hasDerivAt t (update_deriv z i t)
  change HasDerivAt _ (delta i (mixed g w) (Function.update z i t)) t
  rw [delta_eq_part H]
  exact he

theorem mono_on_axis {g : Space n → ℝ} {z : Space n} {i : Fin n} {D : Set ℝ} {k : Fin 3}
    (w : List (Fin n)) (hd : Convex ℝ D)
    (ha : ∀ t ∈ D, AnalyticAt ℝ g (Function.update z i t))
    (hs : ∀ t ∈ D, sgn3 (mixed g (i::w) (Function.update z i t)) = k) :
    MonotoneOn (fun t => mixed g w (Function.update z i t)) D ∨
    AntitoneOn (fun t => mixed g w (Function.update z i t)) D := by
  have hh := fun t ht => along_mixed w (ha t ht)
  have hc : ContinuousOn (fun t => mixed g w (Function.update z i t)) D :=
    fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ (fun t => mixed g w (Function.update z i t)) (interior D) :=
    fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt
  by_cases h : k = 0
  · right
    apply antitoneOn_of_deriv_nonpos hd hc hd'
    intro t ht
    rw [(hh t (interior_subset ht)).deriv]
    by_contra! hn
    simpa [sgn3,not_lt_of_ge hn.le,hn.ne',h] using hs t (interior_subset ht)
  left
  apply monotoneOn_of_deriv_nonneg hd hc hd'
  intro t ht
  rw [(hh t (interior_subset ht)).deriv]
  by_contra! hn
  exact h (by simpa [sgn3,hn] using (hs t (interior_subset ht)).symm)

theorem mono_on_sign_piece (q : Equation I n) (j : Fin (n+1)) (W : Finset (List (Fin n)))
    (s : W → Fin 3) (x : I → ℝ) (g : Space n → ℝ) (z : Space n) (i : Fin n) (w : List (Fin n))
    (hw : i::w ∈ W) (D : Set ℝ) (hd : Convex ℝ D)
    (ha : ∀ t ∈ D, AnalyticAt ℝ g (Function.update z i t))
    (hsol : ∀ t ∈ D, ∀ᶠ v in 𝓝 (Function.update z i t),
      val q (x,putL (orientation j) (v,g v)) = 0)
    (hu : ∀ t ∈ D, ∀ᶠ v in 𝓝 (Function.update z i t,g (Function.update z i t)),
      val q (x,putL (orientation j) v) = 0 → g v.1 = v.2)
    (hp : ∀ t ∈ D, putL (orientation j) (Function.update z i t,g (Function.update z i t)) ∈ signPiece q j W s x) :
    MonotoneOn (fun t => mixed g w (Function.update z i t)) D ∨
    AntitoneOn (fun t => mixed g w (Function.update z i t)) D := by
  let e := orientation j
  apply mono_on_axis (k := s ⟨i::w,hw⟩) w hd ha
  intro t ht
  let v := Function.update z i t
  let p := putL e (v,g v)
  have hb : baseAt e p = v := by
    funext l
    exact putL_coord e (v,g v) l.succ
  have h0 : p (e 0) = g v := putL_coord e (v,g v) 0
  have eq := (hp t ht).2 ⟨i::w,hw⟩
  change sgn3 (valueAt q j (i::w) x p) = _ at eq
  have H : valueAt q j (i::w) x p = mixed g (i::w) v := by
    rw [← hb]
    apply value_of_branch _ _ _ _ _ _ _ _ _
    · change ContinuousAt g (baseAt e p)
      rw [hb]; exact (ha t ht).continuousAt
    · change g (baseAt e p) = p (e 0)
      rw [hb,h0]
    · change ∀ᶠ y in 𝓝 (baseAt e p), _
      rw [hb]; exact hsol t ht
    · change ∀ᶠ y in 𝓝 (baseAt e p,p (e 0)), _
      rw [hb,h0]; exact hu t ht
  rwa [H] at eq

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
