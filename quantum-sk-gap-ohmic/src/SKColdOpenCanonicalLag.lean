module
public import SKColdOpenProperLimits
public import SKColdPhysicalMinimal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

/-- Direct open-grid physical lag law for the actual zero-field canonical
free line. Re-root the exact mesh at the moving first mark and compare
to fixed containing windows; this avoids postulating an infinite DLR
probability or treating the proper weighted row as an input. -/
theorem original_open_physical_lag_law {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (g : Grid)
    (K : ColdIterBath) (hI : Integrable K.val) (hS : Spectral K.val)
    (hStrict : (∫ t,K.val t)<Γ) :
    LagLaw (finiteSpin g Γ 0 K.val) (physicalFreeLineUpdate μ K).val := by
  intro i j t hi _hj hLag
  let g' : Grid := ⟨g.edges,i,g.step,g.pos,g.fine,hi.1,hi.2⟩
  have hLagEq (m : ℕ) : lagX g m (i m) (j m)=site g' m (j m) :=
    sites g m (i m) (j m)
  have hLag' : Tendsto (fun m=>site g' m (j m)) atTop (𝓝 t) :=
    hLag.congr hLagEq
  have hRow (m : ℕ) :
      densityX (finiteSpin g Γ 0 K.val) m (i m) (j m) =
        originalMeshPair Γ (g.step m) K.val (fun q=>g.step m*(q.val:ℝ)) (i m) (j m) :=
    original_open_density_as_physical_mesh g m Γ K.val (i m) (j m)
  let F (T : ℕ) := freeResponse μ T K.val (fun y=>signP y 0*signP y t)
  let C (T : ℕ) (m : ℕ) := openExteriorPair Γ (g.step m) K.val (i m) (j m) T
  let U := (physicalFreeLineUpdate μ K).val t
  have hP := bath_profile hS hI
  have hEven : Function.Even K.val := fun x=>le_antisymm (hP.dec (by rw [abs_neg])) (hP.dec (by rw [abs_neg]))
  have hAnti : AntitoneOn K.val (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    change 0≤x at hx
    change 0≤y at hy
    exact hP.dec (by simpa only [abs_of_nonneg hx,abs_of_nonneg hy] using hxy)
  have hCT (T : ℕ) : Tendsto (C T) atTop (𝓝 (F T)) :=
    (freeMeshPairAt_limit_two_sided prior g' T j hLag' (specContinuous hS) zero_le_one K.property.2).congr
      (fun m=>(original_openExterior_eq_freeMeshPairAt prior hΓ g' m T K.val (j m)).symm)
  have hBelow (T m : ℕ) : C T m ≤ densityX (finiteSpin g Γ 0 K.val) m (i m) (j m) := by
    rw [hRow]
    exact cropped_open_le_full_open hΓ (g.pos m) hP.nn (i m) (j m) T
  have hSupB : BddAbove (range fun T : ℕ=>containedFreeWindowResponse μ K T t) := by
    refine ⟨1,?_⟩
    rintro x ⟨T,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs K T t)).2
  have hFle (T : ℕ) (hT : |t|<(T:ℝ)) : F T≤U := by
    unfold F U
    change freeResponse μ T K.val (fun y=>signP y 0*signP y t)≤
      ⨆ S : ℕ, containedFreeWindowResponse μ K S t
    simpa only [containedFreeWindowResponse,if_pos hT] using le_ciSup hSupB T
  apply tendsto_order.2
  constructor
  · intro l hl
    have hWitness : ∃ T : ℕ, l<containedFreeWindowResponse μ K T t := by
      by_contra! h
      exact (not_le_of_gt hl) (ciSup_le h)
    obtain ⟨T,hT⟩ := hWitness
    have hWant : ∃ T' : ℕ, l<F T' := by
      by_cases hIn : |t|<(T:ℝ)
      · exact ⟨T,by simpa only [F,containedFreeWindowResponse,if_pos hIn] using hT⟩
      · have hl' : l< -1 := by simpa only [containedFreeWindowResponse,if_neg hIn] using hT
        have h0 : -1≤F 0 := by
          simpa only [F,Nat.cast_zero] using
            (abs_le.mp (freePairResponse_abs_le_one (μ:=μ) 0 0 t K.property.1 K.property.2)).1
        exact ⟨0,hl'.trans_le h0⟩
    obtain ⟨T,hT⟩ := hWant
    filter_upwards [(hCT T).eventually (lt_mem_nhds hT)] with m h
    exact h.trans_le (hBelow T m)
  · intro r hr
    let ε := (r-U)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨h₀,T₀,h₀p,hErr⟩ := original_open_crop_uniform_error prior hΓ hI
      hEven hP.nn hAnti hStrict (|t|+1) hε
    obtain ⟨T,hT⟩ := exists_nat_gt (max T₀ |t|)
    have hTin : |t|<(T:ℝ) := (le_max_right _ _).trans_lt hT
    have hR : F T+ε<r := by
      have hU := hFle T hTin
      dsimp [ε]
      linarith
    filter_upwards [g.fine.eventually (gt_mem_nhds h₀p),
      hLag.abs.eventually (gt_mem_nhds (lt_add_one |t|)),
      ((hCT T).add_const ε).eventually (gt_mem_nhds hR)] with m hm hLagBound hCl
    rw [hRow]
    have hMarkBound : |g.step m*((j m).val-(i m).val : ℝ)|≤|t|+1 := by
      have hEq : lagX g m (i m) (j m)=g.step m*((j m).val-(i m).val : ℝ) :=
        sites g m (i m) (j m)
      rw [←hEq]
      exact hLagBound.le
    exact (hErr (g.step m) (g.pos m) hm.le (i m) (j m) hMarkBound T
      ((le_max_left _ _).trans hT.le)).trans_lt hCl

/-- The existing marked proper-row diagram sees the actual canonical
covariance on its physical grid, rather than an assumed continuum
stationarity or an abstract comparison kernel. -/
theorem original_canonical_proper_local_input {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (g : Grid)
    (hI : Integrable (physicalLineLeast μ).val)
    (hS : Spectral (physicalLineLeast μ).val)
    (hStrict : (∫ t,(physicalLineLeast μ).val t)<Γ) :
    LocalInput g Γ 0 (physicalLineLeast μ).val (physicalLineLeast μ).val := by
  have h := original_open_physical_lag_law prior hΓ g (physicalLineLeast μ) hI hS hStrict
  rw [funext (physicalLineLeast_fixed prior hΓ)] at h
  exact fromLag g hΓ hS hI hStrict 0 hS h

end SKCold
end

#print axioms SKCold.original_open_physical_lag_law
#print axioms SKCold.original_canonical_proper_local_input
