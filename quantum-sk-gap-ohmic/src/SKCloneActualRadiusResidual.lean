module
public import SKCloneActualDualRadius
public import SKReflectedCloneRadius

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

def cloneDualRadiusCandidates {β : ℝ} (hβ : 0<β) (x : CloneRetained) (a : ℕ) : Set ℝ :=
  {s | ∃ (m : ℕ) (r : Fin m ↪ ℕ), (∀ j,r j≠a) ∧ ∃ v : Fin m→ℝ,
    s=2*(∑ j,v j*cloneRetainedScalar hβ x a (r j))-
      reflectPanelQuad v (fun j=>if j.1=j.2 then 1 else cloneRetainedScalar hβ x (r j.1) (r j.2))}

def cloneActualDualRadius {β : ℝ} (hβ : 0<β) (x : CloneRetained) (a : ℕ) : ℝ :=
  sSup (cloneDualRadiusCandidates hβ x a)

theorem clone_dual_radius_zero_mem {β : ℝ} (hβ : 0<β) (x : CloneRetained) (a : ℕ) :
    0∈cloneDualRadiusCandidates hβ x a := by
  let r : Fin 0 ↪ ℕ := ⟨Fin.elim0,fun {i} _=>Fin.elim0 i⟩
  refine ⟨0,r,fun j=>Fin.elim0 j,fun _=>0,?_⟩
  simp [reflectPanelQuad]

/-- Original closed reflected radius cap, expressed only using
the actual off-diagonal array's dual radius. It does not rely on
choosing a representation by a directing Hilbert law. The separate
selected scalar comparison q ≤ dual radius remains required. -/
theorem clone_original_reflected_dual_radius_residual {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ a : ℕ,
      0≤cloneActualDualRadius hβ x a ∧
      cloneActualDualRadius hβ x a≤cloneCanonicalLag Γ hβ (x.1 (a,a)) (β/2) ∧
      HankelPositive β (fun t=>cloneCanonicalLag Γ hβ (x.1 (a,a)) t-cloneActualDualRadius hβ x a) := by
  filter_upwards [clone_actual_reflected_dual_radius_lower hΓ hβ N hN i hρ] with x hx
  intro a
  let S := cloneDualRadiusCandidates hβ x a
  let H := cloneCanonicalLag Γ hβ (x.1 (a,a))
  let R := cloneActualDualRadius hβ x a
  have h0 : 0∈S := clone_dual_radius_zero_mem hβ x a
  have hB (y : ℝ) (hy : y∈S) : y≤H (β/2) := by
    obtain ⟨m,r,hr,v,he⟩ := hy
    rw [he]
    have hU : β/4∈Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith [hβ.le]⟩
    have e := hx a 1 m r hr (fun _=>β/4) (fun _=>1) v (fun _=>hU)
    simpa [reflectPanelQuad,H,show β/4+β/4=β/2 by ring] using e
  have hBdd : BddAbove S := ⟨H (β/2),fun y hy=>hB y hy⟩
  refine ⟨le_csSup hBdd h0,csSup_le ⟨0,h0⟩ hB,?_⟩
  intro d u b hu
  rw [hankel_sub_const]
  apply sub_nonneg.mpr
  let w := (∑ j,b j)^2
  have hQ (s : ℝ) (hs : s∈S) : w*s≤hankel H u b := by
    obtain ⟨m,r,hr,v,he⟩ := hs
    rw [he]
    exact hx a d m r hr u b v hu
  change R*w≤hankel H u b
  by_cases hw : w=0
  · rw [hw,mul_zero]
    simpa only [hw,zero_mul] using hQ 0 h0
  · have hw' : 0<w := lt_of_le_of_ne (sq_nonneg _) (fun h=>hw h.symm)
    apply (le_div_iff₀ hw').mp
    refine csSup_le ⟨0,h0⟩ fun s hs=>(le_div_iff₀ hw').mpr ?_
    simpa only [mul_comm] using hQ s hs

end SK
end
end
#print axioms SK.clone_original_reflected_dual_radius_residual
