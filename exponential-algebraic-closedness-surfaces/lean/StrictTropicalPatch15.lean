module
public import StrictGenericIsolation15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d : ℕ} {W : Set (Point (d+2))}

/-- Do not assume a tropical fan, multiplicities, or even existence of a
regular flat. A patch of actual tropical limits in an injective d-plane
forces a regular integral top flat with *exactly that plane*. -/
theorem top_flat_of_patch (dim : ¬AtLeast W Prod.snd (d+1))
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin (d+2) → ℝ)) (inj : Function.Injective L)
    (U : Set (Fin d → ℝ)) (op : IsOpen U) (non : U.Nonempty)
    (inside : ∀ v ∈ U, L v ∈ Trop W) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty ∧ (realRows A).ker = L.range := by
  classical
  obtain ⟨B,hind,cover⟩ := tropical_flat_cover dim
  let H (b : ↥B) := (realRows b.val).ker
  let Bad := {b : ↥B // ¬ L.range ≤ H b}
  let domain (b : Bad) := (H b.val).comap L
  have proper (b : Bad) : domain b ≠ ⊤ := by
    intro eq
    apply b.2
    rintro _ ⟨u,rfl⟩
    exact (show u ∈ domain b from eq ▸ Submodule.mem_top)
  have dense : Dense (⋂ b : Bad, ((domain b : Set (Fin d → ℝ))ᶜ)) :=
    dense_iInter_of_isOpen (fun b => (domain b).closed_of_finiteDimensional.isOpen_compl)
      (fun b => dense_compl_space _ (proper b))
  obtain ⟨u,hu,hbad⟩ := dense.inter_open_nonempty U op non
  let w := L u
  have wt : w ∈ Trop W := inside u hu
  have nb (b : Bad) : ∀ᶠ z in 𝓝 w, z ∉ H b.val :=
    (H b.val).closed_of_finiteDimensional.isOpen_compl.mem_nhds (mem_iInter.mp hbad b)
  have hd (b : ↥B) : finrank ℝ (H b) = d := ker_dimension b.val (hind _ b.2)
  have eql (b : ↥B) (well : L.range ≤ H b) : L.range = H b :=
    Submodule.eq_of_le_of_finrank_eq well (by rw [LinearMap.finrank_range_of_inj inj,hd]; simp)
  obtain ⟨A,ha,atA⟩ := cover w wt
  let a : ↥B := ⟨A,ha⟩
  have within : w ∈ H a := funext fun i => (realRows_coord A w i).trans (atA i)
  have full : L.range = H a := eql a (by by_contra h; exact (mem_iInter.mp hbad ⟨a,h⟩) within)
  obtain ⟨π,right'⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have right (x : Fin d → ℝ) : π (L x) = x := LinearMap.congr_fun right' x
  have near : ∀ᶠ z in 𝓝 w, π z ∈ U :=
    π.toContinuousLinearMap.continuous.continuousAt.eventually (op.mem_nhds ((right u).symm ▸ hu))
  refine ⟨A,hind A ha,⟨w,wt,?_⟩,full.symm⟩
  filter_upwards [eventually_all.mpr nb,near] with z skipBad openz
  constructor
  · intro ht
    obtain ⟨C,hC,hz⟩ := cover z ht
    let c : ↥B := ⟨C,hC⟩
    have belongs : z ∈ H c := funext fun i => (realRows_coord C z i).trans (hz i)
    have same := eql c (by by_contra h; exact skipBad ⟨c,h⟩ belongs)
    have inA : realRows A z = 0 := (show z ∈ H a from full ▸ same.symm ▸ belongs)
    exact fun j => (realRows_coord A z j).symm.trans (congrFun inA j)
  · intro hz
    have inA : z ∈ H a := funext fun j => (realRows_coord A z j).trans (hz j)
    obtain ⟨v,rfl⟩ := (show z ∈ L.range from full.symm ▸ inA)
    exact inside v ((right v) ▸ openz)

end EAC.ResultI.StrictCone
end
