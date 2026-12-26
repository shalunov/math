import CubeTrace
import TauKU

/-! Finite edits of each row of the binary grid. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Function Filter CubeTrace
open scoped Topology

noncomputable def editMask : ℕ → Finset ℕ :=
  (exists_surjective_nat (Finset ℕ)).choose

theorem editMask_surjective : Surjective editMask :=
  (exists_surjective_nat (Finset ℕ)).choose_spec

noncomputable def edit (x : Grid) (z : ℕ → ℕ) : Grid :=
  fun i => JPCube.flip (editMask (z i)) (x i)

theorem continuous_edit_uncurry :
    Continuous (fun p : Grid × (ℕ → ℕ) => edit p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  let bit (p : ℕ × Bool) := if j ∈ editMask p.1 then !p.2 else p.2
  have hz : Continuous (fun p : Grid × (ℕ → ℕ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hx : Continuous (fun p : Grid × (ℕ → ℕ) => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  exact (continuous_of_discreteTopology (f := bit)).comp (hz.prodMk hx)

theorem continuous_edit (x : Grid) : Continuous (edit x) :=
  continuous_edit_uncurry.comp (continuous_const.prodMk continuous_id)

theorem edit_E3 (x : Grid) (z : ℕ → ℕ) : E3 x (edit x z) := by
  intro i
  apply (editMask (z i)).finite_toSet.subset
  intro j hj
  by_contra h
  exact hj (by simp [edit, JPCube.flip, show j ∉ editMask (z i) from h])

/-- Editing is an involution when the parameter is retained. -/
private noncomputable def editHomeo : Grid × (ℕ → ℕ) ≃ₜ Grid × (ℕ → ℕ) :=
  let e (p : Grid × (ℕ → ℕ)) := (edit p.1 p.2, p.2)
  have he : Involutive e := by
    rintro ⟨x, z⟩
    exact Prod.ext (funext fun i => JPCube.flip_flip (editMask (z i)) (x i)) rfl
  { toEquiv := ⟨e, e, he, he⟩
    continuous_toFun := continuous_edit_uncurry.prodMk continuous_snd
    continuous_invFun := continuous_edit_uncurry.prodMk continuous_snd }

theorem edit_good {C : Set Grid} (hC : C ∈ residual Grid) :
    ∀ᶠ x in residual Grid, ∀ᶠ z in residual (ℕ → ℕ), edit x z ∈ C := by
  have h : editHomeo ⁻¹' (Prod.fst ⁻¹' C) ∈ residual (Grid × (ℕ → ℕ)) :=
    tendsto_residual_of_isOpenMap editHomeo.continuous editHomeo.isOpenMap
      (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hC)
  exact TauCeti.eventually_eventually_left_of_mem_residual h

/-- Keep the first k edit codes fixed. In every remaining row, edit
the first N bits to agree with y and then let N tend to infinity. -/
theorem edit_dense (x : Grid) (z : ℕ → ℕ) (k : ℕ) (y : Grid)
    (hy : ∀ i < k, y i = edit x z i) :
    y ∈ closure (edit x '' {w | ∀ i < k, w i = z i}) := by
  obtain ⟨code, hc⟩ := editMask_surjective.hasRightInverse
  have decode (s : Finset ℕ) : editMask (code s) = s := hc s
  let diff (N i : ℕ) := (Finset.range N).filter fun j => x i j ≠ y i j
  let w (N i : ℕ) := if i < k then z i else code (diff N i)
  have lim : Tendsto (fun N => edit x (w N)) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with N hN
    by_cases hi : i < k
    · simpa only [edit, w, ite_eq_left hi] using congrFun (hy i hi) j
    · simp only [edit, w, ite_eq_right hi, decode, JPCube.flip, diff, Finset.mem_filter,
        Finset.mem_range, hN, true_and]
      split
      · exact (Bool.not_eq_iff.mpr ‹x i j ≠ y i j›).symm
      · exact (not_not.mp ‹¬ x i j ≠ y i j›).symm
  exact mem_closure_of_tendsto lim (Eventually.of_forall fun N =>
    ⟨w N, fun i hi => ite_eq_left hi, rfl⟩)

end InvariantsUniversality.ProductsAndOrbit931
