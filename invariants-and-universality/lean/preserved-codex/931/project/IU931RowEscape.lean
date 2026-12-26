import E0Category
import TauKU

/-! Escaping the E₃ class inside a residual set while fixing an initial block of rows. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Function Filter CubeTrace
open JPCube (Cantor)

/-- Exchange the extra binary row with row k of a grid. -/
private def swapRow (k : ℕ) : Grid × Cantor ≃ₜ Grid × Cantor :=
  let e (p : Grid × Cantor) := (update p.1 k p.2, p.1 k)
  have he : Involutive e := by
    rintro ⟨x, t⟩
    simp [e]
  have hc : Continuous e := (continuous_update (A := fun _ : ℕ => Cantor) k).prodMk
    ((continuous_apply k).comp continuous_fst)
  { toEquiv := ⟨e, e, he, he⟩
    continuous_toFun := hc
    continuous_invFun := hc }

theorem escape_good {C : Set Grid} (hC : C ∈ residual Grid) :
    ∀ᶠ x in residual Grid, ∀ k : ℕ, ∃ y ∈ C, (∀ i < k, y i = x i) ∧ ¬ E3 x y := by
  refine eventually_countable_forall.mpr fun k => ?_
  have h : swapRow k ⁻¹' (Prod.fst ⁻¹' C) ∈ residual (Grid × Cantor) :=
    tendsto_residual_of_isOpenMap (swapRow k).continuous (swapRow k).isOpenMap
      (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hC)
  filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual h] with x hx
  have good : {t : Cantor | update x k t ∈ C} ∈ residual Cantor := hx
  have away : {t : Cantor | ¬ E0 (x k) t} ∈ residual Cantor :=
    AnchorLookup.e0_class_meagre (x k)
  obtain ⟨t, ht, hn⟩ := (dense_of_mem_residual (inter_mem good away)).nonempty
  refine ⟨update x k t, ht, fun i hi => update_of_ne (ne_of_lt hi) _ _, ?_⟩
  intro he
  exact hn (by simpa only [update_self] using he k)

end InvariantsUniversality.ProductsAndOrbit931
