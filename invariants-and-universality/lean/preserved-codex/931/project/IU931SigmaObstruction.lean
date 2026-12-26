import IU931Edits
import IU931RowEscape
import IU931Orbit
import IU931Infinite
import IUClosedBankCategoryStock

/-! The obstruction in Grebík, Corollary 3.7. We use the closed cover
of each bounded orbit directly in the Baire space of finite row edits. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Filter Set CubeTrace Topology MeasureCategory
open MarkedFreeze.ClosedBankErgodicity (measurable_continuousOn_residual)
universe u w

/-- A countable closed cover of one target class would catch the images
of a dense set of edits on a cylinder. Continuity on a comeager set then
forces it to catch an escape from the original E₃-class. -/
theorem no_reduction_fsigma {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : Setoid X)
    (h : ∀ x : X, IsFσ {y | R x y}) : ¬ ∃ f, Reduction eThree R f := by
  rintro ⟨f,d⟩
  obtain ⟨C,hC,cf⟩ := measurable_continuousOn_residual d.borel
  let D := {x : Grid | x ∈ C ∧ ∀ k : ℕ, ∃ y ∈ C, (∀ i < k, y i = x i) ∧ ¬ E3 x y}
  have hD : D ∈ residual Grid := inter_mem hC (escape_good hC)
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (edit_good hD)).nonempty
  obtain ⟨F,hF,he⟩ := h (f x)
  let A (n : ℕ) := {z : ℕ → ℕ | edit x z ∈ D ∧ f (edit x z) ∈ F n}
  have hA : (⋃ n, A n) ∈ residual (ℕ → ℕ) := by
    filter_upwards [hx] with z hz
    have ht : f (edit x z) ∈ {y | R (f x) y} := (d.rel _ _).mp (edit_E3 x z)
    rw [he] at ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  have hint : ∃ n, (interior (closure (A n))).Nonempty := by
    by_contra! hh
    have hm : IsMeagre (⋃ n, A n) := isMeagre_iUnion fun n =>
      IsNowhereDense.isMeagre (hh n)
    obtain ⟨_,hy,hn⟩ := (dense_of_mem_residual (inter_mem hA hm)).nonempty
    exact hn hy
  obtain ⟨n,w,hw⟩ := hint
  obtain ⟨_, ⟨p,k,rfl⟩, hwp, hp⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
      hw isOpen_interior
  obtain ⟨z,hz,hzA⟩ := mem_closure_iff.mp (interior_subset hw)
    _ (PiNat.isOpen_cylinder _ p k) hwp
  obtain ⟨y,hy,hyz,hn⟩ := hzA.1.2 k
  have sub : {v : ℕ → ℕ | ∀ i < k, v i = z i} ⊆ closure (A n) := by
    intro v hv
    apply interior_subset
    apply hp
    exact PiNat.mem_cylinder_iff.mpr fun i hi =>
      (hv i hi).trans (PiNat.mem_cylinder_iff.mp hz i hi)
  have hycl : y ∈ closure (edit x '' A n) := by
    apply closure_minimal _ isClosed_closure (edit_dense x z k y hyz)
    exact (image_mono sub).trans (image_closure_subset_closure_image (continuous_edit x))
  have cfy : ContinuousWithinAt f (edit x '' A n) y :=
    (cf y hy).mono (by rintro _ ⟨v,hv,rfl⟩; exact hv.1.1)
  have fy : f y ∈ F n := by
    apply closure_minimal _ (hF n) (cfy.mem_closure_image hycl)
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact hv.2
  have hxy : R (f x) (f y) := by
    change f y ∈ {t | R (f x) t}
    rw [he]
    exact mem_iUnion.mpr ⟨n,fy⟩
  exact hn (eThree.trans (eThree.symm (edit_E3 x z)) ((d.rel x y).mpr hxy))

theorem bounded_no_eThree {G : Type w} [Group G] [TopologicalSpace G]
    [PolishSpace G] [IsTopologicalGroup G] {X : Type u} [MeasurableSpace X]
    [MulAction G X] (h : GBounded G X) : ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f := by
  obtain ⟨t,p,b,c,hv⟩ := h
  exact no_reduction_fsigma _ (orbit_fsigma hv)

end InvariantsUniversality.ProductsAndOrbit931
