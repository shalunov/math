module
public import StrictFiniteLifts14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {d n : ℕ} {W : Set (Point n)}

def coordinateProjection (s : Fin d ↪ Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (s i)

def slopeMap (a b : Fin n → Fin (d+1) →₀ ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j => (-(delta (a j) (b j))⁻¹) •
    ∑ i, ((tailRow (a j) (b j) i : ℤ):ℝ) • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)

theorem slopeMap_coord (a b : Fin n → Fin (d+1) →₀ ℕ) (v : Fin d → ℝ) (j : Fin n) :
    slopeMap a b v j = liftSlope (a j) (b j) v := by
  simp [slopeMap,liftSlope,wt,LinearMap.sum_apply,div_eq_mul_inv,mul_comm]

/-- A finite family of linear lifts suffices on *all* projected weight
vectors, not only a generic subset. The kernels and equations are fixed
before the weight. The proof uses the closedness of the true tropicalization. -/
theorem finite_tropical_sections (hc : ClosedG W) (hir : Irred W) (hi : ¬ AtLeast W Prod.snd (d+1))
    (s : Fin d ↪ Fin n) (dom : Dominant W (fun p j => p.2 (s j))) :
    ∃ M : Finset ((Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)), ∀ v, ∃ L ∈ M,
      L v ∈ Trop W ∧ coordinateProjection s (L v) = v := by
  classical
  choose P hn he using graph_eliminant hi s
  let J := fun j => ↥(P j).support
  let Label := ∀ j, J j × J j
  let L (q : Label) := slopeMap (fun j => (q j).1.val) (fun j => (q j).2.val)
  let S (q : Label) := {v : Fin d → ℝ | L q v ∈ Trop W ∧ coordinateProjection s (L q v) = v}
  have closed (q : Label) : IsClosed (S q) := by
    have ct : Continuous (L q) := (L q).toContinuousLinearMap.continuous
    exact ((closed_trop W).preimage ct).inter (isClosed_eq
      ((coordinateProjection s).toContinuousLinearMap.continuous.comp ct) continuous_id)
  have sub : genericRates d ⊆ ⋃ q : Label, S q := by
    intro v hv
    obtain ⟨q,ht,hr⟩ := finite_label_lift hc hir s dom P hn he hv
    have e (j) : L q v j = liftSlope (q j).1.val (q j).2.val v :=
      slopeMap_coord (fun j => (q j).1.val) (fun j => (q j).2.val) v j
    refine mem_iUnion.mpr ⟨q,?_,?_⟩
    · rwa [funext e]
    · change (fun i => L q v (s i)) = v
      exact funext fun i => (e (s i)).trans (hr i)
  have all : (⋃ q : Label, S q) = univ :=
    (isClosed_iUnion_of_finite closed).closure_eq.symm.trans ((dense_genericRates d).mono sub).closure_eq
  refine ⟨Finset.univ.image L,fun v => ?_⟩
  obtain ⟨q,h⟩ := mem_iUnion.mp (show v ∈ ⋃ q : Label, S q from all ▸ mem_univ v)
  exact ⟨L q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,h⟩

theorem tropical_projection_surjective (hc : ClosedG W) (hir : Irred W) (hi : ¬AtLeast W Prod.snd (d+1))
    (s : Fin d ↪ Fin n) (dom : Dominant W (fun p j => p.2 (s j))) :
    (coordinateProjection s) '' Trop W = univ := by
  obtain ⟨M,hM⟩ := finite_tropical_sections hc hir hi s dom
  apply eq_univ_of_forall
  intro v
  obtain ⟨L,_,hw,he⟩ := hM v
  exact ⟨L v,hw,he⟩

end EAC.ResultI.StrictCone
end
