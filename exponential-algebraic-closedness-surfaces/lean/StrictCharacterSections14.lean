module
public import StrictCharacterLift14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {d n : ℕ} {W : Set (Point n)}
/-- A finite family of linear lifts suffices on *all* projected weight
vectors, not only a generic subset. The kernels and equations are fixed
before the weight. The proof uses the closedness of the true tropicalization. -/
theorem finite_character_sections (hc : ClosedG W) (hir : Irred W) (hi : ¬ AtLeast W Prod.snd (d+1))
    (B : Rows d n) (dom : Dominant W (fun p => monMap B p.2)) :
    ∃ M : Finset ((Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)), ∀ v, ∃ L ∈ M,
      L v ∈ Trop W ∧ realRows B (L v) = v := by
  classical
  choose P hn he using character_graph_eliminant hc hir hi B
  let J := fun j => ↥(P j).support
  let Label := ∀ j, J j × J j
  let L (q : Label) := slopeMap (fun j => (q j).1.val) (fun j => (q j).2.val)
  let S (q : Label) := {v : Fin d → ℝ | L q v ∈ Trop W ∧ realRows B (L q v) = v}
  have closed (q : Label) : IsClosed (S q) := by
    have ct : Continuous (L q) := (L q).toContinuousLinearMap.continuous
    exact ((closed_trop W).preimage ct).inter (isClosed_eq
      ((realRows B).toContinuousLinearMap.continuous.comp ct) continuous_id)
  have sub : genericRates d ⊆ ⋃ q : Label, S q := by
    intro v hv
    obtain ⟨q,ht,hr⟩ := finite_label_character_lift hc hir B dom P hn he hv
    have e (j) : L q v j = liftSlope (q j).1.val (q j).2.val v :=
      slopeMap_coord (fun j => (q j).1.val) (fun j => (q j).2.val) v j
    refine mem_iUnion.mpr ⟨q,?_,?_⟩
    · rwa [funext e]
    · rwa [funext e]
  have all : (⋃ q : Label, S q) = univ :=
    (isClosed_iUnion_of_finite closed).closure_eq.symm.trans ((dense_genericRates d).mono sub).closure_eq
  refine ⟨Finset.univ.image L,fun v => ?_⟩
  obtain ⟨q,h⟩ := mem_iUnion.mp (show v ∈ ⋃ q : Label, S q from all ▸ mem_univ v)
  exact ⟨L q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,h⟩

theorem tropical_character_surjective (hc : ClosedG W) (hir : Irred W) (hi : ¬AtLeast W Prod.snd (d+1))
    (B : Rows d n) (dom : Dominant W (fun p => monMap B p.2)) :
    (realRows B) '' Trop W = univ := by
  obtain ⟨M,hM⟩ := finite_character_sections hc hir hi B dom
  apply eq_univ_of_forall
  intro v
  obtain ⟨L,_,hw,he⟩ := hM v
  exact ⟨L v,hw,he⟩


end EAC.ResultI.StrictCone
end
