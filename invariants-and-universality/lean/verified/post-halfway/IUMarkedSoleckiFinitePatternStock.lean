import IUMarkedOrbitKechrisLouveauStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u

variable {L : Type u}

def resetFinite (F : Finset L) (a : F→Bool) (x : L→Bool) : L→Bool :=
  fun i=>if hi : i∈F then a ⟨i,hi⟩ else x i

theorem continuous_resetFinite (F : Finset L) (a : F→Bool) :
    Continuous (resetFinite F a) := by
  apply continuous_pi
  intro i
  by_cases hi : i∈F
  · simpa [resetFinite,hi] using (continuous_const : Continuous (fun _ : L→Bool=>a ⟨i,hi⟩))
  · simpa [resetFinite,hi] using (continuous_apply i : Continuous (fun x : L→Bool=>x i))

theorem isOpenMap_resetFinite (F : Finset L) (a : F→Bool) :
    IsOpenMap (resetFinite F a) := by
  intro U oU
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨x,hx,rfl⟩
  obtain ⟨J,V,oV,hV⟩ := isOpen_pi_iff.mp oU x hx
  let M := J.filter (fun i=>i∉F)
  let w := resetFinite F a x
  let W : Set (L→Bool) := (M : Set L).pi V ∩ (F : Set L).pi (fun i=>{w i})
  have oW : IsOpen W :=
    (isOpen_set_pi M.finite_toSet (fun i hi=>(oV i (Finset.mem_filter.mp hi).1).1)).inter
      (isOpen_set_pi F.finite_toSet (fun _ _=>isOpen_discrete _))
  have hW : w∈W := by
    refine ⟨?_,fun i _=>mem_singleton _⟩
    intro i hi
    obtain ⟨hJ,hF⟩ := Finset.mem_filter.mp (show i∈M from hi)
    simpa [w,resetFinite,hF] using (oV i hJ).2
  refine ⟨W,?_,oW,hW⟩
  intro t ht
  let y := resetFinite F (fun i=>x i.val) t
  have hy : y∈(J : Set L).pi V := by
    intro i hi
    by_cases hF : i∈F
    · simpa [y,resetFinite,hF] using (oV i hi).2
    · simpa [y,resetFinite,hF] using ht.1 i (Finset.mem_filter.mpr ⟨hi,hF⟩)
  refine ⟨y,hV hy,?_⟩
  funext i
  by_cases hF : i∈F
  · exact (by simpa [w,resetFinite,hF] using (mem_singleton_iff.mp (ht.2 i hF)).symm)
  · simp [y,resetFinite,hF]

/-- A dense open binary-product test can be forced by a finite pattern
away from any prescribed finite blacklist, uniformly in the blacklist bits.
The index type and blacklist are arbitrary, not initial segments. -/
theorem finite_pattern_away (F : Finset L) [Countable L] {U : Set (L→Bool)}
    (oU : IsOpen U) (dU : Dense U) :
    ∃ D : Finset L,Disjoint D F ∧ ∃ a : L→Bool,
      ∀ y : L→Bool,(∀ i∈D,y i=a i) → y∈U := by
  let V : Set (L→Bool) := ⋂ a : F→Bool,resetFinite F a ⁻¹' U
  have oV : IsOpen V := isOpen_iInter_of_finite (fun a=>oU.preimage (continuous_resetFinite F a))
  have dV : Dense V := dense_iInter_of_isOpen
    (fun a=>oU.preimage (continuous_resetFinite F a)) (fun a=>dU.preimage (isOpenMap_resetFinite F a))
  obtain ⟨x,hx⟩ := dV.nonempty
  obtain ⟨J,O,oO,hO⟩ := isOpen_pi_iff.mp oV x hx
  let D := J.filter (fun i=>i∉F)
  refine ⟨D,Finset.disjoint_left.mpr fun i hi hf=>(Finset.mem_filter.mp hi).2 hf,x,?_⟩
  intro y hy
  let y' := resetFinite F (fun i=>x i.val) y
  have hJ : y'∈(J : Set L).pi O := by
    intro i hi
    by_cases hf : i∈F
    · simpa [y',resetFinite,hf] using (oO i hi).2
    · have hD := hy i (Finset.mem_filter.mpr ⟨hi,hf⟩)
      simpa [y',resetFinite,hf,hD] using (oO i hi).2
  have h := mem_iInter.mp (hO hJ) (fun i=>y i.val)
  have e : resetFinite F (fun i=>y i.val) y'=y := by
    funext i
    by_cases hf : i∈F <;> simp [y',resetFinite,hf]
  exact e ▸ h

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.finite_pattern_away
