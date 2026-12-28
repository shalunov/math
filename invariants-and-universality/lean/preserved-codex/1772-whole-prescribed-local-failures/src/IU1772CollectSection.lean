import IU1772CollectPoints
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}


def sectionName (B : GroundZF M) (P : InternalForcing M)
    (cm : χ ∈ M) (am : A ∈ M) (c : ClosedNames P.carrier A) : Code P :=
  let k := Code.old B P cm
  Code.pick B k k (envelope B P am c) (smallCode (ground_space P B))

theorem sectionName_get (B : GroundZF M) (gen : Generic P G)
    (cm : χ ∈ M) (oc : OrdinalSet χ) (am : A ∈ M) (c : ClosedNames P.carrier A)
    (h : UniformBound P χ A) :
    (sectionName B P cm am c).get G = sectionH (extension P G) χ := by
  let W := ground_space P B
  let V₀ := generic_space B gen
  have m := ground_subset_extension P (B.basic.checkFragment P) gen cm
  obtain ⟨Y,q⟩ := V₀.power (V₀.prod m m)
  apply ZFSet.ext
  intro x
  unfold sectionName
  rw [Code.pick_get _ _ _ _ _ gen,Code.old_get B cm gen]
  constructor
  · rintro ⟨k,l⟩
    exact (section_iff V₀).mpr ((small_spec W V₀
      ((two m m).cons (V₀.down ((envelope B P am c).mem G) k))).mp l)
  intro l
  obtain ⟨z,zc,p⟩ := represent V₀ m oc q l
  obtain ⟨σ,sa,u⟩ := h G gen Y q z zc
  exact ⟨(envelope_get B gen am c).mpr ⟨σ,sa,point_single oc p u⟩,
    (small_spec W V₀ ((two m m).cons (mem_sep.mp l).1)).mpr ((section_iff V₀).mp l)⟩

theorem uniform_section (B : GroundZF M) (h : CollectionZF M) (P : InternalForcing M)
    (cm : χ ∈ M) (oc : OrdinalSet χ) :
    ∃ A ∈ M, ClosedNames P.carrier A ∧ UniformBound P χ A ∧
      ∃ a : Code P, ∀ G : Set P.Conditions, Generic P G →
        a.get G = sectionH (extension P G) χ ∧
        CheckFormula.Replace (extension P G) (Ceiling.Point (extension P G) χ) := by
  obtain ⟨A,am,c,b⟩ := point_reservoir B h P cm
  refine ⟨A,am,c,b,sectionName B P cm am c,?_⟩
  intro G gen
  have V₀ := generic_space B gen
  have m := ground_subset_extension P (B.basic.checkFragment P) gen cm
  obtain ⟨Y,q⟩ := V₀.power (V₀.prod m m)
  have eq := sectionName_get B gen cm oc am c b
  exact ⟨eq,(replacement_iff V₀ m oc q).mpr (eq ▸ (sectionName B P cm am c).mem G)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
