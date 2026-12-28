import IU1772CeilingImage
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def NameBound (P : InternalForcing M) (G : Set P.Conditions) (χ Y : ZFSet.{u}) :=
  ∃ A ∈ M, ClosedNames P.carrier A ∧ ∀ z ∈ valid (extension P G) χ Y,
    ∃ σ ∈ A, Point (extension P G) χ z (val P G σ)

variable (B : GroundZF M) {G : Set P.Conditions} (gen : Generic P G)
local notation "Np" => extension P G

include B in
theorem individual_names (m : z ∈ valid Np χ Y) :
    ∃ A ∈ M, ClosedNames P.carrier A ∧ ∃ σ ∈ A, Point Np χ z (val P G σ) := by
  obtain ⟨x,xm,p⟩ := (mem_sep.mp m).2
  obtain ⟨σ,sm,h,rfl⟩ := (mem_extension P G _).mp xm
  obtain ⟨A,am,l,c⟩ := (certified P B sm).mpr h
  exact ⟨A,am,c,σ,l,p⟩

include B gen in
theorem ground_bound_iff : NameBound P G χ Y ↔ Bound Np χ Y := by
  constructor
  · rintro ⟨A,am,c,b⟩
    have m := (ground_space P B).prod am P.carrier_mem
    have h : HereditaryName P (prod A P.carrier) := by
      apply (hereditaryName_iff P _).mpr
      intro e k
      obtain ⟨x,xa,p,pc,rfl⟩ := mem_prod.mp k
      exact ⟨x,⟨p,pc⟩,rfl,closed_sound P c xa⟩
    refine ⟨_,(mem_extension P G _).mpr ⟨_,m,h,rfl⟩,?_⟩
    intro z k
    obtain ⟨σ,sa,w⟩ := b z k
    obtain ⟨p,g⟩ := gen.nonempty
    exact ⟨_,(mem_val P G _ _).mpr ⟨σ,p,pair_mem_prod.mpr ⟨sa,p.property⟩,g,rfl⟩,w⟩
  rintro ⟨V,vm,b⟩
  obtain ⟨ρ,rm,h,rfl⟩ := (mem_extension P G _).mp vm
  obtain ⟨A,am,l,c⟩ := (certified P B rm).mpr h
  refine ⟨A,am,c,?_⟩
  intro z k
  obtain ⟨x,m,w⟩ := b z k
  obtain ⟨σ,p,u,_,rfl⟩ := (mem_val P G _ _).mp m
  obtain ⟨τ,ta,_,_,e⟩ := c _ l _ u
  exact ⟨σ,(pair_inj.mp e).1.symm ▸ ta,w⟩

include B gen in
theorem bound_name_iff (cm : χ ∈ Np) (oc : OrdinalSet χ)
    (q : Pow Np (prod χ χ) Y) :
    NameBound P G χ Y ↔ ∃ a : Code P, a.get G = sectionH Np χ := by
  rw [ground_bound_iff B gen,bound_iff (generic_space B gen) cm oc q]
  refine ⟨fun m => ?_,fun ⟨a,e⟩ => e ▸ a.mem G⟩
  obtain ⟨σ,sm,h,l⟩ := (mem_extension P G _).mp m
  exact ⟨⟨σ,sm,h⟩,l.symm⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
