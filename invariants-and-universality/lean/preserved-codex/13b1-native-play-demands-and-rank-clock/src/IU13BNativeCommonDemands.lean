import IU13BDerivedComplete
set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ μ I g : M.obj}

/-- Fuse one internally indexed family of certified large conditions.
The family of choices is constructed from the given actual model relation;
it is not assumed to exist or to be coded. Downward-monotone demand
certificates survive the common large restriction. -/
theorem common_internal_demands (u : Ultra M κ μ) (small : M.mem I κ)
    {Q : M.obj → M.obj → Prop} (r : M.Rel I μ g Q)
    (available : ∀ i, M.mem i I → ∃ Y, M.mem Y μ ∧ Q i Y)
    (restrict : ∀ i X Y, M.mem i I → M.sub X Y → Q i Y → Q i X) :
    ∃ f X, M.Map f I μ ∧ M.mem X μ ∧
      ∀ i, M.mem i I → Q i (M.app f i) ∧ M.sub X (M.app f i) ∧ Q i X := by
  obtain ⟨f,mf,cert⟩ := select r available
  obtain ⟨X,hX,sub⟩ := u.complete I f small mf
  exact ⟨f,X,mf,hX,fun i hi => ⟨cert i hi,sub i hi,
    restrict i X (M.app f i) hi (sub i hi) (cert i hi)⟩⟩

end IU13B1.Derived

