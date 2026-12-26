import CohenQuotientChoice16410
import CohenQuotientInfinity16410

/-! All ordinary ZFC fields now assemble on the same concrete Cohen
quotient. The fixed-cardinal expansion has three separately identified
ordinal/cardinal obligations; they are not proved in this binder. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization
open IU11121.Forcing
variable {M : Sets.{0}}

private theorem inductive_members_iff (law : Weak.Fragment M) (A : M.obj) :
    M.inductiveSet A ↔ InductiveMembers M.mem A := by
  have succ (x z : M.obj) : M.mem z (M.succ x) ↔ M.mem z x ∨ z = x :=
    Weak.adjoin_iff law x x z
  constructor
  · rintro ⟨zero,next⟩
    exact ⟨⟨M.empty,zero,law.empty_spec⟩,fun x xA => ⟨M.succ x,next x xA,succ x⟩⟩
  · rintro ⟨⟨z,zA,empty⟩,next⟩
    have ze : z = M.empty := law.ext _ _ fun x =>
      ⟨fun h => (empty x h).elim,fun h => (law.empty_spec x h).elim⟩
    refine ⟨ze ▸ zA,fun x xA => ?_⟩
    obtain ⟨y,yA,hy⟩ := next x xA
    have eq : y = M.succ x := law.ext _ _ (fun w => (hy w).trans (succ x w).symm)
    exact eq ▸ yA

/-- The exact three nonlogical cardinal specifications in the original
language whose proof is still independent of ordinary quotient ZFC. -/
structure CardinalConstantsCorrect (M : Sets.{0}) : Prop where
  omegaOne : M.Next M.omega M.omegaOne
  omegaTwo : M.Next M.omegaOne M.omegaTwo
  K : M.IsAleph M.omegaOne M.K

variable {V : ZFCModel.{0}} {F : GenericFilter V}

theorem concrete_cohen_infinity_field (cover : TransitiveCover V) (g : GenericOnAdd F) :
    let M := cohenQuotientSets cover g
    M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a := by
  let M := cohenQuotientSets cover g
  let law := Weak.concrete_fragment cover g
  change M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  exact ⟨(inductive_members_iff law M.omega).mpr (cohen_check_omega_is_inductive cover g),
    fun a ha => cohen_check_omega_least cover g a ((inductive_members_iff law a).mp ha)⟩

/-- Exact original Sets.ZFC record, conditional only on the three
fixed-cardinal specifications of this same quotient. No Choice, Val,
or additional logical axiom is supplied by the caller. -/
theorem concrete_cohen_zfc_from_constants (cover : TransitiveCover V) (g : GenericOnAdd F)
    (constants : CardinalConstantsCorrect (cohenQuotientSets cover g)) :
    (cohenQuotientSets cover g).ZFC := by
  let w := Weak.concrete_fragment cover g
  exact {
    ext := w.ext
    empty_spec := w.empty_spec
    pair_spec := w.pair_spec
    union_spec := w.union_spec
    power_spec := fun a x => (BinaryNames.cohen_quotient_power_set cover g a).choose_spec x
    infinity := concrete_cohen_infinity_field cover g
    foundation := w.foundation
    separation := w.separation
    replacement := w.replacement
    application := w.application
    choice := concrete_cohen_choice cover g
    omegaOne_spec := constants.omegaOne
    omegaTwo_spec := constants.omegaTwo
    K_spec := constants.K
  }

noncomputable def concrete_cohen_pair_from_constants (cover : TransitiveCover V) (g : GenericOnAdd F)
    (constants : CardinalConstantsCorrect (cohenQuotientSets cover g)) : GenericPair.{0} :=
  concrete_cohen_generic_pair cover g (concrete_cohen_zfc_from_constants cover g constants)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.concrete_cohen_infinity_field
#print axioms IU16410.CohenRealization.concrete_cohen_zfc_from_constants
#print axioms IU16410.CohenRealization.concrete_cohen_pair_from_constants
