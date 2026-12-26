import CohenLiteralVal16410
import CohenQuotientPowerSet16410
import IU11121Union

/-! The actual Cohen quotient as a carrier in the original first-order
Sets language. Existing elementary operation proofs are consumed as-is.
The cardinal constants use the check images; no preservation axiom is
asserted here. Literal internal Val is now instantiated on this carrier. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization
open IU11121.Forcing BinaryNames
variable {V : ZFCModel.{0}} {F : GenericFilter V}

noncomputable def cohenQuotientPair (g : GenericOnAdd F) (a b : g.Domain) : g.Domain :=
  (pairing_quotient V.laws g a b).choose

theorem cohen_quotient_pair_spec (g : GenericOnAdd F) (a b x : g.Domain) :
    g.mem x (cohenQuotientPair g a b) ↔ x = a ∨ x = b :=
  (pairing_quotient V.laws g a b).choose_spec x

private def quotientAtPair (g : GenericOnAdd F) (f x y : g.Domain) : Prop :=
  g.mem (cohenQuotientPair g (cohenQuotientPair g x x) (cohenQuotientPair g x y)) f

private noncomputable def quotientApp (g : GenericOnAdd F) (f x : g.Domain) : g.Domain := by
  classical
  exact if h : ∃! y, quotientAtPair g f x y then h.exists.choose else g.name V.empty

noncomputable def cohenQuotientSets (cover : TransitiveCover V) (g : GenericOnAdd F) : Sets.{0} where
  obj := g.Domain
  mem := g.mem
  empty := g.name V.empty
  pair := cohenQuotientPair g
  sUnion := fun x => (cohen_quotient_union g x).choose
  power := fun x => (cohen_quotient_power_set cover g x).choose
  app := quotientApp g
  omega := groundQuotientMap cover g V.omega
  omegaOne := groundQuotientMap cover g V.omegaOne
  omegaTwo := groundQuotientMap cover g V.omegaTwo
  K := groundQuotientMap cover g V.K

theorem concrete_cohen_val_operations (cover : TransitiveCover V) (g : GenericOnAdd F) :
    ValOperations (cohenQuotientSets cover g) := by
  refine ⟨fun a b same => (cohen_quotient_extensional cover g a b).mp same,
    cohen_quotient_pair_spec g,?_⟩
  intro f x y link unique
  have ex : ∃! z, quotientAtPair g f x z := ⟨y,link,unique⟩
  change quotientApp g f x = y
  unfold quotientApp
  rw [dite_eq_left ex]
  exact unique _ ex.exists.choose_spec

theorem concrete_cohen_literal_val (cover : TransitiveCover V) (g : GenericOnAdd F) (a : V.obj) :
    (cohenQuotientSets cover g).Val (cohenGenericObject cover g)
      (groundQuotientMap cover g a) (g.name a) :=
  cohen_literal_val (E := cohenQuotientSets cover g) g (Equiv.refl _) (fun _ _ => Iff.rfl)
    cover (concrete_cohen_val_operations cover g) a

theorem concrete_cohen_val_generated (cover : TransitiveCover V) (g : GenericOnAdd F)
    (z : (cohenQuotientSets cover g).obj) :
    ∃ a : V.obj, (cohenQuotientSets cover g).Val (cohenGenericObject cover g)
      (groundQuotientMap cover g a) z :=
  Quotient.inductionOn z (fun a => ⟨a,concrete_cohen_literal_val cover g a⟩)

theorem concrete_ordinary_filter_val_generated (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ z : (cohenQuotientSets cover g).obj, ∃ a : V.obj,
      (cohenQuotientSets cover g).Val (cohenGenericObject cover g) (groundQuotientMap cover g a) z :=
  concrete_cohen_val_generated cover (ordinary_cohen_filter_is_truth_ready cover F)

/-- The exact concrete carrier can be made an original GenericPair as
soon as its remaining ZFC obligations are discharged. Valuation
generation, membership transport, and the filter are not new fields
required from that caller. -/
noncomputable def concrete_cohen_generic_pair (cover : TransitiveCover V) (g : GenericOnAdd F)
    (laws : (cohenQuotientSets cover g).ZFC) : GenericPair.{0} :=
  let E : ZFCModel.{0} := ⟨cohenQuotientSets cover g,laws⟩
  cohen_quotient_generic_pair cover g E (Equiv.refl g.Domain) (fun _ _ => Iff.rfl)
    (concrete_cohen_val_generated cover g)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.cohen_quotient_pair_spec
#print axioms IU16410.CohenRealization.concrete_cohen_val_operations
#print axioms IU16410.CohenRealization.concrete_cohen_literal_val
#print axioms IU16410.CohenRealization.concrete_cohen_val_generated
#print axioms IU16410.CohenRealization.concrete_ordinary_filter_val_generated
#print axioms IU16410.CohenRealization.concrete_cohen_generic_pair
