import IUGregoryActualCollapseClosedWitnessCode
import IUGregoryActualNamedWitnessMaximum

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse.NamedClosedWitness
universe namedProjectionU
variable {D : Type namedProjectionU}

/-- Boolean value of the actual existential over every total normalized
Baire name on the original finite-injective-condition poset. -/
noncomputable def potentialProjectionValue (g : D→Cantor) (e : ℕ→ForbiddenCylinder)
    (F : Set ForbiddenCylinder) : PosetRO (CollapseCondition D) :=
  ⨆ W : DigitPartition (PosetRO (CollapseCondition D)),
    enumerationBooleanValue
      (NamedClosedWitness.joinedWitnessName (groundBitEvent g) W) (bankCode e F)

theorem actual_commitmentTape_iff_projection_value_top [Infinite D]
    (g : D→Cantor) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (F : Set ForbiddenCylinder) :
    Nonempty (CommitmentTape g F) ↔ potentialProjectionValue g e F=⊤ := by
  let V := groundBitEvent g
  let c := bankCode e F
  constructor
  · intro h
    obtain ⟨C⟩ := h
    obtain ⟨W,safe⟩ := literalWitnessName_of_commitmentTape C
    have top := (joinedWitness_bankCodeTop_iff_probes V (literalDigitPartition W) e onto F).mpr safe
    unfold potentialProjectionValue
    apply top_unique
    rw [←top]
    exact le_iSup (fun T : DigitPartition (PosetRO (CollapseCondition D))=>
      enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V T) c) (literalDigitPartition W)
  · intro top
    obtain ⟨W,eq⟩ := posetRO_actual_witness_maximum V c
    have hTop : enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W) c=⊤ := eq.trans top
    let L : LiteralWitnessName D := ⟨W.digit,W.total,W.unique⟩
    have safe : ∀ b∈F,witnessProbe g L b=⊥ :=
      (joinedWitness_bankCodeTop_iff_probes V W e onto F).mp hTop
    exact commitmentTape_of_literalWitnessName L safe

end InvariantsUniversality.GregoryCollapse.CollapseCondition
