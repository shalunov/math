import UniFSigma1633

set_option autoImplicit false
set_option warningAsError true

open Cardinal IU1631 IU1633 IU1633.Names EastonBV EastonBV.Name
universe u

-- A fresh client must be able to apply the terminal proof at exactly this type.
example {E I : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    (π : ∀ i, E → X i) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ((pattern π).v κ = ↑(1 : Cardinal.{u}) ↔
      ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B),
        CCC B ∧ DensityLE B κ ∧ NamedContinuum B κ ∧
        ∃ D : Name B, sub D (space B I) = ⊤ ∧ NamedFSigma I D ∧ universalTruth π D = ⊤) ∧
    (∀ (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B],
      CCC B → DensityLE B κ → NamedContinuum B κ →
      ∀ D : Name B, sub D (space B I) = ⊤ → universalTruth π D = ⊤ →
        (pattern π).v κ = ↑(1 : Cardinal.{u})) :=
  IU1633.uni_fsigma π hκ hp

#check @IU1633.uni_fsigma
#check @IU1633.fsigma
#check @IU1633.descent
#check @IU1633.forward
#check @IU1633.Cond.trace
#check @IU1633.Cond.universal
#print IU1633.pattern
#print IU1633.Names.NamedContinuum
#print IU1633.Names.AllReals
#print IU1633.Names.Onto
#print IU1633.Names.NamedFSigma
#print IU1633.Names.universalTruth
#print IU1633.Names.witness
#print IU1633.Names.evaluate
#print axioms IU1631.exactTransfer
#print axioms InvariantsUniversality.KunenBorel.cantorRow_join
#print axioms IU1637Cohen.chainCondition
#print axioms IU1633.pattern
#print axioms IU1633.Ground
#print axioms IU1633.RealName
#print axioms IU1633.Test
#print axioms IU1633.row
#print axioms IU1633.bundle
#print axioms IU1633.Agree
#print axioms IU1633.Lower
#print axioms IU1633.Extensional
#print axioms IU1633.Universal
#print axioms IU1633.Cylinder
#print axioms IU1633.lit
#print axioms IU1633.hit
#print axioms IU1633.openValue
#print axioms IU1633.FSigma
#print axioms IU1633.row_bundle
#print axioms IU1633.Upper
#print axioms IU1633.Continuum
#print axioms IU1633.Extension
#print axioms IU1633.WithFSigma
#print axioms IU1633.WithBinary
#print axioms IU1633.Bits
#print axioms IU1633.Pos
#print axioms IU1633.Neg
#print axioms IU1633.Record
#print axioms IU1633.Record.Before
#print axioms IU1633.Record.bounded
#print axioms IU1633.Record.size
#print axioms IU1633.Record.roster
#print axioms IU1633.Contains
#print axioms IU1633.Contains.mono
#print axioms IU1633.Avoid
#print axioms IU1633.Avoid.mono
#print axioms IU1633.Cond
#print axioms IU1633.Cond.size
#print axioms IU1633.Cond.compatible
#print axioms IU1633.Cond.more
#print axioms IU1633.Cond.splitBits
#print axioms IU1633.Cond.exclude
#print axioms IU1633.Cond.Meets
#print axioms IU1633.Cond.separate
#print axioms IU1633.Cond.cover
#print axioms IU1633.Record.cut
#print axioms IU1633.Record.cut_before
#print axioms IU1633.Record.le_cut
#print axioms IU1633.Record.cut_le
#print axioms IU1633.Cond.cut
#print axioms IU1633.Cond.contains_cut
#print axioms IU1633.Cond.lift_stage
#print axioms IU1633.finite_ccc
#print axioms IU1633.nice
#print axioms IU1633.enumerateNice
#print axioms IU1633.positive
#print axioms IU1633.exists_below
#print axioms IU1633.dense_le
#print axioms IU1633.refine_principal
#print axioms IU1633.event
#print axioms IU1633.event_intro
#print axioms IU1633.event_refine
#print axioms IU1633.Cond.Algebra
#print axioms IU1633.Cond.real
#print axioms IU1633.Cond.value
#print axioms IU1633.Cond.weight
#print axioms IU1633.Cond.test
#print axioms IU1633.Cond.test_fsigma
#print axioms IU1633.Cond.val_intro
#print axioms IU1633.Cond.padded
#print axioms IU1633.Cond.represented
#print axioms IU1633.Cond.bit
#print axioms IU1633.Cond.lower
#print axioms IU1633.Cond.meets_hit
#print axioms IU1633.Cond.avoid_hit
#print axioms IU1633.Cond.excluded
#print axioms IU1633.Cond.trace
#print axioms IU1633.openValue_ext
#print axioms IU1633.fsigma_ext
#print axioms IU1633.onRow
#print axioms IU1633.rowCylinder
#print axioms IU1633.hit_row
#print axioms IU1633.rowWeight
#print axioms IU1633.openValue_row
#print axioms IU1633.combined
#print axioms IU1633.combined_fsigma
#print axioms IU1633.combined_universal
#print axioms IU1633.realNameBound
#print axioms IU1633.RealCount.coincide
#print axioms IU1633.RealCount.restrictAgree
#print axioms IU1633.RealCount.below
#print axioms IU1633.RealCount.changeLeft
#print axioms IU1633.RealCount.earlier
#print axioms IU1633.RealCount.first
#print axioms IU1633.RealCount.firstTotal
#print axioms IU1633.RealCount.firstDisjoint
#print axioms IU1633.RealCount.code
#print axioms IU1633.RealCount.firstMono
#print axioms IU1633.RealCount.codeExact
#print axioms IU1633.upperOfSize
#print axioms IU1633.upper
#print axioms IU1633.Names.roster
#print axioms IU1633.Names.subset
#print axioms IU1633.Names.bits
#print axioms IU1633.Names.bits_subset
#print axioms IU1633.Names.subset_typed
#print axioms IU1633.Names.normalize
#print axioms IU1633.Names.NatKey
#print axioms IU1633.Names.real
#print axioms IU1633.Names.stream
#print axioms IU1633.Names.normalize_real
#print axioms IU1633.Names.real_eq
#print axioms IU1633.Names.tuple
#print axioms IU1633.Names.tuple_eq
#print axioms IU1633.Names.space
#print axioms IU1633.Names.test
#print axioms IU1633.Names.testName
#print axioms IU1633.Names.testName_typed
#print axioms IU1633.Names.normalize_test
#print axioms IU1633.Names.test_ext
#print axioms IU1633.Names.test_iff
#print axioms IU1633.Names.typedLabels
#print axioms IU1633.Names.evaluate
#print axioms IU1633.Names.NamedUniversal
#print axioms IU1633.Names.universal_iff
#print axioms IU1633.Names.paste
#print axioms IU1633.Names.paste_at
#print axioms IU1633.Names.witness
#print axioms IU1633.Names.universalTruth
#print axioms IU1633.Names.truth_iff
#print axioms IU1633.Names.NamedFSigma
#print axioms IU1633.Names.fsigma_iff
#print axioms IU1633.Names.extension_iff
#print axioms IU1633.Names.AllReals
#print axioms IU1633.Names.Onto
#print axioms IU1633.Names.NamedContinuum
#print axioms IU1633.Names.full_range
#print axioms IU1633.Names.small_reals
#print axioms IU1633.Names.onto_of_lower
#print axioms IU1633.Names.lower_of_onto
#print axioms IU1633.Names.continuum_iff
#print axioms IU1633.readRows
#print axioms IU1633.readRows_universal
#print axioms IU1633.realOfColor
#print axioms IU1633.realOfColor_at
#print axioms IU1633.realOfColor_injective
#print axioms IU1633.decodePartitions
#print axioms IU1633.namedSingleton
#print axioms IU1633.descent
#print axioms IU1633.Cond.chain
#print axioms IU1633.Cond.ccc
#print axioms IU1633.Cond.density
#print axioms IU1633.Cond.readNice
#print axioms IU1633.Cond.universal
#print axioms IU1633.forward
#print axioms IU1633.ground_one
#print axioms IU1633.v_one
#print axioms IU1633.binary_of_fsigma
#print axioms IU1633.reverse
#print axioms IU1633.fsigma
#print axioms IU1633.uni_fsigma
