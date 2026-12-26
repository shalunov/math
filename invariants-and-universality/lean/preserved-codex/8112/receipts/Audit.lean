import IU8112ContentOfDegree
open Set Function Filter MeasureTheory Encodable
open scoped ENNReal Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.JPCube (fairHaar)


open Content8112
open scoped Classical
set_option pp.maxSteps 10000000
#check @Content8112.printed_content_of_degree_8_11_2
set_option pp.all true in
#check @Content8112.printed_content_of_degree_8_11_2
#print Content8112.printed_content_of_degree_8_11_2
#check (show ∀ b x : ℕ → Bool,
  physicalTapeReducesTo
    (fun e => decide (∃ y, Evaluates (tapeNat (fun _ => false)) (exprAt e) e y)) b →
  let D : Set Tape := {r | physicalTapeReducesTo r x ∧ physicalTapeReducesTo x r}
  let comp := fun a : ℕ → ℕ => Nat.RecursiveIn (tapeOracle b) (fun i => Part.some (a i))
  let atPrecision := fun (z : ℝ≥0∞) (k a : ℕ) =>
    ↑a * ((2 : ℝ≥0∞)⁻¹)^(k+1) ≤ z ∧ z ≤ (↑a+2) * ((2 : ℝ≥0∞)⁻¹)^(k+1)
  let content := sInf {z : ℝ≥0∞ | ∃ U : Set Tape, D ⊆ U ∧
    ((∃ f n, Nat.RecursiveIn (tapeOracle b) f ∧ U = oracleEnumeratedLevel f n) ∧
      ∃ a, comp a ∧ ∀ k, atPrecision (fairHaar U) k (a k)) ∧ z = fairHaar U}
  let schnorr := fun r : Tape => ∀ f : ℕ →. ℕ,
    ((Nat.RecursiveIn (tapeOracle b) f ∧
      ∀ n, fairHaar (oracleEnumeratedLevel f n) ≤ ((2 : ℝ≥0∞)⁻¹)^(n+1)) ∧
      ∃ a, comp a ∧ ∀ n k, atPrecision (fairHaar (oracleEnumeratedLevel f n)) k
        (a (Nat.pair n k))) → ∃ n, r ∉ oracleEnumeratedLevel f n
  let ordinary := fun r : Tape => ∀ f : ℕ →. ℕ,
    Nat.RecursiveIn (tapeOracle (fun _ => false)) f →
    (∀ n, fairHaar (oracleEnumeratedLevel f n) ≤ ((2 : ℝ≥0∞)⁻¹)^(n+1)) →
    ∃ n, r ∉ oracleEnumeratedLevel f n
  (content = 1 ↔ ∃ r ∈ D, schnorr r) ∧
  ((¬ ∃ r ∈ D, schnorr r) → content = 0) ∧
  ((∃ r ∈ D, schnorr r) → (∃ r ∈ D, ordinary r) ∧ ∀ r ∈ D, ordinary r → schnorr r)
  from @Content8112.printed_content_of_degree_8_11_2)
#print physicalTapeReducesTo
#print physicalTapeOracle
#print actualTapeDegreeSame
#print tapeOracle
#print tapeNat
#print exprAt
#print Evaluates
#print oracleEnumeratedLevel
#print rawCylinder
#print fairTestBudget
#print MartinLofRelative
#print Content8112.degree
#print Content8112.emptyTape
#print Content8112.jump
#print Content8112.Red
#print Content8112.Rec
#print Content8112.Total
#print Content8112.dy
#print Content8112.Names
#print Content8112.Named
#print Content8112.Uniform
#print Content8112.Admissible
#print Content8112.s_b
#print Content8112.MLTest
#print Content8112.SchnorrTest
#print Content8112.SR
#print Content8112.MLR
#check @Content8112.jump_diagonal
#check @Content8112.proven_exact
#check @Content8112.bank_complete
#check @Content8112.jump_uniform
#check @Content8112.universal_test
#check @Content8112.content_zero_of_omission
#check @Content8112.tail_degree
#check @Content8112.escape
#check @Content8112.positive
#check @Content8112.miller_yu
#check @Content8112.fast_clopen
#check @Content8112.tiny_pieces
#check @Content8112.compile_index
#check @Content8112.forced_trace
#check @Content8112.trace_opens
#check @Content8112.trace_mass
#check @Content8112.yu_converse
#check @Content8112.yu
#check @Content8112.omissions
#check @Content8112.representatives
#print axioms Content8112.substRec
#print axioms Content8112.liftRec
#print axioms Content8112.compT
#print axioms Content8112.pairT
#print axioms Content8112.precT
#print axioms Content8112.total_of_prim
#print axioms Content8112.primT
#print axioms Content8112.effPrim
#print axioms Content8112.eff_nat
#print axioms Content8112.Eff.comp
#print axioms Content8112.Eff.pair
#print axioms Content8112.Eff.post
#print axioms Content8112.Eff.pre
#print axioms Content8112.Eff.recN
#print axioms Content8112.denote_literal
#print axioms Content8112.literal_prim
#print axioms Content8112.specialize_prim
#print axioms Content8112.jump_diagonal
#print axioms Content8112.jump_dom
#print axioms Content8112.Eff.changeOracle
#print axioms Content8112.Eff.ofEq
#print axioms Content8112.Eff.binary
#print axioms Content8112.oracle_eff
#print axioms Content8112.Semi.jump
#print axioms Content8112.Eff.search
#print axioms Content8112.le_jump
#print axioms Content8112.EnumP.semi
#print axioms Content8112.EnumP.equiv
#print axioms Content8112.EnumP.decide
#print axioms Content8112.EnumP.eq
#print axioms Content8112.EnumP.pull
#print axioms Content8112.EnumP.and
#print axioms Content8112.EnumP.exists
#print axioms Content8112.Eff.every
#print axioms Content8112.EnumP.all
#print axioms Content8112.EnumP.or
#print axioms Content8112.Eff.fst
#print axioms Content8112.Eff.snd
#print axioms Content8112.Eff.unpair
#print axioms Content8112.Eff.code
#print axioms Content8112.Eff.add
#print axioms Content8112.Eff.mul
#print axioms Content8112.Eff.len
#print axioms Content8112.Eff.getD
#print axioms Content8112.Eff.tape
#print axioms Content8112.EnumP.lt
#print axioms Content8112.Step.mono
#print axioms Content8112.Valid.append
#print axioms Content8112.Valid.add
#print axioms Content8112.collect
#print axioms Content8112.proven_intro
#print axioms Content8112.accurate_step
#print axioms Content8112.Proven.accurate
#print axioms Content8112.proven_of_eval
#print axioms Content8112.proven_exact
#print axioms Content8112.Eff.take
#print axioms Content8112.EnumP.mem
#print axioms Content8112.enum_step
#print axioms Content8112.valid_enum
#print axioms Content8112.proven_enum
#print axioms Content8112.take_prefix
#print axioms Content8112.raw_mass
#print axioms Content8112.cells_eq
#print axioms Content8112.cells_mass
#print axioms Content8112.stage_mono
#print axioms Content8112.stage_union
#print axioms Content8112.stage_list
#print axioms Content8112.lower_region
#print axioms Content8112.dy_pos
#print axioms Content8112.dy_inv
#print axioms Content8112.price_lt
#print axioms Content8112.price_one
#print axioms Content8112.names_of_search
#print axioms Content8112.Eff.encode
#print axioms Content8112.Eff.decode
#print axioms Content8112.list_code
#print axioms Content8112.open_of_enum
#print axioms Content8112.wrote_enum
#print axioms Content8112.bank_complete
#print axioms Content8112.pow_two_prim
#print axioms Content8112.Eff.pow2
#print axioms Content8112.EnumP.ne
#print axioms Content8112.EnumP.nodup
#print axioms Content8112.EnumP.each
#print axioms Content8112.EnumP.extend
#print axioms Content8112.lower_enum
#print axioms Content8112.Eff.cond
#print axioms Content8112.Eff.greatest
#print axioms Content8112.uniform_region
#print axioms Content8112.jump_uniform
#print axioms Content8112.Uniform.lift
#print axioms Content8112.Uniform.single
#print axioms Content8112.jump_admissible
#print axioms Content8112.SR.relative
#print axioms Content8112.avoid_out
#print axioms Content8112.complement_list
#print axioms Content8112.cells_meas
#print axioms Content8112.price_ge
#print axioms Content8112.finite_cap
#print axioms Content8112.enum_avoid
#print axioms Content8112.enum_finite_cap
#print axioms Content8112.approximants
#print axioms Content8112.slice_mass
#print axioms Content8112.slice_full
#print axioms Content8112.slice_enum
#print axioms Content8112.dy_sum
#print axioms Content8112.universal_test
#print axioms Content8112.small_budget
#print axioms Content8112.content_zero_of_omission
#print axioms Content8112.Eff.pow
#print axioms Content8112.dy_two
#print axioms Content8112.dy_add
#print axioms Content8112.dy_mul
#print axioms Content8112.power_error
#print axioms Content8112.power_interval
#print axioms Content8112.power_name
#print axioms Content8112.named_powers
#print axioms Content8112.Decides.neg
#print axioms Content8112.Decides.all
#print axioms Content8112.Decides.any
#print axioms Content8112.first_enum
#print axioms Content8112.common_prefix
#print axioms Content8112.first_disjoint
#print axioms Content8112.first_region
#print axioms Content8112.raw_basis
#print axioms Content8112.prefix_bit
#print axioms Content8112.tail_degree
#print axioms Content8112.prefix_add
#print axioms Content8112.append_cyl
#print axioms Content8112.pieces_zero
#print axioms Content8112.pieces_succ
#print axioms Content8112.pieces_enum
#print axioms Content8112.pieces_sep
#print axioms Content8112.mass_sep
#print axioms Content8112.mass_pieces
#print axioms Content8112.pieces_of_tails
#print axioms Content8112.escape
#print axioms Content8112.admissible_univ
#print axioms Content8112.positive
#print axioms Content8112.check_enum
#print axioms Content8112.pad_bit
#print axioms Content8112.check_sound
#print axioms Content8112.check_complete
#print axioms Content8112.pad_mem
#print axioms Content8112.cyl_of_bit
#print axioms Content8112.sim_enum
#print axioms Content8112.input_region
#print axioms Content8112.input_meas
#print axioms Content8112.input_hit
#print axioms Content8112.input_overlap
#print axioms Content8112.input_sep
#print axioms Content8112.short_sep
#print axioms Content8112.short_region
#print axioms Content8112.dy_anti
#print axioms Content8112.bad_enum
#print axioms Content8112.bad_small
#print axioms Content8112.density_cap
#print axioms Content8112.capped_input
#print axioms Content8112.uniform_first
#print axioms Content8112.level_enum
#print axioms Content8112.trim_pull
#print axioms Content8112.miller_yu
#print axioms Content8112.Eff.findTrue
#print axioms Content8112.EnumP.select
#print axioms Content8112.EnumP.lift
#print axioms Content8112.EnumP.pick
#print axioms Content8112.cells_append
#print axioms Content8112.cells_cell
#print axioms Content8112.diff_list
#print axioms Content8112.gap_iff
#print axioms Content8112.gap_enum
#print axioms Content8112.enum_diff_sub
#print axioms Content8112.eff_difference
#print axioms Content8112.enough_enum
#print axioms Content8112.enough_error
#print axioms Content8112.enough_stage
#print axioms Content8112.fast_clopen
#print axioms Content8112.Eff.cost
#print axioms Content8112.Eff.slots
#print axioms Content8112.tiny_pieces
#print axioms Content8112.Built.mono
#print axioms Content8112.Book.exact
#print axioms Content8112.known_of
#print axioms Content8112.known_leaf
#print axioms Content8112.known_branch
#print axioms Content8112.known_node
#print axioms Content8112.parse_inverts
#print axioms Content8112.Eff.leaf
#print axioms Content8112.Eff.unary
#print axioms Content8112.Eff.branch
#print axioms Content8112.built_enum
#print axioms Content8112.known_enum
#print axioms Content8112.compile_index
#print axioms Content8112.zeroes_prim
#print axioms Content8112.Eff.pos
#print axioms Content8112.Eff.mark
#print axioms Content8112.enum_legal
#print axioms Content8112.addr_large
#print axioms Content8112.stamp_len
#print axioms Content8112.stamp_pre
#print axioms Content8112.stamp_bit
#print axioms Content8112.legal_mark
#print axioms Content8112.read_mark
#print axioms Content8112.possible_enum
#print axioms Content8112.make_move
#print axioms Content8112.make_plan
#print axioms Content8112.Plan.record
#print axioms Content8112.Plan.step
#print axioms Content8112.Plan.valid
#print axioms Content8112.pre_cyl
#print axioms Content8112.pad_pre
#print axioms Content8112.Legal.pre
#print axioms Content8112.Legal.increase
#print axioms Content8112.Plan.prefix
#print axioms Content8112.Plan.length
#print axioms Content8112.Plan.limit
#print axioms Content8112.Plan.scale
#print axioms Content8112.Plan.bound
#print axioms Content8112.Plan.reserve
#print axioms Content8112.Plan.halts
#print axioms Content8112.forced_trace
#print axioms Content8112.read_unique
#print axioms Content8112.enum_read
#print axioms Content8112.slot_mass
#print axioms Content8112.column_mass
#print axioms Content8112.trace_mass
#print axioms Content8112.trace_opens
#print axioms Content8112.yu_converse
#print axioms Content8112.yu
#print axioms Content8112.omissions
#print axioms Content8112.representatives
#print axioms Content8112.printed_content_of_degree_8_11_2
