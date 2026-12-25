import IUGregoryActualGammaBaireWirePrimitives
import IUGregoryActualOmegaRankCoordinateRead

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- The printed witness before any correctness tests. This is one
countable code, not a record containing validity proofs, actual WF,
or a resulting uncountable model. The auxiliary lane stores the
separate named fixed-parameter witnesses when that test is used. -/
structure RawGregoryOuterWitness where
  ambient : RawOmegaRankCode
  graph : ℕ
  chart : List ℕ→ℕ
  parser : RawBank
  lower : RelationTape ℕ
  upper : RelationTape ℕ
  lowerTruth : RawTruth
  upperTruth : RawTruth
  old : ℕ→ℕ
  aux : ℕ→ℕ

namespace RawGregoryOuterWitness

def root (p : RawGregoryOuterWitness) : ℕ := p.chart []

private theorem extFields {x y : RawGregoryOuterWitness}
    (am : x.ambient=y.ambient) (g : x.graph=y.graph) (c : x.chart=y.chart)
    (p : x.parser=y.parser) (l : x.lower=y.lower) (u : x.upper=y.upper)
    (lt : x.lowerTruth=y.lowerTruth) (ut : x.upperTruth=y.upperTruth)
    (o : x.old=y.old) (a : x.aux=y.aux) : x=y := by
  cases x
  cases y
  cases am
  cases g
  cases c
  cases p
  cases l
  cases u
  cases lt
  cases ut
  cases o
  cases a
  rfl

private theorem ambient_extFields {x y : RawOmegaRankCode}
    (m : x.mem=y.mem) (n : x.nums=y.nums) (o : x.omega=y.omega)
    (r : x.rank=y.rank) (le : x.rankLE=y.rankLE) : x=y := by
  cases x
  cases y
  cases m
  cases n
  cases o
  cases r
  cases le
  rfl

private theorem parser_extFields {x y : RawBank} (i : x.inst=y.inst)
    (c : x.conjunct=y.conjunct) : x=y := by
  cases x
  cases y
  cases i
  cases c
  rfl

noncomputable def rows (p : RawGregoryOuterWitness) (lane i : ℕ) : ℕ :=
  match lane with
  | 0=>gammaWireBitDigit (p.ambient.mem (Nat.unpair i).1 (Nat.unpair i).2)
  | 1=>p.ambient.nums i
  | 2=>p.ambient.omega
  | 3=>p.ambient.rank i
  | 4=>gammaWireBitDigit (p.ambient.rankLE (Nat.unpair i).1 (Nat.unpair i).2)
  | 5=>p.graph
  | 6=>p.chart ((Encodable.decode (α:=List ℕ) i).getD [])
  | 7=>gammaWireInstructionDigit (p.parser.inst (Nat.unpair i).1 (Nat.unpair i).2)
  | 8=>p.parser.conjunct (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1 (Nat.unpair (Nat.unpair i).2).2
  | 9=>gammaWireTruthDigit p.lowerTruth i
  | 10=>gammaWireTruthDigit p.upperTruth i
  | 11=>gammaWireTapeDigit p.lower i
  | 12=>gammaWireTapeDigit p.upper i
  | 13=>p.old i
  | _=>p.aux i

noncomputable def encode (p : RawGregoryOuterWitness) : Baire := gammaWirePack p.rows

noncomputable def decode (w : Baire) : RawGregoryOuterWitness where
  ambient := ⟨fun i j=>gammaWireBit (gammaWireLane w 0 (Nat.pair i j)),
    gammaWireLane w 1,gammaWireLane w 2 0,gammaWireLane w 3,
    fun i j=>gammaWireBit (gammaWireLane w 4 (Nat.pair i j))⟩
  graph := gammaWireLane w 5 0
  chart := fun i=>gammaWireLane w 6 (Encodable.encode i)
  parser := ⟨fun n i=>gammaWireInstruction n (gammaWireLane w 7 (Nat.pair n i)),
    fun n i j=>gammaWireLane w 8 (gammaWireTriple n i j)⟩
  lower := fun n i t=>gammaWireLane w 11 (gammaWireTriple n i (gammaWireTupleDigit t))=1
  upper := fun n i t=>gammaWireLane w 12 (gammaWireTriple n i (gammaWireTupleDigit t))=1
  lowerTruth := fun n i t=>gammaWireBit (gammaWireLane w 9 (gammaWireTriple n i (gammaWireTupleDigit t)))
  upperTruth := fun n i t=>gammaWireBit (gammaWireLane w 10 (gammaWireTriple n i (gammaWireTupleDigit t)))
  old := gammaWireLane w 13
  aux := gammaWireLane w 14

/-- Packing the actual data constructed in the positive proof gives
a single physical Baire witness with exactly those fields, even
when source/model cardinality was strictly larger than Nat. -/
theorem decode_encode (p : RawGregoryOuterWitness) : decode p.encode=p := by
  apply extFields
  · apply ambient_extFields
    · funext i j
      simp only [decode,encode,gammaWireLane_pack,rows,Nat.unpair_pair,gammaWireBit_bitDigit]
    · funext n
      simp only [decode,encode,gammaWireLane_pack,rows]
    · simp only [decode,encode,gammaWireLane_pack,rows]
    · funext i
      simp only [decode,encode,gammaWireLane_pack,rows]
    · funext i j
      simp only [decode,encode,gammaWireLane_pack,rows,Nat.unpair_pair,gammaWireBit_bitDigit]
  · simp only [decode,encode,gammaWireLane_pack,rows]
  · funext i
    simp only [decode,encode,gammaWireLane_pack,rows,Encodable.encodek,Option.getD_some]
  · apply parser_extFields
    · funext n i
      simp only [decode,encode,gammaWireLane_pack,rows]
      rw [Nat.unpair_pair]
      exact gammaWireInstruction_read _
    · funext n i j
      simp only [decode,encode,gammaWireLane_pack,rows,gammaWireTriple,Nat.unpair_pair]
  · funext n i t
    apply propext
    simp only [decode,encode,gammaWireLane_pack,rows,gammaWireTapeDigit_exact]
  · funext n i t
    apply propext
    simp only [decode,encode,gammaWireLane_pack,rows,gammaWireTapeDigit_exact]
  · funext n i t
    simp only [decode,encode,gammaWireLane_pack,rows,gammaWireTruthDigit_exact]
  · funext n i t
    simp only [decode,encode,gammaWireLane_pack,rows,gammaWireTruthDigit_exact]
  · funext i
    simp only [decode,encode,gammaWireLane_pack,rows]
  · funext i
    simp only [decode,encode,gammaWireLane_pack,rows]

theorem decode_surj : Surjective decode := fun p=>⟨p.encode,p.decode_encode⟩

/-- A numerical word charts the exact same conjectured root as
the native positive-pair tables. A second independently chosen
physical root address is not encoded. -/
theorem decode_root (w : Baire) : (decode w).root=gammaWireLane w 6 (Encodable.encode ([] : List ℕ)) :=
  rfl

theorem decode_ambient_measurable :
    RawOmegaRankCode.CoordinateRead (fun w : Baire=>(decode w).ambient) where
  mem i j := gammaWireBit_measurable 0 (Nat.pair i j)
  nums i := gammaWireLane_measurable 1 i
  omega := gammaWireLane_measurable 2 0
  rank i := gammaWireLane_measurable 3 i
  rankLE i j := gammaWireBit_measurable 4 (Nat.pair i j)

theorem decode_graph_measurable : Measurable (fun w : Baire=>(decode w).graph) :=
  gammaWireLane_measurable 5 0

theorem decode_chart_measurable (i : List ℕ) : Measurable (fun w : Baire=>(decode w).chart i) :=
  gammaWireLane_measurable 6 (Encodable.encode i)

theorem decode_inst_measurable (n i : ℕ) : Measurable (fun w : Baire=>(decode w).parser.inst n i) :=
  (gammaWire_measurable_discrete (gammaWireInstruction n)).comp (gammaWireLane_measurable 7 (Nat.pair n i))

theorem decode_conjunct_measurable (n i j : ℕ) :
    Measurable (fun w : Baire=>(decode w).parser.conjunct n i j) :=
  gammaWireLane_measurable 8 (gammaWireTriple n i j)

theorem decode_lowerTruth_measurable (n i : ℕ) (t : Fin n→ℕ) :
    Measurable (fun w : Baire=>(decode w).lowerTruth n i t) :=
  gammaWireBit_measurable 9 (gammaWireTriple n i (gammaWireTupleDigit t))

theorem decode_upperTruth_measurable (n i : ℕ) (t : Fin n→ℕ) :
    Measurable (fun w : Baire=>(decode w).upperTruth n i t) :=
  gammaWireBit_measurable 10 (gammaWireTriple n i (gammaWireTupleDigit t))

theorem decode_lower_borel (n i : ℕ) (t : Fin n→ℕ) :
    MeasurableSet {w : Baire | (decode w).lower n i t} :=
  (measurableSet_singleton 1).preimage (gammaWireLane_measurable 11 (gammaWireTriple n i (gammaWireTupleDigit t)))

theorem decode_upper_borel (n i : ℕ) (t : Fin n→ℕ) :
    MeasurableSet {w : Baire | (decode w).upper n i t} :=
  (measurableSet_singleton 1).preimage (gammaWireLane_measurable 12 (gammaWireTriple n i (gammaWireTupleDigit t)))

theorem decode_old_measurable (i : ℕ) : Measurable (fun w : Baire=>(decode w).old i) :=
  gammaWireLane_measurable 13 i

theorem decode_aux_measurable (i : ℕ) : Measurable (fun w : Baire=>(decode w).aux i) :=
  gammaWireLane_measurable 14 i

end RawGregoryOuterWitness
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.RawGregoryOuterWitness.decode_encode
#print axioms InvariantsUniversality.GregoryFragment.RawGregoryOuterWitness.decode_ambient_measurable
