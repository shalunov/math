import IU911Pullback
import IU211Capture
import IU921TypicalConstantSelection
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
open InvariantsUniversality
open InvariantsUniversality.RowPermutation (C Ω μ)
open InvariantsUniversality.TypicalConstantSelection
open MeasureTheory
#print OrbitCompact.FieldInvariant
#print OrbitCompact.Classifiable
#print OrbitCompact.Decomposes
#check OrbitCompact.invariant_compact_decomposition
#check OrbitCompact.ranges_to_structures
#print C
#print Ω
#print μ
#synth StandardBorelSpace Ω
#synth Encodable (Fin 3 → ℕ)
#print RowCore.Family
#print RowCore.Listed
#print RowCore.BitChanges
#check RowCore.Listed.regular
#check RowCore.prob_bit_capture
#check RowCore.cat_bit_capture
#print Baire
#print F
#print FieldInvariant
#print Labels
#print LightfaceDelta11
#print Hyperarithmetic
#check selection_of_labels
example (P : Set (Ω × Baire)) : OrbitCompact.FieldInvariant F P = FieldInvariant F P := rfl
