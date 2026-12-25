import IU1861MixedIndices
import IU1861HaarListSplice
import TauRelations

/-! The same coordinates as the prime tape: the row n consists of
the bits (m,k) enumerated by Nat.pair m k. -/
open Set Function Filter MeasureTheory
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension
noncomputable section

def unpackRows1861 (x : Cantor) (n j : ℕ) : Bool := x (Nat.pair n j)
def packRows1861 (x : ℕ → Cantor) (i : ℕ) : Bool := x (jpRow i) i.unpair.2

theorem pack_unpack_1861 (x : Cantor) : packRows1861 (unpackRows1861 x) = x := by
  funext i
  simp [packRows1861,unpackRows1861,jpRow,Nat.pair_unpair]

theorem unpack_pack_1861 (x : ℕ → Cantor) : unpackRows1861 (packRows1861 x) = x := by
  funext n j
  simp [packRows1861,unpackRows1861,jpRow]

theorem measurable_pack_1861 : Measurable packRows1861 :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i.unpair.2).comp (measurable_pi_apply (jpRow i))

theorem measurable_unpack_1861 : Measurable unpackRows1861 :=
  measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun j => measurable_pi_apply (Nat.pair n j)

theorem row_finite_iff_1861 (x y : Cantor) (n : ℕ) :
    {i : ℕ | jpRow i = n ∧ i ∈ bitsDiff x y}.Finite ↔
      TauCeti.eZero (unpackRows1861 x n) (unpackRows1861 y n) := by
  rw [TauCeti.eZero_iff_finite]
  let S := {i : ℕ | jpRow i = n ∧ i ∈ bitsDiff x y}
  let T := {j | unpackRows1861 x n j ≠ unpackRows1861 y n j}
  constructor
  · intro h
    apply (h.image (fun i : ℕ => i.unpair.2)).subset
    intro j hj
    exact ⟨Nat.pair n j,⟨by simp [jpRow],hj⟩,by simp⟩
  · intro h
    apply (h.image (Nat.pair n)).subset
    rintro i ⟨hi,hd⟩
    have he : Nat.pair n i.unpair.2 = i := by
      rw [← hi]
      exact Nat.pair_unpair i
    refine ⟨i.unpair.2,?_,he⟩
    change x (Nat.pair n i.unpair.2) ≠ y (Nat.pair n i.unpair.2)
    rw [he]
    exact hd

theorem pack_rows_sub_rowF {x y : ℕ → Cantor} (h : ∀ n, TauCeti.eZero (x n) (y n)) :
    rowF (packRows1861 x) (packRows1861 y) := by
  apply finite_empty.subset
  intro n hn
  have e := (row_finite_iff_1861 (packRows1861 x) (packRows1861 y) n).mpr
    (by simpa only [unpack_pack_1861] using h n)
  exact (hn (e.subset (fun _ hp => ⟨hp.2,hp.1⟩))).elim

theorem splice_sub_rowF (n : ℕ) (x y : Cantor) :
    rowF x (rawRowSplice (boolCode {n}) y x) := by
  apply (finite_singleton n).subset
  intro j hj
  by_contra h
  apply hj
  apply finite_empty.subset
  rintro i ⟨d,hi⟩
  change jpRow i = j at hi
  change x i ≠ rawRowSplice (boolCode {n}) y x i at d
  exact (d (by simp [rawRowSplice,boolCode,hi,h])).elim

end
#print axioms pack_unpack_1861
#print axioms unpack_pack_1861
#print axioms measurable_pack_1861
#print axioms measurable_unpack_1861
#print axioms row_finite_iff_1861
#print axioms pack_rows_sub_rowF
#print axioms splice_sub_rowF
end InvariantsUniversality.PrimeExtension
