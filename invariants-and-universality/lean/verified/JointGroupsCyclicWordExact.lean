module
public import JointGroupsSortedGeneratedNormalizeExact
public import JointGroupsPureCyclicBankExact

@[expose] public section
open scoped Cardinal DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev CyclicCoefficients {I : Type u} (n : I → ℕ) := ⨁ i, IntCyclic (n i)

def integerCoefficient {n : ℕ} (x : IntCyclic n) : ℤ :=
  (QuotientAddGroup.mk'_surjective _ x).choose

theorem integerCoefficient_coe {n : ℕ} (x : IntCyclic n) : (integerCoefficient x : IntCyclic n) = x :=
  (QuotientAddGroup.mk'_surjective _ x).choose_spec

theorem integerCoefficient_smul_cover {n : ℕ} (x : IntCyclic n) :
    integerCoefficient x • intCyclicOne n = x :=
  (intCyclicCoe_as_zsmul (integerCoefficient x)).symm.trans (integerCoefficient_coe x)

def cyclicSupportItem {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n)
    (j : Fin (Fintype.card x.support)) : x.support :=
  (Fintype.equivFin x.support).symm j

theorem cyclicSupport_expansion {I : Type u} (n : I → ℕ) (x : CyclicCoefficients n) :
    (∑ j : Fin (Fintype.card x.support), integerCoefficient (x (cyclicSupportItem x j).val) •
      DirectSum.of (fun i : I => IntCyclic (n i)) (cyclicSupportItem x j).val
        (intCyclicOne (n (cyclicSupportItem x j).val))) = x := by
  let E := (Fintype.equivFin x.support).symm
  let T (j : x.support) := integerCoefficient (x j.val) •
    DirectSum.of (fun i : I => IntCyclic (n i)) j.val (intCyclicOne (n j.val))
  change (∑ j, T (E j)) = x
  rw [E.sum_comp T,Finset.univ_eq_attach]
  have ha : (∑ j ∈ x.support.attach, T j) =
      ∑ j ∈ x.support, integerCoefficient (x j) •
        DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j)) :=
    Finset.sum_attach x.support (fun j => integerCoefficient (x j) •
      DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j)))
  rw [ha]
  have hm : (∑ j ∈ x.support, integerCoefficient (x j) •
      DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j))) =
      ∑ j ∈ x.support, DFinsupp.single j (x j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_zsmul,integerCoefficient_smul_cover]
    rfl
  rw [hm]
  exact DFinsupp.sum_single

abbrev CyclicLexeme := ULift.{u} (Option (ℕ ⊕ ℤ))

def cyclicEnd : CyclicLexeme.{u} := ⟨none⟩
def cyclicOrderLexeme (n : ℕ) : CyclicLexeme.{u} := ⟨some (Sum.inl n)⟩
def cyclicIntLexeme (k : ℤ) : CyclicLexeme.{u} := ⟨some (Sum.inr k)⟩

-- Three channels: the basis label, the cyclic order, and the integer coefficient.
def cyclicWord {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n)
    (j : ℕ) (k : Fin 3) : I ⊕ CyclicLexeme.{u} :=
  if hj : j < Fintype.card x.support then
    let i := (cyclicSupportItem x ⟨j,hj⟩).val
    if k = 0 then .inl i else if k = 1 then .inr (cyclicOrderLexeme (n i))
      else .inr (cyclicIntLexeme (integerCoefficient (x i)))
  else .inr cyclicEnd

theorem cyclicWord_complete {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n) (j : ℕ)
    (hj : j < Fintype.card x.support) :
    let i := (cyclicSupportItem x ⟨j,hj⟩).val
    cyclicWord x j 0 = .inl i ∧ cyclicWord x j 1 = .inr (cyclicOrderLexeme (n i)) ∧
      cyclicWord x j 2 = .inr (cyclicIntLexeme (integerCoefficient (x i))) := by
  dsimp only
  simp only [cyclicWord,dite_eq_left hj,ite_true,
    ite_eq_right (show (1 : Fin 3) ≠ 0 by omega),ite_eq_right (show (2 : Fin 3) ≠ 0 by omega),
    ite_eq_right (show (2 : Fin 3) ≠ 1 by omega),and_self]

theorem cyclicWord_stop {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n) :
    cyclicWord x (Fintype.card x.support) 0 = .inr cyclicEnd := by simp [cyclicWord]

#print axioms cyclicSupport_expansion
end
end IU.Root.Ch17.JointGroups
