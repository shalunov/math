import IUGregoryActualGroundRosterBooleanTests
import IUGregoryActualPairedBooleanNames

universe u v w

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
variable {B : Type u} {C : Type v} {D : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

def equalRowsTest (i j : ℕ) : EnumerationTest :=
  .conjunction (fun k=>enumerationOr (enumerationAnd (.atom i k true) (.atom j k true))
    (enumerationAnd (.atom i k false) (.atom j k false)))

theorem equalRowsTest_read (i j : ℕ) (x : ValueList) : (equalRowsTest i j).eval x↔x i=x j := by
  change (∀ k, (enumerationOr (enumerationAnd (.atom i k true) (.atom j k true))
    (enumerationAnd (.atom i k false) (.atom j k false))).eval x) ↔ _
  simp_rw [enumerationOr_read,enumerationAnd_read,EnumerationTest.eval,funext_iff]
  apply forall_congr'
  intro k
  cases x i k <;> cases x j k <;> decide

private theorem equalRowsTest_value (V : ℕ→ℕ→B) (i j : ℕ) :
    enumerationBooleanValue V (equalRowsTest i j)=
      ⨅ k,(V i k⊓V j k)⊔((V i k)ᶜ⊓(V j k)ᶜ) := by
  change (⨅ k,enumerationBooleanValue V
    (enumerationOr (enumerationAnd (.atom i k true) (.atom j k true))
      (enumerationAnd (.atom i k false) (.atom j k false))))=_
  simp only [enumerationOr_value,enumerationAnd_value,enumerationBooleanValue,ite_true,ite_false,
    Bool.false_eq_true]

def pairedRangeTest : EnumerationTest :=
  enumerationAnd
    (.conjunction (fun i=>enumerationExists (fun j=>equalRowsTest (2*i) (2*j+1))))
    (.conjunction (fun j=>enumerationExists (fun i=>equalRowsTest (2*i) (2*j+1))))

theorem pairedRangeTest_read (x : ValueList) :
    pairedRangeTest.eval x↔range (fun i=>x (2*i))=range (fun j=>x (2*j+1)) := by
  rw [pairedRangeTest,enumerationAnd_read]
  change ((∀ i,(enumerationExists (fun j=>equalRowsTest (2*i) (2*j+1))).eval x) ∧
    (∀ j,(enumerationExists (fun i=>equalRowsTest (2*i) (2*j+1))).eval x))↔_
  simp_rw [enumerationExists_read,equalRowsTest_read]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply le_antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩:=h₁ i
      exact ⟨j,hj.symm⟩
    · rintro _ ⟨j,rfl⟩
      exact h₂ j
  · intro h
    refine ⟨fun i=>?_,fun j=>?_⟩
    · have e : x (2*i)∈range (fun j=>x (2*j+1)) := by rw [←h]; exact mem_range_self i
      obtain ⟨j,hj⟩:=e
      exact ⟨j,hj.symm⟩
    · have e : x (2*j+1)∈range (fun i=>x (2*i)) := by rw [h]; exact mem_range_self j
      exact e

theorem pairedRangeTest_covers (P : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C)
    (coherent : enumerationBooleanValue (pairedName P V W) pairedRangeTest=⊤) :
    P.Covers (totalRoster V) (totalRoster W) := by
  rw [pairedRangeTest,enumerationAnd_value] at coherent
  intro i
  change P.left ⊤ ≤ ⨆ j,P.right ⊤⊓P.sameWord (totalRoster V) (totalRoster W) i j
  simp only [map_top,top_inf_eq]
  have h :
      (⊤ : D)≤⨅ n,enumerationBooleanValue (pairedName P V W)
        (enumerationExists fun j=>equalRowsTest (2*n) (2*j+1)) := by
    rw [←coherent]
    exact inf_le_left
  have k := h.trans (iInf_le _ i)
  simp only [enumerationExists_value,equalRowsTest_value,pairedName_even,pairedName_odd] at k
  exact k

end
end InvariantsUniversality.HomogeneousHost
