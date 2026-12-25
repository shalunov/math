import IUGregoryActualBooleanRosterReads
import IUGregoryActualEnumerationFiniteBooleanConnectives

universe u

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

def totalRoster (V : ℕ→ℕ→B) : BooleanRoster B ℕ :=
  ⟨fun _=>⊤,V⟩

theorem totalRoster_readRange (V : ℕ→ℕ→B) (R : BooleanRead B) :
    (totalRoster V).readRange R=range (booleanReadEnumeration R V) := by
  ext r
  exact ⟨fun ⟨i,_,h⟩=>⟨i,h⟩,fun ⟨i,h⟩=>⟨i,R.one,h⟩⟩
def groundRowTest (i : ℕ) (r : Cantor) : EnumerationTest :=
  .conjunction (fun k=>.atom i k (r k))

theorem groundRowTest_read (i : ℕ) (r : Cantor) (x : ValueList) :
    (groundRowTest i r).eval x↔x i=r := by
  simp only [groundRowTest,EnumerationTest.eval,funext_iff]

theorem groundRowTest_value (V : ℕ→ℕ→B) (i : ℕ) (r : Cantor) :
    enumerationBooleanValue V (groundRowTest i r)=(totalRoster V).word i r := rfl

def groundRangeTest (g : ValueList) : EnumerationTest :=
  enumerationAnd
    (.conjunction (fun i=>enumerationExists (fun j=>groundRowTest i (g j))))
    (.conjunction (fun j=>enumerationExists (fun i=>groundRowTest i (g j))))

theorem groundRangeTest_read (g x : ValueList) :
    (groundRangeTest g).eval x↔range x=range g := by
  rw [groundRangeTest,enumerationAnd_read]
  change ((∀ i,(enumerationExists (fun j=>groundRowTest i (g j))).eval x) ∧
    (∀ j,(enumerationExists (fun i=>groundRowTest i (g j))).eval x))↔_
  simp_rw [enumerationExists_read,groundRowTest_read]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply le_antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩:=h₁ i
      exact ⟨j,hj.symm⟩
    · rintro _ ⟨j,rfl⟩
      exact h₂ j
  · intro h
    exact ⟨fun i=>by
      have e : x i∈range g := h ▸ mem_range_self i
      obtain ⟨j,hj⟩:=e
      exact ⟨j,hj.symm⟩,
      fun j=>show g j∈range x from h.symm ▸ mem_range_self j⟩

/-- Isomorphism-invariant equality of the raw enumerated real sets,
computed with the original ground enumeration. -/
theorem groundRangeTest_value_top (V : ℕ→ℕ→B) (g : ValueList)
    (hF : ∀ i,(⊤ : B)≤⨆ r : (totalRoster V).possible,(totalRoster V).word i r.val)
    (hA : ∀ r∈(totalRoster V).possible,(totalRoster V).hasWord r=⊤)
    (hG : range g=(totalRoster V).possible) :
    enumerationBooleanValue V (groundRangeTest g)=⊤ := by
  rw [groundRangeTest,enumerationAnd_value]
  change ((⨅ i,enumerationBooleanValue V (enumerationExists (fun j=>groundRowTest i (g j)))) ⊓
    (⨅ j,enumerationBooleanValue V (enumerationExists (fun i=>groundRowTest i (g j)))))=⊤
  simp_rw [enumerationExists_value,groundRowTest_value]
  apply top_unique
  apply le_inf
  · apply le_iInf
    intro i
    apply (hF i).trans
    apply iSup_le
    intro r
    have hr : r.val∈range g := hG.symm ▸ r.2
    obtain ⟨j,hj⟩:=hr
    rw [←hj]
    exact le_iSup (fun j : ℕ=>(totalRoster V).word i (g j)) j
  · apply le_iInf
    intro j
    have h := hA (g j) (hG ▸ mem_range_self j)
    change (⨆ i,(⊤ : B)⊓(totalRoster V).word i (g j))=⊤ at h
    have he : (⨆ i,(totalRoster V).word i (g j))=(⊤ : B) := by simpa only [top_inf_eq] using h
    exact he.ge


end
end InvariantsUniversality.HomogeneousHost
