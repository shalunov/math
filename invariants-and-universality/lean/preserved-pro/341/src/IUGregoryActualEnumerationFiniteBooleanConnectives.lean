import IUGregoryActualEnumerationBooleanCore
import Mathlib.Tactic.Tauto

universe u

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

def enumerationExists (cs : ℕ→EnumerationTest) : EnumerationTest :=
  .neg (.conjunction (fun k=>.neg (cs k)))

def enumerationAnd (c d : EnumerationTest) : EnumerationTest :=
  .conjunction (fun n=>if n=0 then c else d)

theorem enumerationExists_read (cs : ℕ→EnumerationTest) (x : ValueList) :
    (enumerationExists cs).eval x↔∃ k,(cs k).eval x := by
  simp [enumerationExists,EnumerationTest.eval]

theorem enumerationAnd_read (c d : EnumerationTest) (x : ValueList) :
    (enumerationAnd c d).eval x↔c.eval x ∧ d.eval x := by
  change (∀ n : ℕ,(if n=0 then c else d).eval x)↔_
  constructor
  · intro h
    exact ⟨by simpa using h 0,by simpa using h 1⟩
  · rintro ⟨hc,hd⟩ n
    by_cases h : n=0 <;> simp [h,hc,hd]

theorem enumerationExists_value (V : ℕ→ℕ→B) (cs : ℕ→EnumerationTest) :
    enumerationBooleanValue V (enumerationExists cs)=⨆ k,enumerationBooleanValue V (cs k) := by
  simp only [enumerationExists,enumerationBooleanValue,compl_iInf,compl_compl]

theorem enumerationAnd_value (V : ℕ→ℕ→B) (c d : EnumerationTest) :
    enumerationBooleanValue V (enumerationAnd c d)=
      enumerationBooleanValue V c⊓enumerationBooleanValue V d := by
  change (⨅ n : ℕ,enumerationBooleanValue V (if n=0 then c else d))=_
  apply le_antisymm
  · apply le_inf
    · have h₀ := iInf_le (fun n : ℕ=>enumerationBooleanValue V (if n=0 then c else d)) 0
      exact h₀
    · have h₁ := iInf_le (fun n : ℕ=>enumerationBooleanValue V (if n=0 then c else d)) 1
      exact h₁
  · apply le_iInf
    intro n
    by_cases h : n=0 <;> simp [h]

def enumerationOr (c d : EnumerationTest) : EnumerationTest :=
  .neg (enumerationAnd (.neg c) (.neg d))

theorem enumerationOr_read (c d : EnumerationTest) (x : ValueList) :
    (enumerationOr c d).eval x↔c.eval x∨d.eval x := by
  simp only [enumerationOr,EnumerationTest.eval,enumerationAnd_read]
  tauto

theorem enumerationOr_value (V : ℕ→ℕ→B) (c d : EnumerationTest) :
    enumerationBooleanValue V (enumerationOr c d)=
      enumerationBooleanValue V c⊔enumerationBooleanValue V d := by
  simp only [enumerationOr,enumerationBooleanValue,enumerationAnd_value,compl_inf,compl_compl]

end
end InvariantsUniversality.HomogeneousHost
