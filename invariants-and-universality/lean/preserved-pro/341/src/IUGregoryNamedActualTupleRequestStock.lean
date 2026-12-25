import IUGregoryNamedAttachStock
import IUGregoryNamedFairTapeStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- One common lift supplies all finite-parameter requests. A move is
written at exact current slots; the fair schedule can request any
actual tuple whatsoever, since literal finite exposure is proved. -/
theorem Request.at_actual_tuple {n : ℕ} (Q : (Fin n→D)→State→Prop)
    (names : ∀ a, Request (fun A : State=>a∈range A.names))
    (ready : ∀ (A : State) (j : Fin n→Fin A.width), ∃ B : State, B.Refines A ∧ Q (A.names∘j) B)
    (t : Fin n→D) :
    Request (Q t) := by
  constructor
  intro A
  obtain ⟨A',hA,j,hj⟩ := expose_tuple (fun B a=>(names a).step B) A t
  obtain ⟨B,hB,h⟩ := ready A' j
  exact ⟨B,refines_trans hB hA,hj ▸ h⟩

/-- Even an empty requested tuple is executed after a genuine old
element is named. That one preliminary move makes every provisional
carrier nonempty, rather than assuming the source theory has already
been inspected for an infinitude sentence. -/
theorem Request.at_nonempty_tuple [Nonempty D] {n : ℕ} (Q : (Fin n→D)→State→Prop)
    (names : ∀ a, Request (fun A : State=>a∈range A.names))
    (ready : ∀ (A : State), 0<A.width → ∀ j : Fin n→Fin A.width,
      ∃ B : State, B.Refines A ∧ Q (A.names∘j) B)
    (t : Fin n→D) :
    Request (Q t) := by
  constructor
  intro A
  let a : D := Classical.choice inferInstance
  obtain ⟨A',hA',ha⟩ := (names a).step A
  obtain ⟨A'',hA'',j,hj⟩ := expose_tuple (fun S b=>(names b).step S) A' t
  obtain ⟨i,hi⟩ := named_mono hA'' ha
  have hPos : 0<A''.width := Nat.zero_lt_of_lt i.isLt
  obtain ⟨Z,hZ,h⟩ := ready A'' hPos j
  exact ⟨Z,refines_trans hZ (refines_trans hA'' hA'),hj ▸ h⟩

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.Request.at_actual_tuple
