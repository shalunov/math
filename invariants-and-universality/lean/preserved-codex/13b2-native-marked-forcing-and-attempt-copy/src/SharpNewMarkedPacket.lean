import SharpConstructibleFormula
import SharpActualNameBridge
import ShuttleMarked
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

def sharpForcingPacket (M : Presentation O) (markName parserName ordName : V.obj) : V.obj :=
  V.ordered (V.ordered M.carrier M.edges) (V.ordered (V.ordered markName parserName) ordName)

/-- Genuine all-set name coverage and one ground bounded ordinal tape
for the actual forcing, both correlated named objects defining the
new marked class, and its exact bound name. Ground reselected type
invariance then passes through the original forcing theorem to the
actual new marked constructible class. -/
theorem sharp_pack_new_mark (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) :
    ∃ τ ρ ξ α X R β f B T h : V.obj,
      g.name τ = A ∧ g.name ξ = γ ∧
      Marked V α X R β f B T h (sharpForcingPacket M τ ρ ξ) ∧
      ∀ x y (s : Nat → V.obj),
        (∀ p, V.mem p M.carrier →
          typeOver V (nameEnvironment M p x (push ρ (push τ (push ξ s))))
            (nameEnvironment M p y (push ρ (push τ (push ξ s))))) →
        ∀ φ : Formula,
          sharpClassSat (extension M g).mem
            (sharpLiteralConstructible (extension M g) A)
            (push (filterObj M g) (push ((checkInclusion M g).j x)
              (g.name ∘ push ρ (push τ (push ξ s))))) φ ↔
          sharpClassSat (extension M g).mem
            (sharpLiteralConstructible (extension M g) A)
            (push (filterObj M g) (push ((checkInclusion M g).j y)
              (g.name ∘ push ρ (push τ (push ξ s))))) φ := by
  let E := extension M g
  obtain ⟨p,d,repr⟩ := sharp_constructible_class_formula E A
  obtain ⟨τ,τA⟩ := Quotient.exists_rep A
  obtain ⟨ρ,ρP⟩ := Quotient.exists_rep p
  obtain ⟨ξ,ξg⟩ := Quotient.exists_rep γ
  change g.name τ = A at τA
  change g.name ρ = p at ρP
  change g.name ξ = γ at ξg
  obtain ⟨α,X,R,β,f,B,T,h,code⟩ := encode_root V (sharpForcingPacket M τ ρ ξ)
  refine ⟨τ,ρ,ξ,α,X,R,β,f,B,T,h,τA,ξg,code,?_⟩
  intro x y s inv φ
  have e := sharp_actual_name_relative_type M g d φ x y ρ (push τ (push ξ s)) inv
  dsimp only at e
  have cp : (fun i => d.holds E.mem (push i (fun _ => g.name ρ))) =
      sharpLiteralConstructible E A := by
    rw [ρP]
    exact funext fun x => propext (repr x)
  change sharpClassSat E.mem (sharpLiteralConstructible E A) _ _ ↔
      sharpClassSat E.mem (sharpLiteralConstructible E A) _ _
  rw [← cp]
  exact e

end IU13B2.Dyadic.InternalTree.Loom
