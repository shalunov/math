import Preliminary
import FaceTransport
import PrimeGuest
import BanachGuest
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# §17.9.5. One guest omitted by the whole list

Theorems here are conditional on the indicated §17.9.4 input in the
extension. The joint construction chooses all bits once, before choosing
a prime or a real exponent. Each existential quantifier over a guest
precedes the universal quantifier over hosts.
-/
noncomputable section
namespace IU179
universe u
open Cardinal TopologicalSpace
open scoped Ordinal

variable {κ θ : Cardinal.{u}} {I : Type u} (H : I → Type u)
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- In the first conjunct, exact exponent two and commutativity give the
Boolean group. In the other two conjuncts the guest may depend on q or p. -/
def OneGuest (θ : Cardinal.{u}) : Prop :=
  PrimeGuest H θ 2 ∧
  (∀ q : ℕ, q.Prime → PrimeGuest H θ q) ∧
  ∀ p : ℝ, 2 < p → BanachGuest H θ p

variable [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

theorem oneGuestOfMissingFaces (hκ : ℵ₀ ≤ κ) (hω : κ ^ ℵ₀ = κ)
    (hθ : ℵ₀ ≤ θ) (missing : MissingFaces κ θ) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H θ := by
  obtain ⟨T,hT,hne,h⟩ := hostTables H hκ hω hθ missing hI hW hH
  have prime (q : ℕ) (hq : q.Prime) : PrimeGuest H θ q :=
    primeGuestOfTables H hθ T hT hne q hq (h (by norm_num : (2:ℝ) < 4))
  exact ⟨prime 2 Nat.prime_two, prime, fun p hp => banachGuestOfTables H hθ T hT p hp (h hp)⟩

/-- Sufficient lower bound in the language of the nominal face system. -/
theorem oneGuestOmitted (hc : κ = 𝔠) (hθ : ℵ₀ ≤ θ)
    (faces : FaceLower κ θ) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H θ := by
  subst κ
  exact oneGuestOfMissingFaces H aleph0_le_continuum continuum_power_aleph0 hθ
    (faces.missing rfl) hI hW hH

/-- Direct input from the exact system invariant of §16.3.1 on the §17.9.4 faces. -/
theorem oneGuestOfSystemNumbers (hc : κ = 𝔠) (hθ : ℵ₀ ≤ θ)
    (faces : SystemNumbers κ θ) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H θ :=
  oneGuestOmitted H hc hθ faces.lower hI hW hH

/-- Specialization to the cardinals of the GCH/Cohen extension in
Corollary uni:jump. The continuum and face-number facts are inputs. -/
theorem oneGuestJump (hc : (ℵ_ (ω_ 1) : Cardinal.{u}) = 𝔠)
    (faces : FaceNumbers.{u} (ℵ_ (ω_ 1)) (ℵ_ ω)) (hI : #I < 2 ^ (ℵ_ (ω_ 1)))
    (hW : ∀ i, WeightAtMost (H i) (ℵ_ (ω_ 1)))
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H (ℵ_ ω) :=
  oneGuestOmitted H hc (aleph0_le_aleph _) faces.lower hI hW hH

/-- In the general extension Θ is the old set of size beth_ω(μ), with its
current cardinality. No assertion that the old cardinal is preserved is used.
The implication works for every infinite Θ, including |Θ| < κ. -/
theorem oneGuestTransfer (Θ : Type u) [Infinite Θ] (hc : κ = 𝔠)
    (faces : FaceNumbers κ (#Θ)) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H (#Θ) :=
  oneGuestOmitted H hc (aleph0_le_mk Θ) faces.lower hI hW hH

end IU179

#print axioms IU179.oneGuestOfMissingFaces
#print axioms IU179.oneGuestOmitted
#print axioms IU179.oneGuestOfSystemNumbers
#print axioms IU179.oneGuestJump
#print axioms IU179.oneGuestTransfer
