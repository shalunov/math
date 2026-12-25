import BGroupBorel
import BAlgebraBorel
import BHDescriptions

/-!
Invariants and Universality, Theorem 15.10.2, with the statements it imports
from 15.9.1 and the Algebras paragraph. Throughout c = n + 1. The cardinal
q bounds the size of the family. The flag true requires internal hosts.
The flag false allows all hosts of the underlying signature.
-/
namespace IU15102
universe u
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel

section Groups
open InvariantsUniversality.Deletion (centralLayer)
open InvariantsUniversality.Deletion.EquationalGroups (Law Models)
open InvariantsUniversality.Deletion.EquationalGroups.Blocks
  (Budget BorelHost exact_numerical least_number exact_Borel)

theorem group_numerical {T : Set Law} {n : ℕ} (hn : 1 ≤ n)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥)
    {μ δ a b : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a)
    (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b) (internal : Bool) :
    (∀ q, Budget T n μ a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u} ≤ q) ∧
    sInf {q | Budget T n μ a b q internal} = ArrayNumber (n+1) a b Bitslot.{u} :=
  ⟨fun _ => exact_numerical hn hμ hm hd ha hb hp hBound hExact internal,
    least_number hn hμ hm hd ha hb hp hBound hExact internal⟩

theorem group_borel {T : Set Law} {n : ℕ} (hn : 1 ≤ n)
    (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥) :
    (Kunen ℝ ↔ BorelHost T n true) ∧ (Kunen ℝ ↔ BorelHost T n false) :=
  exact_Borel hn hBound hExact

end Groups

open Blocks (Term Exact Budget BorelHost exact_numerical least_number exact_Borel)

theorem lie_numerical {k : Type u} [Field k] {T : Set (Term k × Term k)} {n : ℕ}
    (hn : 1 ≤ n) (he : Exact true T n)
    {μ δ a b : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a)
    (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b) (hk : #k ≤ a) (internal : Bool) :
    (∀ q, Budget true T n μ a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u} ≤ q) ∧
    sInf {q | Budget true T n μ a b q internal} = ArrayNumber (n+1) a b Bitslot.{u} :=
  ⟨fun _ => exact_numerical hn he hμ hm hd ha hb hp hk internal,
    least_number hn he hμ hm hd ha hb hp hk internal⟩

theorem lie_borel {k : Type} [Field k] [Countable k] {T : Set (Term k × Term k)} {n : ℕ}
    (hn : 1 ≤ n) (he : Exact true T n) :
    (Kunen ℝ ↔ BorelHost true T n true) ∧ (Kunen ℝ ↔ BorelHost true T n false) :=
  exact_Borel hn he

theorem associative_numerical {k : Type u} [Field k] {T : Set (Term k × Term k)} {n : ℕ}
    (hn : 1 ≤ n) (he : Exact false T n)
    {μ δ a b : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a)
    (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b) (hk : #k ≤ a) (internal : Bool) :
    (∀ q, Budget false T n μ a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u} ≤ q) ∧
    sInf {q | Budget false T n μ a b q internal} = ArrayNumber (n+1) a b Bitslot.{u} :=
  ⟨fun _ => exact_numerical hn he hμ hm hd ha hb hp hk internal,
    least_number hn he hμ hm hd ha hb hp hk internal⟩

theorem associative_borel {k : Type} [Field k] [Countable k] {T : Set (Term k × Term k)} {n : ℕ}
    (hn : 1 ≤ n) (he : Exact false T n) :
    (Kunen ℝ ↔ BorelHost false T n true) ∧ (Kunen ℝ ↔ BorelHost false T n false) :=
  exact_Borel hn he

end IU15102
