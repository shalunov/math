import DecoderJump1645
import Readback1645
import Simultaneous1645
import Sequence1645

/-! §16.4.5, uni:jump. The printed alternatives are the two intervals
of λ for the one forcing Add(ω,κ). Families of countably many finite
tables are recorded separately. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {κ a μ : Cardinal.{u}}

abbrev tensorProblem (n : ℕ) (a κ : Cardinal.{u}) :=
  tensors (CohenBA κ) (axes.{u} n) a κ

abbrev groupProblem (a κ : Cardinal.{u}) (L : Law) (internal : Bool) :=
  groups (CohenBA κ) a κ L internal

structure DecoderResult (κ : Cardinal.{u}) : Prop where
  arithmetic : Arithmetic κ
  forcing : CohenFacts κ
  sequences : SequenceCoding (CohenBA κ) κ ∧ ReverseSequenceCoding (CohenBA κ) κ
  code : ∀ (p : CohenBA κ) (x y : Val (CohenBA κ) κ),
    p ≤ x.agree y ↔ ∀ n, p ⊓ cohenCode x n = p ⊓ cohenCode y n
  small : ∀ a, ℵ₀ ≤ a → a ≤ κ → a ≤ ℵ₁ → ∀ n, Decoders a κ n 1
  large : ∀ a, ℵ_ 2 ≤ a → a ≤ κ → ∀ n, Decoders a κ n (Order.succ κ)
  joint : ∀ a, ℵ₀ ≤ a → a ≤ κ → ∀ n (J : Type u) [Nonempty J] [Countable J],
    Simultaneous (CohenBA κ) κ a n J

theorem decoderSpectrum (h : GCH.{u}) (hk : κ = host) : DecoderResult κ := by
  have ar := arithmetic h hk
  have c := cohenFacts ar.infinite ar.countable
  refine ⟨ar,c,⟨sequenceCoding ar.infinite c.transfer.count ar.countable,
    sequenceReverse _ _⟩,cohenCode_iff,?_,?_,?_⟩
  · intro a ha hak hsmall n
    exact spectrum_small (κ := κ) hsmall ▸ decoderJump ar c n ha hak
  · intro a ha hak n
    exact spectrum_large (κ := κ) ha ▸ decoderJump ar c n ((aleph0_le_aleph _).trans ha) hak
  · exact fun _ ha hak n J _ _ => simultaneous ar c.transfer n ha hak J

structure AtValue (a κ μ : Cardinal.{u}) : Prop where
  tables : ∀ n, Decoders a κ n μ
  integral : ∀ n, (tensorProblem n a κ).Exact μ
  group : ∀ (L : Law) (internal : Bool), (groupProblem a κ L internal).Exact μ

structure Jump (κ : Cardinal.{u}) : Prop extends DecoderResult κ where
  smallAll : ∀ a, ℵ₀ ≤ a → a ≤ κ → a ≤ ℵ₁ → AtValue a κ 1
  largeAll : ∀ a, ℵ_ 2 ≤ a → a ≤ κ → AtValue a κ (Order.succ κ)

structure AlgebraConstructions (B : Type u) [CompleteBooleanAlgebra B]
    (a κ : Cardinal.{u}) : Prop where
  tensorHost : a ≤ ℵ₁ → SequenceCoding B κ → ∀ n,
    (weak B (axes.{u} n) a κ).Coding (tensors B (axes.{u} n) a κ)
  groupHost : a ≤ ℵ₁ → SequenceCoding B κ → ∀ L,
    (weak B (axes.{u} 0) a κ).Coding (groups B a κ L true)
  tensorGuest : ℵ_ 2 ≤ a → ∀ n, TensorTests B (axes.{u} n) a
  groupGuest : ℵ_ 2 ≤ a → ∀ L, GroupTests B a L

def AlgebraProducer (κ : Cardinal.{u}) : Prop :=
  ∀ a : Cardinal.{u}, ℵ₀ ≤ a → a ≤ κ → AlgebraConstructions (CohenBA κ) a κ

end IU1645
end
#print axioms IU1645.decoderSpectrum
