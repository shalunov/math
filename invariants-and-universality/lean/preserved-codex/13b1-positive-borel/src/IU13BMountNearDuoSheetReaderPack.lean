import IU13BMountNearDuoSheetReaderSource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
def pack (p₀ : Policy e₁ Clock νH) (I₀ E₀ Z : M.obj) :=
  M.ordered M.empty (M.ordered M.one (M.ordered M.omega (M.ordered M.two (M.ordered e₁.atoms.types (M.ordered e₁.atoms.arity (M.ordered e₁.atoms.domain (M.ordered e₁.atoms.elastic (M.ordered e₁.atoms.root (M.ordered e₁.atoms.exceeds (M.ordered e₁.payload (M.ordered a₁.marks (M.ordered p₀.book.Length (M.ordered p₀.book.Prev (M.ordered p₀.book.Lens (M.ordered p₀.book.Words (M.ordered p₀.book.Subtypes (M.ordered p₀.book.Inputs (M.ordered p₀.book.H (M.ordered I₀ (M.ordered E₀ (M.ordered p₀.first (M.ordered p₀.score (Z)))))))))))))))))))))))

structure Data (p₀ : Policy e₁ Clock νH) (I₀ E₀ U : M.obj) : Prop where
  d0 : M.mem M.empty U
  d1 : M.mem M.one U
  d2 : M.mem M.omega U
  d3 : M.mem M.two U
  d4 : M.mem e₁.atoms.types U
  d5 : M.mem e₁.atoms.arity U
  d6 : M.mem e₁.atoms.domain U
  d7 : M.mem e₁.atoms.elastic U
  d8 : M.mem e₁.atoms.root U
  d9 : M.mem e₁.atoms.exceeds U
  d10 : M.mem e₁.payload U
  d11 : M.mem a₁.marks U
  d12 : M.mem p₀.book.Length U
  d13 : M.mem p₀.book.Prev U
  d14 : M.mem p₀.book.Lens U
  d15 : M.mem p₀.book.Words U
  d16 : M.mem p₀.book.Subtypes U
  d17 : M.mem p₀.book.Inputs U
  d18 : M.mem p₀.book.H U
  d19 : M.mem I₀ U
  d20 : M.mem E₀ U
  d21 : M.mem p₀.first U
  d22 : M.mem p₀.score U

theorem packed (tr : M.isTrans U) (m : M.mem (pack p₀ I₀ E₀ Z) U) :
    Data p₀ I₀ E₀ U ∧ M.mem Z U := by
  obtain ⟨d0,m⟩ := ordered_parts tr m
  obtain ⟨d1,m⟩ := ordered_parts tr m
  obtain ⟨d2,m⟩ := ordered_parts tr m
  obtain ⟨d3,m⟩ := ordered_parts tr m
  obtain ⟨d4,m⟩ := ordered_parts tr m
  obtain ⟨d5,m⟩ := ordered_parts tr m
  obtain ⟨d6,m⟩ := ordered_parts tr m
  obtain ⟨d7,m⟩ := ordered_parts tr m
  obtain ⟨d8,m⟩ := ordered_parts tr m
  obtain ⟨d9,m⟩ := ordered_parts tr m
  obtain ⟨d10,m⟩ := ordered_parts tr m
  obtain ⟨d11,m⟩ := ordered_parts tr m
  obtain ⟨d12,m⟩ := ordered_parts tr m
  obtain ⟨d13,m⟩ := ordered_parts tr m
  obtain ⟨d14,m⟩ := ordered_parts tr m
  obtain ⟨d15,m⟩ := ordered_parts tr m
  obtain ⟨d16,m⟩ := ordered_parts tr m
  obtain ⟨d17,m⟩ := ordered_parts tr m
  obtain ⟨d18,m⟩ := ordered_parts tr m
  obtain ⟨d19,m⟩ := ordered_parts tr m
  obtain ⟨d20,m⟩ := ordered_parts tr m
  obtain ⟨d21,m⟩ := ordered_parts tr m
  obtain ⟨d22,m⟩ := ordered_parts tr m
  exact ⟨⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22⟩,m⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
