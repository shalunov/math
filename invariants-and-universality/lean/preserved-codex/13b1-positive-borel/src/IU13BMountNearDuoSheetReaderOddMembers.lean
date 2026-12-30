import IU13BMountNearDuoSheetReaderHullApplied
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

def AtOdd (M : ZFCModel.{0}) (L J I W T p : M.obj) :=
  ∀ i f, M.mem i I → StageArrow M J M.empty i f →
    ∃ s t u, M.app W i = M.ordered (M.ordered s t) u ∧
      M.sub s (M.app f p) ∧ Current.At M (M.app f T) s t u ∧
      M.mem (M.app W i) (M.app L i)

theorem row_in (tree : OriginalTreeDiagram M L O J F) (at0 : M.mem T (M.app L M.empty))
    (iw : M.mem i M.omega) (idx : M.atPair O M.empty i) (ff : StageArrow M J M.empty i f)
    (h : Current.At M (M.app f T) s t u) :
    M.mem (M.ordered (M.ordered s t) u) (M.app L i) :=
  tree.ranks _ iw _ ((tree.admissible _ _ _ M.laws.infinity.1.1 iw (.inr idx) ff).1.2 _ at0).1 _ h

theorem row_parts (tr : M.isTrans X) (e : w = M.ordered (M.ordered s t) u) (h : M.mem w X) :
    M.mem s X ∧ M.mem t X ∧ M.mem u X := by
  subst w
  obtain ⟨a,b⟩ := ordered_parts tr h
  obtain ⟨c,d⟩ := ordered_parts tr a
  exact ⟨c,d,b⟩

theorem original_row (tree : OriginalTreeDiagram M L O J F)
    (rows : Current.OddRows M L O J I W G T p) (iw : M.mem i M.omega) (ii : M.mem i I) :
    M.mem (M.app W i) (M.app L i) := by
  have idx := rows.index _ ii
  obtain ⟨_,h⟩ := tree.arrow _ _ M.laws.infinity.1.1 iw (.inr idx)
  obtain ⟨_,_,_,e,_,a⟩ := rows.node _ _ ii h
  rw [e]
  exact row_in tree rows.tree iw idx h a
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
