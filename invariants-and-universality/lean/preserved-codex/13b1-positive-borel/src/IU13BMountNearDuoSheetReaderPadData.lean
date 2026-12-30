import IU13BMountNearDuoSheetReaderPadHit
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

def roomData (e₁ : Equipped a₁ Tree Subtype High Cap) (Γ νH Catalog Table U : M.obj) :=
  provisions e₁ Catalog
    (M.ordered νH (M.ordered (triple M νL) (extra M νH Table (M.ordered Γ U))))

structure PadData (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Γ νH Catalog Table Z : M.obj) : Prop where
  cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
    (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g)
  tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g)
  gx : M.mem Γ Z
  prov : ∃ U, M.mem (roomData e₁ Γ νH Catalog Table U) Z

variable (data : PadData e₁ Γ νH Catalog Table Z)
include data

theorem PadData.unpack (tr : M.isTrans Z) :
    M.mem (M.succ νH) Z ∧ M.mem Table Z ∧ M.mem Catalog Z ∧ M.mem (triple M νL) Z := by
  obtain ⟨_,h⟩ := data.prov
  obtain ⟨a,b⟩ := ordered_parts tr h
  obtain ⟨tu,ex⟩ := ordered_parts tr (ordered_parts tr a).2
  obtain ⟨hh,rest⟩ := ordered_parts tr ex
  exact ⟨hh,(ordered_parts tr rest).1,(ordered_parts tr b).1,tu⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
