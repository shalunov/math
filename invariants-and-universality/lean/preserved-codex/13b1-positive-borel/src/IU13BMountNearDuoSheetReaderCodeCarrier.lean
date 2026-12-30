import IU13BMountNearDuoSheetReaderResponsePool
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
open IU13B2.Dyadic.InternalTree.SyntaxAll
def carrierParts (M : ZFCModel.{0}) (Q κ Λ E F T R P G : M.obj) :=
  (Terms M Q κ Λ E T) ∧
  (M.Rel T T R (fun p q => ShortExtenderRead M F p q false)) ∧
  (InternallyWellFounded M T R) ∧
  (CollapseCode M T R T P G) ∧
  (M.Onto G T P)

theorem code_carrier (ok : DefaultEmpty M) (Q κ Λ E F T R P G : Nat) :
    CodeWith M (fun q => Carrier M (q Q) (q κ) (q Λ) (q E) (q F) (q T) (q R) (q P) (q G)) := by
  have test : CodeWith M (fun q => carrierParts M (q Q) (q κ) (q Λ) (q E) (q F) (q T) (q R) (q P) (q G)) := by
    unfold carrierParts 
    simp only [Terms,ShortRepresentative,PartialFunctionOn,LevyGraph,ZFCModel.Rel,ShortExtenderRead,
      ShortBinaryTest,testAt,Bool.false_eq_true,ite_false,InternallyWellFounded,CollapseCode,Sets.Onto]
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4⟩ => ⟨h0,h1,h2,h3,h4⟩,fun c => ⟨c.terms,c.reads,c.founded,c.collapse,c.onto⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
