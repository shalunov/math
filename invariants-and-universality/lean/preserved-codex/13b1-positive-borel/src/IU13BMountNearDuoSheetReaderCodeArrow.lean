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
def relative_mapParts (M : ZFCModel.{0}) (C B Y j d ρ L l r : M.obj) :=
  (M.mem d ρ) ∧
  (Elementary M C Y j) ∧
  (M.isTrans Y) ∧
  (∀ i, M.mem i d → M.app j i = i) ∧
  (M.sub ρ (M.app j d)) ∧
  (HasLists M Y ρ) ∧
  (Derived.OnDigits M d ρ j l r) ∧
  (M.isTrans L) ∧
  (M.sub ρ L) ∧
  (Derived.Spans M d ρ j B L)

theorem code_relative_map (ok : DefaultEmpty M) (C B Y j d ρ L l r : Nat) :
    CodeWith M (fun q => RelativeMap M (q C) (q B) (q Y) (q j) (q d) (q ρ) (q L) (q l) (q r)) := by
  have test : CodeWith M (fun q => relative_mapParts M (q C) (q B) (q Y) (q j) (q d) (q ρ) (q L) (q l) (q r)) := by
    unfold relative_mapParts HasLists Derived.OnDigits Derived.Spans
    apply CodeWith.both
    · playcode ok
    apply CodeWith.both (code_elementary ok C Y j)
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ => ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩,fun c => ⟨c.above,c.elem,c.trans,c.fixed,c.jump,c.lists,c.digits,c.closure,c.region,c.spans⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

