import IU13BMountNearDuoSheetReaderChosenMap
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
def slice_tableParts (M : ZFCModel.{0}) (X P j D A E : M.obj) :=
  (∃ I J, PowAt M X D I ∧ PowAt M P A J ∧ M.Map E I J) ∧
  (∀ S, M.mem S X → M.sub S D → ∀ i,
    M.mem i (M.app E S) ↔ M.mem i A ∧ M.mem i (M.app j S))

theorem code_slice_table (ok : DefaultEmpty M) (X P j D A E : Nat) :
    CodeWith M (fun q => SliceTable M (q X) (q P) (q j) (q D) (q A) (q E)) := by
  have test : CodeWith M (fun q => slice_tableParts M (q X) (q P) (q j) (q D) (q A) (q E)) := by
    unfold slice_tableParts PowAt
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1⟩ => ⟨h0,h1⟩,fun c => ⟨c.table,c.read⟩⟩

def layer_readParts (M : ZFCModel.{0}) (X j ρ K : M.obj) :=
  (∀ n, M.mem n M.omega → ∀ S, M.mem S X → ∃ B, M.atPair K (M.ordered n S) B) ∧
  (∀ n, M.mem n M.omega → ∀ S B, M.atPair K (M.ordered n S) B →
    M.mem S X ∧ ∀ t, M.mem t B ↔ M.Map t n ρ ∧ M.mem t (M.app j S))

theorem code_layer_read (ok : DefaultEmpty M) (X j ρ K : Nat) :
    CodeWith M (fun q => LayerRead M (q X) (q j) (q ρ) (q K)) := by
  have test : CodeWith M (fun q => layer_readParts M (q X) (q j) (q ρ) (q K)) := by
    unfold layer_readParts 
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1⟩ => ⟨h0,h1⟩,fun c => ⟨c.pick,c.read⟩⟩

def constantsParts (M : ZFCModel.{0}) (Q κ G a P i : M.obj) :=
  (M.Map i Q P) ∧
  (∀ x, M.mem x Q → FixedImage M Q κ G a x (M.app i x))

theorem code_constants (ok : DefaultEmpty M) (Q κ G a P i : Nat) :
    CodeWith M (fun q => Constants M (q Q) (q κ) (q G) (q a) (q P) (q i)) := by
  have test : CodeWith M (fun q => constantsParts M (q Q) (q κ) (q G) (q a) (q P) (q i)) := by
    unfold constantsParts FixedImage
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1⟩ => ⟨h0,h1⟩,fun c => ⟨c.map,c.values⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

