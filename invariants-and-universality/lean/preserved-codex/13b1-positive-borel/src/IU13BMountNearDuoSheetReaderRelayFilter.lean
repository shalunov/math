import IU13BMountNearDuoSheetReaderRelayRows
import IU13BMountNearDuoSheetReaderJoinCut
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
variable {r₂ : Loom.GStarRound M}

theorem relay_filter (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g) (ax : M.mem A X) (fx : M.mem p₀.filter Z)
    (power : M.mem (M.power a₁.codes) Z)
    (ux : M.mem r₂.u X) (mr : M.mem m (M.app W d))
    (law : ∀ v, M.mem v A → M.atPair (M.app f e₁.atoms.subtype) v r₂.u ∧
      (M.mem m (M.app (M.app f e₁.payload) v) → M.atPair (M.app f p₀.filter) v r₂.u))
    (hit : M.mem v (M.app g A)) (ent : Entered e₁ h ξ q v)
    (mb : M.mem m (M.app e₁.payload v)) :
    M.atPair (M.app h e₁.atoms.subtype) v (M.app g r₂.u) ∧
    M.atPair (M.app h p₀.filter) v (M.app g r₂.u) := by
  have el := m₀.arrow.1.2
  have sub := dispatch step m₀.target m₁.target ax (el _ m₀.subtype).1 ux
    (fun _ a => (law _ a).1) hit
  have mp := image_map m₀.arrow m₀.source m₀.target m₀.types power m₀.pay e₁.pm
  have mx := m₀.rank _ mr
  have ix := (el _ mx).1
  have stays := (comp _ mx).symm.trans (m₁.fixed _ mr)
  rw [m₀.fixed _ mr] at ix stays
  have wb := ent.2.2.2
  have bx := (ordered_parts m₁.target (m₁.target _ (m₁.arrow.1.2 _ m₁.pay).1 _ wb)).2
  rw [comp _ m₁.pay] at wb
  rw [comp _ fx,comp _ m₁.subtype]
  exact ⟨sub,pass_filter step m₀.target m₁.target ax (el _ m₀.pay).1 (el _ fx).1 ux ix
    (fun _ a => (law _ a).2) mp hit bx wb (by rwa [stays])⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
