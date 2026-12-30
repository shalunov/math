import IU13BMountNearDuoSheetReaderRequest
import IU13BMountNearDuoSheetReaderRoot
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
open IU16410.ZFCModel.Bank13B2 RankSets
variable {r₂ : Loom.GStarRound M}

def LowRoot (e₁ : Equipped a₁ Tree Subtype High Cap) (f : M.obj) (r₂ : Loom.GStarRound M) :=
  r₂.k = M.empty → r₂.s = M.empty ∧ r₂.t = M.empty ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) M.empty M.empty r₂.u (M.app f νL)

theorem low_root (m : AtCut e₁ d u R Z P f) (stock : Resources p₀ I₀ E₀ Z)
    (now : ImageTurn p₀ I₀ E₀ f y r₂) : LowRoot e₁ f r₂ := by
  intro empty
  obtain ⟨_,_,tm,ut,_,_,_,sm,_,node,_,alt⟩ := now.legal
  have ur := (alt.resolve_right (fun no => no.1 empty)).2
  have nil {a D : M.obj} (graph : M.Map a r₂.k D) : a = M.empty := by
    apply M.laws.ext
    intro z
    constructor
    · intro za
      obtain ⟨i,ik,_⟩ := graph.1 _ za
      exact (M.laws.empty_spec _ (empty ▸ ik)).elim
    exact fun e => (M.laws.empty_spec _ e).elim
  have o := stock.data
  have law := lift_rootLaw m.arrow m.source m.target o.d0 o.d2 stock.rz stock.sz stock.lz
    m.pay o.d8 stock.tree stock.low (root_source e₁)
  obtain ⟨omega,fix⟩ := actual_selected_omega_fixed m.arrow m.source m.target o.d2
  rw [omega,fix _ M.laws.infinity.1.1] at law
  have pm := image_map m.arrow m.source m.target m.types stock.power m.pay e₁.pm
  obtain ⟨_,_,a,_,c,_,B,bx,_,_,paid,hit⟩ :=
    identified m.target (m.arrow.1.2 _ m.pay).1 (m.arrow.1.2 _ o.d11).1 pm ut node
  exact ⟨nil sm,nil tm,law _ ur B bx paid c hit⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
