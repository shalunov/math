import IU13BMountNearDuoSheetReaderRecover
import IU13BMountNearDuoSheetReaderImageTrims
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
theorem Returns.trim (path : Returns e₁ τ w R Z P f L) (names : ExactNames e₁)
    (stock : Supplies p₀ I₀ E₀ Z) (wood : Woodin M δ) (hx : M.mem νH Z)
    (kw : M.mem k M.omega) (dd : M.mem d δ)
    (ue : Entered e₁ f d (M.succ k) u) (tw : Twin e₁ f Γ νH k s t A u) :
    ∃ x, Shorter e₁ k u d x ∧ Entered e₁ f d k x := by
  have m₀ := path.step
  have tr := m₀.target
  have dd' : M.mem d (M.app f δ) := by rwa [path.still]
  obtain ⟨X,_,_,hit,_,hi⟩ := tw
  have xp := (cell tr (m₀.arrow.1.2 _ stock.tree).1 hit).2
  obtain ⟨x,xt,xd,xa,B,_,C,_,ub,xc,cut⟩ :=
    image_trims wood kw m₀ stock hx X xp u ue.1 d dd' ue.2.1 ue.2.2.1 hi
  have eq := path.name names stock.power kw xt xd xa xc
  obtain ⟨_,xs,dom,ar,pay⟩ := path.recover stock.power kw dd' xt xc eq
  have pm := image_map m₀.arrow m₀.source m₀.target m₀.types stock.power m₀.pay e₁.pm
  have bb := (map_at pm ue.2.2.2).symm.trans (map_at pm ub)
  have cc := map_at e₁.pm pay
  subst B C
  exact ⟨x,⟨xs,dom,ar,eq,cut⟩,xt,xd,xa,xc⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
