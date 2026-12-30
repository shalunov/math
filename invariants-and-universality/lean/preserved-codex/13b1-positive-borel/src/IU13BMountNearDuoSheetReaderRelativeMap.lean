import IU13BMountNearDuoSheetReaderOddStock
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
structure RelativeMap (M : ZFCModel.{0}) (C B Y j d ρ L l r : M.obj) : Prop where
  above : M.mem d ρ
  elem : Elementary M C Y j
  trans : M.isTrans Y
  fixed : ∀ i, M.mem i d → M.app j i = i
  jump : M.sub ρ (M.app j d)
  lists : HasLists M Y ρ
  digits : Derived.OnDigits M d ρ j l r
  closure : M.isTrans L
  region : M.sub ρ L
  spans : Derived.Spans M d ρ j B L

theorem relative_map (stock : Cut.LocalStock M U)
    (cu : M.mem C U) (yu : M.mem Y U) (lu : M.mem L U)
    (h : Diagram M U M.omega C B Y j d ρ L l r) :
    RelativeMap M C B Y j d ρ L l r := by
  obtain ⟨ea,tr,cl,reg,dr,fix,⟨D,_,p,jump⟩,lists,lm,rm,⟨s,_,t,_,ls,rt,onto⟩,
    I,_,g,_,J,_,h,_,sub,gm,ij,gh,read⟩ := h
  have el := stock.read cu yu ea
  have all := all_lists_below stock.lists
    (show M.sub ρ U from fun _ a => stock.stock.trans _ lu _ (reg _ a))
  rw [←map_at el.1 p] at jump
  rw [←map_at el.1 ls,←map_at el.1 rt] at onto
  rw [←map_at el.1 ij,←map_at el.1 gh] at read
  exact ⟨dr,el,tr,fun _ a => map_at el.1 (fix _ a),jump,
    fun _ m => lists _ (all _ m) m,⟨lm,rm,onto⟩,cl,reg,I,g,sub,gm,read⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
