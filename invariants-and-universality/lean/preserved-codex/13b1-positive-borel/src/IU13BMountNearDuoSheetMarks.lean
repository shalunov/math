import IU13BMountNearDuoSheetCut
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
def Under (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (d : M.obj) :=
  ∀ k p, M.atPair a₁.marks k p → M.mem k (M.app W d) ∧ M.mem p (M.app W d)

theorem from_reentry (come : Reenter e₁ r₁ β g d x ξ w)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (dd : M.mem d δ) :
    Under a₁ d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,it,_,raised,_⟩ := come _ dd
  obtain ⟨_,reg⟩ := raised.region cf dt it.inside
  exact fun _ _ h => reg.mark_rank (a₁ := a₁) h

theorem AtCut.node (m₀ : AtCut e₁ d u R Z P f)
    (under : Under a₁ d) (mx : M.mem a₁.marks Z) (cx : M.mem (M.power a₁.codes) Z)
    (ent : Entered e₁ f ξ q w) (node : e₁.atoms.node w s t) :
    (shiftedAtoms e₁ f).node w s t := by
  have map := RankSets.elementary_literal_map_image m₀.arrow m₀.source m₀.target
    m₀.types cx m₀.pay e₁.pm
  obtain ⟨p,key,hit⟩ := (e₁.auth w s t).mp node
  have h := m₀.arrow.atPair m₀.source m₀.target mx key
  obtain ⟨low,small⟩ := under _ _ key
  rw [m₀.fixed _ low,m₀.fixed _ small] at h
  exact ⟨p,h,by rwa [map_at map ent.2.2.2]⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
