import IU13BMountNearDuoSheetReaderShortTerms
import IU13BMountJoin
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
variable {Q κ : M.obj} (cut₀ : RegularCut M X b H Q)
include cut₀ in
theorem power_below (ax : M.mem A Q) (p : PowAt M X A U) : PowAt M Q A U := by
  intro x
  rw [p]
  exact ⟨fun a => ⟨cut₀.downward a.1 ax a.2,a.2⟩,
    fun a => ⟨cut₀.hist.trans _ cut₀.inner _ a.1,a.2⟩⟩

include cut₀ in
theorem power_map_below (aq : M.mem A Q) (bq : M.mem B Q) (h : PowerMap M X A B E) :
    PowerMap M Q A B E := by
  obtain ⟨U,V,u,v,m⟩ := h
  exact ⟨U,V,power_below cut₀ aq u,power_below cut₀ bq v,m⟩

include cut₀ in
theorem issued_below (loc : Local M Q) (kq : M.mem κ Q) (rq : M.mem ρ Q)
    (d₀ : IU13B1.Neeman.Issued M X κ ρ E F) :
    IU13B1.Neeman.Issued M Q κ ρ E F := by
  obtain ⟨map,I,J,ii,js,bn⟩ := d₀
  exact ⟨power_map_below cut₀ kq rq map,I,J,ii,js,
    power_map_below cut₀ (loc.square_mem kq ii) (loc.square_mem rq js) bn⟩

include cut₀ in
theorem complete_below (loc : Local M X) (wb : M.mem M.omega b)
    (kq : M.mem κ Q) (sc₀ : StageComplete M X κ ρ K) :
    StageComplete M Q κ ρ K := by
  intro C u l cq uq lq um lm test
  have incl := loc.trans _ cut₀.inner
  obtain ⟨v,vx,m,choose⟩ := sc₀ _ _ _ (incl _ cq) (incl _ uq) (incl _ lq) um lm test
  have mq : M.Map v M.omega Q := ⟨m.1,fun n nw =>
    ⟨(cut₀.relative_local loc wb).trans _ kq _ (m.2 _ nw).1,(m.2 _ nw).2⟩⟩
  obtain ⟨e,ep,h,o⟩ := loc.toFragment.identity loc.nat
  exact ⟨v,cut₀.graph loc.toFragment (cut₀.ordinals _ wb) ep h o vx mq,m,choose⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


