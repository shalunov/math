import IU13BMountNearDuoSheetReaderRelayFilter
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

def BothReplies (p₀ : Policy e₁ Clock νH) (h g : M.obj) (r₂ : Loom.GStarRound M) (i v ξ : M.obj) :=
  Entered e₁ h ξ (M.succ r₂.k) v ∧ M.mem ξ (M.app g i) ∧
    (shiftedAtoms e₁ h).node v M.empty M.empty ∧ (shiftedAtoms e₁ h).node v r₂.s r₂.t ∧
    Loom.GStarI (shiftedAtoms e₁ h) (shiftAnswer M g r₂ v) ∧
    Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) h) (shiftAnswer M g r₂ v)

theorem relay_legal (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g) (ax : M.mem A X)
    (rank : M.mem (M.app W δ) Z) (codes : M.mem a₁.codes Z)
    (stock : Supplies p₀ I₀ E₀ Z) (fx : M.mem p₀.filter Z)
    (fix : M.app f δ = δ) (under : Under a₁ d) (sv : RuleSeven e₁)
    (linked : Attached e₁) (stable : Stable a₁)
    (kw : M.mem r₂.k M.omega) (full : AcrossRanks a₁ (M.succ r₂.k) p Witness.query)
    (book : Booked e₁ f r₂ i) (cut : Shorter e₁ r₂.k r₂.u i x)
    (link : Link M C i (M.succ (M.succ r₂.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₂.k)) (M.app e₁.payload x) A)
    (sub : M.sub C a₁.codes)
    (ans : Returned e₁ f' Catalog r₂.k r₂.s r₂.t Y i x y ξ v)
    (hit : M.mem v (M.app g A)) : BothReplies p₀ h g r₂ i v ξ := by
  obtain ⟨m,mk,mb⟩ := (e₁.auth _ _ _).mp ans.blank
  have law := image_reply linked stable m₀ rank codes stock.dx fx fix under kw full mk
  obtain ⟨rows,choice⟩ := enter_rows m₀ rank codes stock.power book cut link sub law
  have ux := m₀.target _ (m₀.arrow.1.2 _ m₀.types).1 _ book.image.1
  have ix := edge_mem m₀.target (m₀.arrow.1.2 _ m₀.dom).1 book.image.2.1
  have qw := M.laws.infinity.1.2 _ kw
  obtain ⟨ent,lt⟩ := relay_rows m₀ m₁ comp step ax ix qw rows ans.token hit
  obtain ⟨original,filtered⟩ := relay_filter m₀ m₁ comp step ax fx stock.power ux
    (under _ _ mk).2 choice hit ent mb
  obtain ⟨_,_,sched,_,switches⟩ := sv
  obtain ⟨a,b,key,_,_,_,ph,pc,_⟩ := sched _ qw
  have high := m₁.read qw ans.registered ent m₁.high ph
    (fun _ h => (switches _ _ h qw _ _ key).1) ans.high
  have cap := m₁.read qw ans.registered ent m₁.cap pc
    (fun _ h => (switches _ _ h qw _ _ key).2) ans.cap
  exact ⟨ent,lt,m₁.node under stock.data.d11 stock.power ent ans.blank,
    m₁.node under stock.data.d11 stock.power ent ans.current,
    ⟨ent.1,ent.2.2.1,original,high,cap⟩,ent.1,ent.2.2.1,filtered,high,cap⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
