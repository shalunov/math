import IU13BMountNearDuoSheetReaderGroundImprint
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

theorem image_imprint (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (kw : M.mem k M.omega) (ht : M.mem (triple M νL) (M.succ θ))
    (stage : StageLevel p₀ I₀ E₀ d u R Z X f)
    (data : PadData e₁ Γ νH Catalog Table Z)
    (cpl : Coupled a₁ (M.succ k) c (tuning a₁ (M.succ k)) run_test) :
    Imprint M X M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree) (M.app f Γ) k (M.app f νL)
      (triple M (M.app f νL)) (M.succ (M.succ k)) δ (M.app f e₁.atoms.types)
      (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity) (M.app a₁.enc M.empty)
      (M.app a₁.enc M.one) (tuning a₁ (M.succ k)) c := by
  have m := stage.cut
  have stock := stage.kit.stock
  obtain ⟨_,_,cat,tu⟩ := data.unpack m.source
  have z₀ := m.nat (a₁.addr.enc.2 M.empty M.laws.infinity.1.1).1
  have z₁ := m.nat (a₁.addr.enc.2 M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).1
  have qw := M.laws.infinity.1.2 _ kw
  have qs := m.nat (M.laws.infinity.1.2 _ qw)
  have tune := tuned_below stable m.below m.strong qw
  have cr := (cpl.1.small m.below m.strong).1
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m.below) _ m.strong.2.1
  have law := lift_imprint m.arrow m.source m.target stock.data.d0 stock.data.d2
    stock.rz stock.sz stock.lz m.pay cat stock.tree data.gx (m.nat kw).1 stock.low tu
    qs.1 stock.dx m.types m.dom m.arity z₀.1 z₁.1 (m.rank _ tune) (m.rank _ cr)
    (ground_imprint stable tree kw ht data.cat cpl)
  rw [(m.nat M.laws.infinity.1.1).2,m.fixed _ om,z₀.2,z₁.2,m.fixed _ tune,m.fixed _ cr,
    qs.2,(m.nat kw).2,stage.fix,triple_image m.arrow m.source m.target tu] at law
  exact law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
