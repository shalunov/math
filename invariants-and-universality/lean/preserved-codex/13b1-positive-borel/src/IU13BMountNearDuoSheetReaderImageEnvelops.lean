import IU13BMountNearDuoSheetReaderLiftEnvelops
import IU13BMountNearDuoSheetReaderGroundEnvelops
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

def ImageEnvelops (e₁ : Equipped a₁ Tree Subtype High Cap) (P f q k c b : M.obj) :=
  Envelops M P M.empty M.omega (M.app f δ) (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) (M.app f e₁.atoms.domain)
    (M.app f e₁.atoms.arity) (M.app f e₁.atoms.types) (M.succ q) (M.succ (M.succ k)) k
    (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (tuning a₁ q) c b (key a₁ k)

theorem image_envelops (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (qw : M.mem q M.omega) (kw : M.mem k M.omega)
    (cpl : Coupled a₁ q c (tuning a₁ q) run_test)
    (high : AcrossCovers a₁ (M.succ q) b (Face.oneDown Branch.query))
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ)
    (m : AtCut e₁ d u R (M.app V μ) P f) (stock : Supplies p₀ I₀ E₀ (M.app V μ)) :
    ImageEnvelops e₁ P f q k c b := by
  have z₀ := m.nat (a₁.addr.enc.2 M.empty M.laws.infinity.1.1).1
  have z₁ := m.nat (a₁.addr.enc.2 M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).1
  have qs := m.nat (M.laws.infinity.1.2 _ qw)
  have ns := m.nat (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw))
  have tune := tuned_below stable m.below m.strong qw
  have cr := (cpl.1.small m.below m.strong).1
  have br := (high.1.small m.below m.strong).1
  have ke := fixed_key stable m.below m.strong kw
  have row := stock.data
  have law := lift_envelops m.arrow m.source m.target row.d0 row.d2 stock.dx stock.rz stock.sz
    stock.lz m.pay m.dom m.arity m.types qs.1 ns.1 (m.nat kw).1 z₀.1 z₁.1
    (m.rank _ tune) (m.rank _ cr) (m.rank _ br) (m.rank _ ke)
    (ground_envelops names wood stable cf dt qw kw cpl high o v dm)
  obtain ⟨omega,fix⟩ := actual_selected_omega_fixed m.arrow m.source m.target row.d2
  rw [z₀.2,z₁.2,m.fixed _ tune,m.fixed _ cr,m.fixed _ br,m.fixed _ ke,qs.2,ns.2,(m.nat kw).2,
    omega,fix _ M.laws.infinity.1.1] at law
  exact law
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
