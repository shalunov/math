import IU13BMountNearDuoSheetReaderLiftMeasures
import IU13BMountNearDuoSheetReaderPowerRead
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

def TestsOld (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (q c P f : M.obj) :=
  Measures M P M.empty M.one M.omega (M.app f δ) (M.app f Tower) (M.app f a₁.sats)
    (M.app f a₁.var) (M.app f (M.app W M.omega)) (M.app f (M.power a₁.PP))
    (M.app f (Frame.child M)) (M.app f (Frame.masks M)) (M.app f a₁.enc)
    (M.app f a₁.main) (M.app a₁.enc M.empty) (M.app a₁.enc M.one)
    (tuning a₁ q) c (M.succ q)

theorem transfer_old (m : AtCut e₁ d u R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (stable : Stable a₁) (qw : M.mem q M.omega)
    (cpl : Coupled a₁ q c (tuning a₁ q) run_test) : TestsOld a₁ q c P f := by
  have o := stock.data
  have a := m.nat (a₁.addr.enc.2 M.empty M.laws.infinity.1.1).1
  have b := m.nat (a₁.addr.enc.2 M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).1
  have n := m.nat (M.laws.infinity.1.2 _ qw)
  have k := tuned_below stable m.below m.strong qw
  have small := (cpl.1.small m.below m.strong).1
  have law := lift_measures m.arrow m.source m.target o.d0 o.d1 o.d2 stock.dx stock.rz stock.sz
    stock.m0 stock.m1 stock.m2 stock.m3 stock.m4 stock.m5 stock.m6 a.1 b.1
    (m.rank _ k) (m.rank _ small) n.1 (measures qw cpl)
  obtain ⟨omega,fix⟩ := actual_selected_omega_fixed m.arrow m.source m.target o.d2
  rw [a.2,b.2,m.fixed _ k,m.fixed _ small,n.2,omega,fix _ M.laws.infinity.1.1,
    fix M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)] at law
  exact law
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
