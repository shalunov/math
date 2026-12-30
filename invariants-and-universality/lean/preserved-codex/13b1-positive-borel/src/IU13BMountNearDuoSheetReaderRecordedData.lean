import IU13BMountNearDuoSheetReaderBasedSelection
import IU13BMountNearDuoSheetReaderRecordedPlay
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {root : M.obj}

structure RecordedData (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ : M.obj) : Prop where
  seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀
  wood : Woodin M δ
  stable : Stable a₁
  names : ExactNames e₁
  order : OrderedPolicy p₀ I₀ Γ
  pref : Preferred p₀ I₀ E₀
  ranks : ∃ J, AllRanks e₁ J E₀
  plan : PlayPlan p₀ I₀ E₀ Γ Catalog Table
  delay : ∃ D S, Current.Delay M D S Γ Tree
  agree : ∃ Worlds, AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH ∧ M.mem Tree Worlds
  tree : M.mem Tree (M.app Tower νL)
  gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH
  cf : M.Cofinality θ θ
  dt : M.mem δ θ
  ht : M.mem (triple M νL) (M.succ θ)

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
variable (cur : Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels)
include o cur

theorem Recorded.live : InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i := by
  obtain ⟨_,rank⟩ := o.ranks
  exact cur.1.live o.seed o.names o.order.seven rank o.stable o.tree o.ht

theorem Recorded.prepare :
    ∃ P F U β C B, FoundWord p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i models labels P F U β C B := by
  have live := cur.live o
  have now := live.turn
  obtain ⟨D,S,delay⟩ := o.delay
  by_cases zero : r₁.k = M.empty
  · have empty : M.mem (Policies.blank M) Tree :=
      delay.read.mpr ⟨M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
        Calculus.empty_map M _,fun j _ je => (M.laws.empty_spec j je).elim⟩
    obtain ⟨β,C,B,view⟩ := now.valid.view o.wood
    have pair : PairRanks M δ i X X X δ β C B :=
      ⟨view.ib,view.bd,view.bd,view.ina,view.ina,view.cx,view.cx,view.cx,view.wc,view.wc,
        view.bx,view.bx,view.bx,view.wb,view.wb⟩
    exact ⟨X,f,M.empty,β,C,B,.inl ⟨zero,rfl,rfl,rfl,view⟩,.inl ⟨zero,rfl,rfl⟩,
      blank_word now live.data empty zero,X,δ,pair⟩
  have sel := (o.plan.base.plan.run _ _ _ _ _ _ _ _ _ _ live.data now).2
  exact from_tape delay o.stable o.ht o.tree o.seed now cur.1.2.2.2.2.2.1 sel zero
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

