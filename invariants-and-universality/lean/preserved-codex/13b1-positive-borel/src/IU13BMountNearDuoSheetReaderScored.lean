import IU13BMountNearDuoSheetReaderIteration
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

def scoreAt (p₀ : Policy e₁ Clock νH) (A : Snapshot M) :=
  M.app (M.app A.f p₀.score) (ready M A.h)

def scoreRoot (p₀ : Policy e₁ Clock νH) := M.app p₀.score (ready M (origin M))

include ex
theorem Execution.root_score :
    M.mem (scoreRoot p₀) (M.app V μ) ∧ M.Ordinal (scoreRoot p₀) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have r := p₀.scheme.policies.ranked
  have mem := (r.2.2.1.map.2 _ (ex.data.pref.sub _ ex.data.pref.start)).1
  exact ⟨level.cut.source _ level.kit.labels _ mem,ord_mem r.1 mem⟩

theorem Execution.score (nw : M.mem n M.omega) (a : Aₛ.At U n) :
    M.mem (scoreAt p₀ Aₛ) Aₛ.X ∧ M.Ordinal (scoreAt p₀ Aₛ) := by
  have live := ((ex.fit nw a).chart.1.live ex.data).turn.valid
  have stage := live.stage
  have kit := stage.kit
  have el := stage.cut.arrow
  have src := stage.cut.source
  have dst := stage.cut.target
  have sub := (transport_local (Scope.ciSub 0 1) el src dst 1 (fun _ => I₀)
    kit.rows.reach (fun _ _ => kit.stock.data.d19)).mp ex.data.pref.sub
  have r := p₀.scheme.policies.ranked
  have m := image_map el src dst kit.rows.reach kit.labels kit.stock.data.d22 r.2.2.1.map
  have mem := (m.2 _ (sub _ live.move.active)).1
  exact ⟨dst _ (el.1.2 _ kit.labels).1 _ mem,
    ord_mem (image_ordinal el src dst kit.labels r.1) mem⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

