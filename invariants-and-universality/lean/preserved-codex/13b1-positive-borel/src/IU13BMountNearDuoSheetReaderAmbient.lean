import IU13BMountNearDuoSheetReaderOddCollapse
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

variable {A₀ F₀ R₀ : M.obj}

include ex it
theorem Execution.ambient (iw : M.mem i M.omega) (h : StageArrow M A M.empty i f) :
    MovingStage M δ W d (M.app V μ) (M.app L i) f := by
  obtain ⟨j,jw,which⟩ := it.net.clk.2.2.2.2 _ iw
  rcases index_split ex.ok jw with eq|⟨n,nw,eq⟩
  · rw [eq,it.net.clk.2.1] at which
    rw [(it.net.initial which).1]
    have iden : Ident M (M.app V μ) f := by
      rcases which with rfl|rfl
      · rw [← it.base]
        exact (((it.full.index _ _ _).mp h).view.resolve_right (fun q => q.1 rfl)).2
      rw [it.full.tree.unique _ _ _ _ h it.one_chart.1]
      exact it.one_chart.2
    obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
    exact ⟨iden.elementary,level.cut.source,fun _ a => iden.2 _ (level.cut.rank _ a),
      iden.2 _ level.kit.stock.dx,by rw [iden.2 _ level.kit.rank]; exact fun _ a => a,
      ex.data.seed.room.work.lists⟩
  rw [eq] at which
  obtain ⟨S,B,P,F₀,H,g,v,ξ,π,s⟩ := ex.select nw
  have crown := (Execution.crown ex it n nw).at_key s.1 s.2.1
  rcases which with rfl|rfl
  · rw [it.full.tree.unique _ _ _ _ h crown.1,it.net.at_even ex nw s.1]
    have a := ((ex.fit nw s.1).chart.1.live ex.data).turn
    have m := a.valid.stage
    exact ⟨m.cut.arrow,m.cut.target,m.cut.fixed,m.fix,m.small,a.room.work.lists⟩
  obtain ⟨_,_,c⟩ := s.2.2.2.1
  have row := c.row (ex.fit nw s.1)
  rw [it.full.tree.unique _ _ _ _ h crown.2,it.net.at_odd ex nw s.2.1,row.model,row.chart]
  exact c.joint.2.2.2.2.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

