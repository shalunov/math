import IU13BMountNearDuoSheetReaderCutJumps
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

variable {Q Λ Ψ Δ ι Ξ : M.obj}
variable (atlas : Atlas M δ W d (M.app V μ) L A C)
variable (full : FullOrder M L O J T A F)

variable (col : Columns M L C Q Λ)
variable (qz : M.mem Q (M.app V μ))

variable (ar : ∀ i j f, StageArrow M Ψ i j f ↔ Narrow M A Λ i j f)

variable (mt : Meter p₀ U B) (odd : MarkOdd M Clock I)

include ex it atlas mt
theorem Meter.labelled (iw : M.mem i M.omega) :
    M.mem (M.app B (M.app Clock i)) (M.app (M.app C (M.app Clock i)) p₀.labels) := by
  have r := p₀.scheme.policies.ranked
  rcases index_split ex.ok iw with rfl|⟨n,nw,rfl⟩
  · obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
    rw [it.net.clk.2.1,mt.initial_cost it.net.clk,atlas.zero.2 _ level.kit.labels]
    exact (r.2.2.1.map.2 _ (ex.data.pref.sub _ ex.data.pref.start)).1
  obtain ⟨S,D,P,F₀,H,g,v,ξ,π,s⟩ := ex.select nw
  have crown := (Execution.crown ex it n nw).at_key s.1 s.2.1
  have e := atlas.entry _ (it.net.clk.1.2 _ iw).1
  rw [mt.after nw s.1,it.full.tree.unique _ _ _ _ e crown.1]
  have live := ((ex.fit nw s.1).chart.1.live ex.data).turn.valid
  have stage := live.stage
  have kit := stage.kit
  have el := stage.cut.arrow
  have src := stage.cut.source
  have dst := stage.cut.target
  have sub := (transport_local (Scope.ciSub 0 1) el src dst 1 (fun _ => I₀)
    kit.rows.reach (fun _ _ => kit.stock.data.d19)).mp ex.data.pref.sub
  have m := image_map el src dst kit.rows.reach kit.labels kit.stock.data.d22 r.2.2.1.map
  exact (m.2 _ (sub _ live.move.active)).1

include odd col qz ar in
theorem Meter.contained (lq : M.mem p₀.labels Q) : Current.EvenDrop M Λ T Ψ I B := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  obtain ⟨_,m⟩ := mt.1
  have drop := (Execution.immediate_drop ex it mt odd).exact it.grove it.full m
  have loc i (iw : M.mem i M.omega) (off : ¬M.mem i I) : M.mem (M.app B i) (M.app Λ i) := by
    obtain ⟨j,jw,rfl⟩ := odd.classify it.net.clk iw off
    exact col.trans _ iw _ (Columns.contains atlas col iw lq qz level.kit.labels) _
      (Meter.labelled ex it atlas mt jw)
  refine ⟨fun i iw off => ⟨_,loc _ iw off,(m.2 _ iw).2⟩,?_⟩
  intro i j f x y ni nj edge b ix jy
  obtain ⟨g,h,_,ev⟩ := (ar _ _ _).mp b
  have hx := loc _ (pair_domain m ix).1 ni
  rw [map_at m ix] at hx
  rw [ev _ hx]
  exact drop.2 _ _ _ _ _ ni nj edge h ix jy
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

