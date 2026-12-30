import IU13BMountNearDuoSheetReaderMountedComparison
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

include ex in
theorem Execution.test_range :
    RegularCut M (M.app V μ) d W (M.app W d) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have cv := level.cut
  have inc := cv.strong
  have m := a₁.inc.1.1
  have v := a₁.stages
  obtain ⟨_,map⟩ := v.1
  have h i (id : M.mem i (M.succ d)) : M.mem i (M.succ δ) :=
    below_top (((M.mem_succ _ _).mp id).elim (m.1 _ cv.below _) (fun e => e.symm ▸ cv.below))
  refine ⟨⟨cv.source,inc.1.1,cv.source _ level.kit.stock.dx _ cv.below,level.kit.stages,?_⟩,
    (map.2 _ (below_top cv.below)).2,regular_limit inc.2.2.1 inc.2.1,
    fun g _ gm a => inc.2.2.1.2.2 _ inc.2.1 ⟨g,gm,a⟩⟩
  intro i id
  refine ⟨⟨_,(map.2 _ (h _ id)).2⟩,?_⟩
  intro Z iz x _
  rw [←map_at map iz,v.2 _ (h _ id)]
  exact ⟨fun ⟨j,ji,s⟩ => ⟨_,ji,_,(map.2 _ (below_top (below_le m (h _ id) ji))).2,s⟩,
    fun ⟨j,ji,B,hb,s⟩ => ⟨j,ji,by rwa [map_at map hb]⟩⟩

include ex in
theorem Execution.truth_indexes (qz : M.mem q (M.app V μ)) :
    ∃ U, Calculus.TruthCodes M (M.app V μ) q (M.app W d) U := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have r := ex.data.seed.room
  have cf := r.cm
  have s := initial_stock cf (cf.1.1.1 _ r.dm _ a₁.inc.2.1) r.lev
  exact Calculus.truth_codes s.toLocal s.bounds qz ex.test_range.inner s ex.test_range
    level.cut.strong.2.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

