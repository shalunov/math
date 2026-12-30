import IU13BMountNearDuoSheetReaderCutJumps
import IU13BMountNearDuoSheetReaderSubdiagram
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

include atlas col qz ar in
theorem Columns.odd (tq : M.mem Tree Q) (pq : M.mem p Q)
    (tz : M.mem Tree (M.app V μ)) (sub : M.sub I M.omega)
    (rows : Current.OddRows M L T A I W' R₀ Tree p) :
    Current.OddRows M Λ T Ψ I W' R₀ Tree p := by
  have zero : M.mem Tree (M.app Λ M.empty) := col.head.symm ▸ tq
  have tape : M.mem p (M.app Λ M.empty) := col.head.symm ▸ pq
  refine ⟨rows.off,zero,tape,rows.rows,rows.index,?_,rows.next,?_⟩
  · intro i f ii e
    obtain ⟨g,edge,_,ev⟩ := (ar _ _ _).mp e
    rw [ev _ tape,ev _ zero]
    exact rows.node _ _ ii edge
  intro i j f s t u a b c ii ij e row row'
  obtain ⟨g,edge,_,ev⟩ := (ar _ _ _).mp e
  have iw := sub _ ii
  obtain ⟨s',t',u',eq,_,hit⟩ := rows.node _ _ ii (atlas.entry _ iw)
  have x := col.trans _ iw _ (Columns.contains atlas col iw tq qz tz) _ hit
  rw [← eq,row] at x
  obtain ⟨st,ur⟩ := ordered_parts (col.trans _ iw) x
  have tr := (ordered_parts (col.trans _ iw) st).2
  rw [ev _ tr,ev _ ur]
  exact rows.extend _ _ _ _ _ _ _ _ _ ii ij edge row row'
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

