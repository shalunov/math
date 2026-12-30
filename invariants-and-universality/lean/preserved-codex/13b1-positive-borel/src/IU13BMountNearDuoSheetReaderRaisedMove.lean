import IU13BMountNearDuoSheetReaderAtlasEdge
import IU13BMountNearDuoSheetReaderRaisedPosition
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

open IU13B2.Dyadic
variable (cp : Counted M X A₀ B f)
variable (sp : Spine M A₀ f Λ Ξ)

variable (bound : ∀ i, M.mem i M.omega → M.sub (M.app (M.app f Λ) i) B)
variable (pq : M.mem p Q)

variable (ar : ∀ i j f, StageArrow M Ψ i j f ↔ Narrow M A Λ i j f)
variable (lm : M.Map Λ M.omega Y) (la : M.mem Λ A₀) (ja : M.mem Ψ A₀)
variable (orig : OriginalTreeDiagram M Λ T Ψ Δ)

include ex atlas col qz cp sp bound pq full ar lm la ja orig in
theorem Spine.moving (place : M.mem Y A₀) (step : M.atPair T i j) (a : StageArrow M A i j g) :
    CopyMove M T (M.app f Ψ) (M.ordered i (M.app g (M.app Ξ i))) (M.ordered j (M.app Ξ j)) := by
  have line := (full.index _ _ _).mp a
  have iw := line.1
  have jw := line.target
  have hi := Spine.resident ex atlas col qz cp sp bound pq iw
  have el := full.tree.admissible _ _ _ iw jw (.inr step) a
  have m := Spine.shift_map ex atlas full col qz cp sp bound pq step a
  obtain ⟨h,eh,ev⟩ := Columns.restrict atlas full col qz a (.inr step)
  have old := (ar _ _ _).mpr ⟨_,a,eh.1,ev⟩
  obtain ⟨arr,sq⟩ := Spine.commute cp lm la ja orig sp iw jw (.inr step) old
  have ma := cp.map (cp.preserve_arrow ja iw jw orig old).1
    (cp.value la (cp.cut.hull.digits _ iw) lm iw)
    (cp.value la (cp.cut.hull.digits _ jw) lm jw) eh.1
  have hj := cp.nth la place lm jw
  refine ⟨_,_,_,_,_,rfl,rfl,step,arr,?_⟩
  intro x y t xt xy
  have xx := (pair_domain m xt).1
  have val := (sp.raised i iw).1.2 x xx
  have act := el.atPair (full.tree.ranks _ iw) (full.tree.ranks _ jw) hi val.2
  rw [Atlas.fixed_along ex atlas full a (Counted.small_entry ex cp bound iw xx)] at act
  rw [← map_at ma xy,← map_at m xt,map_at m act,←ev _ val.1,←sq _ xx]
  exact ((sp.raised j jw).1.2 _ (by
    rw [map_at ma xy]
    rw [hj]
    exact (pair_domain ma xy).2)).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
