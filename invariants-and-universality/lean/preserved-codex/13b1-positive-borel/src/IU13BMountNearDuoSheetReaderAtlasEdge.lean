import IU13BMountNearDuoSheetReaderResident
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

include ex atlas full in
theorem Atlas.fixed_along (a : StageArrow M A i j g) (xd : M.mem x (M.app W d)) :
    M.app g x = x := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have line := (full.index _ _ _).mp a
  have eq := atlas.square _ _ _ a x (level.cut.rank _ xd)
  rw [(atlas.stage _ line.1).2.2.1 _ xd,(atlas.stage _ line.target).2.2.1 _ xd] at eq
  exact eq.symm

include ex atlas col qz cp sp bound pq full in
theorem Spine.shift_map (step : M.atPair T i j) (a : StageArrow M A i j g) :
    M.Map (M.app g (M.app Ξ i)) (M.app (M.app f Λ) i) (M.app Λ j) := by
  have line := (full.index _ _ _).mp a
  have el := full.tree.admissible _ _ _ line.1 line.target (.inr step) a
  have inc := (Atlas.floor ex atlas line.1).1
  have dk := Counted.under ex cp (bound _ line.1)
  have hi := Spine.resident ex atlas col qz cp sp bound pq line.1
  have r := image_map el (full.tree.ranks _ line.1) (full.tree.ranks _ line.target) (inc _ dk)
    (col.inside _ line.1) hi (sp.raised _ line.1).1
  rwa [Atlas.fixed_along ex atlas full a dk,Columns.move atlas full col qz a] at r
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

