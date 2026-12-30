import IU13BMountNearDuoSheetReaderAtlas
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

structure Columns (M : ZFCModel.{0}) (L C Q Λ : M.obj) : Prop where
  typed : ∃ Y, M.Map Λ M.omega Y
  head : M.app Λ M.empty = Q
  image : ∀ i, M.mem i M.omega → M.app Λ i = M.app (M.app C i) Q
  inside : ∀ i, M.mem i M.omega → M.mem (M.app Λ i) (M.app L i)
  trans : ∀ i, M.mem i M.omega → M.isTrans (M.app Λ i)

include atlas in
theorem Atlas.columns (ok : DefaultEmpty M) (qz : M.mem Q (M.app V μ)) (tq : M.isTrans Q) :
    ∃ Λ, Columns M L C Q Λ := by
  have code : CodeWith M (fun s => s 0 = M.app (M.app C (s 1)) Q) := by playcode ok
  obtain ⟨Y,Λ,h,eq⟩ := choose_internal (P := fun i a => a = M.app (M.app C i) Q)
    M.omega code (fun _ _ => ⟨_,rfl⟩)
  refine ⟨Λ,⟨Y,h⟩,(eq _ M.laws.infinity.1.1).trans (atlas.zero.2 _ qz),eq,?_,?_⟩
  · intro i iw
    rw [eq _ iw]
    exact ((atlas.stage _ iw).1.1.2 _ qz).1
  intro i iw
  rw [eq _ iw]
  have s := atlas.stage _ iw
  exact s.1.map_trans s.2.1 qz tq

variable (col : Columns M L C Q Λ)

include atlas full col in
theorem Columns.move (qz : M.mem Q (M.app V μ)) (e : StageArrow M A i j g) :
    M.app g (M.app Λ i) = M.app Λ j := by
  have l := (full.index _ _ _).mp e
  rw [col.image _ l.1,col.image _ l.target,atlas.square _ _ _ e _ qz]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
