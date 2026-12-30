import IU13BMountNearDuoSheetReaderRestricted
import IU13BMountNearDuoSheetReaderBoundedEdge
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

include atlas col
theorem Columns.contains (iw : M.mem i M.omega) (aq : M.mem a Q)
    (qz : M.mem Q (M.app V μ)) (az : M.mem a (M.app V μ)) :
    M.mem (M.app (M.app C i) a) (M.app Λ i) := by
  rw [col.image _ iw]
  exact ((atlas.stage _ iw).1.mem_iff az qz).mpr aq

include full qz ar in
theorem Columns.jumps (dq : M.mem δ Q) (dz : M.mem δ (M.app V μ))
    (edge : M.atPair T i j) (a : StageArrow M A i j g)
    (move : Jumps M δ (M.app L i) g τ) :
    ∃ h, StageArrow M Ψ i j h ∧ Jumps M δ (M.app Λ i) h τ ∧
      ∀ x, M.mem x (M.app Λ i) → M.app h x = M.app g x := by
  have iw := ((full.index _ _ _).mp a).1
  have dl := Columns.contains atlas col iw dq qz dz
  rw [(atlas.stage _ iw).2.2.2.1] at dl
  obtain ⟨w,td,_,jump,low⟩ := move
  have tc := col.trans _ iw _ dl _ td
  obtain ⟨h,el,ev⟩ := Columns.restrict atlas full col qz a (.inr edge)
  refine ⟨h,(ar _ _ _).mpr ⟨g,a,el.1,ev⟩,⟨w,td,tc,?_,?_⟩,ev⟩
  · rwa [ev _ tc]
  intro x xt
  exact (ev _ (col.trans _ iw _ tc _ xt)).trans (low _ xt)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

