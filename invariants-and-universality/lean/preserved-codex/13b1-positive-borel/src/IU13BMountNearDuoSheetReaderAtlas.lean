import IU13BMountNearDuoSheetReaderAmbient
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

structure Atlas (M : ZFCModel.{0}) (δ W d Z L A C : M.obj) : Prop where
  table : ∃ D, M.Map C M.omega D
  entry : ∀ i, M.mem i M.omega → StageArrow M A M.empty i (M.app C i)
  stage : ∀ i, M.mem i M.omega → MovingStage M δ W d Z (M.app L i) (M.app C i)
  zero : Ident M Z (M.app C M.empty)
  square : ∀ i j g, StageArrow M A i j g → ∀ x, M.mem x Z →
    M.app (M.app C j) x = M.app g (M.app (M.app C i) x)

include ex it in
theorem Execution.atlas :
    ∃ C, Atlas M δ W d (M.app V μ) L A C := by
  have code : CodeWith M (fun q => StageArrow M A M.empty (q 1) (q 0)) := by
    unfold StageArrow
    playcode ex.ok
  obtain ⟨D,C,m,all⟩ := choose_internal (P := StageArrow M A M.empty) M.omega code
    (fun i iw => by
      obtain ⟨f,l⟩ := it.grove.from_root i iw
      exact ⟨f,(it.full.index _ _ _).mpr l⟩)
  refine ⟨C,⟨_,m⟩,all,fun _ iw => Execution.ambient ex it iw (all _ iw),?_,?_⟩
  · rw [←it.base]
    have z := (it.full.index _ _ _).mp (all _ M.laws.infinity.1.1)
    exact (z.view.resolve_right (fun q => q.1 rfl)).2
  intro i j g arrow x hx
  have line := (it.full.index _ _ _).mp arrow
  obtain ⟨h,b,c⟩ := it.grove.closes j line.target _ _ _ _
    ((it.full.index _ _ _).mp (all _ line.1)) line
  have un := it.full.tree.unique _ _ _ _ (all _ line.target) ((it.full.index _ _ _).mpr b)
  rw [un]
  exact c _ (it.base.symm ▸ hx)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

