import IU13BMountNearDuoSheetReaderLinked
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

def RankLink (p₀ : Policy e₁ Clock νH) (Z : M.obj) (A : Snapshot M)
    (P F H P₁ G₁ H₁ w τ k t π : M.obj) :=
  Linked p₀ Z A P F H P₁ G₁ H₁ w τ k t π ∧
  ∃ ρ β C B Y j l b L, M.mem A.i ρ ∧ Mounted M δ P₁ A.X τ ρ β C B Y j l b L P π ∧
    RelativeMap M C B Y j τ ρ L l b ∧
    Landed M P₁ A.X C Y j τ ρ (M.app A.f (M.app W δ)) l b L P π

include o in
theorem Linked.realize
    (r : Linked p₀ (M.app V μ) Aₛ P F H P₁ G₁ H₁ w τ k t π)
    (fit : Aₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ n)
    (old : StageRoom M δ θ μ V P₁) :
    RankLink p₀ (M.app V μ) Aₛ P F H P₁ G₁ H₁ w τ k t π := by
  have now := (fit.chart.1.live o).turn
  obtain ⟨ρ,β,C,B,Y,j,l,b,L,above,m⟩ := r.issuer
  exact ⟨r,ρ,β,C,B,Y,j,l,b,L,above,m,m.identify now.valid.stage now.room old⟩

theorem RankLink.embedding
    (r : RankLink p₀ Z Aₛ P F H P₁ G₁ H₁ w τ k t π) :
    Elementary M P₁ P π ∧ M.isTrans P ∧ (∀ x, M.mem x τ → M.app π x = x) ∧
    M.mem Aₛ.i (M.app π τ) ∧ M.mem M.omega τ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,above,m,_,land⟩ := r
  exact ⟨land.arrow,land.trans,land.fixed,land.jump _ above,m.1⟩

theorem Circuit.origin_room
    (c : Circuit p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want)
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀) :
    StageRoom M δ θ μ V P ∧ M.atPair e₁.atoms.domain v ξ := by
  obtain ⟨_,_,_,_,stage,_,_,_,_,⟨_,_,back⟩,_⟩ := c.joint
  obtain ⟨_,_,root,room⟩ := seed.anchor
  exact ⟨((moving_stage_iff root room).mp stage).2,back.dom⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

