import IU13BMountNearDuoSheetReaderUniqueSlot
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
def SourcesAt (p₀ : Policy e₁ Clock νH) (Γ Catalog X j k s t v ξ : M.obj) :=
  (j = M.empty ∧ ∃ μ V P' f' U α ρ d T J f x g h, ∃ r : Loom.GStarRound M,
    Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = k ∧ r.s = s ∧ r.t = t ∧
    ReadyReply e₁ νH k M.empty s t r.u d x ξ v g h ∧
    Staged e₁ U α ρ d T J f μ V P' f' ξ v r ∧
    AgreeOn M (M.app V μ) X ξ ξ) ∨
  (j ≠ M.empty ∧ OddSource e₁ Γ Catalog X k s t v ξ)

theorem SourcesAt.carry (old : SourcesAt p₀ Γ Catalog X j k s t v ξ)
    (same : AgreeOn M X Z ξ ξ) : SourcesAt p₀ Γ Catalog Z j k s t v ξ := by
  rcases old with ⟨zero,μ,V,P',f',U,α,ρ,d,T,J,f,x,g,h,r,turn,n,ar,sg,word,ready,stage,eq⟩ | ⟨nz,earlier⟩
  · exact .inl ⟨zero,μ,V,P',f',U,α,ρ,d,T,J,f,x,g,h,r,turn,n,ar,sg,word,ready,stage,
      fun y a => (eq _ a).trans (same _ a)⟩
  exact .inr ⟨nz,earlier.carry same⟩

def Logbook (p₀ : Policy e₁ Clock νH) (Γ Catalog X f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ ξ, M.mem ξ i ∧ MarkedReply e₁ r.k r.w ξ ∧ SourcesAt p₀ Γ Catalog X j r.k r.s r.t r.w ξ
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

