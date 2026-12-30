import IU13BMountNearDuoSheetReaderReveals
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
theorem reveals_source (st : Cut.LocalStock M Z)
    (rz : M.mem Tower Z) (sz : M.mem a₁.sats Z) (lz : M.mem e₁.lang Z)
    (pz : M.mem e₁.payload Z) (sv : RuleSeven e₁) (accept : ∀ u, M.mem u E₀ → Placed e₁ u) :
    Reveals M Z M.empty M.omega M.two δ Tower a₁.sats e₁.lang e₁.payload a₁.marks
      e₁.atoms.types e₁.atoms.arity e₁.atoms.high e₁.atoms.cap e₁.atoms.exceeds E₀ := by
  rintro u acc ut w wt p pw a _ rfl ar hi cap start edge k kw i _ q qw rfl rfl ua s _ t _ sm tm now
  obtain ⟨β,args,σ,f,h,db,c,tree,last,_,ind,node⟩ :=
    placed_cross (accept _ acc) sv wt ar pw hi cap start.node ut ua kw sm tm now.node edge
  exact scene_source st rz sz lz pz db wt ut kw qw c tree last ind node
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
