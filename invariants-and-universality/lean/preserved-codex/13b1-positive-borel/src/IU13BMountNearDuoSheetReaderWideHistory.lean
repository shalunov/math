import IU13BMountNearDuoSheetReaderGroundShelter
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
theorem wide_history (tr : M.isTrans X) (o : M.Ordinal β)
    (bx : M.mem β X) (a : WideRank M X β C) :
    ∃ H, History M X β H ∧ M.atPair H β C := by
  obtain ⟨⟨H,hx,⟨b,bx',Y,_,next,m,read⟩,top⟩,_⟩ := a
  have eq : b = M.succ β := by
    apply M.laws.ext
    intro z
    rw [M.mem_succ]
    refine ⟨fun h => (next _ (tr _ bx' _ h)).mp h,fun h => (next _ ?_).mpr h⟩
    exact h.elim (tr _ bx _) (fun e => e.symm ▸ bx)
  subst b
  refine ⟨H,⟨tr,o,bx,hx,?_⟩,top⟩
  intro i ib
  refine ⟨⟨_,(m.2 _ ib).2⟩,?_⟩
  intro D e y yx
  rw [read i ib D (edge_mem tr hx e) e y yx]
  refine exists_congr fun j => and_congr_right fun _ => exists_congr fun A => ?_
  exact and_iff_right_of_imp fun h => edge_mem tr hx h.1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
