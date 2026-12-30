import IU13BMountNearDuoSheetReaderPadRanks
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
variable {N : M.obj}

theorem landed_lists (src : LocalStage M X) (part : Fragment M N) (bound : Bounds M N)
    (tp : M.isTrans P) (old : HasLists M P P) (encl : Encloses M P M.omega ρ L) (lp : M.mem L P)
    (arrow : RelativeMap M C B Y j i ρ L l t)
    (land : Landed M X P C Y j i ρ K l t L N g)
    (wr : M.mem M.omega ρ) :
    HasLists M N N := by
  have labels : HasLists M N ρ := by
    intro s ms
    have ml : M.Map s M.omega L :=
      ⟨ms.1,fun a aw => ⟨arrow.region _ (ms.2 _ aw).1,(ms.2 _ aw).2⟩⟩
    exact land.shared _ (encl.2.2 _ (all_lists_below old (tp _ lp) _ ml) ml)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tab,_,plane,_⟩ := land.records
  obtain ⟨c,cq,id',same⟩ := plane.loc.choice (fun _ _ i y => y = i) (equal M 5 4)
    _ plane.crit _ plane.crit _ plane.crit (fun i ik => ⟨i,ik,rfl⟩)
  exact plane.lists src.lists part bound labels wr cq id' same
    (plane.seed_value tab.normal cq id' same)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
