import IU13BMountNearDuoSheetReaderCommonCut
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
variable {N : M.obj} {r₂ : Loom.GStarRound M}

theorem CommonCut.forward (cut : CommonCut M δ i P X τ β C B)
    (wood : Woodin M δ)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (way : Passage p₀ I₀ E₀ d u R Z X N f h g h₀ r₁ i)
    (fix : ∀ z, M.mem z i → M.app g z = z)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    CommonCut M δ k₀ P N τ β C B := by
  have oi := ord_mem a₁.inc.1.1 now.book.below
  have ti := oi.1 _ cut.upper _ cut.between
  obtain ⟨cn,wcn⟩ := step_rank wood now way fix cut.upper cut.cx cut.wc'
  obtain ⟨bn,wbn⟩ := step_rank wood now way fix ti cut.bx cut.wb'
  have tx := now.stage.cut.target
  have tn := way.next.cut.target
  have ix := (sitting_level now.stage now.book.below).1
  have bx := tx _ ix _ cut.upper
  have ina : RankInaccessibleAt M N (M.app g β) :=
    (transport_local (native_rank_inaccessible_code 0) way.step tx tn 0
      (fun _ => β) bx (fun _ _ => bx)).mp cut.right
  rw [fix _ cut.upper] at ina
  have lo := way.step.ordinal_sub_image tx tn ix oi
  exact ⟨cut.between,ans.ordinal.1 _ ans.older _ (lo _ cut.upper),cut.bound,cut.left,ina,
    cut.cp,cn,cut.wc,wcn,cut.bp,bn,cut.wb,wbn⟩

theorem Landed.cut (land : Landed M X P C Y j i ρ K l t L N g)
    (stock : RegStock M X δ) (tx : M.isTrans X)
    (ib : M.mem i β) (bd : M.mem β δ) (ina : RankInaccessibleAt M X β)
    (cx : M.mem C X) (wc : WideRank M X β C)
    (arrow : RelativeMap M C B Y j i ρ L l t)
    (oρ : M.Ordinal ρ)
    (tests : AgreementTests M P δ C i j L ρ ξ)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    ∃ z A D, CommonCut M δ k₀ P N ξ z A D := by
  obtain ⟨z,A,D,pair⟩ := land.ranks stock tx ib bd ina cx wc arrow oρ tests
  exact ⟨z,A,D,cut_of_pair pair (ans.ordinal.1 _ ans.older _ (land.jump _ pair.2.1))⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

