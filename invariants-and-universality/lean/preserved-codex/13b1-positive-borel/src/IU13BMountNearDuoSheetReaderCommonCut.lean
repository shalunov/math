import IU13BMountNearDuoSheetReaderAgreementTests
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

structure CommonCut (M : ZFCModel.{0}) (δ i P X τ β C B : M.obj) : Prop where
  between : M.mem τ β
  upper : M.mem β i
  bound : M.mem β δ
  left : RankInaccessibleAt M P β
  right : RankInaccessibleAt M X β
  cp : M.mem C P
  cx : M.mem C X
  wc : WideRank M P β C
  wc' : WideRank M X β C
  bp : M.mem B P
  bx : M.mem B X
  wb : WideRank M P τ B
  wb' : WideRank M X τ B

theorem cut_of_pair (pair : PairRanks M δ τ P X L ρ β C B)
    (upper : M.mem β i) : CommonCut M δ i P X τ β C B := by
  obtain ⟨a,_,b,c,d',_,e',f',g',h',_,j',k',l',m'⟩ := pair
  exact ⟨a,upper,b,c,d',e',f',g',h',j',k',l',m'⟩

theorem CommonCut.square (cut : CommonCut M δ i P X τ β C B)
    (tp : M.isTrans P) (tx : M.isTrans X) (sp : Sheltered M P δ)
    (sx : Sheltered M X δ) : AgreeOn M P X τ τ := by
  have p := sp _ cut.bound cut.left _ cut.cp cut.wc
  have x := sx _ cut.bound cut.right _ cut.cx cut.wc'
  have tc := p.2.1 _ cut.between
  exact across_rank x p (tx _ cut.cx) (tp _ cut.cp) tc tc

theorem step_rank (wood : Woodin M δ)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (way : Passage p₀ I₀ E₀ d u R Z X N f h g h₀ r₁ i)
    (fix : ∀ z, M.mem z i → M.app g z = z)
    (ai : M.mem a i) (cx : M.mem C X) (wc : WideRank M X a C) :
    M.mem C N ∧ WideRank M N a C := by
  have tx := way.now.stage.cut.target
  have tn := way.next.cut.target
  obtain ⟨ix,_⟩ := sitting_level now.stage now.book.below
  have ax := tx _ ix _ ai
  obtain ⟨_,_,_,_,_,_,_,D,dx,wd⟩ := now.stage.pad_ranks wood _ now.book.below
  obtain ⟨eq,_,mem⟩ := now.rows _ now.book.below _ dx wd
  have cd := mem _ ai _ cx (now.rows _ (a₁.inc.1.1.1 _ now.book.below _ ai) _ cx wc).1.1
  rw [←eq.read] at cd
  have fixed := way.fixes _ cd
  have read : WideRank M N (M.app g a) (M.app g C) :=
    (transport_local (wide_code 0 1) way.step tx tn 1
      (push a (fun _ => C)) cx (fun k _ => push_read ax (fun _ => cx) k)).mp wc
  have cn := (way.step.1.2 _ cx).1
  rw [fixed] at cn read
  rw [fix _ ai] at read
  exact ⟨cn,read⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

