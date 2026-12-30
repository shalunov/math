import IU13BMountNearDuoSheetReaderCodeContinue
import IU13BMountNearDuoSheetReaderCodeReplies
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
def AdvanceChecks (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h g h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (v flag want x y : M.obj) (r₂ : Loom.GStarRound M) (i ξ k₀ : M.obj) :=
  Continuation p₀ I₀ E₀ h g h₀ r₁ v flag want x y r₂ ∧
  M.sub (M.app (M.app f p₀.book.Inputs) h₀) (M.app (M.app h p₀.book.Inputs) y) ∧
  M.sub (M.app g (M.app (M.app f p₀.book.Tape) h₀)) (M.app (M.app h p₀.book.Tape) y) ∧
  M.mem (M.app (M.app h p₀.score) (ready M y)) (M.app g (M.app (M.app f p₀.score) (ready M h₀))) ∧
  M.app (M.app h p₀.book.Prev) y = M.app g r₁.u ∧
  M.atPair (M.app h e₁.atoms.domain) r₂.u k₀ ∧ M.mem k₀ (M.app h δ) ∧
  M.Ordinal k₀ ∧ M.mem (M.app g i) k₀ ∧ M.mem ξ k₀

theorem code_ascending (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (I₀ E₀ : M.obj)
    (f h g h₀ n l k t u w a s v flag want x y n' l' k' t' u' w' a' s' i ξ k₀ : Nat) :
    CodeWith M (fun q => Ascending p₀ I₀ E₀ (q f) (q h) (q g) (q h₀) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q v) (q flag) (q want) (q x) (q y) ⟨q n',q l',q k',q t',q u',q w',q a',q s'⟩ (q i) (q ξ) (q k₀)) := by
  have test : CodeWith M (fun q => AdvanceChecks p₀ I₀ E₀ (q f) (q h) (q g) (q h₀) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q v) (q flag) (q want) (q x) (q y) ⟨q n',q l',q k',q t',q u',q w',q a',q s'⟩ (q i) (q ξ) (q k₀)) := by
    unfold AdvanceChecks ready
    apply CodeWith.both (code_continue ok p₀ I₀ E₀ h g h₀ n l k t u w a s v flag want x y n' l' k' t' u' w' a' s')
    playcode ok
  apply test.congr
  intro q
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨⟨a,b,c,d⟩,e,f,g,h,i,j⟩
  intro m
  exact ⟨m.toContinuation,m.prefixBits,m.tape,m.drop,m.previous,m.issued,m.below,m.ordinal,m.older,m.newer⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

