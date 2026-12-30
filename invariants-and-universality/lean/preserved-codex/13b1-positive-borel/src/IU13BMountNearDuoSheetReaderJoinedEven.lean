import IU13BMountNearDuoSheetReaderMounted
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

def JoinedEven (M : ZFCModel.{0}) (δ Z X f P N g h i ξ : M.obj) :=
  (∀ a, M.mem a Z → M.app h a = M.app g (M.app f a)) ∧
    ∃ ρ β C B Y j l t L, M.mem ξ ρ ∧ Mounted M δ X P i ρ β C B Y j l t L N g

theorem RecordedChoice.even
    (step : RecordedChoice p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i z models labels N g h v ξ P F H) :
    JoinedEven M δ (M.app V μ) X f P N g h i ξ := by
  obtain ⟨_,β,C,B,word,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ρ,L,Y,j,l,t,A,rd,br,xr,lp,yp,jp,lc,tc,
    _,_,_,_,di,land,_,_,_,way,_⟩ := step
  obtain ⟨_,_,pair⟩ := word.2.2.2
  have now := way.now
  have wi := (ord_mem a₁.inc.1.1 now.book.below).1 _ now.older _ now.stage.cut.strong.2.1
  have odd := word.2.2.1.1
  exact ⟨way.comp,ρ,β,C,B,Y,j,l,t,L,xr,mounted (cut_of_pair pair pair.2.1)
    now.stage.cut.target odd.cut.target now.stage.insideδ odd.insideδ wi rd br lp yp jp lc tc
    (ord_mem a₁.inc.1.1 rd) di land⟩

theorem code_even (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ) (Z : M.obj)
    (X f P N g h i ξ : Nat) :
    CodeWith M (fun q => JoinedEven M δ Z (q X) (q f) (q P) (q N) (q g) (q h) (q i) (q ξ)) := by
  unfold JoinedEven
  apply CodeWith.both
  · playcode ok
  repeat' first
  | apply code_mounted ok od
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.mem
  | apply param_var
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

