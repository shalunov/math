import IU13BMountNearDuoSheetReaderReduceWorkshop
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
variable {π H' γ N Q Q' α' D' : M.obj}

theorem Retention.select (prev : Retention M δ Z Y H τ π σ)
    (w : Workshop M Z Y F H τ ρ δ β C L)
    (lz : Local M Z) (ly : Local M Y)
    (hist : History M P b H) (db : M.mem δ b) :
    ∃ α D, Workshop M Z Y F H τ ρ δ α D L ∧ SameImages M π σ α D := by
  have od := ord_mem hist.ord db
  obtain ⟨wt,tb,br,l,r,_⟩ := w.actual
  rcases prev with all|⟨γ,D,tg,gd,atD,fresh,prior⟩
  · exact ⟨β,C,w,shared_level all l r⟩
  have gb := hist.ord.1 _ db _ gd
  have bd := od.1 _ w.below _ br
  rcases ord_compare (ord_mem od bd) (ord_mem od gd) with sub|bg
  · obtain ⟨m,mg,first⟩ := fresh _ tg wt
    obtain ⟨a,ag,second⟩ := fresh _ mg (first.1.1 _ first.2.1 _ wt)
    obtain ⟨K,w'⟩ := w.reduce lz ly od (sub _ ag) second.2.1 first second
    exact ⟨a,K,w',lower_shared hist gb atD prior w'.actual.2.2.2.1 w'.actual.2.2.2.2.1 ag⟩
  exact ⟨β,C,w,lower_shared hist gb atD prior l r bg⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


