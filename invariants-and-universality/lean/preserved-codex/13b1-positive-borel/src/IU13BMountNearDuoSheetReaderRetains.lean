import IU13BMountNearDuoSheetReaderRankRelation
import IU13BMountNearDuoSheetReaderSupportedOffer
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
variable {π : M.obj}

variable {Aₛ Bₛ : Snapshot M}
variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)
def RankAnswers (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ D K : M.obj) :=
  ∀ X f h i models labels charts, ∀ r : Loom.GStarRound M,
    M.mem (probe M X f h i models labels charts r) D →
    Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts r →
    RankBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts r
      (M.app K (probe M X f h i models labels charts r))

theorem RecordedOpening.retains
    (op : RecordedOpening p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (ok : DefaultEmpty M) (clk : HistoryMark.GStarBinaryClock M Clock) :
    ∃ D K left right, RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right ∧
      RankAnswers p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ D K := by
  obtain ⟨l,r,keys⟩ := op.keys
  let Q := RankRelation p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀
  have code : ∀ i j : Nat, CodeWith M (fun s => Q (s i) (s j)) :=
    rank_relation ok p₀ I₀ E₀ Γ Catalog d _ τ₀ w₀
  obtain ⟨D,sub,tr,_,cl⟩ := CodeWith.pool (Q := Q) (code 1 0) (M.adjoin (M.pair l r) M.empty)
  have zero := sub _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))
  obtain ⟨K,map,pick⟩ := select_code (Q := Q) code D D zero cl
  have active : RankAnswers p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ D K := by
    intro X f h i ms ls cs turn mem cur
    obtain ⟨y,ans⟩ := cur.supported_offer op.1 clk
    obtain ⟨_,_,_,_,_,_,_,_,eq,selected⟩ := pick _ mem ⟨y,X,f,h,i,ms,ls,cs,turn,rfl,ans⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := probe_unique eq
    exact selected
  have pair : M.sub (M.pair l r) D := fun _ h => sub _ ((M.adjoin_iff _ _ _).mpr (.inl h))
  refine ⟨D,K,l,r,⟨keys,⟨tr,map,?_⟩,pair _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    pair _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),clk⟩,active⟩
  intro X f h i ms ls cs turn mem cur
  obtain ⟨P,F,H,N,g,j,v,ξ,m,l,c,a,b,_,eq,_,_,move,go⟩ := active X f h i ms ls cs turn mem cur
  exact ⟨P,F,H,N,g,j,v,ξ,m,l,c,a,b,eq,move,go⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
