import IU13BMountNearDuoSheetReaderBookExists
import IU13BMountNearDuoSheetReaderBookRelation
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

structure UniformBook (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ D K : M.obj) : Prop where
  trans : M.isTrans D
  table : M.Map K D D
  answer : ∀ X f h i models labels charts, ∀ r : Loom.GStarRound M,
    M.mem (probe M X f h i models labels charts r) D →
    Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts r →
    RoundBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h i models labels charts r
      (M.app K (probe M X f h i models labels charts r))

theorem RecordedData.uniform
    (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (ok : DefaultEmpty M) (clk : HistoryMark.GStarBinaryClock M Clock) (S : M.obj) :
    ∃ D K, M.sub S D ∧ UniformBook p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ D K := by
  let Q := BookRelation p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀
  have code : ∀ i j : Nat, CodeWith M (fun r => Q (r i) (r j)) :=
    book_relation ok p₀ I₀ E₀ Γ Catalog d _ τ₀ w₀
  obtain ⟨D,sub,td,_,cl⟩ := CodeWith.pool (Q := Q) (code 1 0) (M.adjoin S M.empty)
  have zero := sub _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))
  obtain ⟨K,map,pick⟩ := select_code (Q := Q) code D D zero cl
  refine ⟨D,K,fun _ h => sub _ ((M.adjoin_iff _ _ _).mpr (.inl h)),td,map,?_⟩
  intro X f h i models labels charts r mem cur
  obtain ⟨y,ans⟩ := cur.offer o clk
  obtain ⟨X',f',h',i',m',l',c',r',eq,selected⟩ := pick _ mem
    ⟨y,X,f,h,i,models,labels,charts,r,rfl,ans⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := probe_unique eq
  exact selected
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

