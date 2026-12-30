import IU13BMountNearDuoSheetReaderRankDomains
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
variable {Q κ S' : M.obj} (cut₀ : RegularCut M X b H Q)
include cut₀ in
theorem endomap_below (q : Local M Q) (kq : M.mem κ Q) (fx : M.mem f X) (m : M.Map f κ κ) :
    M.mem f Q := by
  obtain ⟨U,uq,r⟩ := q.square kq
  apply cut₀.downward fx uq
  intro t tf
  obtain ⟨i,ik,rfl⟩ := m.1 _ tf
  exact (r _).mpr ⟨_,_,ik,(m.2 _ ik).1,rfl⟩

include cut₀ in
theorem table_below (loc : Local M X) (wb : M.mem M.omega b)
    (kb : M.mem κ b) (rb : M.mem ρ b)
    (t₁ : SourceTables M X κ ρ E F S K l r)
    (eq' : M.mem E Q) (fq : M.mem F Q) (sq : M.mem S Q) (kq : M.mem K Q) :
    SourceTables M Q κ ρ E F S K l r := by
  have low := cut₀.relative_local loc wb
  have a := cut₀.ordinals _ kb
  have c := cut₀.ordinals _ rb
  have d' := t₁.coordinates
  refine ⟨a,c,eq',fq,sq,kq,issued_below cut₀ low a c t₁.domains,?_,t₁.boolean,
    t₁.normal,t₁.cylinders,complete_below cut₀ loc wb a t₁.complete⟩
  exact ⟨endomap_below cut₀ low a d'.left d'.fst,endomap_below cut₀ low a d'.right d'.snd,
    d'.fst,d'.snd,d'.full,d'.cover⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


