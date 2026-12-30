import IU13BMountNearDuoSheetReaderRankChoice
import IU13BMountNearDuoSheetReaderRetains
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

variable (keep : RankAnswers p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ D K)
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

include sys keep ok run in
theorem RunSystem.rank_choice (nw : M.mem n M.omega) :
    ∃ q, RankChoice p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U n q := by
  obtain ⟨S,atS,fit⟩ := (sys.valid ok run _ nw).snapshot
  obtain ⟨_,_,log⟩ := run
  have qd := (log.1.2 _ nw).1
  have dr := log.2.2 _ nw
  unfold Snapshot.At Snapshot.key at atS
  rw [atS] at qd dr
  obtain ⟨b,inp⟩ := feed M Clock z S.turn.n
  obtain ⟨P,F,H,N,g,h,v,ξ,ms,ls,cs,l,r,π,eq,step,pin,joint,both⟩ :=
    keep _ _ _ _ _ _ _ _ (ordered_parts sys.book.trans qd).2 fit.chart
  obtain ⟨key,tag,flag,want,x,y,k,t,re,pick,_,turn,_⟩ := both _ inp.1
  have read : Draw M Clock K z S.key key :=
    ⟨S.bit,_,S.turn.n,b,_,rfl,⟨S.X,S.f,S.h,S.i,S.models,S.labels,S.charts,S.turn,rfl,rfl⟩,inp,rfl,
      P,F,H,N,g,h,v,ξ,ms,ls,cs,l,r,eq,tag⟩
  exact ⟨_,S,⟨x,N,h,y,k,ms,ls,cs,t⟩,atS,(dr.unique read).trans re,P,F,H,g,v,ξ,flag,want,π,
    rfl,⟨joint,pick,turn⟩,step,pin⟩

def SupportedRun (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G : M.obj) :=
  ∀ n, M.mem n M.omega → RankChoice p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U n (M.app G n)

include sys keep ok run in
theorem RunSystem.supported_arrows :
    ∃ G, Arrows p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G ∧ SupportedRun p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G := by
  obtain ⟨Y,G,m,all⟩ := choose_internal
    (P := RankChoice p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U) M.omega
    (code_rank_choice ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U 1 0) (fun _ iw => sys.rank_choice keep ok run iw)
  refine ⟨G,⟨⟨Y,m⟩,?_⟩,all⟩
  intro i iw
  obtain ⟨a,b,x,y,P,F,H,g,v,ξ,flag,want,π,eq,c,_,⟨_,pin⟩,_⟩ := all _ iw
  exact ⟨a,b,x,y,P,F,H,g,v,ξ,flag,want,π,eq,c,pin⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
