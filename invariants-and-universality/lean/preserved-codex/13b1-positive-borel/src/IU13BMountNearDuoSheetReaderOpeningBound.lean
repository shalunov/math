import IU13BMountNearDuoSheetReaderScoreBook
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


variable {Q S₀ : M.obj}

structure ScoreFrame (p₀ : Policy e₁ Clock νH) (Q S H : M.obj) : Prop where
  rank : ∃ α β V, M.Ordinal β ∧ levels M β V ∧ M.mem α (M.succ β) ∧ Q = M.app V α
  trans : M.isTrans Q
  tall : M.mem δ Q
  base : M.mem (M.app W δ) Q
  tree : M.mem Tree Q
  labels : M.mem p₀.labels Q
  covers : ∀ i c X, M.mem i M.omega → M.sub X (M.app W δ) → M.Map c X Q → M.mem (M.ordered i c) S
  book : ScoreBook M S H

theorem prepare (p₀ : Policy e₁ Clock νH) : ∃ Q S H, ScoreFrame p₀ Q S H := by
  obtain ⟨α,β,V,o,v,m,da,h⟩ := Arena.above a₁.inc.1.1
    (M.ordered (M.app W δ) (M.ordered Tree p₀.labels))
  have ab := below_top (below_le o m (at_top _ _))
  have tr := v.trans o ab
  obtain ⟨pool,pair⟩ := ordered_parts tr h
  obtain ⟨tree,lab⟩ := ordered_parts tr pair
  obtain ⟨R,r⟩ := M.cartesian (M.app W δ) (M.app V α)
  obtain ⟨S,s⟩ := M.cartesian M.omega (M.power R)
  obtain ⟨H,book⟩ := score_book M S
  refine ⟨M.app V α,S,H,⟨_,_,_,o,v,ab,rfl⟩,tr,v.ordinals o ab _ da,pool,tree,lab,?_,book⟩
  intro i c X iw sub mc
  refine (s _).mpr ⟨_,_,iw,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro y yc
  obtain ⟨x,hx,rfl⟩ := mc.1 _ yc
  exact (r _).mpr ⟨_,_,sub _ hx,(mc.2 _ hx).1,rfl⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
