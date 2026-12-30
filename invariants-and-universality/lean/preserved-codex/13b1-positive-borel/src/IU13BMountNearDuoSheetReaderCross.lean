import IU13BMountNearDuoSheetReaderSustained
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
theorem placed_rank (placed : Placed e u)
    (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (kw : M.mem k M.omega)
    (level : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (truth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats η) h (M.app e.payload u)) :
    M.mem δ η := by
  obtain ⟨l,β,g,lw,la,bt,db,gm,_,last,old⟩ := placed
  have arity := (map_at e.ar la).symm.trans (map_at e.ar ar)
  have sw := M.laws.infinity.1.2
  have eq := M.succ_inj lw kw (M.succ_inj (sw _ lw) (sw _ kw) arity)
  subst l
  exact (delta_transfer ut ar (sw _ kw) bt gm old (by rwa [last]) level hm truth).2

theorem placed_cross (placed : Placed e u) (sv : RuleSeven e)
    (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w (M.succ p))
    (pw : M.mem p M.omega)
    (high : M.atPair e.atoms.high w p) (cap : M.atPair e.atoms.cap w p)
    (start : e.atoms.node w M.empty M.empty)
    (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (here : e.atoms.node u s t) (hit : M.atPair e.atoms.exceeds u w) :
    ∃ β args σ f h, M.mem δ β ∧
      Crossing e w u (M.succ p) (M.succ (M.succ k)) (triple M β) (M.succ β) args σ f h ∧
      M.app h M.empty = M.app f M.empty ∧ M.app h (M.succ k) = β ∧
      M.mem (Policies.blank M) (M.app h M.empty) ∧ Indexed M k h ∧ Current.NodeAt M k s t h := by
  obtain ⟨η,ξ,args,σ,f,h,c⟩ := Witness.crossing wt wa ut ar hit
  have dξ := placed_rank placed ut ar kw c.nextLevel c.hm c.nextTruth
  have dη := (ordinal_le a₀.ord c.oldLevel).1 _ c.gap _ (below_top dξ)
  obtain ⟨β,db,rfl,rfl,top,found,empty,seen,node⟩ := c.marked sv wt wa pw c.oldLevel dη c.fm
    c.oldTruth high cap start kw sm tm here
  have data := placed.reread ut ar kw c.nextLevel dξ c.hm c.nextTruth
  have last := found.height kw data.1 top.1 c.hm node
  have eq := seen.tree kw empty data.1 data.2.1
  exact ⟨β,args,σ,f,h,db,c,eq,last,by rw [eq]; exact empty,data.1,node⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
