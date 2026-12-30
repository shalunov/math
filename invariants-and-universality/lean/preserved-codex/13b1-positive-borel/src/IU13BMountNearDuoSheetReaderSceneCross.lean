import IU13BMountNearDuoSheetReaderRecoverCross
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
theorem scene_cross
    (qw : M.mem q M.omega)
    (cpl : Coupled a₁ q c (tuning a₁ q) run_test)
    (td : M.mem τ δ)
    (paid : M.mem (sample a₁ q c τ) (M.app e₁.payload w))
    (scene : Scene M U M.empty M.omega δ Tower a₁.sats e₁.lang e₁.payload w u
      (M.succ q) n k s t) :
    ∃ β args σ g h, M.mem δ β ∧
      Crossing e₁ w u (M.succ q) n (triple M β) (M.succ β) args σ g h ∧
      MovesAt a₁ (M.succ (M.succ β)) τ (M.succ q) g ∧
      Indexed M k h ∧ M.app h (M.succ k) = β := by
  obtain ⟨β,bp,_,sp,_,jp,_,lp,V,vp,H,_,a,_,π,_,g,gp,h,_,db,rfl,rfl,rfl,sub,old,new,spell,site⟩ := scene
  have cr := recover_cross old new sub spell
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hm,_⟩ := new
  refine ⟨β,a,π,g,h,db,cr,?_,recover_slots hm site⟩
  obtain ⟨S,sm,_,_,_,_,rank,sat,_,pay,gm,truth⟩ := old
  rw [pay.read] at paid
  have power := measures (Z := U) qw cpl _ td _ jp _ lp _ vp _ sm _ gp rfl
    (below_top (below_top db)) rank.1 sat.1 gm ((truth _).mp paid).2
  rw [←rank.read] at gm power
  obtain ⟨t,tu,⟨_,_,bound⟩,keep⟩ := power
  refine ⟨t,tu,?_,bound⟩
  intro i iq
  obtain ⟨x,_,ix,_,_,holds⟩ := keep _ iq
  rwa [map_at gm ix]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
