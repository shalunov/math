import IU13BMountNearDuoSheetReaderCrossCut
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
theorem recover_cross
    (old : Tested M U M.omega Tower a₁.sats e₁.lang e₁.payload w (triple M β) g V)
    (new : Tested M U M.omega Tower a₁.sats e₁.lang e₁.payload u (M.succ β) h H)
    (sub : M.sub p n) (spell : Spell M p n H h args σ g) :
    Crossing e₁ w u p n (triple M β) (M.succ β) args σ g h := by
  obtain ⟨_,_,_,_,_,_,orank,os,ol,op,gm,gt⟩ := old
  obtain ⟨_,_,_,_,_,_,nrank,ns,nl,np,hm,ht⟩ := new
  have bt := (pair_domain a₁.lev.1.choose_spec orank.1).1
  have lt := (pair_domain a₁.lev.1.choose_spec nrank.1).1
  rw [←orank.read] at gm
  rw [←nrank.read] at hm spell
  rw [←os.read,←ol.read,←op.read] at gt
  rw [←ns.read,←nl.read,←np.read] at ht
  obtain ⟨am,pr,front,ord⟩ := spell
  refine ⟨bt,lt,at_top _ _,gm,hm,am,sub,pr,?_,?_,gt,ht⟩
  · intro i ip
    obtain ⟨xu,pair⟩ := am.2 _ (sub _ ip)
    exact (map_at gm (front i ip _ xu pair)).symm
  intro i ni
  obtain ⟨jn,ij⟩ := pr.1.2 _ ni
  obtain ⟨xu,jx⟩ := am.2 _ jn
  exact map_at hm (ord i ni _ jn _ xu ij jx)

theorem recover_slots (hm : M.Map h M.omega H)
    (site : Site M U M.empty H k s t β g h) :
    Indexed M k h ∧ M.app h (M.succ k) = β := by
  obtain ⟨_,_,_,_,_,_,_,_,_,xm,⟨_,slots,_,rfl,last⟩,_⟩ := site
  refine ⟨?_,map_at hm last⟩
  intro i ik
  obtain ⟨_,_,rfl,rfl,hit⟩ := slots _ _ ik (xm.2 _ ik).2
  exact ⟨_,map_at hm hit⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
