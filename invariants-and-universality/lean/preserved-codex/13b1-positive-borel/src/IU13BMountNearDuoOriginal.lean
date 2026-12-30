import IU13BMountNearDuoGoverns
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

variable {Table : M.obj}

theorem original
    (pr : ProgramAt a₁ (M.succ k) c Require)
    (bt : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (tree : M.mem Tree (M.app Tower νL))
    (kd : M.mem (operand a₁ (M.succ k)) (M.app W δ))
    (cat : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g)) :
    Governs M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Table Tree k νH (M.succ νH)
      (M.succ k) (M.succ (M.succ k)) δ e₁.atoms.types e₁.atoms.domain e₁.atoms.arity a₁.F
      Γ (M.ordered s t) (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (operand a₁ (M.succ k)) c := by
  intro X hit vm u ut d dd x xt input B xb tag
  obtain ⟨ud,xd,ua,xa,⟨η,H,Sat,C,P,g,eq,rh,ss,lc,pb,gm,sl,truth,_⟩,b,l,ub,xc,rc⟩ := input
  rw [←map_at e₁.pm ub,←map_at e₁.pm xc] at rc
  obtain ⟨f,fm,tu,ht⟩ := e₁.read_entry (k := k) (X := X) (u := u) (α := νH)
    ⟨η,H,Sat,C,P,g,eq,rh,ss,lc,pb,gm,sl,truth⟩
  have fx := upper_short ut xt ua xa ud xd ht rc
  rw [←map_at e₁.pm xb] at tag ⊢
  obtain ⟨A,au,am,fr⟩ := front a₁ bt gap kw tree vm hit fm tu
  have moves := applies pr bt dh dd kd fm ((fx _).mp tag).2 au am fr
  obtain ⟨_,r⟩ := a₁.lev.1
  exact ⟨_,_,_,f,_,(r.2 _ bt).2,(a₁.satMap.2 _ bt).2,(e₁.lm.2 _ xt).2,
    (e₁.pm.2 _ xt).2,fm,slots_iff.mpr tu,fx,rfl,(cat _ _ _ dd (M.laws.infinity.1.2 _ kw) fm).mpr moves⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
