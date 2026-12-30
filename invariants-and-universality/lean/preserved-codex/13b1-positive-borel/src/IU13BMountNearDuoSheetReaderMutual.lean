import IU13BMountNearDuoSheetReaderApplyOld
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
variable {r₂ : Loom.GStarRound M}
def Mutual (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty)
    (shift U Zero Ω δ₁ Rank Sats Lang Pay w u p q k s t d τ : M.obj) :=
  ∃ b, M.mem b U ∧ ∃ i, M.mem i U ∧ ∃ j, M.mem j U ∧ ∃ l, M.mem l U ∧
  ∃ V, M.mem V U ∧ ∃ L, M.mem L U ∧ ∃ a, M.mem a U ∧ ∃ π, M.mem π U ∧
  ∃ f, M.mem f U ∧ ∃ h, M.mem h U ∧
    M.mem δ₁ b ∧ i = M.succ b ∧ j = M.succ i ∧ l = M.succ j ∧ M.sub p q ∧
    Tested M U Ω Rank Sats Lang Pay w l f V ∧ Tested M U Ω Rank Sats Lang Pay u i h L ∧
    Spell M p q L h a π f ∧ Site M U Zero L k s t b f h ∧
    ShiftStretch a₁ shift L (M.succ k) d h ∧
    ShiftStretch a₁ shift V p τ f

def BothSides (e₁ : Equipped a₁ Tree Subtype High Cap) (f P : M.obj)
    (k w τ : M.obj) (r₂ : Loom.GStarRound M) (k₀ : M.obj) :=
  Mutual a₁ f P M.empty M.omega (M.app f δ) (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) w r₂.u
    (M.succ (M.succ k)) (M.succ (M.succ r₂.k)) r₂.k r₂.s r₂.t k₀ τ

theorem both_sides {r₃ : Loom.GStarRound M}
    (m : AtCut e₁ d u R Z P f) (stock : Supplies p₀ I₀ E₀ Z)
    (stable : Stable a₁) (kw : M.mem r₃.k M.omega)
    (ent : Entered e₁ f τ (M.succ r₃.k) r₃.w)
    (cpl : Coupled a₁ (M.succ r₃.k) c (tuning a₁ (M.succ r₃.k)) run_test)
    (hit : M.mem (sample a₁ (M.succ r₃.k) c τ) (M.app e₁.payload r₃.w))
    (active : Active e₁ f P r₂ r₃ k₀) : BothSides e₁ f P r₃.k r₃.w τ r₂ k₀ := by
  have law := transfer_old m stock stable (M.laws.infinity.1.2 _ kw) cpl
  have dm := image_map m.arrow m.source m.target m.types stock.dx m.dom e₁.dm
  have td := (pair_domain dm ent.2.1).2
  obtain ⟨β,bp,_,sp,_,jp,_,lp,V,vp,H,hp,a,ap,π,pp,g,gp,h,up,db,rfl,rfl,rfl,sub,old,new,spell,site,move⟩ := active
  exact ⟨β,bp,_,sp,_,jp,_,lp,V,vp,H,hp,a,ap,π,pp,g,gp,h,up,db,rfl,rfl,rfl,sub,old,new,spell,site,move,
    apply_old law ent hit td jp lp gp vp (below_top (below_top db)) old⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
