import IU13BMountNearDuoSheetReaderFunctional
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

theorem root_tested (m : AtCut e₁ d u R Z P f) (stock : Resources p₀ I₀ E₀ Z)
    (low : LowRoot e₁ f r₂) (zero : r₂.k = M.empty) :
    ∃ g Ht, M.mem g P ∧ M.mem Ht P ∧ M.mem (M.succ (M.app f νL)) P ∧
      Tested M P M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) r₂.u (M.succ (M.app f νL)) g Ht ∧
      Slots M M.empty (M.app f Tree) M.empty M.empty (M.app f νL) g := by
  obtain ⟨_,_,_,Ht,S,C,B,g,rfl,rh,ss,lc,pb,gm,sl,truth,c,cb⟩ := low zero
  have el := m.arrow
  have tp := m.target
  obtain ⟨ep,hp⟩ := cell tp (el.1.2 _ stock.rz).1 rh
  have sp := (cell tp (el.1.2 _ stock.sz).1 ss).2
  have cp := (cell tp (el.1.2 _ stock.lz).1 lc).2
  have bp := (cell tp (el.1.2 _ m.pay).1 pb).2
  have gp := (cell tp sp ((truth _).mp cb).2).2
  exact ⟨g,Ht,gp,hp,ep,⟨S,sp,C,cp,B,bp,
    image_val el m.source tp stock.rz a₁.lev.1.choose_spec rh,
    image_val el m.source tp stock.sz a₁.satMap ss,
    image_val el m.source tp stock.lz e₁.lm lc,
    image_val el m.source tp m.pay e₁.pm pb,gm,truth⟩,sl⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
