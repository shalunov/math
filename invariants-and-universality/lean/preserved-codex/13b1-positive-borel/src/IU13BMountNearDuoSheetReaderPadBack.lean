import IU13BMountNearDuoSheetReaderPadData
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

theorem pad_back (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (data : PadData e₁ Γ νH Catalog Table Z)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (zero : r₁.k = M.empty) :
    ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ f i r₁.k x ∧
      Back e₁ f Catalog Γ νH r₁.k r₁.s r₁.t M.empty r₁.u i x := by
  have m := now.stage.cut
  have k := now.stage.kit
  have path := now.stage.returns
  have reach := now.empty_reach empty zero Γ
  have ent := now.book.image
  have kw := now.move.legal.2.1
  obtain ⟨s,t,_⟩ := now.low zero
  obtain ⟨mark,mt,_⟩ := (e₁.auth _ _ _).mp now.book.node
  have rt := mt
  rw [s,t] at rt
  have sm : M.Map r₁.s r₁.k M.two := by rw [s,zero]; exact Calculus.empty_map M _
  obtain ⟨U,prov⟩ := data.prov
  unfold roomData at prov
  obtain ⟨_,hx,law⟩ := permits_in_odd m k.stock data.gx k.under prov wood sv p₀.guard.gap
    p₀.guard.bound tree empty kw sm now.move.legal.2.2.1 rt mt data.cat
  have twins := repeat_at_high m k.stock data.gx hx agree present kw now.book.node ent reach
  obtain ⟨x,short,xe⟩ := path.trim names k.stock wood hx kw now.book.below ent twins
  have dd : M.mem i (M.app f δ) := by rw [path.still]; exact now.book.below
  have cofinal := Branch.OnImage.answers law twins ent xe dd short
  exact ⟨x,short,xe,path.back k.stock cofinal rt mt sv kw⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
