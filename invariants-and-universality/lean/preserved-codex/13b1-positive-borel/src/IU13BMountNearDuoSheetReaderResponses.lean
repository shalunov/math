import IU13BMountNearDuoSheetReaderAscending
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
variable {μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj}

def Responses (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h g h₀ : M.obj)
    (r₂ : Loom.GStarRound M) (v i ξ : M.obj) :=
  ∀ flag want, Pick M Clock r₂.n flag want → ∃ x y, ∃ r₃ : Loom.GStarRound M, ∃ k₀,
    Ascending p₀ I₀ E₀ f h g h₀ r₂ v flag want x y r₃ i ξ k₀

theorem responses (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z)

    (pref : Preferred p₀ I₀ E₀) (lm : M.mem p₀.labels Z) (dx : M.mem δ Z)
    (now : ImageTurn p₀ I₀ E₀ f h₀ r₂)
    (dom : M.atPair (M.app f e₁.atoms.domain) r₂.u i)
    (both : BothReplies p₀ h g r₂ i v ξ) :
    Responses p₀ I₀ E₀ f h g h₀ r₂ v i ξ := by
  intro flag want sel
  obtain ⟨b,y,r₃,nxt⟩ := relay_play m₀ m₁ comp step o rows pref now sel lm both.2.2.2.2.2
  exact ⟨b,y,r₃,ascending m₀ m₁ comp step o rows dx dom both.2.1 nxt⟩

theorem Responses.odd (act : Responses p₀ I₀ E₀ f h g h₀ r₂ v i ξ)
    (n : r₂.n = M.one) (first : M.app (M.app (M.app f p₀.book.Inputs) h₀) M.empty = b)
    (now : ImageTurn p₀ I₀ E₀ f h₀ r₂) :
    ∃ x y, ∃ r₃ : Loom.GStarRound M, ∃ k₀,
      Ascending p₀ I₀ E₀ f h g h₀ r₂ v M.one M.empty x y r₃ i ξ k₀ ∧
      M.atPair (M.app h p₀.first) (answered M (M.app g h₀) (shiftAnswer M g r₂ v)) (ready M y) ∧
      r₃.n = M.two ∧ M.app (M.app (M.app h p₀.book.Inputs) y) M.empty = b ∧
      M.app (M.app (M.app h p₀.book.Inputs) y) M.one = x := by
  have pick : Pick M Clock r₂.n M.one M.empty :=
    ⟨M.empty,M.laws.infinity.1.1,.inr ⟨by rw [n,p₀.scheme.clk.2.1]; rfl,rfl,rfl⟩⟩
  obtain ⟨x,y,r₃,k₀,ans⟩ := act _ _ pick
  have at₀ : M.mem M.empty r₂.n := by rw [n]; exact at_top _ _
  have m := now.legal.2.2.2.2.2.2.1
  have old := map_at ans.inputs (ans.prefixBits _ (m.2 _ at₀).2)
  exact ⟨x,y,r₃,k₀,ans,ans.internal (Ne.symm (tags M).1),
    ans.date.trans (congrArg M.succ n),old.trans first,by rw [←n]; exact ans.digit⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
