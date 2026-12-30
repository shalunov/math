import IU13BMountNearDuoSheetReaderPriorInputs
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

structure NextMove (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h g h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (v flag want x y : M.obj) (r₂ : Loom.GStarRound M) : Prop
    extends Continuation p₀ I₀ E₀ h g h₀ r₁ v flag want x y r₂ where
  prefixBits : M.sub (M.app (M.app f p₀.book.Inputs) h₀) (M.app (M.app h p₀.book.Inputs) y)
  tape : M.sub (M.app g (M.app (M.app f p₀.book.Tape) h₀)) (M.app (M.app h p₀.book.Tape) y)
  drop : M.mem (M.app (M.app h p₀.score) (ready M y))
    (M.app g (M.app (M.app f p₀.score) (ready M h₀)))

theorem relay_play (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z) (pref : Preferred p₀ I₀ E₀)
    (now : ImageTurn p₀ I₀ E₀ f h₀ r₁) (sel : Pick M Clock r₁.n flag want)
    (lm : M.mem p₀.labels Z)
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) h) (shiftAnswer M g r₁ v)) :
    ∃ x y, ∃ r₂ : Loom.GStarRound M, NextMove p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ := by
  have action := relay_react m₀ m₁ comp step o rows pref now sel
  obtain ⟨b,y,r₂,c⟩ := continue_image m₁ o rows pref leg action
  have hist := image_mem step m₀.target m₁.target (m₀.arrow.1.2 _ o.d18).1 now.hist
  rw [←comp _ o.d18] at hist
  have keep := consistent_image m₁ o rows hist c.next.hist c.extendsTape
  rw [prior_inputs m₀ m₁ comp step o rows now] at keep
  have old := c.extendsTape
  rw [(composite_read m₀ m₁ comp step o.d18 rows.tapes rows.tape p₀.scheme.mount.tape now.hist).2] at old
  have drop := c.down
  rw [prior_score m₀ m₁ comp step o rows lm now pref] at drop
  exact ⟨b,y,r₂,c,keep,old,drop⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
