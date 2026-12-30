import IU13BMountReplyMiddle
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
theorem new_post (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (fix : Still M f r₁) (bx : Holds p₀ h₀ r₁ X) (rm : M.mem R X)
    (hit : M.mem w (M.app f R))
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w))
    (law : PostLaw M R p₀.filter e₁.atoms.high e₁.atoms.cap (M.succ r₁.k) r₁.n r₁.l r₁.k r₁.t r₁.u M.empty r₁.s M.two p₀.book.Ranked p₀.posts p₀.edges p₀.reach p₀.score (NodeCode.offered M h₀ r₁) h₀) :
    Post M M.two (M.app f p₀.book.Ranked) (M.app f p₀.posts) (M.app f p₀.edges)
      (M.app f p₀.reach) (M.app f p₀.score)
      (NodeCode.offered M (M.app f h₀) (shiftAnswer M f r₁ w)) (M.app f h₀) (packet₀ (shiftAnswer M f r₁ w))
      (answered M (M.app f h₀) (shiftAnswer M f r₁ w)) := by
  have up := carry el tx tp rm bx.m1 bx.m2 bx.m3 bx.m4 bx.m5 bx.m6 bx.m7 bx.m8 bx.m9 bx.m10 bx.m11 bx.m12 bx.m13 bx.m14 bx.m15 bx.m16 bx.m17 bx.m18 bx.m19 law
  rw [fix.after,fix.date,fix.pointer,fix.length,fix.word,fix.first,fix.stem,fix.two,
    middle (w := w) el tx tp fix bx] at up
  obtain ⟨B,Z,eq,res⟩ := up w hit leg.2.2.1 leg.2.2.2.1 leg.2.2.2.2
  have be : B = packet₀ (shiftAnswer M f r₁ w) := eq
  subst B
  have ze := res.pair
  subst Z
  exact res

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
