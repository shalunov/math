import IU13BMountReplyCourse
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

theorem initial_law (turn : Turn p₀ h₀ r₁)
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) :
    PostLaw M R p₀.filter e₁.atoms.high e₁.atoms.cap (M.succ r₁.k) r₁.n r₁.l r₁.k r₁.t r₁.u M.empty r₁.s M.two p₀.book.Ranked p₀.posts p₀.edges p₀.reach p₀.score (NodeCode.offered M h₀ r₁) h₀ := by
  intro v hv link high cap
  have uv := ok v hv
  exact ⟨_,_,rfl,post (w := v) turn ⟨uv.1,uv.2.2.1,link,high,cap⟩⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
