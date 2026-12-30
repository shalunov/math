import IU13BMountWitnessPreserve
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

structure Post (N : ZFCModel.{0}) (H Ranked Posts Edges Reach Score Mid h b Z : N.obj) : Prop where
  record : N.atPair Ranked h b
  saved : N.mem (N.ordered h b) Posts
  step : N.atPair Edges Mid Z
  active : N.mem Z Reach
  lower : ∃ i j, N.atPair Score Z i ∧ N.atPair Score Mid j ∧ N.mem i j
  pair : Z = N.ordered H (N.ordered h b)

theorem post (turn : Turn p₀ h₀ r₁)
    (leg : Loom.GStarI (e₁.selected p₀.filter).atoms (respond r₁ w)) :
    Post M M.two p₀.book.Ranked p₀.posts p₀.edges p₀.reach p₀.score (NodeCode.offered M h₀ r₁) h₀
      (packet₀ (respond r₁ w)) (answered M h₀ (respond r₁ w)) := by
  let r := respond r₁ w
  have xb : M.mem r.x e₁.atoms.X := by rw [e₁.bx]; exact below_top (at_top M M.empty)
  have ii := (p₀.guard.legal p₀.filter r).mpr
    (show Loom.GStarII e₁.atoms r M.two (M.app p₀.book.Prev h₀) (M.app p₀.book.Lens h₀)
      (M.app p₀.book.Words h₀) (M.app p₀.book.Subtypes h₀) (M.app p₀.book.Inputs h₀) ∧
      ExactAt e₁ νH r.u from ⟨turn.legal,turn.actual⟩)
  obtain ⟨hr,move⟩ := p₀.scheme.register r turn.hist turn.date turn.pointer ii leg.1 xb
  obtain ⟨_,zp,_,edge⟩ := p₀.scheme.response r rfl hr leg move
  have key := (p₀.scheme.key move).2.2
  have notTurn := (p₀.scheme.graph.answer key).2
  obtain ⟨hit,lt⟩ := p₀.scheme.policies.open_other turn.issued notTurn zp edge
  have mem := (p₀.scheme.data.posts _).mpr ⟨_,_,turn.hist,(p₀.scheme.ranked hr).2.1,rfl⟩
  have ranks := p₀.scheme.policies.ranked.2.2.1.map
  exact ⟨hr,mem,edge,hit,⟨_,_,(ranks.2 _ hit).2,(ranks.2 _ turn.issued).2,lt⟩,rfl⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
