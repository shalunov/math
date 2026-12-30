import IU13BMountReplyShift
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

structure Trace (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r : Loom.GStarRound M) (x h' : M.obj) : Prop where
  bit : M.mem x M.two
  target : M.mem h' p₀.book.H
  step : M.atPair p₀.raw (enterBit M h₀ r x) h'
  edge : M.atPair p₀.edges (answered M h₀ r) (ready M h')
  reached : M.mem (ready M h') p₀.reach
  drop : M.mem (M.app p₀.score (ready M h')) (M.app p₀.score (answered M h₀ r))
  length : M.app p₀.book.Length h' = M.succ r.n
  sub : M.sub (M.app p₀.book.Tape h₀) (M.app p₀.book.Tape h')
  stamp : M.app (M.app p₀.book.Tape h') r.n = packet₀ (NativeGstar.withRaw r x)
  raw : Loom.GStarRaw e₁.atoms (NativeGstar.withRaw r x) (M.app p₀.book.Inputs h')

theorem trace (hr : M.atPair p₀.book.Ranked h₀ (packet₀ r₂))
    (edge : M.atPair p₀.edges (answered M h₀ r₂) y)
    (reach : M.mem y p₀.reach)
    (lt : M.mem (M.app p₀.score y) (M.app p₀.score (answered M h₀ r₂))) :
    ∃ x h', y = ready M h' ∧ Trace p₀ h₀ r₂ x h' := by
  obtain ⟨x,s,m,hh,eq,raw,len,sub,top,r⟩ := p₀.scheme.finish hr edge
    (p₀.scheme.policies.exactG.1 _ reach)
  have b : M.mem x e₁.atoms.X := m
  rw [e₁.bx] at b
  subst y
  exact ⟨x,s,rfl,b,hh,raw,edge,reach,lt,len,sub,top,r⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
