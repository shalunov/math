import IU13BMountReplyInput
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

structure Taken (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P w flag want x y : M.obj) : Prop where
  choice : Advanced p₀ h₀ r₁ f P w flag want x y
  below : M.mem (M.app (M.app f p₀.score) (ready M y)) (M.app f (M.app p₀.score (ready M h₀)))
  extended : M.sub (M.app (M.app f p₀.book.Tape) (M.app f h₀)) (M.app (M.app f p₀.book.Tape) y)
  last : M.atPair (M.app (M.app f p₀.book.Tape) y) r₁.n
      (packet₀ (NativeGstar.withRaw (shiftAnswer M f r₁ w) x))
  inputs : M.Map (M.app (M.app f p₀.book.Inputs) y) (M.succ r₁.n) M.two
  bit : M.app (M.app (M.app f p₀.book.Inputs) y) r₁.n = x

def full_box (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M) (U : M.obj) : M.obj :=
  offered M (tables p₀ h₀ r₁ (offered M U p₀.labels p₀.book.Y p₀.book.InputsT))
    p₀.filter e₁.atoms.subtype r₁.u

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
