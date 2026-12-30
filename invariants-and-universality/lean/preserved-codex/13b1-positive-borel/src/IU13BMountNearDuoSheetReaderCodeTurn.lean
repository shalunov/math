import IU13BMountNearDuoSheetReaderReducedTurn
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
def TurnTests (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h : M.obj)
    (r : Loom.GStarRound M) :=
  (M.mem h (M.app f p₀.book.H)) ∧
  (M.mem (ready M h) (M.app f I₀)) ∧
  (r.n = M.app (M.app f p₀.book.Length) h) ∧
  (M.mem r.l M.omega) ∧
  (M.app (M.app f p₀.first) (ready M h) = NodeCode.offered M h r) ∧
  (M.mem (NodeCode.offered M h r) (M.app f I₀)) ∧
  (M.mem (M.app (M.app f p₀.score) (NodeCode.offered M h r))
    (M.app (M.app f p₀.score) (ready M h))) ∧
  (Loom.GStarII (shiftedAtoms e₁ f) r M.two (M.app (M.app f p₀.book.Prev) h)
    (M.app (M.app f p₀.book.Lens) h) (M.app (M.app f p₀.book.Words) h)
    (M.app (M.app f p₀.book.Subtypes) h) (M.app (M.app f p₀.book.Inputs) h)) ∧
  (M.mem r.u (M.app f E₀))

theorem code_turn (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ : M.obj) (f h n l k t u w x s : Nat) :
    CodeWith M (fun q => ImageTurn p₀ I₀ E₀ (q f) (q h)
      ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) := by
  have test : CodeWith M (fun q => TurnTests p₀ I₀ E₀ (q f) (q h)
      ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) := by
    simp only [TurnTests,NodeCode.offered,ready,NativeGstar.IITriple,Loom.GStarII,Loom.GStarNonroot,
      Loom.GStarPred,shiftedAtoms,NativeGstar.ActualPayloadNode]
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ => ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩,fun c => ⟨c.hist,c.active,c.date,c.pointer,c.move,c.issued,c.decrease,c.legal,c.accepted⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
