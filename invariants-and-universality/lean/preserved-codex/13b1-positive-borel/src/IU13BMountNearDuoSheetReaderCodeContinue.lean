import IU13BMountNearDuoSheetReaderChartedState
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
def ContinueTest (p₀ : Policy e₁ Clock νH) (I₀ E₀ h g h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (v flag want x y : M.obj) (r₂ : Loom.GStarRound M) :=
  (M.mem x M.two) ∧
  (flag = M.empty → x = want) ∧
  (flag ≠ M.empty →
    M.atPair (M.app h p₀.first) (answered M (M.app g h₀) (shiftAnswer M g r₁ v)) (ready M y)) ∧
  (M.atPair (M.app h p₀.raw) (enterBit M (M.app g h₀) (shiftAnswer M g r₁ v) x) y) ∧
  (M.atPair (M.app h p₀.edges) (answered M (M.app g h₀) (shiftAnswer M g r₁ v)) (ready M y)) ∧
  (M.mem (M.app (M.app h p₀.score) (ready M y)) (M.app (M.app h p₀.score) (ready M (M.app g h₀)))) ∧
  (M.sub (M.app (M.app h p₀.book.Tape) (M.app g h₀)) (M.app (M.app h p₀.book.Tape) y)) ∧
  (M.atPair (M.app (M.app h p₀.book.Tape) y) r₁.n
      (packet₀ (NativeGstar.withRaw (shiftAnswer M g r₁ v) x))) ∧
  (M.Map (M.app (M.app h p₀.book.Inputs) y) (M.succ r₁.n) M.two) ∧
  (M.app (M.app (M.app h p₀.book.Inputs) y) r₁.n = x) ∧
  (ImageTurn p₀ I₀ E₀ h y r₂) ∧
  (r₂.n = M.succ r₁.n)

theorem code_continue (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (I₀ E₀ : M.obj)
    (h g h₀ n l k t u w a s v flag want x y n' l' k' t' u' w' a' s' : Nat) :
    CodeWith M (fun q => Continuation p₀ I₀ E₀ (q h) (q g) (q h₀) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q v) (q flag) (q want) (q x) (q y) ⟨q n',q l',q k',q t',q u',q w',q a',q s'⟩) := by
  have p : CodeWith M (fun q => ContinueTest p₀ I₀ E₀ (q h) (q g) (q h₀) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q v) (q flag) (q want) (q x) (q y) ⟨q n',q l',q k',q t',q u',q w',q a',q s'⟩) := by
    simp only [ContinueTest,answered,enterBit,packet₀,Loom.packet,NativeGstar.withRaw,shiftAnswer,ready]
    playcode ok
    all_goals apply code_turn ok p₀ I₀ E₀
  exact p.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ => ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩,fun c => ⟨c.bit,c.external,c.internal,c.raw,c.edge,c.down,c.extendsTape,c.last,c.inputs,c.digit,c.next,c.date⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

