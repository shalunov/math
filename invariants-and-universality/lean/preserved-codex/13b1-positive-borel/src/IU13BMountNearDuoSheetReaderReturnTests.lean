import IU13BMountNearDuoSheetReaderFiledTests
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
def ReturnTests (e₁ : Equipped a₁ Tree Subtype High Cap)
    (f Catalog k s t X d x y ξ w : M.obj) :=
  (M.mem y ξ) ∧
  (M.mem d ξ) ∧
  (M.mem ξ δ) ∧
  (M.mem w e₁.atoms.types) ∧
  (M.atPair e₁.atoms.domain w ξ) ∧
  (M.atPair e₁.atoms.arity w (M.succ (M.succ k))) ∧
  (w = Rule5.token M ξ (M.succ k) (M.app e₁.payload w)) ∧
  (e₁.atoms.node w M.empty M.empty) ∧
  (e₁.atoms.node w s t) ∧
  (M.atPair e₁.atoms.high w (M.succ k)) ∧
  (M.atPair e₁.atoms.cap w (M.succ k)) ∧
  (Entered e₁ f ξ (M.succ k) w) ∧
  (M.atPair (M.app f e₁.atoms.exceeds) w x) ∧
  (ElasticRead M (M.app f e₁.payload) (M.app f e₁.atoms.arity)
    (M.app f a₁.largest) (M.app f a₁.inside) (M.app f a₁.inacc) (M.app f a₁.stretch) w) ∧
  (LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree)
    k X (M.app f νL) (triple M (M.app f νL)) w ξ (M.app e₁.payload w) (M.succ (M.succ k)))
theorem code_returned (ok : DefaultEmpty M) (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Catalog : M.obj) (f k s t H i x y τ w : Nat) :
    CodeWith M (fun q => Returned e₁ (q f) Catalog (q k) (q s) (q t) (q H) (q i) (q x) (q y) (q τ) (q w)) := by
  have test : CodeWith M (fun q => ReturnTests e₁ (q f) Catalog (q k) (q s) (q t) (q H) (q i) (q x) (q y) (q τ) (q w)) := by
    simp only [ReturnTests, e₁.auth, NativeGstar.ActualPayloadNode, Rule5.token, Entered,
      ElasticRead, Rule5ElasticToken, LowerRecord, Slots, Loom.typeTruth, triple]
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ => ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩,fun c => ⟨c.above,c.past,c.small,c.registered,c.dom,c.arity,c.token,c.blank,c.current,c.high,c.cap,c.entry,c.exceeds,c.elastic,c.lower⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

