import IU13BMountNearDuoSheetReaderCodeTurn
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
def CertCells (M : ZFCModel.{0}) (T A H C Pay Marks k w : M.obj) :=
  (M.mem w T) ∧
  (M.atPair A w (M.succ (M.succ k))) ∧
  (M.atPair H w (M.succ k)) ∧
  (M.atPair C w (M.succ k)) ∧
  (NativeGstar.ActualPayloadNode M Pay Marks w M.empty M.empty)

theorem cert_iff (T A H C Pay Marks k w : M.obj) :
    Cert M T A H C Pay Marks k w ↔ CertCells M T A H C Pay Marks k w :=
  Iff.symm (⟨fun ⟨h0,h1,h2,h3,h4⟩ => ⟨h0,h1,h2,h3,h4⟩,fun c => ⟨c.registered,c.arity,c.high,c.cap,c.blank⟩⟩)

def FiledTests (e₁ : Equipped a₁ Tree Subtype High Cap) (f T B j : M.obj)
    (r₃ : Loom.GStarRound M) :=
  (M.atPair T j (Loom.packet r₃)) ∧
  (M.mem r₃.n M.omega) ∧
  (M.mem r₃.l M.omega) ∧
  (M.mem r₃.k M.omega) ∧
  (M.Map r₃.t r₃.k M.omega) ∧
  (M.Map r₃.s r₃.k M.two) ∧
  (M.mem r₃.x M.two) ∧
  (M.mem r₃.w B) ∧
  (ImageCert e₁ f r₃.k r₃.w)

theorem code_tabled (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (f h i j n l k t u w x s : Nat) :
    CodeWith M (fun q => Tabled e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h))
      (M.app (M.app (q f) W) (q i)) (q j) ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) := by
  have test : CodeWith M (fun q => FiledTests e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h))
      (M.app (M.app (q f) W) (q i)) (q j) ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) := by
    simp only [FiledTests,Loom.packet,ImageCert,cert_iff,CertCells,NativeGstar.ActualPayloadNode]
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ => ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩,fun c => ⟨c.saved,c.date,c.index,c.arity,c.word,c.segment,c.bit,c.lower,c.cert⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

