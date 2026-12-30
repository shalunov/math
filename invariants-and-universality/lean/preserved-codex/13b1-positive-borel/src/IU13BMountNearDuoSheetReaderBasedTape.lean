import IU13BMountNearDuoSheetReaderBasedSource
import IU13BMountNearDuoSheetReaderCheckedCut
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}

def BasedTape (p₀ : Policy e₁ Clock νH) (Γ Catalog d Z τ₀ w₀ X f h₀ n i models labels : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ P H τ β C B, P = M.app models j ∧ H = M.app labels j ∧
      BasedSource e₁ Γ Catalog d Z τ₀ w₀ P j r.k r.s r.t r.w τ H ∧
      CheckedCut M δ i P X τ β C B

theorem code_tape (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (Γ Catalog d Z τ₀ w₀ : M.obj) (X f h n i models labels : Nat) :
    CodeWith M (fun q => BasedTape p₀ Γ Catalog d Z τ₀ w₀ (q X) (q f) (q h)
      (q n) (q i) (q models) (q labels)) := by
  have test : CodeWith M (fun q => ∀ j, M.mem j (q n) → ∃ a l k t u w x s,
      Tabled e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h)) (M.app (M.app (q f) W) (q i))
        j ⟨a,l,k,t,u,w,x,s⟩ ∧
      ∃ P H τ β C B, P = M.app (q models) j ∧ H = M.app (q labels) j ∧
        BasedSource e₁ Γ Catalog d Z τ₀ w₀ P j k s t w τ H ∧
        CheckedCut M δ (q i) P (q X) τ β C B) := by
    repeat' first
    | apply code_tabled ok p₀
    | apply code_based ok e₁
    | apply code_cut M a₁.inc.1.1
    | apply CodeWith.every
    | apply CodeWith.imp
    | apply CodeWith.some
    | apply CodeWith.both
    | apply TermWith.eq
    | apply TermWith.mem
    | apply TermWith.app ok
    | apply param_var
  apply test.congr
  intro q
  constructor
  · intro rs j jn
    obtain ⟨a,l,k,t,u,w,x,s,slot,rest⟩ := rs j jn
    exact ⟨⟨a,l,k,t,u,w,x,s⟩,slot,rest⟩
  intro rs j jn
  obtain ⟨r,slot,rest⟩ := rs j jn
  exact ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,slot,rest⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

