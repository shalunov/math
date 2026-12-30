import IU13BMountNearDuoSheetReaderJoinedOdd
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
theorem code_predecessor (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (f h₀ i n k t u τ : Nat) :
    CodeWith M (fun q => ∃ old : Loom.GStarRound M,
        Tabled e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h₀)) (M.app (M.app (q f) W) (q i)) (q n) old ∧
        M.atPair e₁.atoms.domain old.w (q τ) ∧ Loom.GStarPred M (q k) old.k (q t) old.t ∧
        M.atPair (M.app (q f) e₁.atoms.exceeds) (q u) old.w) := by
  have check : CodeWith M (fun q => ∃ a l b c d w x s,
        Tabled e₁ (q f) (M.app (M.app (q f) p₀.book.Tape) (q h₀)) (M.app (M.app (q f) W) (q i)) (q n)
          ⟨a,l,b,c,d,w,x,s⟩ ∧
        M.atPair e₁.atoms.domain w (q τ) ∧ Loom.GStarPred M (q k) b (q t) c ∧
        M.atPair (M.app (q f) e₁.atoms.exceeds) (q u) w) := by
    unfold Loom.GStarPred
    playcode ok
    apply code_tabled ok p₀
  apply check.congr
  intro q
  constructor
  · rintro ⟨a,l,b,c,d,w,x,s,u⟩
    exact ⟨⟨a,l,b,c,d,w,x,s⟩,u⟩
  rintro ⟨r,u⟩
  exact ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,u⟩

theorem code_joined (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (Z : M.obj)
    (X f h₀ models labels charts i P F U n l k t u w x s : Nat) :
    CodeWith M (fun q => JoinedOdd p₀ Z (q X) (q f) (q h₀) (q models) (q labels) (q charts) (q i)
        (q P) (q F) (q U) ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) := by
  unfold JoinedOdd Chained
  repeat' first
  | apply code_mounted ok a₁.inc.1.1
  | apply code_predecessor ok p₀
  | apply code_constant
  | apply CodeWith.either
  | apply CodeWith.every
  | apply CodeWith.imp
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.eq
  | apply TermWith.mem
  | apply TermWith.app ok
  | apply param_fixed
  | apply param_var
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
