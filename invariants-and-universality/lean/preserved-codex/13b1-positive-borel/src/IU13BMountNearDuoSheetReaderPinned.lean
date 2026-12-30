import IU13BMountNearDuoSheetReaderPredecessor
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

def Pinned (p₀ : Policy e₁ Clock νH) (Z : M.obj) (A : Snapshot M) (P F H π : M.obj) :=
  (A.turn.k = M.empty ∧ π = M.empty ∧ P = A.X ∧ F = A.f) ∨
  (A.turn.k ≠ M.empty ∧ M.mem A.turn.l A.turn.n ∧ ∃ Q D G τ ρ β C B Y j l b L,
      Q = M.app A.models A.turn.l ∧ D = M.app A.labels A.turn.l ∧ G = M.app A.charts A.turn.l ∧
      M.mem τ A.i ∧ M.mem A.i ρ ∧ Mounted M δ Q A.X τ ρ β C B Y j l b L P π ∧
      M.sub (M.app π D) H ∧ Chained M Z A.turn.l G π F ∧
      ∃ old : Loom.GStarRound M,
        Tabled e₁ A.f (M.app (M.app A.f p₀.book.Tape) A.h) (M.app (M.app A.f W) A.i) A.turn.l old ∧
        M.atPair e₁.atoms.domain old.w τ ∧ Loom.GStarPred M A.turn.k old.k A.turn.t old.t ∧
        M.atPair (M.app A.f e₁.atoms.exceeds) A.turn.u old.w)

theorem Circuit.pin
    (c : Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want) :
    ∃ π, Pinned p₀ Z Aₛ P F H π := by
  obtain ⟨_,odd,sub⟩ := c.joint.2.1
  rcases odd with ⟨e,eq,ef,_⟩|⟨ne,lt,Q,D,G,τ,ρ,β,C,B,Y,j,l,b,L,π,q,d,h,r,t,m,rfl,chain,old⟩
  · exact ⟨M.empty,.inl ⟨e,rfl,eq,ef⟩⟩
  exact ⟨π,.inr ⟨ne,lt,Q,D,G,τ,ρ,β,C,B,Y,j,l,b,L,q,d,h,r,t,m,sub,chain,old⟩⟩

theorem code_pinned (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (Z : M.obj)
    (a X f h i ms ls cs n l k t u w x s P F H π : Nat) :
    CodeWith M (fun q => Pinned p₀ Z
      ⟨q a,q X,q f,q h,q i,q ms,q ls,q cs,⟨q n,q l,q k,q t,q u,q w,q x,q s⟩⟩
      (q P) (q F) (q H) (q π)) := by
  unfold Pinned Chained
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
