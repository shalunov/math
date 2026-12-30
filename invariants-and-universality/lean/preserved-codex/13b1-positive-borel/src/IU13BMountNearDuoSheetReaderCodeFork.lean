import IU13BMountNearDuoSheetReaderRoutes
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

theorem code_fork_tail (ok : DefaultEmpty M) (Clock G : M.obj) (i X m f ms k l : Nat) :
    CodeWith M (fun q => q X = M.app (q ms) (M.succ (q i)) ∧
      ((q k = M.empty ∧ q m = M.app Clock (M.succ (q i)) ∧ Ident M (q X) (q f)) ∨
       (q k ≠ M.empty ∧ q m = M.succ (M.app Clock (q l)) ∧
        ∃ g, M.app G (q i) = M.ordered g (q f)))) := by
  unfold Ident
  playcode ok

theorem code_fork (ok : DefaultEmpty M) (Clock U G : M.obj) (i X m f : Nat) :
    CodeWith M (fun q => Fork M Clock U G (q i) (q X) (q m) (q f)) := by
  unfold Fork
  apply coded_two
  iterate 32 apply CodeWith.some
  iterate 2
    apply CodeWith.both
    · simp only [Snapshot.At, Snapshot.key, probe, Loom.packet]
      playcode ok
  exact code_fork_tail ok Clock G (i+32) (X+32) (m+32) (f+32) 10 21 22
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

