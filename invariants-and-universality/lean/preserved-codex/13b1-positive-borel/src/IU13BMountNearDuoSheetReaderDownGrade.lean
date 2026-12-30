import IU13BMountNearDuoSheetReaderReadHistory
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem reflect_grade (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wx : M.mem M.omega X) (dx : M.mem d X) (bx : M.mem b X)
    (g : Grade M Y M.omega (M.app j d) (M.app j b)) : Grade M X M.omega d b := by
  let row : Nat → M.obj := push M.omega (push d (fun _ => b))
  have valid : ∀ i, M.mem (row i) X := push_read wx (push_read dx (fun _ => bx))
  apply (transport_local (ci_grade 0 1 2) el tx ty 2 row bx (fun i _ => valid i)).mpr
  change Grade M Y (M.app j M.omega) (M.app j d) (M.app j b)
  rwa [(RankSets.actual_selected_omega_fixed el tx ty wx).1]

theorem reflect_history (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (bx : M.mem b X) (fx : M.mem F X)
    (hist : History M Y (M.app j b) (M.app j F)) : History M X b F := by
  have ob : M.Ordinal b := (transport_local (ordinal_code 0) el tx ty 0 (fun _ => b)
    bx (fun _ _ => bx)).mpr hist.ord
  apply (reads_history tx ob bx fx).mp
  apply (transport_local ci_reads_ranks el tx ty 1 (push b (fun _ => F)) fx
    (fun i _ => push_read bx (fun _ => fx) i)).mpr
  exact (reads_history ty hist.ord hist.height hist.book).mpr hist

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


