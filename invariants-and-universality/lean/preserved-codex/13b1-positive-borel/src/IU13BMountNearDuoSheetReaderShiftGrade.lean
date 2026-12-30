import IU13BMountNearDuoSheetReaderRaiseMark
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

def OnGrade (M : ZFCModel.{0}) (X w δ D r : M.obj) :=
  ∀ t, M.mem t D → ∀ b, M.mem b X → M.atPair r t b → Grade M X w δ b

theorem ci_on_grade :
    Scope.codesIn (fun M P v => OnGrade M P (v 0) (v 1) (v 2) (v 3)) :=
  ciBall 2 (ciAll (ciImp (ciEntry 5 1 0) (ci_grade 2 3 0)))

theorem TallScores.shift (scores : TallScores M δ D r)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wf : M.mem M.omega X) (wd : M.mem M.omega δ) (dd : M.mem δ X)
    (dx : M.mem D X) (rx : M.mem r X) (m : M.Map r D α) (fix : M.app j δ = δ) :
    OnGrade M Y M.omega δ (M.app j D) (M.app j r) := by
  have s : OnGrade M X M.omega δ D r := by
    intro t td b _ tb
    rw [←map_at m tb]
    exact grade_regular (scores _ td).1 wd (scores _ td).2
  let row : Nat → M.obj := push M.omega (push δ (push D (fun _ => r)))
  have ok : ∀ n, M.mem (row n) X := push_read wf (push_read dd (push_read dx (fun _ => rx)))
  have h : OnGrade M Y (M.app j M.omega) (M.app j δ) (M.app j D) (M.app j r) :=
    (transport_local ci_on_grade el tx ty 3 row rx (fun n _ => ok n)).mp s
  rwa [(RankSets.actual_selected_omega_fixed el tx ty wf).1,fix] at h

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


