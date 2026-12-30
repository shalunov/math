import IU13BMountNearDuoSheetReaderGradeInterval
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
def GradeSupply (M : ZFCModel.{0}) (P Ω δ : M.obj) :=
  ∀ β, M.mem β δ → RankInaccessibleAt M P β →
    ∀ τ, M.mem τ β → M.mem Ω τ → ∃ α, M.mem α β ∧ Grade M P Ω τ α

theorem ci_supply (w d : Nat) :
    Scope.codesIn (fun M P q => GradeSupply M P (q w) (q d)) :=
  ciBall d (ciImp (native_rank_inaccessible_code 0) (ciBall 0 (ciImp (ciMem (w+2) 0)
    (ciBex 1 (ci_grade (w+3) 1 0)))))

theorem ground_grades (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal μ) (v : levels M μ V) (dm : M.mem δ μ) :
    GradeSupply M (M.app V μ) M.omega δ := by
  have sub := v.mono o (at_top _ _) dm
  rw [v.agree lev o (below_top dm) (at_top _ _)] at sub
  intro β bd ina τ tb wt
  have cut := actual_inaccessible inc lev (v.trans o (at_top _ _)) sub bd ina
  obtain ⟨α,ta,ab,g⟩ := grade_between cut tb
  exact ⟨α,ab,grade_regular g wt ta⟩

theorem supply_iff (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (wx : M.mem M.omega X) (dx : M.mem δ X) :
    GradeSupply M X M.omega δ ↔ GradeSupply M P M.omega (M.app f δ) := by
  have a := transport_local (ci_supply 0 1) el tx tp 1 (push M.omega (fun _ => δ))
    dx (fun i _ => push_read wx (fun _ => dx) i)
  change GradeSupply M X M.omega δ ↔ GradeSupply M P (M.app f M.omega) (M.app f δ) at a
  rwa [(RankSets.actual_selected_omega_fixed el tx tp wx).1] at a

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


