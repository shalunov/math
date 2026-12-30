import IU13BMountNearDuoSheetReaderReturns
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
theorem at_origin (m₀ : AtCut e₁ τ w R Z P f)
    (qw : M.mem q M.omega) (rm : M.mem S Z)
    (plain : Plain M a₁.rawStock a₁.free M.empty q p)
    (law : ∀ v, M.mem v e₁.atoms.types → (M.atPair S v q ↔ M.mem p (M.app e₁.payload v)))
    (ut : M.mem u e₁.atoms.types) (edge : Entered e₁ f d q u)
    (hit : M.atPair (M.app f S) u q) : M.atPair S u q := by
  have base : Marker M e₁.atoms.types e₁.payload S q p := by
    intro v vt h b vb
    rw [←map_at e₁.pm vb]
    exact (law v vt).mp h
  have val := lift_marker m₀.arrow m₀.source m₀.target m₀.types m₀.pay rm
    (m₀.nat qw).1 (m₀.plain plain).1 base
  rw [(m₀.nat qw).2,(m₀.plain plain).2] at val
  exact (law u ut).mpr (val u edge.1 hit _ edge.2.2.2)

theorem back_checks (m₀ : AtCut e₁ τ w R Z P f) (seven : RuleSeven e₁)
    (qw : M.mem q M.omega) (ut : M.mem u e₁.atoms.types) (edge : Entered e₁ f d q u)
    (hh : M.atPair (M.app f e₁.atoms.high) u q) (ch : M.atPair (M.app f e₁.atoms.cap) u q) :
    M.atPair e₁.atoms.high u q ∧ M.atPair e₁.atoms.cap u q := by
  obtain ⟨_,_,sched,_,switches⟩ := seven
  obtain ⟨p,b,key,_,_,_,ph,pc,_⟩ := sched _ qw
  exact ⟨at_origin m₀ qw m₀.high ph (fun _ h => (switches _ _ h qw _ _ key).1) ut edge hh,
    at_origin m₀ qw m₀.cap pc (fun _ h => (switches _ _ h qw _ _ key).2) ut edge ch⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
