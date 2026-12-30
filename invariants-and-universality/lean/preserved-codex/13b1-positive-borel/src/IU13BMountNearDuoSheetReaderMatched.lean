import IU13BMountNearDuoSheetReaderMutual
import IU13BMountNearDuoSheetReaderArmed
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
def MatchedStart (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M)
    (I₀ E₀ d x τ w g p : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E P T c j a y C B J f, M.mem z ρ ∧ M.mem τ ρ ∧
    Inaccessible M ρ ∧ M.mem ρ i ∧ Inaccessible M i ∧ M.mem i α ∧ M.mem α δ ∧ Inaccessible M α ∧
    Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a (M.app e₁.lang x) y C B (M.app e₁.payload x) J ∧
    RecordAt a₁ r₁.k w νH a ∧
    ∀ U, ∃ μ V P' f' R,
      Staged e₁ (full_box p₀ h₀ r₁ (pack p₀ I₀ E₀ (cache p₀ I₀ E₀ (request p₀ I₀ E₀ (tools p₀ I₀ E₀ U))))) α ρ d T j f μ V P' f' τ w r₁ ∧
      ReadsUntil a₁ νH (M.succ r₁.k) ρ a (M.app e₁.lang x) y (M.app e₁.payload x) J f' ∧
      M.mem R (M.app V μ) ∧ M.mem w (M.app f' R) ∧
      (∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f') (shiftAnswer M f' r₁ w) ∧
      M.mem U (M.app V μ) ∧ Supplies p₀ I₀ E₀ (M.app V μ) ∧ AtCut e₁ d r₁.u R (M.app V μ) P' f' ∧
      M.mem w (M.app f' (M.app W d)) ∧
      ∀ b, M.mem b M.two → ∃ y, ∃ r₂ : Loom.GStarRound M, ∃ d',
        Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w M.empty b b y r₂ d' ∧
        Booked e₁ f' r₂ d' ∧ RootStretch e₁ f' P' r₂ d' ∧ FirstCross e₁ r₁ f' P' w b r₂ d' ∧
        (r₂.k ≠ M.empty → BothSides e₁ f' P' r₁.k w τ r₂ d') ∧
        r₂.n = M.one ∧ M.app (M.app (M.app f' p₀.book.Inputs) y) M.empty = b

theorem matched_start (stable : Stable a₁) (kw : M.mem r₁.k M.omega)
    (cpl : Coupled a₁ (M.succ r₁.k) c (tuning a₁ (M.succ r₁.k)) run_test)
    (paid : M.mem (sample a₁ (M.succ r₁.k) c τ) (M.app e₁.payload w))
    (init : ArmedStart p₀ h₀ r₁ I₀ E₀ d x τ w g p) :
    MatchedStart p₀ h₀ r₁ I₀ E₀ d x τ w g p := by
  intro z zd
  obtain ⟨ρ,i,α,E,P,T,c₀,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,all⟩ := init z zd
  refine ⟨ρ,i,α,E,P,T,c₀,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,?_⟩
  intro U
  obtain ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,um,stock,m,mem,go⟩ := all U
  refine ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,um,stock,m,mem,?_⟩
  intro b bb
  obtain ⟨h',r₂,d',step,booked',root,cross,eq,first⟩ := go _ bb
  refine ⟨h',r₂,d',step,booked',root,cross,?_,eq,first⟩
  intro nz
  exact both_sides (r₃ := NativeGstar.withRaw (shiftAnswer M f' r₁ w) b)
    m stock stable kw stage.entry cpl paid (cross nz).2.2.2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
