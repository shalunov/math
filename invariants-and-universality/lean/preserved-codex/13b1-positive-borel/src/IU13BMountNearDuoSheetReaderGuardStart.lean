import IU13BMountNearDuoSheetReaderGuardSuccessor
import IU13BMountNearDuoSheetReaderContinuedRanks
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

def GuardStart (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M)
    (I₀ E₀ Γ d x τ w g p : M.obj) :=
  ∃ b₁, AcrossCovers a₁ (M.succ (M.succ r₁.k)) b₁ (Face.oneDown Branch.query) ∧
  ∀ z₀, M.mem z₀ δ → ∃ z, M.mem z₀ z ∧ Inaccessible M z ∧ M.mem z δ ∧ M.mem τ z ∧ ∃ ρ i α E P T c j a y C B J f, M.mem z ρ ∧ M.mem τ ρ ∧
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
        Guarded p₀ I₀ E₀ d r₁.u R (M.app V μ) P' f' y r₂ d' ∧
        Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w M.empty b b y r₂ d' ∧
        Booked e₁ f' r₂ d' ∧ RootStretch e₁ f' P' r₂ d' ∧ FirstCross e₁ r₁ f' P' w b r₂ d' ∧
        (r₂.k ≠ M.empty → BothSides e₁ f' P' r₁.k w τ r₂ d') ∧
        (r₂.k ≠ M.empty → GuardSuccessor p₀ μ V f' d r₁.u R I₀ E₀ Γ M.empty P' y b r₂ d' τ w z b₁) ∧
        r₂.n = M.one ∧ M.app (M.app (M.app f' p₀.book.Inputs) y) M.empty = b

theorem guard_start (rank : AllRanks e₁ L E₀) (sv : RuleSeven e₁) (names : ExactNames e₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (turn : Turn p₀ h₀ r₁) (zero : r₁.n = M.empty)
    (jump : M.mem d τ)
    (init : ContinuedStart p₀ h₀ r₁ I₀ E₀ Γ d x τ w g p) :
    GuardStart p₀ h₀ r₁ I₀ E₀ Γ d x τ w g p := by
  obtain ⟨b₁,high,bounds⟩ := init
  refine ⟨b₁,high,?_⟩
  intro z₀ z₀d
  obtain ⟨z,z₀z,ina,zd,tz,ρ,i,α,E,P,T,c₀,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,all⟩ :=
    bounds z₀ z₀d
  refine ⟨z,z₀z,ina,zd,tz,ρ,i,α,E,P,T,c₀,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,?_⟩
  intro U
  obtain ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,um,stock,m,mem,go⟩ := all U
  refine ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,um,stock,m,mem,?_⟩
  intro b bb
  obtain ⟨h',r₂,d',step,booked',root,cross,both,cont,eq,first⟩ := go _ bb
  have stage₀ := start_level cf dt ad stage stock m
  have older := step.growth.ordinal.1 _ step.growth.newer _ jump
  have sit : Sitting p₀ I₀ E₀ d r₁.u R (M.app V μ) P' f' h' r₂ d' :=
    ⟨stage₀,step.growth.step.next,booked',older,step.empty,root⟩
  have past := journal_start stage stage₀ turn zero mem bb step
  have ord := stage.held.cf.1.1
  have dm := ord.1 _ stage.held.above _ dt
  have now := guarded_at rank sv sit past ord stage.held.lev dm
  exact ⟨h',r₂,d',now,step,booked',root,cross,both,
    fun nz => guard_successor rank sv names now ord stage.held.lev dm (cont nz),eq,first⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
