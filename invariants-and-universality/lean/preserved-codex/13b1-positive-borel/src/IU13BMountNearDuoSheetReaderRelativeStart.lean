import IU13BMountNearDuoSheetReaderRelativeChoice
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

def RelativeStart (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M)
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
        Following p₀ I₀ E₀ h₀ r₁ f' P' d τ w M.empty b b y r₂ d' ∧
        Booked e₁ f' r₂ d' ∧ RootStretch e₁ f' P' r₂ d' ∧ FirstCross e₁ r₁ f' P' w b r₂ d' ∧
        (r₂.k ≠ M.empty → BothSides e₁ f' P' r₁.k w τ r₂ d') ∧
        (r₂.k ≠ M.empty → RelativeChoice p₀ I₀ E₀ Γ M.empty P' r₂ d' τ w z b₁) ∧
        r₂.n = M.one ∧ M.app (M.app (M.app f' p₀.book.Inputs) y) M.empty = b

theorem relative_start (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (linked : Attached e₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ)) (delay : Current.Delay M D S Γ Tree)
    (zero : r₁.k = M.empty)
    (ans : ReadyReply e₁ νH r₁.k M.empty r₁.s r₁.t r₁.u d x τ w g h)
    (cpl : Coupled a₁ (M.succ r₁.k) c (tuning a₁ (M.succ r₁.k)) run_test)
    (paid : M.mem (sample a₁ (M.succ r₁.k) c τ) (M.app e₁.payload w))
    (init : SharedStart p₀ h₀ r₁ I₀ E₀ Γ d x τ w g p) :
    RelativeStart p₀ h₀ r₁ I₀ E₀ Γ d x τ w g p := by
  have am : M.Map M.empty r₁.k Γ := by rw [zero]; exact Calculus.empty_map M _
  have kw : M.mem r₁.k M.omega := by rw [zero]; exact M.laws.infinity.1.1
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
  obtain ⟨h',r₂,d',step,booked',root,cross,both,_,eq,first⟩ := go _ bb
  refine ⟨h',r₂,d',step,booked',root,cross,both,?_,eq,first⟩
  intro nz
  have env := stage.held
  have law := image_envelops names wood stable cf dt (M.laws.infinity.1.2 _ kw)
    step.growth.step.next.legal.2.1 cpl high env.cf.1.1 env.lev
    (env.cf.1.1.1 _ env.above _ dt) m stock
  have path := closed_map cf dt ad env m stock zd zr ina tz law stage.entry booked'.image paid
    (first_scene cross nz)
  have choices := sharing_closed names wood sv agree present tree empty stable dt cf ht delay kw am ans.1 high
    ad env m step.growth.step.next booked' zd path
  obtain ⟨under,c',pr,keyed⟩ := hit_at wood stable rank cf dt ad env tr m stock ans.1 step booked'
  exact relative_choice names wood linked stable cf dt gap tree step.growth.step.next.legal.2.1
    booked' under zd pr keyed choices
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
