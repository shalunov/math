import IU13BMountNearDuoSheetReaderBegin
import IU13BMountNearDuoSheetReaderGrow
import IU13BMountNearDuoSheetReaderStable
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
def cache (p₀ : Policy e₁ Clock νH) (I₀ E₀ U : M.obj) :=
  pack p₀ I₀ E₀ (M.ordered W (M.ordered δ (M.ordered p₀.book.Tape U)))

def Starts (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M)
    (I₀ E₀ d x τ w g p : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E P T c j a y C B J f, M.mem z ρ ∧ M.mem τ ρ ∧
    Inaccessible M ρ ∧ M.mem ρ i ∧ Inaccessible M i ∧ M.mem i α ∧ M.mem α δ ∧ Inaccessible M α ∧
    Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a (M.app e₁.lang x) y C B (M.app e₁.payload x) J ∧
    RecordAt a₁ r₁.k w νH a ∧
    ∀ U, ∃ μ V P' f' R,
      Staged e₁ (full_box p₀ h₀ r₁ (pack p₀ I₀ E₀ (cache p₀ I₀ E₀ U))) α ρ d T j f μ V P' f' τ w r₁ ∧
      ReadsUntil a₁ νH (M.succ r₁.k) ρ a (M.app e₁.lang x) y (M.app e₁.payload x) J f' ∧
      M.mem R (M.app V μ) ∧ M.mem w (M.app f' R) ∧
      (∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f') (shiftAnswer M f' r₁ w) ∧
      M.mem U (M.app V μ) ∧ AtCut e₁ d r₁.u R (M.app V μ) P' f' ∧
      M.mem w (M.app f' (M.app W d)) ∧
      ∀ flag want, Pick M Clock r₁.n flag want → ∃ b y, ∃ r₂ : Loom.GStarRound M,
        ∃ d', Grows p₀ I₀ E₀ h₀ r₁ f' P' d τ w flag want b y r₂ d'

theorem start (turn : Turn p₀ h₀ r₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ud : M.atPair e₁.atoms.domain r₁.u d)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (opening : Begins p₀ h₀ r₁ I₀ E₀ d x τ w g p) :
    Starts p₀ h₀ r₁ I₀ E₀ d x τ w g p := by
  intro z zd
  obtain ⟨ρ,i,α,E,P,T,c,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,all⟩ := opening z zd
  refine ⟨ρ,i,α,E,P,T,c,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,ia,ad,ai,trans,at₀,?_⟩
  intro U
  obtain ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,bx,go⟩ := all (cache p₀ I₀ E₀ U)
  have env := stage.held
  have tx := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨o,more⟩ := packed tx bx
  obtain ⟨wx,rest⟩ := ordered_parts tx more
  obtain ⟨dx,rest⟩ := ordered_parts tx rest
  obtain ⟨tape,um⟩ := ordered_parts tx rest
  obtain ⟨stock,_,sx,ux⟩ := offered_parts tx stage.keeps
  obtain ⟨rows,_⟩ := act_rows tx stock
  obtain ⟨Q,area⟩ := env.original.region cf dt ad
  have dd := area.inc.1.1.1 _ area.small _ area.past
  have rk : M.sub (M.app W d) (M.app V μ) := fun _ h => env.includes _
    (area.src.trans _ area.rank _ (area.lev.mono area.inc.1.1 (at_top _ _) dd _ h))
  have m : AtCut e₁ d r₁.u R (M.app V μ) P' f' :=
    ⟨env.arrow,tx,env.trans,dd,area.strong,rk,fun _ h => env.fixed area h,rm,ux,
      o.d4,o.d6,o.d5,o.d10,rows.given.m2,rows.given.m3,sx⟩
  have vd : M.mem (M.app W d) (M.app Tower θ) := area.src.trans _ area.rank _
    ((a₁.stages.2 _ (at_top _ _) _).mpr ⟨d,dd,fun _ h => h⟩)
  have mem := area.large _ (reply_low cmp reg area.small tr)
  rw [env.eq _ vd] at mem
  refine ⟨μ,V,P',f',R,stage,read,rm,hit,ok,leg,sel,um,m,mem,?_⟩
  intro flag want pick
  obtain ⟨b,h,r₂,step⟩ := go _ _ pick
  exact ⟨b,h,r₂,growth m turn ud o tape dx wx past stage.domain mem step⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
