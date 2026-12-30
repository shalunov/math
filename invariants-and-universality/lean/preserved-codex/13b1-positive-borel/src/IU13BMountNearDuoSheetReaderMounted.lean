import IU13BMountNearDuoSheetReaderInternalDiagram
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

def Mounted (M : ZFCModel.{0}) (δ X P d ρ β C B Y j l t L N g : M.obj) :=
  M.mem M.omega d ∧ M.mem ρ δ ∧ M.mem l C ∧ M.mem t C ∧
  CheckedCut M δ ρ X P d β C B ∧
  (∃ Ω, Ω = M.omega ∧ InDiagram M P Ω C B Y j d ρ L l t) ∧
  LandingGraph M X P C j d ρ N g

theorem code_mounted (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ)
    (X P d ρ β C B Y j l t L N g : Nat) :
    CodeWith M (fun q => Mounted M δ (q X) (q P) (q d) (q ρ) (q β) (q C) (q B)
      (q Y) (q j) (q l) (q t) (q L) (q N) (q g)) := by
  unfold Mounted
  repeat' first
  | apply code_cut M od
  | apply code_diagram ok
  | apply code_landing ok
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.eq
  | apply TermWith.mem
  | apply param_fixed
  | apply param_var

theorem mounted
    (cut : CommonCut M δ i X P τ β C B)
    (tx : M.isTrans X) (tp : M.isTrans P) (dx : M.mem δ X) (dp : M.mem δ P)
    (wt : M.mem M.omega τ) (rd : M.mem ρ δ) (br : M.mem β ρ)
    (lp : M.mem L P) (yp : M.mem Y P) (jp : M.mem j P)
    (lc : M.mem l C) (tc : M.mem t C) (or' : M.Ordinal ρ)
    (hit : Diagram M P M.omega C B Y j τ ρ L l t)
    (land : Landed M X P C Y j τ ρ K l t L N g) :
    Mounted M δ X P τ ρ β C B Y j l t L N g := by
  have rp := tp _ dp _ rd
  have kp := tp _ rp _ (or'.1 _ br _ cut.between)
  exact ⟨wt,rd,lc,tc,⟨tx,tp,dx,dp,{cut with upper := br}⟩,
    ⟨M.omega,rfl,tp,tp _ kp _ wt,cut.cx,cut.bx,yp,jp,kp,rp,lp,tp _ cut.cx _ lc,tp _ cut.cx _ tc,hit⟩,
    land.graph⟩

theorem Mounted.identify
    (cert : Mounted M δ X P τ ρ β C B Y j l t L N g)
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ α F X) :
    RelativeMap M C B Y j τ ρ L l t ∧
    Landed M X P C Y j τ ρ (M.app f (M.app W δ)) l t L N g := by
  obtain ⟨wt,rd,lc,tc,⟨_,_,_,_,cut⟩,⟨_,rfl,_,_,_,_,yp,jp,_,_,lp,_,_,di⟩,graph⟩ := cert
  have pair : PairRanks M δ τ X P P ρ β C B :=
    ⟨cut.between,cut.upper,cut.bound,cut.left,cut.right,cut.cx,cut.cp,cut.cx,cut.wc,cut.wc',
      cut.bx,cut.bp,cut.bx,cut.wb,cut.wb'⟩
  obtain ⟨arrow,_,_,land⟩ := paired_plane stage room old pair wt rd lp yp jp lc tc di
  obtain ⟨rfl,rfl⟩ := graph.unique land.graph
  exact ⟨arrow,land⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

