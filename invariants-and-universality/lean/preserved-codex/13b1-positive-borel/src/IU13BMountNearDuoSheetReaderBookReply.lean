import IU13BMountNearDuoSheetReaderBookTables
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
variable {r₂ : Loom.GStarRound M}

def BookReply (e₁ : Equipped a₁ Tree Subtype High Cap) (X P f C B β d w u k x p : M.obj) :=
  ∃ ρ L Y j l t R, M.mem ρ δ ∧ M.mem β ρ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem l C ∧ M.mem t C ∧ M.mem R C ∧
    M.mem w L ∧ RelativeMap M C B Y j d ρ L l t ∧
    BookTables M X P C Y j d ρ (M.app f (M.app W δ)) l t ∧ M.mem w (M.app j R) ∧
    Link M (M.app f a₁.codes) d (M.succ (M.succ k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) (M.app e₁.payload x) R ∧
    M.sub R (M.app W δ) ∧ ∀ v, M.mem v R → M.atPair e₁.atoms.subtype v u ∧
      WitnessedReply e₁ u d x k p v

theorem book_reply (tp : FiniteCore M P) (law : Sheltered M P δ)
    (path : Returns e₁ τ u R Z P f L) (ranks : PairRanks M δ d X P L η β C B)
    (core : Local M C) (bound : Bounds M C) (closed : HasLists M C C)
    (td : M.mem τ d) (ans : TablesReply e₁ X P f C B β d w v k x p) :
    BookReply e₁ X P f C B β d w v k x p := by
  obtain ⟨ρ,L',Y,j,l,t,A,rd,br,lp,yp,jp,lc,tc,ac,wl,arrow,tables,wj,decl⟩ := ans
  obtain ⟨db,_,bd,_,ina,cl,_,cp,_,rank,_⟩ := ranks
  have cover := law _ bd ina _ cp rank
  have ck := path.regions.2.2.2 _ cl
  have kp := tp.trans _ (path.step.arrow.1.2 _ path.rank).1
  have od := ord_mem (ord_mem a₁.inc.1.1 bd) db
  have wd := od.1 _ td _ path.step.strong.2.1
  have pack := book_tables tp kp cp ck cover core bound closed od (ord_mem a₁.inc.1.1 rd)
    wd yp jp lc tc arrow tables path.views
  exact ⟨ρ,L',Y,j,l,t,A,rd,br,lp,yp,jp,lc,tc,ac,wl,arrow,pack,wj,decl⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
