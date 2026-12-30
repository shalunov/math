import IU13BMountNearDuoSheetReaderWordSource
import IU13BMountNearDuoSheetReaderBasedLift
import IU13BMountNearDuoSheetReaderBasedPlay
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

def OriginAt (M : ZFCModel.{0}) (W δ : M.obj) (r : Loom.GStarRound M)
    (X f models labels P U : M.obj) :=
  (r.k = M.empty ∧ P = X ∧ U = M.empty) ∨
  (r.k ≠ M.empty ∧ M.mem r.l r.n ∧
    ∃ C Y j τ ρ l t L g, Landed M (M.app models r.l) X C Y j τ ρ (M.app f (M.app W δ))
      l t L P g ∧ U = M.app g (M.app labels r.l))

def FoundWord (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i models labels P F U β C B : M.obj) :=
  WordSource p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁ i P F U β C B ∧
  OriginAt M W δ r₁ X f models labels P U ∧
  LiftedWord p₀ I₀ E₀ Γ Catalog Table d u R μ V P F i r₁ U ∧
  ∃ L ρ, PairRanks M δ i X P L ρ β C B

theorem from_tape
    (delay : Current.Delay M D S Γ Tree) (stable : Stable a₁) (ht : M.mem (triple M νL) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL))
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (past : BasedTape p₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁.n i models labels)
    (sel : Selection p₀ f X h₀ r₁ i) (nz : r₁.k ≠ M.empty) :
    ∃ P F U β C B, FoundWord p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i models labels P F U β C B := by
  obtain ⟨r,τ,b,entry,high,law,_⟩ := sel nz
  obtain ⟨r',slot,P,H,ξ,β,C,B,pm,hl,base,_,_,_,_,cut⟩ := past _ entry.prior
  have eq := unique_slot now.valid.toSitting slot.saved entry.atIndex.saved
  subst r' P H
  obtain ⟨mark,src⟩ := base.file seed stable tree ht slot.arity
  have de := (map_at e₁.dm mark.dom).symm.trans (map_at e₁.dm entry.marked.dom)
  subst ξ
  have origin := src.source
  obtain ⟨α,F,room,_⟩ := origin.2
  obtain ⟨ρ,L,Y,j,l,t,A,N,g,rd,br,lx,yx,jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,z,D',S',ranks⟩ :=
    actual_odd now room origin.stock cut origin.1 law
  obtain ⟨h,word⟩ := base.lifted seed delay stable ht now entry high cut rd encl lx arrow land ac col ug
  exact ⟨N,h,_,z,D',S',.inr ⟨nz,r,τ,b,_,β,C,B,_,entry,src,cut,high,ρ,L,Y,j,l,t,A,g,rd,br,lx,yx,
    jx,lc,tc,ac,ul,encl,hit,arrow,land,uj,ug,col,tests,ranks,d,u,R,μ,V,rfl,word⟩,
    .inr ⟨nz,entry.prior,C,Y,j,τ,ρ,l,t,L,g,land,rfl⟩,word,L,ρ,ranks⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
