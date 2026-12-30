import IU13BMountNearDuoSheetReaderStart
import IU13BMountNearDuoSheetReaderRoll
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
variable {l₁ l₂ : M.obj}

def Continues (p₀ : Policy e₁ Clock νH) (r₁ : Loom.GStarRound M)
    (I₀ E₀ h₀ d R ξ w L ρ l₁ l₂ : M.obj) :=
  ∀ U, ∃ μ V E F H K T B P G f,
    M.Cofinality μ μ ∧ levels M μ V ∧ M.mem θ μ ∧ M.mem U (M.app V μ) ∧
    SourceTables M (M.app W δ) d ρ E F H K l₁ l₂ ∧
    Plane M (M.app V μ) d ρ E F H T B P G ∧ Constants M (M.app V μ) d G M.omega P f ∧
    AtCut e₁ d r₁.u R (M.app V μ) P f ∧ M.sub ρ (M.app f d) ∧ M.sub L (M.app f (M.app W d)) ∧
    M.mem w (M.app f R) ∧ Entered e₁ f ξ (M.succ r₁.k) w ∧ M.mem ξ (M.app f d) ∧
    (shiftedAtoms e₁ f).node w M.empty M.empty ∧ (shiftedAtoms e₁ f).node w r₁.s r₁.t ∧
    Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w) ∧
    Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f) (shiftAnswer M f r₁ w) ∧
    ∀ flag want, Pick M Clock r₁.n flag want → ∃ b y, ∃ r₂ : Loom.GStarRound M,
        ∃ d', Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ d'


theorem Rolls.continues (turn : Turn p₀ h₀ r₁) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (wl : M.mem w L) (rolls : Rolls p₀ r₁ I₀ E₀ h₀ d R ξ w L ρ l₁ l₂) :
    Continues p₀ r₁ I₀ E₀ h₀ d R ξ w L ρ l₁ l₂ := by
  intro U
  obtain ⟨μ,V,E,F,H,K,T,B,P,G,f,cf,v,tm,bx,src,pl,co,m,jump,region,hit,ent,lt,blank,node,leg,sel,go⟩ :=
    rolls (cache p₀ I₀ E₀ U)
  obtain ⟨o,more⟩ := packed m.source bx
  obtain ⟨wx,rest⟩ := ordered_parts m.source more
  obtain ⟨dx,rest⟩ := ordered_parts m.source rest
  obtain ⟨tape,um⟩ := ordered_parts m.source rest
  refine ⟨μ,V,E,F,H,K,T,B,P,G,f,cf,v,tm,um,src,pl,co,m,jump,region,hit,ent,lt,blank,node,leg,sel,?_⟩
  intro flag want pick
  obtain ⟨b,y,r₂,step⟩ := go _ _ pick
  exact ⟨b,y,r₂,growth m turn ud o tape dx wx past lt (region _ wl) step⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
