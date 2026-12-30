import IU13BMountNearDuoSheetReaderResume
import IU13BMountNearDuoSheetReaderGroundImprint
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
theorem ground_resume
    (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (jw : M.mem j M.omega)
    (ht : M.mem (triple M νL) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (mark : M.atPair a₁.marks (M.ordered s t) m)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g))
    (high : AcrossCovers a₁ (M.succ (M.succ j)) c (Face.oneDown Branch.query))
    (om : M.Ordinal μ) (lev : levels M μ V) (dm : M.mem δ μ) :
    Resume M (M.app V μ) M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Catalog Tree Γ j νL
      (triple M νL) (M.succ (M.succ j)) δ e₁.atoms.types (M.app a₁.enc M.empty) (key a₁ k) c k s t m := by
  intro H _ vm w _ ξ xd U _ low B _ wide A _ col
  obtain ⟨R,S,L,g,_,rk,sa,lc,_,gm,tu,tru,rfl,ag⟩ := low
  rw [←map_at a₁.lev.1.choose_spec rk] at gm
  rw [←map_at e₁.lm lc,←map_at a₁.satMap sa] at tru
  have sw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ jw)
  have move := (cat _ _ _ xd sw gm).mp ag
  have ina := stretch_inaccessible ht (below_top (below_top a₁.high)) sw gm move
  have eq := ((wide_iff om lev (at_top _ _)).mp wide).2.trans
    (lev.agree a₁.stages om (below_top dm) (below_top xd))
  rw [eq] at col
  exact base_law (e := e₁) delay jw vm gm (slots_iff.mp tu) ht kw sm tm mark xd ina
    (fixed_key stable xd ina kw) tru high col
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

