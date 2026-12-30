import IU13BMountNearDuoSheetRespond
import IU13BMountWidthSlice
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
variable {Y V' l₁ l₂ : M.obj}

theorem across_cut (raised : Raised a₁ α ρ d T j f)
    (target : M.mem T (M.app W δ)) (ad : M.mem α δ)
    (cut : Inaccessible M z) (lev : levels M z V')
    (dz : M.mem d z) (zr : M.mem z ρ)
    (wr : M.mem w (M.app W ρ)) (sub : M.sub R (M.app W d)) (hit : M.mem w (M.app f R)) :
    ∃ Y j₀ l₁ l₂,
      M.mem Y (M.app W δ) ∧ M.mem j₀ (M.app W δ) ∧
      Derived.Bridge M z V' Y j₀ d ρ (M.app W ρ) l₁ l₂ ∧
      M.mem R (M.app V' z) ∧ M.mem w (M.app j₀ R) := by
  obtain ⟨V,m,E,F,H,K,l,r,T₀,Q,P₀,G,v,top,sup,inside,_,ext⟩ := raised
  have h := ext.source
  have za := h.cut.1.1.1 _ h.below _ zr
  have zd := a₁.inc.1.1.1 _ ad _ za
  have vx : M.mem (M.app V' z) (M.app V α) := (v.2 _ (at_top _ _) _).mpr
    ⟨z,za,by rw [v.agree lev h.cut.1.1 (below_top za) (at_top _ _)]; exact fun _ h => h⟩
  have inc := a₁.stages.mono a₁.inc.1.1 (at_top _ _) ad
  have vd := inc _ (top ▸ vx)
  have tr := a₁.stages.trans a₁.inc.1.1 (at_top _ _)
  have yd := tr _ (tr _ target _ inside) _ (h.elem.1.2 _ vx).1
  obtain ⟨j₀,br,eq⟩ := h.smaller zr dz cut lev
  rw [sup] at br
  have jd := Rule5.rank_map_mem a₁.inc a₁.stages vd yd br.elem.1
  have dr := a₁.stages.agree lev a₁.inc.1.1 (below_top zd) (below_top dz)
  have rz : M.mem R (M.app V' z) := (lev.2 _ (at_top _ _) _).mpr ⟨d,dz,by rwa [←dr]⟩
  refine ⟨_,j₀,l,r,yd,jd,br,rz,?_⟩
  rw [eq _ rz]
  exact (ext.test _ (v.trans h.cut.1.1 (at_top _ _) _ vx _ rz) _ (by rw [sup]; exact wr)).mp hit
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
