import IU13BMountNearDuoSheetReaderExamined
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

variable (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
variable (el : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
variable (qx : M.mem Q (M.app V μ)) (nw : M.mem n M.omega) (src : codes M n Q U)


include cf wm lev el ty qx in
theorem Directory.examine (dst : Cut.LocalStock M Y)
    (dir : Directory M A Q I H) (ix : Calculus.TruthCodes M (M.app V μ) Q B I)
    (fix : ∀ k, M.mem k B → M.app j k = k)
    (ef : Elementary M A (M.app j Q) f) :
    Examine M Y A (M.app j Q) H (M.app j I) f := by
  intro D _ n _ k _ E _ v w s _ t _ ms mt read
  obtain ⟨_,_,rfl,e⟩ := v
  obtain ⟨_,_,rfl,h⟩ := w
  obtain ⟨n',k',S,U,E',eq,hw,a,b,generated,entry⟩ := (dir _ _).mp e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have tx := lev.trans cf.1.1 (at_top _ _)
  have wx := lev.ordinals cf.1.1 (at_top _ _) _ wm
  have ke := (ix.typed _ _ _ entry).1
  have shifted := el.atPair tx ty ix.inside entry
  rw [fix _ ke,el.ordered tx ty (ordered_parts tx (tx _ ix.inside _ entry)).2,
    (RankSets.actual_selected_omega_fixed el tx ty wx).2 _ hw] at shifted
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) (image_single el tx ty ix.inside ix.single h shifted)
  have moved := (shifted_space cf wm lev el ty qx hw b dst).2
  have pair := PairedTest.lifted cf wm lev el ty qx hw b dst a generated
  exact ef.2.2 _ hw _ _ a moved _ _ pair _ _ ((a _).mpr ms) ((moved _).mpr mt)
    ((ReadsOn.exact ms ef.1 mt).mp read)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


