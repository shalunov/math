import IU13BMountNearDuoSheetReaderMovingTest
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


variable {π : M.obj}
open Rule5.Scope

theorem EdgeLaw.actual (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
    (el : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
    (inc : Inaccessible M d) (v : levels M d W) (sub : M.sub (M.app W d) (M.app V μ))
    (fix : ∀ k, M.mem k (M.app W d) → M.app j k = k)
    (low : ∀ i, M.mem i M.omega → M.mem (M.app L i) (M.app W d))
    (orig : OriginalTreeDiagram M L T J F)
    (dx : M.mem D (M.app V μ)) (ex : M.mem E (M.app V μ))
    (act : ∀ t u, M.mem t D → M.mem u D → CopyMove M T J t u → M.atPair E t u)
    (iw : M.mem i M.omega) (kw : M.mem k M.omega)
    (s : M.atPair (M.app j D) i c) (t : M.atPair (M.app j D) k b)
    (motion : CopyMove M T J (M.ordered i c) (M.ordered k b)) :
    M.atPair (M.app j E) (M.ordered i c) (M.ordered k b) := by
  obtain ⟨i',c',k',b',h,e₁,e₂,edge,a,comp⟩ := motion
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e₂
  have hw := Rule5.rank_map_mem inc v (low _ iw) (low _ kw)
    (orig.admissible _ _ _ iw kw (.inr edge) a).1
  have tx := lev.trans cf.1.1 (at_top _ _)
  have wx := lev.ordinals cf.1.1 (at_top _ _) _ wm
  have nf := (RankSets.actual_selected_omega_fixed el tx ty wx).2
  have law := (EdgeLaw.from_move tx (sub _ hw) edge a act).shift el tx ty dx ex
    (tx _ wx _ iw) (tx _ wx _ kw) (sub _ hw)
  rw [nf _ iw,nf _ kw,fix _ hw] at law
  have dy := (el.1.2 _ dx).1
  exact law _ (ordered_parts ty (ty _ dy _ s)).2 _ (ordered_parts ty (ty _ dy _ t)).2
    _ s _ t rfl rfl (fun _ _ _ _ _ _ => comp _ _ _)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


