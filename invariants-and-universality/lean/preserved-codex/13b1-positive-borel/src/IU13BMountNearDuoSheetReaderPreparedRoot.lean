import IU13BMountNearDuoSheetReaderCopyOutcome
import IU13BMountNearDuoSheetReaderReadyPlay
import IU13BMountNearDuoSheetReaderAnchorTable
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable {X₂ A₂ B₂ f₂ R₂ π₂ Y₂ I₂ Ξ₂ T₂ : M.obj}
variable (red : Reduced M L T A F Y₂ R₂ I₂ X₂ A₂ B₂ f₂ π₂)
variable (lm : M.Map L M.omega Y₂)
variable (sp : Spine M A₂ f₂ L Ξ₂)
variable (rf : RegularFall M δ L T A C ζ₁ N B₁)
variable (ba : M.mem B₁ A₂) (ya : M.mem T₂ A₂) (bm : M.Map B₁ M.omega T₂)

variable (at₀ : Atlas M δ W d (M.app V μ) L A C)
variable (da : M.mem δ A₂) (na : M.mem N A₂) (nx : M.mem N (M.app V μ))

variable (za : M.mem ζ₁ A₂) (zx : M.mem ζ₁ (M.app V μ))

variable (h₂ : SecondHull M δ L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂)
variable (book : IU13B1.Large.levels M ζ₁ N)
variable (hi : M.Ordinal ζ₁)

variable {Z₂ : M.obj} (ct : CutTable M L B₁ C N f₂ Z₂)

variable (s₀ : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π)

variable (wide : UniformGrades M L δ B₁)
variable {Z₁ : M.obj}

variable (oc : OriginalCuts M L B₁ C N Z₁)

theorem bank_agreement {P' N' α' A' f'₀ j' j'₀ H' : M.obj}
    (rj : RootAnchor M N' α' H' P' A' f'₀ j')
    (inv : ∀ x, M.mem x A' → M.mem x P' → M.app j'₀ (M.app f'₀ x) = x) :
    ∀ x, M.mem x (M.app f'₀ P') → M.app j' x = M.app j'₀ x := by
  intro x hx
  obtain ⟨xa,e⟩ := rj.undo x hx
  have k := inv _ xa (rj.element.1.2 _ hx).1
  rw [e] at k
  exact k.symm

include rf at₀ nx book in
theorem SecondHull.root_inside : M.mem (M.app N (M.app B₁ M.empty)) (M.app L M.empty) := by
  obtain ⟨P,cut⟩ := rf.cut M.laws.infinity.1.1
  have t := cut.top
  rw [at₀.zero.2 _ nx] at t
  obtain ⟨_,m⟩ := book.1
  exact (map_at m t).symm ▸ cut.inner

include ex rf at₀ nx zx h₂ book hi ct in
theorem SecondHull.prepared_root :
    let P := M.app N (M.app B₁ M.empty)
    ∃ j, Bank.Prepared M (M.app (M.app f₂ L) M.empty)
        (M.app (M.app f₂ B₁) M.empty) (M.app Z₂ M.empty) P j ∧
      M.mem j P ∧ ∀ x, M.mem x (M.app Z₂ M.empty) → M.app j x = M.app (M.app Ξ₂ M.empty) x := by
  have z := M.laws.infinity.1.1
  have rr := SecondHull.first_cut rf at₀ nx zx h₂ book
  have eq := SecondHull.root_eq rf at₀ nx zx h₂ book ct
  obtain ⟨j,rj⟩ := SecondHull.start ex rf at₀ nx zx h₂ book hi
  have lo := RegularFall.room rf at₀ zx
  obtain ⟨V',lev⟩ := book.restrict hi lo
  have pp := SecondHull.root_inside rf at₀ nx book
  have back := h₂.inverse.higher _ z _ rr.1 pp
  have fit := bank_agreement (j'₀ := M.app Ξ₂ M.empty) rj (fun _ xa xp =>
    h₂.inverse.higher _ z _ xa ((Atlas.floor ex at₀ z).2.loc.trans _ pp _ xp))
  have ww := SecondHull.high h₂ z a₁.inc.2.1
  have sx := local_next (SecondHull.local_at ex at₀ h₂ ct z).1 rr.2.hist.height
  have cf := rf.origin
  have level := book.agree lev hi (below_top lo) (at_top _ _)
  rw [← h₂.origin _ z] at cf lev
  have pt : M.app V' (M.app (M.app Ξ₂ M.empty) (M.app (M.app f₂ B₁) M.empty)) = _ :=
    (congrArg (M.app V') (h₂.origin _ z)).trans (level.symm.trans back.symm)
  have ar : Elementary M (M.app f₂ (M.app N (M.app B₁ M.empty)))
      (M.app (M.app Ξ₂ M.empty) (M.app f₂ (M.app N (M.app B₁ M.empty)))) j := by
    rw [back]
    exact rj.element
  have b := Bank.first rr.2 ww sx (h₂.inverse.raised _ z) (Atlas.floor ex at₀ z).2.loc cf lev pt ar fit
  rw [back] at b
  rw [eq]
  exact ⟨j,b,rj.resident,fit⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
