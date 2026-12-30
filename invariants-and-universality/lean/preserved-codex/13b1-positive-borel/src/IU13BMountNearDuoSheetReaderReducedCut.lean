import IU13BMountNearDuoSheetReaderScoreReads
import IU13BMountNearDuoSheetReaderDownGrade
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

include red lm sp rf ba ya bm da in
theorem Reduced.local_grade (wd : M.mem M.omega δ) (iw : M.mem i M.omega) :
    Grade M (M.app (M.app f₂ L) i) M.omega (M.app f₂ δ) (M.app (M.app f₂ B₁) i) := by
  have tx := red.tree.ranks _ iw
  have ty := (rf.history _ iw).trans
  have v := Reduced.back_score red lm sp rf ba ya bm iw
  have k := rf.grades _ iw
  have d := Reduced.anticollapse red lm sp iw da (ty _ (rf.continuous.value _ iw).1 _ k.2.1)
  have wi := ty _ (ty _ (rf.continuous.value _ iw).1 _ k.2.1) _ wd
  have wx := Reduced.retain red lm iw red.frame.cut.hull.nat wi
  rw [red.frame.cut.omega] at wx
  apply reflect_grade (sp.raised _ iw) tx ty wx d.1 v.1
  rwa [d.2,v.2]

include red lm sp rf ba ya bm da at₀ na nx za zx in
theorem Reduced.local_cut (wd : M.mem M.omega δ) (iw : M.mem i M.omega) :
    ∃ P, RegularCut M (M.app (M.app f₂ L) i) (M.app (M.app f₂ B₁) i)
      (M.app f₂ (M.app (M.app C i) N)) P := by
  have tx := red.tree.ranks _ iw
  have ty := (rf.history _ iw).trans
  have a := Reduced.issuer_book red lm sp at₀ za zx iw
  have n := Reduced.issuer_book red lm sp at₀ na nx iw
  have v := Reduced.back_score red lm sp rf ba ya bm iw
  have el := sp.raised _ iw
  have h := reflect_history el tx ty a.2.1 n.2.1 (by rw [a.2.2,n.2.2]; exact rf.history _ iw)
  have ba' := (el.mem_iff v.1 a.2.1).mp (by rw [v.2,a.2.2]; exact rf.higher _ iw)
  obtain ⟨P,p⟩ := h.exists_at (below_top ba')
  exact ⟨_,(Reduced.local_grade red lm sp rf ba ya bm da wd iw).regular h ba' p⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
