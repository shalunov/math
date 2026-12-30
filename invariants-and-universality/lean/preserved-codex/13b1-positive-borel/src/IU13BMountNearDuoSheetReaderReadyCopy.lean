import IU13BMountNearDuoSheetReaderSupplyInside
import IU13BMountNearDuoSheetReaderReflectLanding
import IU13BMountNearDuoSheetReaderTargetLaunch
import IU13BMountNearDuoSheetReaderDownstream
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

variable {D₁ D₂ Picker : M.obj}
variable (file : Desk M δ L A D₁ D₂ Picker) (keep : M.mem Picker A₂) (high : M.mem D₂ A₂)
variable (low : M.mem (M.app W δ) A₂)

variable {selector : M.obj}
variable (bank : SupportBank M δ D₁ D₂ selector) (sa : M.mem selector A₂)

def ReadyCopy (M : ZFCModel.{0}) (δ A C N A₂ f₂ Z₁ Z₂ B₁ i m j g τ η : M.obj) :=
    M.mem τ A₂ ∧ ∃ k, M.mem k A₂ ∧
      (∀ x, M.mem x (M.app Z₁ i) → M.app k x = M.app g x) ∧
      StageArrow M (M.app f₂ A) i j (M.app f₂ g) ∧
      M.mem (M.app Z₂ j) (M.app (M.app f₂ g) (M.app Z₂ i)) ∧
      Elementary M (M.app Z₂ i) (M.app (M.app f₂ g) (M.app Z₂ i)) (M.app f₂ k) ∧
      Jumps M (M.app f₂ δ) (M.app Z₂ i) (M.app f₂ k) (M.app f₂ τ) ∧
      (∀ x, M.mem x (M.app Z₂ i) → M.app (M.app f₂ k) x = M.app (M.app f₂ g) x) ∧
      Downstream M (M.app Z₂ i) (M.app Z₂ m) (M.app (M.app f₂ g) (M.app Z₂ i))
        (M.app f₂ (M.app (M.app C i) N)) (M.app f₂ (M.app (M.app C m) N))
        (M.app f₂ τ) (M.app f₂ η) (M.app f₂ k) (M.app f₂ δ) (M.app (M.app f₂ B₁) j) (M.app Z₂ j)

include ex it rf at₀ nx h₂ ct wide oc file high low bank sa in
theorem Launched.ready_copy (uw : M.mem m M.omega) (chart : StageArrow M A M.empty m F₀)
    (edge : Launched M δ L T A i m j (M.app F₀ (M.app W δ)) g τ η)
    (sup : Supported M δ (M.app L i) (M.app L m) (M.app L j) g τ η) (ma : M.mem η A₂) :
    ReadyCopy M δ A C N A₂ f₂ Z₁ Z₂ B₁ i m j g τ η := by
  obtain ⟨ta',k',ka',same',arrow,nest,elem,jump,ag,_⟩ :=
    Launched.certified_copy ex it rf at₀ nx h₂ ct wide oc file high low bank sa uw chart edge sup ma
  obtain ⟨ta,k,bnd,same⟩ :=
    Launched.with_target ex it rf at₀ nx h₂ ct wide oc file low bank sa uw chart edge sup ma
  obtain ⟨ij,a,iss⟩ := edge
  obtain ⟨_,_,line⟩ := (it.full.strict _ _).mp ij
  obtain ⟨_,_,_,_,roster,red'⟩ := h₂.package
  have iw := line.1
  have s := Desk.actual_cut at₀ nx h₂ ct oc file iw
  have w := Desk.next_cut it at₀ nx h₂ ct oc file ij a
  have x := SecondHull.stock_cut ex at₀ nx h₂ ct oc iw
  have t : UnderRank M A₂ D₂ τ :=
    ⟨ta,file.high.trans _ file.le _ (file.low.trans _ file.del _ (iss.bounds a₁.inc.1.1).1)⟩
  have c := oc.2 _ uw
  have models (t) (tw : M.mem t M.omega) :=
    red'.frame.value red'.models (red'.frame.cut.hull.digits _ tw) roster tw
  have dx (t) (tw : M.mem t M.omega) :=
    (oc.2 _ tw).hist.trans _ (oc.2 _ tw).hist.height _ (rf.grades _ tw).2.1
  obtain ⟨ka,km,ρ',B',β',C',D',r,ranks,sub⟩ := LandedRow.reflect red'.frame file.high high s
    (Desk.actual_cut at₀ nx h₂ ct oc file uw) w t ma
    (SecondHull.table at₀ nx h₂ iw).1 (SecondHull.table at₀ nx h₂ uw).1
    (models _ iw) (models _ uw) h₂.large (models _ line.target) (oc.2 _ iw).hist.trans c.hist.trans (dx _ iw) (dx _ uw)
    (c.hist.transitive (at_top _ _) c.top) (SecondHull.stock_cut ex at₀ nx h₂ ct oc uw).1 x.1 x.2 bnd
  refine ⟨ta',k',ka',same',arrow,nest,elem,jump,ag,?_⟩
  have eq := (SecondHull.cut_eq at₀ nx h₂ ct oc iw).2
  have eq' := (SecondHull.successor_eq it at₀ nx h₂ ct oc ij a).2
  rw [←eq',←eq] at elem
  rw [←eq] at ag
  have kj := Counted.restricts red'.frame s.1 w.1 ka km same (fun x xa xq =>
    (red'.transfer _ _ _ iw line.target a).2.2 _ xa
      ((oc.2 _ iw).hist.trans _ (oc.2 _ iw).inner _ xq)) elem ag
  rw [eq,eq'] at elem
  rw [eq] at ag
  rw [eq,eq',(SecondHull.cut_eq at₀ nx h₂ ct oc uw).2,kj] at r
  rw [← red'.triangle _ iw,← red'.triangle _ uw] at ranks
  rw [← red'.triangle _ line.target] at sub
  have sq := SecondHull.square it at₀ nx h₂ ct ij arrow
  have loc t tw := (SecondHull.local_at ex at₀ h₂ ct (i := t) tw).1
  exact downstream sq (ct.2 _ uw) (loc _ iw) (loc _ uw) (loc _ line.target)
    (h₂.grade _ iw).2.1 (h₂.grade _ uw).2.1 (h₂.grade _ line.target).2.1
    (SecondHull.supply ex at₀ h₂ ct iw) (SecondHull.regular_supply ex at₀ h₂ ct uw) elem r ranks sub

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


