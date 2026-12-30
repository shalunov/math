import IU13BMountNearDuoSheetReaderPreservation
import IU13BMountNearDuoSheetReaderSameWorkshop
import IU13BMountNearDuoSheetReaderPadRetention
import IU13BMountNearDuoSheetReaderBlankStock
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

variable (wd₂ : UniformGrades M (M.app f₂ L) (M.app f₂ δ) (M.app f₂ B₁))
open IU16410.ZFCModel.Bank13B2

def past (M : ZFCModel.{0}) (δ C N f Z i j τ π σ : M.obj) :=
  Retention M (M.app f δ) (M.app Z i) (M.app Z j)
    (M.app f (M.app (M.app C j) N)) (M.app f τ) π σ

def Forward (M : ZFCModel.{0}) (δ C N f Z m j η σ s : M.obj) :=
  ∃ ρ D, M.mem (M.app f η) ρ ∧ Preservation M (M.app f δ) (M.app Z m)
    (M.app f (M.app (M.app C m) N)) (M.app Z j) (M.app f (M.app (M.app C j) N)) ρ D σ s

include ex it at₀ nx h₂ ct wd₂ in
theorem ReadyCopy.place (mw : M.mem m M.omega) (ij : M.atPair T i j)
    (edge : ReadyCopy M δ A C N A₂ f₂ Z₁ Z₂ B₁ i m j g τ η)
    (pre : Placed M L B₁ f₂ Z₂ i Q π) (now : Placed M L B₁ f₂ Z₂ m X σ)
    (back : past M δ C N f₂ Z₂ i m τ π σ) :
    ∃ Y s, M.mem Y X ∧ Placed M L B₁ f₂ Z₂ j Y s ∧ Forward M δ C N f₂ Z₂ m j η σ s := by
  obtain ⟨_,k,_,_,a,_,ultra,jump,_,ρ',B',β',C',L',U',row,w,src,sn,drop,low,cap⟩ := edge
  obtain ⟨_,_,line⟩ := (it.full.strict _ _).mp ij
  have iw := line.1
  have jw := line.target
  have sq := SecondHull.square it at₀ nx h₂ ct ij a
  have lo := SecondHull.local_at ex at₀ h₂ ct iw
  have mid := SecondHull.local_at ex at₀ h₂ ct mw
  have hi' := SecondHull.local_at ex at₀ h₂ ct jw
  have db := (h₂.grade _ mw).2.1
  obtain ⟨_,_,win,ag⟩ := Retention.select back w lo.2.1 mid.2.1 (ct.2 _ mw).hist db
  have dom := Wider.bound (wd₂ _ iw) ((h₂.grade _ iw).1.1 _ (h₂.grade _ iw).2.1 _ jump.2.1)
  obtain ⟨_,me,onto⟩ := onto_of_small hi'.2.2 ⟨_,hi'.2.1.nat⟩
  obtain ⟨_,_,_,Y,s,_,_,_,prepared,lower,sm,_,common⟩ :=
    win.advance row ultra src sn drop low cap pre.1 dom now.1.stock now.1.arrow now.2 me onto ag
  have inc := hi'.1.trans _ (sq.arrow.1.2 _ sq.cut.inner).1
  have law := sq.preservation lo.1 hi'.1 (SecondHull.high h₂ iw a₁.inc.2.1)
    (SecondHull.supply ex at₀ h₂ ct jw) src drop low cap w.below w.actual.2.2.2.2.2 common
  obtain ⟨_,_,_,_,_,_,_,_,_,_,er,_⟩ := row
  exact ⟨Y,s,lower,⟨widen_stock prepared inc,sm⟩,ρ',L',er,law⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


