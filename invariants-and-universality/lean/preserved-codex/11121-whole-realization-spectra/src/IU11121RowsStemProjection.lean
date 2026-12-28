import IU11121RowsInitialInclusion
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

theorem SeesStem.project (h : SeesStem D₀ book p i x)
    (hp : D₀.order.valid p) (mj : V.mem j J) (ij : V.mem i j)
    (pr : Forcing.Prefix V.toSets p j u) : SeesStem D₀ book u i x := by
  obtain ⟨mi,dp,t⟩ := h
  have du := (prefix_dom pr).mpr ⟨dp,ij⟩
  have sp : Supported V J p := hp.1.1
  refine ⟨mi,du,?_⟩
  intro v pv
  rw [sp.prefix_value pr du]
  exact t v (prefix_cut pr pv ((ord_mem D₀.ord mj).1 _ ij))

theorem SeesStem.exclusive [Countable V.obj] (hp : D₀.order.valid p)
    (hx : SeesStem D₀ book p i x) (hy : SeesStem D₀ book p i y) (cl : StemClash V x y) : False := by
  obtain ⟨mi,dp,t⟩ := hx
  obtain ⟨_,_,v⟩ := hy
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨G,g,gu⟩ := generate _ (valid_prefix hp.1 mi pu).1
  obtain ⟨a,b,m⟩ := book.complete i mi
  have cal := book.correct i mi a b m _ g
  have cond := (cal.2.1 (g.name (V.app p i))).mp ((valid_prefix hp.1 mi pu).2 dp G g gu)
  refine AllAbove.exclusive cond (t _ pu _ g gu) (v _ pu _ g gu) ?_
  have bc := ground_change (book.table.code i mi) g
  obtain ⟨k,l,r,kx,ky,ne⟩ := cl
  exact ⟨_,_,_,(bc.edge _ _ _).mpr kx,(bc.edge _ _ _).mpr ky,fun e => ne (bc.inject e)⟩

theorem stem_nearby (P : Presentation O) (g : Generic O G₀)
    (h : AllAbove (extension P g) (g.name a) (check P g x)) :
    ∃ v ∈ G₀, ∀ G (l : Generic O G), v ∈ G →
      AllAbove (extension P l) (l.name a) (check P l x) := by
  obtain ⟨b,hb⟩ := labels_total V P.carrier x
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  let e := push a (V.env b)
  rw [check_eq P g hb] at h
  obtain ⟨v,gv,u⟩ := (g.truth e φ).mp ((c _ (normalized P g) (g.name ∘ e)).mpr h)
  refine ⟨v,gv,?_⟩
  intro G l vg
  rw [check_eq P l hb]
  exact (c _ (normalized P l) (l.name ∘ e)).mp ((l.truth e φ).mpr ⟨_,vg,u⟩)

end
end IU11121.Spectra.FreshRows
