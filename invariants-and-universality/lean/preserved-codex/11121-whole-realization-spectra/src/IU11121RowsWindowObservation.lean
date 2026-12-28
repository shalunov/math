import IU11121RowsMeasuredPrefix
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

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

theorem PrefixWindow.generic (w : PrefixWindow D₀ book i mi Q₀)
    (gen : Generic (D₀.stages i).forcing G₀) : Generic w.it.order G₀ := by
  have val : ∀ p ∈ G₀, w.it.order.valid p := fun p m => (w.valid _).mpr (gen.valid _ m)
  have gr (A : V.obj) : ∃ p ∈ G₀, DecidesAt w.it.order (fun x => V.mem x A) p := by
    obtain ⟨p,pg,dec⟩ := gen.ground A
    exact ⟨p,pg,dec.imp id (fun no q h => no q ((w.refines _ _).mp h))⟩
  refine ⟨gen.nonempty,val,?_,?_,gr,
    fun σ φ => internal_decide val gr (internal_forces w.it.presentation σ φ),
    fun σ φ => internal_decide val gr (internal_bad w.it.presentation σ φ)⟩
  · exact fun _ m _ h => gen.weaker _ m _ ((w.refines _ _).mp h)
  intro p pg q qg
  obtain ⟨t,tg,tp,tq⟩ := gen.directed _ pg _ qg
  exact ⟨t,tg,(w.refines _ _).mpr tp,(w.refines _ _).mpr tq⟩

def Seen (d : MeasuredIteration V Z J) (book : ScaleBook d) (G : Set V.obj) (f : V.obj) :=
  ∃ p ∈ G, Shows d book p f

theorem PrefixWindow.shows [Countable V.obj] (w : PrefixWindow D₀ book i mi Q₀)
    (hp : (D₀.stages i).forcing.valid p) :
    Shows w.it w.table p f ↔ Shows D₀ book p f := by
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  rw [← shows_iff w.table (φ:=φ) c ((w.valid _).mpr hp),
    ← shows_iff book (φ:=φ) c (initial_inclusion D₀ mi hp).1,w.sameC,w.sameE]
  have m := (initial_inclusion D₀ mi hp).2
  constructor
  · intro h j x u
    have k := h j x u
    exact ⟨D₀.ord.1 _ mi _ k.1,k.2⟩
  intro h j x u
  have k := h j x u
  obtain ⟨_,_,t,_,_,_,_,_,_,pt,_⟩ := k
  exact ⟨m.dom ⟨t,pt⟩,(h j x u).2⟩

theorem PrefixWindow.seen [Countable V.obj] (w : PrefixWindow D₀ book i mi Q₀)
    (gen : Generic D₀.order G₀) (mf : V.Map f F A) (sub : V.sub F i) :
    Seen w.it w.table (PrefixFilter D₀ G₀ i) f ↔ Seen D₀ book G₀ f := by
  have gr := prefix_generic gen mi
  constructor
  · rintro ⟨p,gp,h⟩
    have v := gr.valid _ gp
    exact ⟨p,prefix_inclusion gen mi (initial_inclusion D₀ mi v).1 gp,(w.shows v).mp h⟩
  rintro ⟨p,gp,h⟩
  obtain ⟨u,pu⟩ := prefix_exists V p i
  have gu := prefix_in gen mi gp pu
  exact ⟨u,gu,(w.shows (gr.valid _ gu)).mpr (h.project mf sub mi (gen.valid _ gp) pu)⟩

end
end IU11121.Spectra.FreshRows
