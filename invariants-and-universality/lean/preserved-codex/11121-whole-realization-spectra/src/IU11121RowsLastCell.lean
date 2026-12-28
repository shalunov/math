import IU11121RowsExactCoordinate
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

theorem last_cell_iff (run : IterationRun D₀ book f)
    (mi : V.mem i J) (present : RunDomain V f i)
    (g : Generic (D₀.stages i).forcing G₀) (z : g.Domain) :
    LastCell (extension (book.table.code i mi) g) (filterObj (book.table.code i mi) g)
      (check (book.table.code i mi) g f) (check (book.table.code i mi) g i) z ↔
      CellTail D₀ f i g z := by
  let P := book.table.code i mi
  let W := extension P g
  let j := check P g
  have bc := ground_change P g
  obtain ⟨_,mf⟩ := run.1
  have sp (a : Iℕ V) : Supported V J (V.app f a.val) := (run.2.1 a).1.1
  constructor
  · rintro ⟨k,mk,ev⟩
    obtain ⟨a,ma,rfl⟩ := bc.naturals mk
    refine ⟨⟨a,ma⟩,?_⟩
    intro n le
    obtain ⟨p,u,t,hp,hu,ht,m⟩ := ev _ ((bc.nat _).mpr n.num)
      ((bc.sub _ _).mpr (ProductSpace.N.sub.mp le))
    obtain rfl := map_at (bc.map mf) hp
    rw [bc.app mf n.num] at hu
    obtain ⟨v,x,vx,e,rfl⟩ := bc.entry hu
    obtain rfl := bc.inject e
    obtain rfl := (sp n).eval vx
    rwa [ht.unique (valued_name P g _)] at m
  rintro ⟨a,ev⟩
  obtain ⟨α,start,_⟩ := run.2.2.2 i mi present
  refine ⟨j (max α a).val,(bc.nat _).mpr (max α a).num,?_⟩
  intro n mn le
  obtain ⟨b,mb,rfl⟩ := bc.naturals mn
  let l : Iℕ V := ⟨b,mb⟩
  have bound : max α a ≤ l := ProductSpace.N.sub.mpr ((bc.sub _ _).mp le)
  have dl : Dom V.toSets (V.app f l.val) i := by
    obtain ⟨d,eq⟩ := internal_gap ((le_max_left _ _).trans bound)
    rw [eq]
    exact start d
  exact ⟨_,_,_,(bc.edge _ _ _).mpr (mf.2 _ mb).2,(bc.edge _ _ _).mpr ((sp l).at dl),
    valued_name P g _,ev l ((le_max_right _ _).trans bound)⟩

theorem last_answer_iff (P : Presentation O) (g : Generic O G₀) {q w : g.Domain} :
    LastAnswer (extension P g) (filterObj P g) (check P g (V.ordered f i)) q w ↔
      ∀ t, g.mem t w → (∀ z, g.mem z t ↔ LastCell (extension P g) (filterObj P g)
        (check P g f) (check P g i) z) → q = t := by
  rw [(ground_change P g).ordered]
  refine ⟨fun m t => m _ _ t rfl,?_⟩
  intro m a b t e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=extension P g) e
  exact m t

end
end IU11121.Spectra.FreshRows
