import IU11121RowsClosureChange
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

variable {Z' b' c' g' μ' : W.obj}

theorem ProductClosed.adhesion (cl : ProductClosed V Z c S)
    (P : Data V J Z b c g μ) : ProductClosure V J Z S S := by
  obtain ⟨O,⟨f,mf,_,un⟩,df⟩ := cl
  have sz : V.sub S Z := fun _ m => ((df _).mp m).1
  intro w
  constructor
  · intro m
    exact ⟨sz _ m,fun _ _ => ⟨w,m,fun _ _ => rfl⟩⟩
  rintro ⟨mw,near⟩
  apply (df _).mpr
  refine ⟨mw,?_⟩
  intro hit
  obtain ⟨i,mi,h⟩ := (un _).mp hit
  obtain ⟨_,K,fin,ctl⟩ := (P.led.1 _).mp (mf.2 _ mi).1
  obtain ⟨x,mx,eq⟩ := near _ fin
  apply ((df _).mp mx).2
  apply (un _).mpr
  refine ⟨i,mi,(ctl x w (sz _ mx) mw ?_).mpr h⟩
  intro j y mj
  have xm := (P.alg.1 _).mp (sz _ mx)
  have wm := (P.alg.1 _).mp mw
  exact ⟨fun e => ((eq _ mj).symm.trans (map_at xm e)) ▸ (wm.2 _ (fin.1 _ mj)).2,
    fun e => ((eq _ mj).trans (map_at wm e)) ▸ (xm.2 _ (fin.1 _ mj)).2⟩

theorem ProductClosed.upper (cl : ProductClosed V Z c S)
    (P : Data V J Z b c g μ) (ms : V.mem S b) (cx : IU11121.Cut V.toSets x)
    (lo : ∀ K U, FiniteSubset V.toSets K J → Neighborhood V Z S K U → V.sub x (V.app μ U)) :
    V.sub x (V.app μ S) := by
  obtain ⟨O,⟨f,mf,inc,un⟩,df⟩ := cl
  have mb : V.Map f V.omega b := ⟨mf.1,fun _ m => ⟨P.field (mf.2 _ m).1,(mf.2 _ m).2⟩⟩
  apply tail_bound P mb inc un df cx
  intro i mi
  obtain ⟨_,K,fin,ctl⟩ := (P.led.1 _).mp (mf.2 _ mi).1
  obtain ⟨U,nb⟩ := neighborhood V Z S K
  have mu := (P.led.1 _).mpr
    ⟨fun _ m => ((nb _).mp m).1,_,fin,(nb.control (P.sub ms)).2⟩
  refine ⟨U,P.field mu,?_,lo _ _ fin nb⟩
  intro w hit mw
  obtain ⟨m,x,mx,eq⟩ := (nb _).mp mw
  exact ((df _).mp mx).2 ((un _).mpr ⟨i,mi,(ctl x w (P.sub ms _ mx) m eq).mpr hit⟩)

end
end IU11121.Spectra.FreshRows
