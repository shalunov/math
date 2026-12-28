import IU11121RowsTableChange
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

def Neighborhood (V : ZFCModel.{0}) (Z S K U : V.obj) :=
  ∀ w, V.mem w U ↔ V.mem w Z ∧ ∃ x, V.mem x S ∧ ∀ i y, V.mem i K →
    (V.atPair x i y ↔ V.atPair w i y)

theorem neighborhood (V : ZFCModel.{0}) (Z S K : V.obj) : ∃ U, Neighborhood V Z S K U := by
  exact V.cut Z (push S (V.env K)) (fun z => ∃ x, V.mem x (z 1) ∧ ∀ i y, V.mem i (z 2) →
    (V.atPair x i y ↔ V.atPair (z 0) i y)) (by sets16410)

theorem Neighborhood.control (nb : Neighborhood V Z S K U) :
    V.sub S Z → V.sub S U ∧ Controls V Z U K := by
  intro sz
  refine ⟨fun x mx => (nb _).mpr ⟨sz _ mx,x,mx,fun _ _ _ => Iff.rfl⟩,?_⟩
  intro w t mw mt eq
  rw [nb,nb]
  exact ⟨fun ⟨_,x,mx,hx⟩ => ⟨mt,x,mx,fun i y m => (hx i y m).trans (eq i y m)⟩,
    fun ⟨_,x,mx,hx⟩ => ⟨mw,x,mx,fun i y m => (hx i y m).trans (eq i y m).symm⟩⟩

theorem Neighborhood.table (nb : Neighborhood V Z S K U) (sz : V.sub S Z)
    (ta : Table V K S A) : Table V K U A := by
  intro t
  rw [ta]
  constructor
  · rintro ⟨m,x,mx,tx⟩
    exact ⟨m,x,(nb.control sz).1 _ mx,tx⟩
  rintro ⟨m,x,mx,tx⟩
  obtain ⟨_,y,my,eq⟩ := (nb _).mp mx
  refine ⟨m,y,my,?_⟩
  intro z mz
  obtain ⟨i,mi,rfl⟩ := m.1 _ mz
  exact (eq _ _ mi).mpr (tx _ (m.2 _ mi).2)

theorem Neighborhood.read (nb : Neighborhood V Z S K U) (sp : Space V J Z)
    (sz : V.sub S Z) (kj : V.sub K J) (mw : V.mem w Z) :
    V.mem w U ↔ ∃ x, V.mem x S ∧ ∀ i, V.mem i K → V.app x i = V.app w i := by
  rw [nb]
  have wm := (sp _).mp mw
  constructor
  · rintro ⟨_,x,mx,eq⟩
    exact ⟨x,mx,fun i mi => map_at ((sp _).mp (sz _ mx)) ((eq _ _ mi).mpr (wm.2 _ (kj _ mi)).2)⟩
  rintro ⟨x,mx,eq⟩
  have xm := (sp _).mp (sz _ mx)
  refine ⟨mw,x,mx,?_⟩
  intro i y mi
  exact ⟨fun e => ((eq _ mi).symm.trans (map_at xm e)) ▸ (wm.2 _ (kj _ mi)).2,
    fun e => ((eq _ mi).trans (map_at wm e)) ▸ (xm.2 _ (kj _ mi)).2⟩

end
end IU11121.Spectra.FreshRows
