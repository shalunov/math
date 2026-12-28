import IU11121RowsFiniteNeighborhood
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

def FiniteWindows (V : ZFCModel.{0}) (J L : V.obj) :=
  V.Map L V.omega (V.power J) ∧
  (∀ i, V.mem i V.omega → FiniteSubset V.toSets (V.app L i) J) ∧
  ∀ K, FiniteSubset V.toSets K J → ∃ i, V.mem i V.omega ∧
    ∀ j, V.mem j V.omega → V.sub i j → V.sub K (V.app L j)

theorem finite_windows (cnt : V.AtMost J V.omega) : ∃ L, FiniteWindows V J L := by
  obtain ⟨f,mf,inj⟩ := cnt
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power J) (push J (V.env f))
    (fun z => ∀ x, V.mem x (z 1) ↔ V.mem x (z 2) ∧ ∃ y, V.atPair (z 3) x y ∧ V.mem y (z 0))
    (by sets16410)
  obtain ⟨L,ml,ev⟩ := select rr (by
    intro i mi
    obtain ⟨K,h⟩ := V.cut J (push f (V.env i))
      (fun z => ∃ y, V.atPair (z 1) (z 0) y ∧ V.mem y (z 2)) (by sets16410)
    exact ⟨K,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),h⟩)
  change ∀ i, V.mem i V.omega → ∀ x, V.mem x (V.app L i) ↔
    V.mem x J ∧ ∃ y, V.atPair f x y ∧ V.mem y i at ev
  refine ⟨L,ml,?_,?_⟩
  · intro i mi
    have sub := (V.laws.power_spec _ _).mp (ml.2 _ mi).1
    obtain ⟨t,mt,eq⟩ := restrict_map mf sub
    refine ⟨sub,finite_of_bound ⟨t,⟨mt.1,?_⟩,?_⟩ (finite_num V mi)⟩
    · intro x mx
      obtain ⟨_,y,atx,my⟩ := (ev i mi x).mp mx
      exact ⟨by rw [eq _ mx,map_at mf atx]; exact my,(mt.2 _ mx).2⟩
    intro x y mx my e
    exact inj _ _ (sub _ mx) (sub _ my) ((eq _ mx).symm.trans (e.trans (eq _ my)))
  intro K fin
  obtain ⟨t,mt,eq⟩ := restrict_map mf fin.1
  obtain ⟨i,bd⟩ := numeric_image_bound fin.2 mt
  refine ⟨_,i.num,?_⟩
  intro j mj ij x mx
  exact (ev j mj x).mpr ⟨fin.1 _ mx,_,(mf.2 _ (fin.1 _ mx)).2,ij _ (by rw [← eq _ mx];exact bd _ mx)⟩

theorem neighborhood_sequence (law : Data V J Z b c g μ) (sz : V.sub S Z)
    (win : FiniteWindows V J L) :
    ∃ f, V.Map f V.omega c ∧ ∀ i, V.mem i V.omega →
      Neighborhood V Z S (V.app L i) (V.app f i) := by
  obtain ⟨R,rr⟩ := V.relate V.omega c (push Z (push S (V.env L)))
    (fun z => ∃ K, V.atPair (z 4) (z 0) K ∧ Neighborhood V (z 2) (z 3) K (z 1))
    (by unfold Neighborhood; sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro i mi
    obtain ⟨U,nb⟩ := neighborhood V Z S (V.app L i)
    exact ⟨U,(law.led.1 _).mpr ⟨fun _ t => ((nb _).mp t).1,_,win.2.1 _ mi,(nb.control sz).2⟩,
      _,(win.1.2 _ mi).2,nb⟩)
  refine ⟨f,mf,?_⟩
  intro i mi
  obtain ⟨k,atx,nb⟩ := ev i mi
  change V.atPair L i k at atx
  rw [map_at win.1 atx]
  exact nb

end
end IU11121.Spectra.FreshRows
