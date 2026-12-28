import IU11121RowsBranchMatrix
import IU11121RowsFiberCompact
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

def Adherent (V : ZFCModel.{0}) (J A w : V.obj) :=
  ∀ K, FiniteSubset V.toSets K J →
    ∃ x, V.mem x A ∧ ∀ i, V.mem i K → V.app x i = V.app w i

def Approached (V : ZFCModel.{0}) (J U F R A w : V.obj) :=
  ∀ i, V.mem i V.omega → ∀ j, V.mem j J →
    ∃ s l x, V.mem s U ∧ V.sub s F ∧ V.mem l V.omega ∧ V.sub i l ∧
      (∃ y, V.atPair s l y) ∧ V.mem x A ∧ V.atPair R s x ∧ V.app x j = V.app w j

theorem matrix_witness (sp : Space V J Z) (sub : V.sub A Z)
    (hits : ∀ i, V.mem i V.omega →
      ∃ s, V.mem s U ∧ V.sub s F ∧ (∃ y, V.atPair s i y) ∧ ∃ x, V.mem x A ∧ V.atPair R s x) :
    ∃ w, V.mem w Z ∧ Adherent V J A w ∧ Approached V J U F R A w := by
  obtain ⟨L,rel⟩ := V.relate V.omega Z (push U (push F (push A (V.env R))))
    (fun z => V.mem (z 1) (z 4) ∧ ∃ s, V.mem s (z 2) ∧ V.sub s (z 3) ∧
      (∃ y, V.atPair s (z 0) y) ∧ V.atPair (z 5) s (z 1)) (by sets16410)
  change V.Rel V.omega Z L (fun i x => V.mem x A ∧ ∃ s, V.mem s U ∧ V.sub s F ∧
    (∃ y, V.atPair s i y) ∧ V.atPair R s x) at rel
  obtain ⟨G,pf,cof⟩ := cofinal_ultra rel (by
    intro i mi
    obtain ⟨s,ms,sf,hit,x,mx,rd⟩ := hits i mi
    exact ⟨x,sub _ mx,mx,s,ms,sf,hit,rd⟩)
  obtain ⟨w,mw,sel⟩ := point sp pf
  refine ⟨w,mw,?_,?_⟩
  · intro K fin
    obtain ⟨D₀,md,agree⟩ := finite_test sp pf.1 mw sel fin
    obtain ⟨_,x,_,_,_,⟨mx,_⟩,dx⟩ := cof _ md _ V.laws.infinity.1.1
    exact ⟨x,mx,agree _ dx⟩
  intro i mi j mj
  obtain ⟨D₀,md,agree⟩ := sel _ mj
  obtain ⟨l,x,ml,il,_,⟨mx,s,ms,sf,hit,rd⟩,dx⟩ := cof _ md _ mi
  exact ⟨s,l,x,ms,sf,ml,il,hit,mx,rd,agree _ dx⟩

end
end IU11121.Spectra.FreshRows
