import IU11121RowsFirstCardinal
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

theorem function_alphabet (sm : V.AtMost A V.omega) :
    ∃ T, V.AtMost T V.omega ∧
      ∀ (W : ZFCModel.{0}) (ι : V.obj → W.obj), BaseChange V W ι →
      ∀ k s, W.mem k W.omega → W.Map s k (ι A) → W.mem s (ι T) := by
  obtain ⟨U,r⟩ := V.cartesian V.omega A
  obtain ⟨T,m,h⟩ := IU11122.finite_alphabet
    (prod_size (V:=V) ⟨V.omega_card,.inl rfl⟩ r (V.refl_bound _) sm)
  refine ⟨T,m,?_⟩
  intro W ι bc k s mk ms
  have sub : W.sub s (ι U) := by
    intro z mz
    obtain ⟨i,mi,e⟩ := ms.1 _ mz
    exact (bc.prod r z).mpr ⟨_,_,(show W.mem i (ι V.omega) by
      rw [bc.omega];exact W.omega_ord.1 _ mk _ mi),(ms.2 _ mi).1,e⟩
  let j : Iℕ W := ⟨k,mk⟩
  have fs := IU11122.finite_graph j.finite ms
  obtain ⟨f,sf,rfl⟩ := bc.finite_sub sub fs
  exact (bc.mem _ _).mpr ((h _).mpr ⟨sf,bc.reflect_finite fs⟩)

def StemAlphabet (V : ZFCModel.{0}) (T : V.obj) :=
  V.AtMost T V.omega ∧
    ∀ (W : ZFCModel.{0}) (ι : V.obj → W.obj), BaseChange V W ι →
      ∀ (κ : Measured.Kind) Φ N s k, Scale W.toSets Φ N → Node W.toSets κ N s k →
        W.mem s (ι T)

theorem stem_alphabet (V : ZFCModel.{0}) : ∃ T, StemAlphabet V T := by
  have mt : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨A,sm,read⟩ := function_alphabet (V:=V) (A:=V.two) (sub_bound (V.omega_ord.1 _ mt))
  obtain ⟨T,m,ok⟩ := function_alphabet sm
  refine ⟨T,m,?_⟩
  intro W ι bc d Φ N s k sc nd
  obtain ⟨_,ms⟩ := nd.2.1
  apply ok W ι bc k s nd.1
  refine ⟨ms.1,?_⟩
  intro i mi
  refine ⟨read W ι bc _ _ (arity_number sc d (W.omega_ord.1 _ nd.1 _ mi)) ?_,(ms.2 _ mi).2⟩
  rw [bc.two]
  exact nd.2.2 _ mi

end
end IU11121.Spectra.FreshRows
