import IU11121RowsLayerSequence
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

theorem small_box (ma : V.AtMost A V.omega) (mb : V.AtMost B V.omega) :
    ∃ X, V.AtMost X V.omega ∧ V.Product A B X := by
  obtain ⟨X,pr⟩ := V.cartesian A B
  exact ⟨X,prod_size (V:=V) ⟨V.omega_card,.inl rfl⟩ pr ma mb,pr⟩

theorem finite_letters (small : V.AtMost A V.omega) :
    ∃ T, V.AtMost T V.omega ∧ ∀ (W : ZFCModel.{0}) (ι : V.obj → W.obj), BaseChange V W ι →
      ∀ s, W.sub s (ι A) → FiniteSet W s → W.mem s (ι T) := by
  obtain ⟨T,m,h⟩ := IU11122.finite_alphabet small
  refine ⟨T,m,?_⟩
  intro W ι bc s sub fs
  obtain ⟨f,sf,rfl⟩ := bc.finite_sub sub fs
  exact (bc.mem _ _).mpr ((h _).mpr ⟨sf,bc.reflect_finite fs⟩)

def CellAlphabet (V : ZFCModel.{0}) (A : V.obj) :=
  V.AtMost A V.omega ∧
    ∀ (W : ZFCModel.{0}) (ι : V.obj → W.obj), BaseChange V W ι →
      ∀ (κ : Measured.Kind) Φ N p, Scale W.toSets Φ N → Condition W.toSets κ Φ N p →
        W.sub p (ι A)

theorem cell_alphabet (V : ZFCModel.{0}) : ∃ A, CellAlphabet V A := by
  have mt : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have sm := sub_bound (V.omega_ord.1 _ mt)
  obtain ⟨A,ma,pr⟩ := small_box (V.refl_bound V.omega) sm
  obtain ⟨B,mb,gmask⟩ := finite_letters ma
  obtain ⟨C,mc,word⟩ := function_alphabet sm
  obtain ⟨D,md,poss⟩ := finite_letters mc
  obtain ⟨E,me,pe⟩ := small_box mb md
  obtain ⟨F,mf,pf⟩ := small_box (V.refl_bound V.omega) me
  obtain ⟨H,mh,ph⟩ := small_box (V.refl_bound V.omega) mf
  obtain ⟨L,ml⟩ := stem_alphabet V
  obtain ⟨T,m,pt⟩ := small_box ml.1 mh
  refine ⟨T,m,?_⟩
  rintro W ι bc κ Φ N p sc ⟨S,r,tr,_⟩ z mz
  obtain ⟨_,mp⟩ := tr.1
  obtain ⟨s,ms,rfl⟩ := mp.1 _ mz
  obtain ⟨_,_,k,n,g,P,c,nd,cr,_⟩ := tr.2.2 _ ms
  have ar := arity_number sc κ nd.1
  have tg : W.mem g (ι B) := by
    obtain ⟨u,su,mg⟩ := cr.2.2.1
    apply gmask W ι bc g _ (IU11122.finite_graph
      (finite_of_bound (sub_bound su) (finite_num W ar)) mg)
    intro y my
    obtain ⟨i,mi,rfl⟩ := mg.1 _ my
    apply (bc.prod pr _).mpr
    rw [bc.omega,bc.two]
    exact ⟨_,_,W.omega_ord.1 _ ar _ (su _ mi),(mg.2 _ mi).1,rfl⟩
  have tp : W.mem P (ι D) := by
    obtain ⟨X,mx⟩ := W.map_space (arity W.toSets κ N k) W.two
    have fx := function_finite (finite_num W (show W.mem W.two W.omega by rw [← bc.two];exact (bc.nat _).mpr mt)) ar mx
    refine poss W ι bc P (fun w mw => word W ι bc _ _ ar ?_)
      (finite_of_bound (sub_bound (fun w mw => (mx _).mpr (cr.2.2.2.2.1 w mw).1)) fx)
    rw [bc.two]
    exact (cr.2.2.2.2.1 w mw).1
  unfold InternalTree.Cell at c
  rw [c]
  exact (bc.prod pt _).mpr ⟨_,_,ml.2 W ι bc _ _ _ _ _ sc nd,
    (bc.prod ph _).mpr ⟨_,_,bc.omega.symm ▸ nd.1,
      (bc.prod pf _).mpr ⟨_,_,bc.omega.symm ▸ cr.1,
        (bc.prod pe _).mpr ⟨_,_,tg,tp,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end
end IU11121.Spectra.FreshRows
