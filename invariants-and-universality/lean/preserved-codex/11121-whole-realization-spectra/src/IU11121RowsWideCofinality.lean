import IU11121RowsMeasuredIteration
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


theorem wide_cofinality (md : V.mem d V.omegaTwo) (wide : WideClosure V f d) :
    V.Cofinality V.omegaOne d := by
  have one : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  refine ⟨one.1,?_,?_⟩
  · obtain ⟨g,mg,onto⟩ := onto_of_small (below_next V.laws.omegaTwo_spec one md)
      ⟨_,wide.1⟩
    refine ⟨g,mg,?_⟩
    intro x mx
    obtain ⟨i,mi,e⟩ := onto x mx
    exact ⟨_,mi,.inl e.symm⟩
  rintro b mb ⟨g,mg,cover⟩
  have small : V.AtMost b V.omega :=
    below_next V.laws.omegaOne_spec ⟨V.omega_card,.inl rfl⟩ mb
  obtain ⟨x,mx,_⟩ := cover _ wide.1
  obtain ⟨h,mh,onto⟩ := onto_of_small small ⟨x,mx⟩
  obtain ⟨p,mp,read⟩ := IU11122.compose_internal mh mg
  obtain ⟨a,ma,_,bound⟩ := wide.2 _ mp
  obtain ⟨i,mi,top⟩ := cover a ma
  obtain ⟨n,mn,e⟩ := onto i mi
  have lt := bound _ mn
  rw [read _ mn,e] at lt
  rcases top with eq|gt
  · exact not_self V a (eq.symm ▸ lt)
  exact not_self V a ((ord_mem V.laws.omegaTwo_spec.1.1 md).2.1 _ ma _ lt _ gt)

def CofinalRange (V : ZFCModel.{0}) (b d : V.obj) :=
  ∃ f, V.Map f b d ∧ ∀ x, V.mem x d →
    ∃ i y, V.mem i b ∧ V.atPair f i y ∧ (x = y ∨ V.mem x y)

def MinCof (V : ZFCModel.{0}) (w d : V.obj) :=
  CofinalRange V w d ∧ ∀ b, V.mem b w → ¬ CofinalRange V b d

theorem cofinal_range (V : ZFCModel.{0}) (b d : V.obj) :
    CofinalRange V b d ↔ ∃ f, V.Map f b d ∧ ∀ x, V.mem x d →
      ∃ i, V.mem i b ∧ (x = V.app f i ∨ V.mem x (V.app f i)) := by
  constructor
  · rintro ⟨f,mf,h⟩
    refine ⟨f,mf,?_⟩
    intro x mx
    obtain ⟨i,y,mi,k,v⟩ := h x mx
    exact ⟨i,mi,by rw [map_at mf k];exact v⟩
  rintro ⟨f,mf,h⟩
  refine ⟨f,mf,?_⟩
  intro x mx
  obtain ⟨i,mi,v⟩ := h x mx
  exact ⟨i,_,mi,(mf.2 _ mi).2,v⟩

theorem first_cofinality : MinCof V V.omegaOne d ↔ V.Cofinality V.omegaOne d := by
  unfold MinCof Sets.Cofinality
  simp only [cofinal_range,V.laws.omegaOne_spec.1,true_and]

theorem minCofD (V : ZFCModel.{0}) (w d : ℕ) :
    V.D (fun z => MinCof V (z w) (z d)) := by
  unfold MinCof CofinalRange
  sets16410

theorem clubD (V : ZFCModel.{0}) (k c e : ℕ) :
    V.D (fun z => V.sub (z c) (z k) ∧
      (∀ i, V.mem i (z k) → ∃ j, V.mem j (z c) ∧ V.mem i j) ∧
      ∀ i, V.mem i (z k) → i ≠ z e →
      (∀ j, V.mem j i → ∃ a, V.mem a (z c) ∧ V.mem a i ∧ V.mem j a) → V.mem i (z c)) := by
  unfold Ne
  sets16410

end
end IU11121.Spectra.FreshRows
