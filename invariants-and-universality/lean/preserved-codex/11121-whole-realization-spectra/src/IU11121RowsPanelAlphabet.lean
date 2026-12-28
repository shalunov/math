import IU11121RowsTraceCompatibility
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

theorem countable_power_one (gch : V.GCH) : V.CountablePower V.omegaOne := by
  obtain ⟨F,rf⟩ := V.map_space V.omega V.omegaOne
  exact ⟨F,rf,ZFCModel.antisymm
    (countable_power (V:=V) ⟨V.omega_card,.inl rfl⟩ (gch_powers gch).1
      (V.refl_bound V.omegaOne) rf) (V.constants rf)⟩

theorem finite_small (fin : FiniteSet V A) : V.AtMost A V.omega := by
  obtain ⟨n,m,e⟩ := fin
  exact ZFCModel.trans (small_of_equinum e) (sub_bound (V.omega_ord.1 _ m))

theorem small_alphabet (gch : V.GCH) (sm : V.AtMost A V.omegaOne) :
    ∃ L, V.AtMost L V.omegaOne ∧ ∀ x, V.mem x L ↔ V.sub x A ∧ FiniteSet V x := by
  obtain ⟨L,h⟩ := V.cut (V.power A) (V.env V.omega)
    (fun z => ∃ n, V.mem n (z 1) ∧ V.Equinum (z 0) n) (by sets16410)
  have r (x) : V.mem x L ↔ V.sub x A ∧ FiniteSet V x :=
    (h x).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have cw := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  exact ⟨L,countable_family cw (countable_power_one gch) sm
    (fun _ m => ⟨((r _).mp m).1,finite_small ((r _).mp m).2⟩),r⟩

def SignalBox (V : ZFCModel.{0}) (K A X : V.obj) :=
  ∃ B L Y, V.Product K A B ∧ (∀ t, V.mem t L ↔ V.sub t B ∧ FiniteSet V t) ∧
    V.Product V.omega L Y ∧ V.Product K Y X

theorem small_signal_box (gch : V.GCH) (sm : V.AtMost K V.omegaOne)
    (ma : V.AtMost A V.omega) : ∃ X, V.AtMost X V.omegaOne ∧ SignalBox V K A X := by
  have cw := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨B,pr⟩ := V.cartesian K A
  obtain ⟨L,ml,h⟩ := small_alphabet gch (prod_size cw pr sm (ZFCModel.trans ma (small_omega cw)))
  obtain ⟨Y,py⟩ := V.cartesian V.omega L
  obtain ⟨X,px⟩ := V.cartesian K Y
  exact ⟨X,prod_size cw px sm (prod_size cw py (small_omega cw) ml),B,L,Y,pr,h,py,px⟩

theorem countable_signal_box (sm : V.AtMost K V.omega)
    (ma : V.AtMost A V.omega) : ∃ X, V.AtMost X V.omega ∧ SignalBox V K A X := by
  obtain ⟨B,mb,pr⟩ := small_box sm ma
  obtain ⟨L,ml,h⟩ := IU11122.finite_alphabet mb
  obtain ⟨Y,my,py⟩ := small_box (V.refl_bound V.omega) ml
  obtain ⟨X,mx,px⟩ := small_box sm my
  exact ⟨X,mx,B,L,Y,pr,h,py,px⟩

theorem SignalBox.has (box : SignalBox V K A X) (mi : V.mem i K) (ml : V.mem l V.omega)
    (ms : V.sub S K) (fin : FiniteSet V S) (my : V.Map y S A) :
    V.mem (V.ordered i (V.ordered l y)) X := by
  obtain ⟨B,L,Y,pr,h,py,px⟩ := box
  have sub : V.sub y B := by
    intro z mz
    obtain ⟨j,mj,rfl⟩ := my.1 _ mz
    exact (pr _).mpr ⟨_,_,ms _ mj,(my.2 _ mj).1,rfl⟩
  exact (px _).mpr ⟨_,_,mi,(py _).mpr ⟨_,_,ml,(h _).mpr ⟨sub,IU11122.finite_graph fin my⟩,rfl⟩,rfl⟩

end
end IU11121.Spectra.FreshRows
