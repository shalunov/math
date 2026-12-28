import IU11121RowsJointChoice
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

theorem collect_finite (fin : FiniteSet V F)
    (total : ∀ w, V.mem w F → ∃ b, V.sub b D ∧ FiniteSet V b ∧ V.atPair R w b) :
    ∃ B, V.sub B D ∧ FiniteSet V B ∧
      ∀ w, V.mem w F → ∃ b, V.sub b B ∧ V.atPair R w b := by
  obtain ⟨A,hA⟩ := V.cut (V.power F) (push D (push R (V.env V.omega)))
    (fun z => ∃ B, V.sub B (z 1) ∧ (∃ n, V.mem n (z 3) ∧ V.Equinum B n) ∧
      ∀ w, V.mem w (z 0) → ∃ b, V.sub b B ∧ V.atPair (z 2) w b) (by sets16410)
  have test (t) : V.mem t A ↔ V.sub t F ∧ ∃ B, V.sub B D ∧ FiniteSet V B ∧
      ∀ w, V.mem w t → ∃ b, V.sub b B ∧ V.atPair R w b := by
    rw [hA,V.laws.power_spec]
    exact Iff.rfl
  apply ((test F).mp (finite_induction A ?_ ?_ ⟨fun _ m => m,fin⟩)).2
  · have nil (b) : V.sub V.empty b := fun _ m => (V.laws.empty_spec _ m).elim
    exact (test _).mpr ⟨nil _,V.empty,nil _,finite_num V V.laws.infinity.1.1,
      fun _ m => (V.laws.empty_spec _ m).elim⟩
  intro t i _ mi _ mt
  obtain ⟨st,B,sb,fb,hit⟩ := (test _).mp mt
  obtain ⟨b,sub,small,bi⟩ := total i mi
  obtain ⟨u,un⟩ := union_set V B b
  refine (test _).mpr ⟨?_,u,?_,finite_union fb small un,?_⟩
  · intro w mw
    rcases (V.adjoin_iff _ _ _).mp mw with h|rfl
    · exact st _ h
    exact mi
  · intro w mw
    exact ((un _).mp mw).elim (sb _) (sub _)
  intro w mw
  rcases (V.adjoin_iff _ _ _).mp mw with h|rfl
  · obtain ⟨c,sc,rc⟩ := hit _ h
    exact ⟨c,fun _ m => (un _).mpr (.inl (sc _ m)),rc⟩
  exact ⟨b,fun _ m => (un _).mpr (.inr m),bi⟩

end
end IU11121.Spectra.FreshRows
