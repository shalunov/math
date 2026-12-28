import IU11121RowsReadBelow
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

theorem wide_reading [Countable V.obj] {d : MeasuredIteration V Z V.omegaTwo}
    (gen : Generic d.order G₀) {a : (extension d.presentation gen).obj}
    (ma : (extension d.presentation gen).Map a (extension d.presentation gen).omega
      (check d.presentation gen K)) :
    ∃ z, V.mem z V.omegaTwo ∧
      ∀ i, V.mem i V.omegaTwo → V.sub z i → ReadBelow d G₀ gen K a i := by
  obtain ⟨S,sub,sm,read⟩ := read_bounded (wide_decisions d) gen ma
  have one : V.InfiniteCard V.omegaOne :=
    ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  obtain ⟨z,mz,s⟩ := bounded_part one V.laws.omegaTwo_spec sub (ZFCModel.trans sm (small_omega one))
  exact ⟨z,mz,fun _ mi zi => read _ mi (fun _ m => zi _ (s _ m))⟩

theorem late_stream [Countable V.obj] {d : MeasuredIteration V Z V.omegaTwo}
    (gen : Generic d.order G₀) {a : (extension d.presentation gen).obj}
    (ma : (extension d.presentation gen).Map a (extension d.presentation gen).omega
      (extension d.presentation gen).two) :
    ∃ z, V.mem z V.omegaTwo ∧ ∀ i, V.mem i V.omegaTwo → V.sub z i →
      ∀ κ (s : EmbeddedStep d G₀ gen i κ),
        ∃ u, (extension s.stage s.pref).Map u (extension s.stage s.pref).omega
          (extension s.stage s.pref).two ∧ s.before u = a := by
  rw [← (ground_change d.presentation gen).two] at ma
  obtain ⟨z,mz,read⟩ := wide_reading gen ma
  refine ⟨z,mz,?_⟩
  intro i mi zi κ s
  rw [← (ground_change s.stage s.pref).two]
  exact read i mi zi s.stage s.pref s.before s.base s.ground

end
end IU11121.Spectra.FreshRows
