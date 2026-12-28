import IU11121RowsLateReading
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

theorem BaseChange.bound (bc : BaseChange V W ι) (m : V.AtMost A B) :
    W.AtMost (ι A) (ι B) := by
  obtain ⟨f,mf,inj⟩ := m
  exact ⟨_,bc.map mf,bc.injOn mf inj⟩

theorem CoversGround.reflect (cov : CoversGround V W ι) (bc : BaseChange V W ι)
    (m : W.AtMost (ι A) W.omega) : V.AtMost A V.omega := by
  by_cases h : ∃ x, V.mem x A
  · obtain ⟨x,mx⟩ := h
    obtain ⟨f,mf,onto⟩ := onto_of_small m ⟨_,(bc.mem _ _).mpr mx⟩
    obtain ⟨B,_,sm,b⟩ := cov _ _ mf
    apply ZFCModel.trans _ sm
    apply sub_bound
    intro y my
    obtain ⟨n,mn,eq⟩ := onto _ ((bc.mem _ _).mpr my)
    exact (bc.mem _ _).mp (eq ▸ (b.2 _ mn).1)
  exact sub_bound (fun x mx => (h ⟨x,mx⟩).elim)

theorem CoversGround.omegaOne (cov : CoversGround V W ι) (bc : BaseChange V W ι)
    (ord : W.Ordinal (ι V.omegaOne)) :
    ι V.omegaOne = W.omegaOne := by
  have n1 := V.laws.omegaOne_spec
  have n2 := W.laws.omegaOne_spec
  have big : ¬ W.AtMost (ι V.omegaOne) W.omega :=
    fun h => smaller n1.1 n1.2.1 (cov.reflect bc h)
  have small (x) (mx : W.mem x (ι V.omegaOne)) : W.AtMost x W.omega := by
    obtain ⟨y,my,rfl⟩ := (bc.members _ _).mp mx
    rw [← bc.omega]
    exact bc.bound (below_next n1 ⟨V.omega_card,.inl rfl⟩ my)
  rcases ord_compare ord n2.1.1 with s|m
  · rcases ord_compare n2.1.1 ord with t|k
    · exact W.laws.ext _ _ fun i => ⟨t i,s i⟩
    exact (smaller n2.1 n2.2.1 (small _ k)).elim
  exact (big (below_next n2 ⟨W.omega_card,.inl rfl⟩ m)).elim

theorem iteration_omegaOne [Countable V.obj] {d : MeasuredIteration V Z V.omegaTwo}
    (gen : Generic d.order G₀) :
    check d.presentation gen V.omegaOne = (extension d.presentation gen).omegaOne :=
  (iteration_bounds d gen).1.omegaOne (ground_change d.presentation gen)
    (old_ordinal d.presentation gen V.laws.omegaOne_spec.1.1)

end
end IU11121.Spectra.FreshRows
