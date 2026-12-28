import IU11121RowsOldBounds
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

def CoversGround (V W : ZFCModel.{0}) (ι : V.obj → W.obj) :=
  ∀ K a, W.Map a W.omega (ι K) →
    ∃ A, V.sub A K ∧ V.AtMost A V.omega ∧ W.Map a W.omega (ι A)

def BoundsNumbers (V W : ZFCModel.{0}) (ι : V.obj → W.obj) :=
  ∀ a, W.Map a W.omega W.omega →
    ∃ f, V.Map f V.omega V.omega ∧ ∀ n, W.mem n W.omega → W.mem (W.app a n) (W.app (ι f) n)

theorem FiniteDecisions.covers [Countable V.obj] (dec : FiniteDecisions P)
    (g₀ : Generic O G₀) : CoversGround V (extension P g₀) (check P g₀) := by
  intro K a ma
  obtain ⟨S,h,read⟩ := dec.slalom g₀ ma
  obtain ⟨A,sub,sm,cover⟩ := h.cover
  have bc := ground_change P g₀
  refine ⟨A,sub,sm,ma.1,?_⟩
  intro n mn
  obtain ⟨k,mk,rfl⟩ := bc.naturals mn
  obtain ⟨y,my,e⟩ := read _ mk
  exact ⟨e.symm ▸ (bc.mem _ _).mpr ((cover _).mpr ⟨_,mk,my⟩),(ma.2 _ mn).2⟩

theorem FiniteDecisions.bounds [Countable V.obj] (dec : FiniteDecisions P)
    (g₀ : Generic O G₀) : BoundsNumbers V (extension P g₀) (check P g₀) := by
  intro a ma
  have bc := ground_change P g₀
  obtain ⟨S,h,read⟩ := dec.slalom (K:=V.omega) g₀ (by rwa [bc.omega])
  obtain ⟨f,mf,dom⟩ := h.bounded
  refine ⟨f,mf,?_⟩
  intro n mn
  obtain ⟨k,mk,rfl⟩ := bc.naturals mn
  obtain ⟨y,my,e⟩ := read _ mk
  rw [bc.app mf mk,e]
  exact (bc.mem _ _).mpr (dom _ mk _ my)

theorem iteration_bounds [Countable V.obj] (d : MeasuredIteration V Z V.omegaTwo)
    (gen : Generic d.order G₀) :
    CoversGround V (extension d.presentation gen) (check d.presentation gen) ∧
      BoundsNumbers V (extension d.presentation gen) (check d.presentation gen) :=
  ⟨(wide_decisions d).covers gen,(wide_decisions d).bounds gen⟩

end
end IU11121.Spectra.FreshRows
