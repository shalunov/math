import IU11121RowsSimultaneousFusion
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

theorem internal_succ_ordinal (hi : V.Ordinal i) : V.Ordinal (V.succ i) := by
  refine ⟨?_,?_,?_⟩
  · intro x mx y my
    apply (V.mem_succ _ _).mpr
    left
    rcases (V.mem_succ _ _).mp mx with m|rfl
    · exact hi.1 _ m _ my
    exact my
  · intro x mx
    rcases (V.mem_succ _ _).mp mx with m|rfl
    · exact hi.2.1 _ m
    exact hi.1
  intro x y mx my
  rcases (V.mem_succ _ _).mp mx with hx|rfl <;>
    rcases (V.mem_succ _ _).mp my with hy|rfl
  · exact hi.2.2 _ _ hx hy
  · exact .inr (.inl hx)
  · exact .inr (.inr hy)
  exact .inl rfl

theorem internal_limit (inf : V.InfiniteCard J) (mi : V.mem i J) : V.mem (V.succ i) J := by
  rcases ord_compare (M:=V) (internal_succ_ordinal (ord_mem inf.1.1 mi)) inf.1.1 with s|m
  · obtain ⟨d,md,id⟩ := larger inf mi
    have self : V.mem i i := by
      rcases (V.mem_succ _ _).mp (s _ md) with di|e
      · exact (ord_mem inf.1.1 mi).1 _ di _ id
      exact e ▸ id
    obtain ⟨A,hA⟩ := V.cut J (V.env i) (fun z => z 0 = z 1) (by sets16410)
    obtain ⟨a,ma,no⟩ := V.laws.foundation A (nonempty_set ((hA _).mpr ⟨mi,rfl⟩))
    have eq : a = i := ((hA a).mp ma).2
    subst a
    exact (no _ self ma).elim
  exact m

theorem wide_decisions [Countable V.obj] (d : MeasuredIteration V Z V.omegaTwo) :
    FiniteDecisions d.presentation :=
  simultaneous_fusion d (fun _ => internal_limit (second_infinite V))

end
end IU11121.Spectra.FreshRows
