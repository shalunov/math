import IU11121RowsPositiveTable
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

theorem field_small (law : Data V J X b c g μ) (sm : V.AtMost J V.omega) :
    V.AtMost c V.omega := by
  have mtwo : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨L,sl,pr⟩ := small_box sm (sub_bound (V.omega_ord.1 _ mtwo))
  obtain ⟨A,sa,ma⟩ := IU11122.finite_alphabet sl
  obtain ⟨B,sb,mb⟩ := IU11122.finite_alphabet sa
  obtain ⟨R,hr⟩ := V.relate c B (V.env X)
    (fun z => ProductSpace.Reads V (z 2) (z 1) (z 0))
    (by unfold ProductSpace.Reads;sets16410)
  refine ZFCModel.trans (disjoint_codes hr ?_ ?_) sb
  · intro e me
    obtain ⟨ex,K,fin,dep⟩ := (law.led.1 _).mp me
    obtain ⟨U,tab⟩ := tabulate V K e
    refine ⟨U,(mb _).mpr ⟨?_,?_⟩,table_reads law.alg.1 ex fin.1 dep tab⟩
    · intro a m
      have map := ((tab _).mp m).1
      refine (ma _).mpr ⟨?_,IU11122.finite_graph fin.2 map⟩
      intro z mz
      obtain ⟨i,mi,k⟩ := map.1 _ mz
      exact (pr _).mpr ⟨_,_,fin.1 _ mi,(map.2 _ mi).1,k⟩
    obtain ⟨Y,sy⟩ := V.map_space K V.two
    have sub : V.sub U Y := fun _ m => (sy _).mpr ((tab _).mp m).1
    exact finite_of_bound (sub_bound sub) (finite_space fin.2 sy)
  exact fun e d _ _ _ _ a b => V.laws.ext e d fun r => (a r).trans (b r).symm

theorem field_roster (law : Data V J X b c g μ) (sm : V.AtMost J V.omega) :
    ∃ h, V.Map h V.omega c ∧ V.Onto h V.omega c :=
  onto_of_small (field_small law sm) ⟨X,(law.led.1 _).mpr (local_full V J X)⟩

end
end IU11121.Spectra.FreshRows
