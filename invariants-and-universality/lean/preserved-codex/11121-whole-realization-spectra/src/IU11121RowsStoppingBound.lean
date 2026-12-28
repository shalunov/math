import IU11121RowsStopParts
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

variable {Z' b' c' g' μ' : W.obj}

theorem stopping_bound (std : StandardApp V) (P : Data V J Z b c g μ)
    (ma : V.mem A c) (me : V.mem E c) (ea : V.sub E A)
    (pf : PrefixSet V I h) (pr : IU11121.PosRat V.toSets r)
    (ex : ∀ x, V.mem x E → ∃ i, V.mem i I ∧ Alarm V J Z μ (V.app h i) x A r) :
    ¬ V.mem r (V.app μ E) := by
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
  obtain ⟨az,L,fl,ca⟩ := (P.led.1 _).mp ma
  obtain ⟨ez,U,fu,ce⟩ := (P.led.1 _).mp me
  obtain ⟨K,fin,lk,uk⟩ := finite_join fl fu
  obtain ⟨F,sf⟩ := V.map_space K V.two
  obtain ⟨T,ta⟩ := tabulate V K E
  obtain ⟨X,cart⟩ := V.cartesian T F
  have st : V.sub T F := fun _ m => (sf _).mpr ((ta _).mp m).1
  obtain ⟨f,mf,hits⟩ := stop_table std sf cart ta ea ex
  have ff := finite_space fin.2 sf
  have ft := table_small fin.2 ta
  have sum : number V X * d ≤ number V F * (a * number V F) := by
    apply part_sum_bound mf (finite_prod ft ff cart) ff
    intro u S mu hs
    apply stop_part_bound std P az fin (mono_controls ca lk) pf cart sf st pa pd mu (part_sub mf hs)
    intro z mz
    rw [← map_at mf ((hs _).mp mz)]
    exact hits _ (part_sub mf hs _ mz)
  have bd : number V T * d ≤ a * number V F := by
    apply cancel_pos_left (γ:=number V F) _ (space_pos fin.2 sf)
    rw [prod_count ft ff cart,mul_comm (number V T),mul_assoc] at sum
    exact sum
  have wt := value P.alg.1 P.led ez fin (mono_controls ce uk) ta sf
  rw [← P.same me] at wt
  intro hit
  exact ((frac_lt pd (space_pos fin.2 sf)).mp ((wt _).mp hit).2).not_ge bd

end
end IU11121.Spectra.FreshRows
