import IU11121RowsBorelForecast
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

def PostedTable (V : ZFCModel.{0}) (X b f Q g : V.obj) :=
  V.Map g V.omega b ∧ ∀ n, V.mem n V.omega → ∀ z, V.mem z X →
    (V.mem z (V.app g n) ↔ Posted V (Forecast V f z) Q n)

theorem forecast_posts (std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (h : ∀ i, V.mem i I → ∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z i x))
    (post : SmallPosts V I B Q) : ∃ g, PostedTable V X b f Q g := by
  have d : Question V X V.omega (fun n z => Posted V (Forecast V f z) Q n) :=
    V.relate V.omega X (push f (V.env Q))
      (fun e => Posted V (Forecast V (e 2) (e 1)) (e 3) (e 0))
      (by unfold Posted MatchesStems Forecast;solveTree11121 std)
  refine d.event_map ?_
  intro n mn
  have t : Question V X (V.app Q n) (fun y z => MatchesStems V (Forecast V f z) y) :=
    V.relate (V.app Q n) X (V.env f)
      (fun e => MatchesStems V (Forecast V (e 2) (e 1)) (e 0))
      (by unfold MatchesStems Forecast;sets16410)
  refine t.any sig (finite_small (post.2 n mn).1) ?_
  intro y my
  obtain ⟨S,sub,fs,map⟩ := (post.2 n mn).2 _ my
  exact observe_matches sig y map fs (fun _ m => h _ (sub _ m))

theorem forecast_table (std : StandardApp V) (law : Data V L X b c g μ)
    (sm : V.AtMost L V.omega) (ord : V.Ordinal J) (sub : V.sub I J)
    (tr : SmallTrace V I B T) (fin : ∀ x, V.mem x B → FiniteSet V x)
    (small : V.AtMost C V.omega) (post : SmallPosts V I B Q)
    (rows : ∀ i, V.mem i E → WalkingRows V K L (V.app A i)) (R U : V.obj) :
    ∃ f h, Predicts V X I B C R T A E U f ∧ PostedTable V X b f Q h := by
  obtain ⟨f,read⟩ := forecast_exists std ord sub tr X C R A E U
  obtain ⟨h,t⟩ := forecast_posts std law.probability.1
    (forecast_measurable std law sm tr fin small rows read) post
  exact ⟨f,h,read,t⟩

end
end IU11121.Spectra.FreshRows
