import IU11121RowsQuestion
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

def ForecastBorel (V : ZFCModel.{0}) (X b I B f i : V.obj) :=
  ∀ j, V.mem j I → V.mem j i → ∀ x, V.mem x B →
    IU11122.Observed V X b (fun z => Forecast V f z j x)

theorem observe_matches (sig : IU11121.Sigma V.toSets X b)
    (y : V.obj) (my : V.Map y S B) (small : FiniteSet V S)
    (obs : ∀ j, V.mem j S → ∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z j x)) :
    IU11122.Observed V X b (fun z => MatchesStems V (Forecast V f z) y) := by
  have d : Question V X S (fun j z => ∃ x, V.atPair y j x ∧ Forecast V f z j x) :=
    V.relate S X (push y (V.env f)) (fun e =>
      ∃ x, V.atPair (e 2) (e 0) x ∧ Forecast V (e 3) (e 1) (e 0) x)
      (by unfold Forecast;sets16410)
  refine obs_congr (d.all sig (finite_small small) ?_) ?_
  · intro j mj
    refine obs_congr (obs j mj _ (my.2 _ mj).1) ?_
    exact fun _ _ => ⟨fun h => ⟨_,(my.2 _ mj).2,h⟩,fun ⟨_,a,h⟩ => (map_at my a).symm ▸ h⟩
  intro z _
  constructor
  · intro g j x e
    obtain ⟨w,a,h⟩ := g j (pair_domain my e).1
    exact (map_at my a).symm.trans (map_at my e) ▸ h
  exact fun h j m => ⟨_,(my.2 _ m).2,h _ _ (my.2 _ m).2⟩

def ScanSignal (V : ZFCModel.{0}) (R f z i x n w : V.obj) :=
  ∃ l y, w = V.ordered i (V.ordered l y) ∧ V.mem l V.omega ∧ V.sub n l ∧
    QueryAt V R (V.succ l) x ∧ MatchesStems V (Forecast V f z) y

theorem recurs_signal :
    Recurs V R T f z i x ↔ ∀ n, V.mem n V.omega →
      ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w := by
  constructor
  · intro h n mn
    obtain ⟨l,ml,sub,q,y,my,k⟩ := h n mn
    exact ⟨_,my,l,y,rfl,ml,sub,q,k⟩
  intro h n mn
  obtain ⟨_,m,l,y,rfl,ml,sub,q,k⟩ := h n mn
  exact ⟨l,ml,sub,q,y,m,k⟩

theorem observe_recurs (_std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (tr : SmallTrace V I B T) (prior : ForecastBorel V X b I B f i)
    (R x : V.obj) : IU11122.Observed V X b (fun z => Recurs V R T f z i x) := by
  have d : Question V X V.omega (fun n z => ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w) :=
    V.relate V.omega X (push T (push R (push f (push i (V.env x)))))
      (fun e => ∃ w, V.mem w (e 2) ∧ ScanSignal V (e 3) (e 4) (e 1) (e 5) (e 6) (e 0) w)
      (by unfold ScanSignal QueryAt MatchesStems Forecast;solveTree11121 _std)
  refine obs_congr (d.all sig (V.refl_bound _) ?_) (fun _ _ => recurs_signal.symm)
  intro n _
  have k : Question V X T (fun w z => ScanSignal V R f z i x n w) :=
    V.relate T X (push R (push f (push i (push x (V.env n)))))
      (fun e => ScanSignal V (e 2) (e 3) (e 1) (e 4) (e 5) (e 6) (e 0))
      (by unfold ScanSignal QueryAt MatchesStems Forecast;solveTree11121 _std)
  apply k.any sig tr.1
  intro w mw
  by_cases eq : ∃ l y, w = V.ordered i (V.ordered l y)
  · obtain ⟨l,y,rfl⟩ := eq
    obtain ⟨S,sI,si,fs,my⟩ := trace_prior tr mw
    refine obs_congr (obs_and sig (obs_const sig
      (V.mem l V.omega ∧ V.sub n l ∧ QueryAt V R (V.succ l) x))
      (observe_matches sig y my fs (fun j m => prior j (sI _ m) (si _ m)))) ?_
    intro z _
    constructor
    · exact fun ⟨⟨a,b,c⟩,t⟩ => ⟨l,y,rfl,a,b,c,t⟩
    rintro ⟨a,b,e,m,s,q,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (ordered_inj (M:=V) e).2
    exact ⟨⟨m,s,q⟩,t⟩
  exact obs_congr (obs_const sig False) fun _ _ =>
    iff_of_false id (fun ⟨l,y,e,_⟩ => eq ⟨l,y,e⟩)

end
end IU11121.Spectra.FreshRows
