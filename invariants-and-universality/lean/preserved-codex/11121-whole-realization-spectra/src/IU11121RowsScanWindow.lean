import IU11121RowsPatternWindow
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

def ScanWith (V : ZFCModel.{0}) (t : V.obj → V.obj → Prop) (R i x n w : V.obj) :=
  ∃ l y, w = V.ordered i (V.ordered l y) ∧ V.mem l V.omega ∧ V.sub n l ∧
    QueryAt V R (V.succ l) x ∧ MatchesStems V t y

theorem ScanWith.pair (t : V.obj → V.obj → Prop) :
    ScanWith V t R i x n (V.ordered i (V.ordered l y)) ↔
      (V.mem l V.omega ∧ V.sub n l ∧ QueryAt V R (V.succ l) x) ∧ MatchesStems V t y := by
  constructor
  · rintro ⟨a,b,e,m,s,q,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (ordered_inj (M:=V) e).2
    exact ⟨⟨m,s,q⟩,h⟩
  exact fun ⟨⟨m,s,q⟩,h⟩ => ⟨l,y,rfl,m,s,q,h⟩

theorem ScanWith.off (t : V.obj → V.obj → Prop)
    (h : ¬∃ l y, w = V.ordered i (V.ordered l y)) : ¬ScanWith V t R i x n w :=
  fun ⟨l,y,e,_⟩ => h ⟨l,y,e⟩

theorem sampled_scan (t : V.obj → V.obj → Prop) :
    SampledCell V t R T i x ↔ ∀ n, V.mem n V.omega → ∃ w, V.mem w T ∧ ScanWith V t R i x n w := by
  constructor
  · intro a n m
    obtain ⟨l,k,q,y,my,h⟩ := a ⟨n,m⟩
    exact ⟨_,my,l.val,y,rfl,l.num,ProductSpace.N.sub.mp k,q,h⟩
  intro a n
  obtain ⟨_,my,l,y,rfl,ml,k,q,h⟩ := a _ n.num
  exact ⟨⟨l,ml⟩,ProductSpace.N.sub.mpr k,q,y,my,h⟩

theorem question_signal (_std : StandardApp V) (X R f i x n T : V.obj) :
    Question V X T (fun w z => ScanSignal V R f z i x n w) :=
    V.relate T X (push R (push f (push i (push x (V.env n)))))
      (fun e => ScanSignal V (e 2) (e 3) (e 1) (e 4) (e 5) (e 6) (e 0))
      (by unfold ScanSignal QueryAt MatchesStems Forecast;solveTree11121 _std)

theorem observe_scan (std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (tr : SmallTrace V I B T) (prior : ForecastBorel V X b I B f i)
    (R x n : V.obj) :
    IU11122.Observed V X b (fun z => ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w) := by
  apply (question_signal std _ _ _ _ _ _ _).any sig tr.1
  intro w mw
  by_cases eq : ∃ l y, w = V.ordered i (V.ordered l y)
  · obtain ⟨l,y,rfl⟩ := eq
    obtain ⟨S,sI,si,fs,my⟩ := trace_prior tr mw
    exact obs_congr (obs_and sig (obs_const sig
      (V.mem l V.omega ∧ V.sub n l ∧ QueryAt V R (V.succ l) x))
      (observe_matches sig y my fs (fun j m => prior j (sI _ m) (si _ m))))
      (fun z _ => (ScanWith.pair (Forecast V f z)).symm)
  exact obs_congr (obs_const sig False) fun z _ =>
    iff_of_false id (ScanWith.off (Forecast V f z) eq)

structure TraceWindows (V : ZFCModel.{0}) (J H I B C R T f : V.obj) : Prop where
  stem : ∀ i, V.mem i I → ∀ x, V.mem x B → OnWindow V J H (fun z => Forecast V f z i x)
  patterns : PatternWindow V J H I B f
  recurs : ∀ i, V.mem i I → ∀ x, V.mem x C → OnWindow V J H (fun z => Recurs V R T f z i x)
  scan : ∀ i, V.mem i I → ∀ x, V.mem x C → ∀ n, V.mem n V.omega →
    OnWindow V J H (fun z => ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w)

theorem trace_shield (std : StandardApp V) (law : Data V J X b c g μ)
    (tr : SmallTrace V I B T) (si : V.AtMost I V.omega)
    (sb : V.AtMost B V.omega) (sc : V.AtMost C V.omega)
    (h : ∀ i, V.mem i I → ∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z i x)) (R : V.obj) :
    Shield V X J b (fun H => TraceWindows V J H I B C R T f) := by
  have a := shield2 (P:=fun i x z => Forecast V f z i x) law.alg.1 si sb
    (fun S => V.relate S X (V.env f) (fun e => ∃ i x, e 0 = V.ordered i x ∧
      Forecast V (e 2) (e 1) i x) (by unfold Forecast;sets16410)) h
  have prior (i) : ForecastBorel V X b I B f i := fun j m _ => h j m
  have u := shield2 (P:=fun i x z => Recurs V R T f z i x) law.alg.1 si sc
    (fun S => V.relate S X (push R (push T (V.env f))) (fun e => ∃ i x, e 0 = V.ordered i x ∧
      Recurs V (e 2) (e 3) (e 4) (e 1) i x)
      (by apply D.some;apply D.some;apply D.both; · sets16410
          exact recursFD std 7 8 9 3 1 0))
    (fun i _ x _ => observe_recurs std law.probability.1 tr (prior i) R x)
  have v := shield3 (P:=fun i x n z => ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w)
    law.alg.1 si sc (V.refl_bound _)
    (fun S => V.relate S X (push R (push T (V.env f))) (fun e => ∃ i x n,
      e 0 = V.ordered i (V.ordered x n) ∧ ∃ w, V.mem w (e 3) ∧
        ScanSignal V (e 2) (e 4) (e 1) i x n w)
      (by unfold ScanSignal QueryAt MatchesStems Forecast;solveTree11121 std))
    (fun i _ x _ n _ => observe_scan std law.probability.1 tr (prior i) R x n)
  exact ((a.and (patterns_shield law si sb h)).and (u.and v)).mono
    (fun _ _ t => ⟨t.1.1,t.1.2,t.2.1,t.2.2⟩)

end
end IU11121.Spectra.FreshRows
