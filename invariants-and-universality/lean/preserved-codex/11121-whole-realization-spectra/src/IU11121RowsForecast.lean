import IU11121RowsForecastFormula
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

open IU11122 (Observed obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

def ForecastStep (V : ZFCModel.{0}) : GroundStep V :=
  fun e i f w => ∀ z, V.mem z (e 0) → ∀ x, V.mem x (e 1) →
    (V.atPair w z x ↔ ForecastAnswer V (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) f z i x)

theorem forecast_step (std : StandardApp V) : StepCode V (ForecastStep V) := by
  intro r i f w
  exact D.every ((D.atom V 0 (r 0+1)).imp (D.every ((D.atom V 0 (r 1+2)).imp
    ((D.atPair V (w+2) 1 0).iff (answerFD std (r 2+2) (r 3+2) (r 4+2) (r 5+2)
      (r 6+2) (r 7+2) (f+2) 1 (i+2) 0)))))

theorem deck_exists (std : StandardApp V) (C R T f z i : V.obj) :
    ∃ p, Deck V C R T f z i p := by
  obtain ⟨p,hp⟩ := V.cut C (push R (push T (push f (push z (fun _ => i)))))
    (fun e => Recurs V (e 1) (e 2) (e 3) (e 4) (e 5) (e 0))
    (recursFD std 1 2 3 4 5 0)
  exact ⟨p,hp⟩

theorem trace_prior (tr : SmallTrace V I B T)
    (m : V.atPair T i (V.ordered l y)) :
    ∃ S, V.sub S I ∧ V.sub S i ∧ FiniteSet V S ∧ V.Map y S B := by
  obtain ⟨a,b,c,S,eq,_,_,h⟩ := tr.2 _ m
  obtain ⟨rfl,eq'⟩ := ordered_inj (M:=V) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq'
  exact ⟨S,h⟩

theorem recurs_prefix (tr : SmallTrace V I B T) (pr : Forcing.Prefix V.toSets f i h) :
    Recurs V R T h z i x ↔ Recurs V R T f z i x := by
  have eq (l y) (m : V.atPair T i (V.ordered l y)) :
      MatchesStems V (Forecast V h z) y ↔ MatchesStems V (Forecast V f z) y := by
    obtain ⟨S,_,sub,_,my⟩ := trace_prior tr m
    constructor
    · intro a j u e
      obtain ⟨v,d,k⟩ := a j u e
      exact ⟨v,((prefix_at pr).mp d).1,k⟩
    intro a j u e
    obtain ⟨v,d,k⟩ := a j u e
    exact ⟨v,(prefix_at pr).mpr ⟨d,sub _ (pair_domain my e).1⟩,k⟩
  constructor <;> intro a n mn <;> obtain ⟨l,ml,r,q,y,m,k⟩ := a n mn
  · exact ⟨l,ml,r,q,y,m,(eq l y m).mp k⟩
  exact ⟨l,ml,r,q,y,m,(eq l y m).mpr k⟩

def Predicts (V : ZFCModel.{0}) (X I B C R T A E U f : V.obj) :=
  ∀ i, V.mem i I → ∀ z, V.mem z X → ∀ x, V.mem x B →
    (Forecast V f z i x ↔ ForecastAnswer V C R T A E U f z i x)

theorem forecast_exists (std : StandardApp V) (ord : V.Ordinal J)
    (sub : V.sub I J) (tr : SmallTrace V I B T) (X C R A E U : V.obj) :
    ∃ f, Predicts V X I B C R T A E U f := by
  let e := push X (push B (push C (push R (push T (push A (push E (fun _ => U)))))))
  obtain ⟨f,hist⟩ := dependent_history (σ:=e) (forecast_step std) ord (by
    intro i _ r _
    obtain ⟨w,_,hw⟩ := V.relate X B (push C (push R (push T (push A
      (push E (push U (push r (fun _ => i)))))))) (fun d =>
        ForecastAnswer V (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 0) (d 9) (d 1))
        (answerFD std 5 6 7 8 9 10 11 0 12 1)
    exact ⟨w,fun z mz x mx => hw z x mz mx⟩)
  obtain ⟨_,mf⟩ := hist.1
  refine ⟨f,?_⟩
  intro i mi z mz x mx
  obtain ⟨r,pr⟩ := prefix_exists V f i
  have eq : Forecast V f z i x ↔ V.atPair (V.app f i) z x :=
    ⟨fun ⟨_,a,h⟩ => (map_at mf a).symm ▸ h, fun k => ⟨_,(mf.2 _ (sub _ mi)).2,k⟩⟩
  refine eq.trans ((hist.step (sub _ mi) pr _ mz _ mx).trans ?_)
  change ForecastAnswer V C R T A E U r z i x ↔ _
  unfold ForecastAnswer
  apply or_congr _ Iff.rfl
  apply and_congr Iff.rfl
  apply exists_congr;intro p
  apply and_congr _ Iff.rfl
  exact forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl (recurs_prefix tr pr))

end
end IU11121.Spectra.FreshRows
