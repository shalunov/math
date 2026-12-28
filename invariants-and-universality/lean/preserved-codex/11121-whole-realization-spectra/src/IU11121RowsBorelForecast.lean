import IU11121RowsObservedTrial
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

theorem finite_stem_alphabet (V : ZFCModel.{0}) :
    ∃ B, StemAlphabet V B ∧ ∀ x, V.mem x B → FiniteSet V x := by
  obtain ⟨A,sm,read⟩ := stem_alphabet V
  obtain ⟨B,k⟩ := V.cut A (V.env V.omega)
    (fun e => ∃ n, V.mem n (e 1) ∧ V.Equinum (e 0) n)
    (by apply D.some;exact (D.atom V 0 2).both (D.equi V 1 0))
  have h (x) : V.mem x B ↔ V.mem x A ∧ FiniteSet V x := k x
  refine ⟨B,⟨ZFCModel.trans (sub_bound (fun x m => ((h x).mp m).1)) sm,?_⟩,
    fun _ m => ((h _).mp m).2⟩
  intro W ι bc d Φ N s k sc nd
  obtain ⟨s,ms,rfl⟩ := (bc.members _ _).mp (read _ _ bc _ _ _ _ _ sc nd)
  obtain ⟨_,sg⟩ := nd.2.1
  let n : Iℕ W := ⟨k,nd.1⟩
  exact (bc.mem _ _).mpr ((h _).mpr ⟨ms,bc.reflect_finite (IU11122.finite_graph n.finite sg)⟩)

theorem Deck.unique (a : Deck V C R T f z i p) (d : Deck V C R T f z i q) : p = q :=
  V.laws.ext p q fun _ => (a _).trans (d _).symm

theorem Predicts.test (pred : Predicts V X I B C R T A E U f)
    (mi : V.mem i I) (me : V.mem i E) (mz : V.mem z X)
    (mx : V.mem x B) (deck : Deck V C R T f z i p) :
    Forecast V f z i x ↔ ∀ a, V.mem a x → ReadDigit V p (V.app A i) z a := by
  refine (pred i mi z mz x mx).trans ⟨?_,fun r => .inl ⟨me,p,deck,r⟩⟩
  rintro (⟨_,q,d,k⟩|⟨no,_⟩)
  · exact d.unique deck ▸ k
  exact False.elim (no me)

theorem Predicts.static (pred : Predicts V X I B C R T A E U f)
    (mi : V.mem i I) (me : ¬ V.mem i E) (mz : V.mem z X) (mx : V.mem x B) :
    Forecast V f z i x ↔ V.atPair U i x := by
  refine (pred _ mi _ mz _ mx).trans ⟨?_,fun r => .inr ⟨me,r⟩⟩
  exact fun k => (k.resolve_left (fun h => me h.1)).2

theorem forecast_measurable (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (tr : SmallTrace V I B T)
    (fin : ∀ x, V.mem x B → FiniteSet V x) (small : V.AtMost C V.omega)
    (rows : ∀ i, V.mem i E → WalkingRows V K J (V.app A i))
    (pred : Predicts V X I B C R T A E U f) :
    ∀ i, V.mem i I → ∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z i x) := by
  obtain ⟨L,cut⟩ := V.cut I (push B (push b (push X (V.env f))))
    (fun e => ¬∀ x, V.mem x (e 1) → ∃ a, V.mem a (e 2) ∧ ∀ z, V.mem z (e 3) →
      (V.mem z a ↔ Forecast V (e 4) z (e 0) x)) (by unfold Forecast;sets16410)
  have bad (i) : V.mem i L ↔ V.mem i I ∧ ¬∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z i x) := cut i
  intro k mk
  by_contra h
  obtain ⟨i,m,least⟩ := V.laws.foundation L (nonempty_set ((bad _).mpr ⟨mk,h⟩))
  obtain ⟨mi,no⟩ := (bad _).mp m
  have prior : ForecastBorel V X b I B f i := fun j mj l =>
    Classical.byContradiction fun e => least _ l ((bad j).mpr ⟨mj,e⟩)
  apply no
  intro x mx
  have sig := law.probability.1
  by_cases me : V.mem i E
  · obtain ⟨h,_,deck⟩ := deck_map std C R T f X i
    have d := observed_deck std sig tr prior small deck
    have q : Question V X x (fun a z => ReadDigit V (V.app h z) (V.app A i) z a) :=
      V.relate x X (push h (V.env (V.app A i)))
        (fun e => ReadDigit V (V.app (e 2) (e 1)) (e 3) (e 1) (e 0))
        (by apply readFLift std <;> solveTree11121 std)
    exact obs_congr (q.all sig (finite_small (fin _ mx))
      (fun a _ => observe_digit std law sm d (rows _ me) a))
      (fun _ mz => (pred.test mi me mz mx (deck _ mz)).symm)
  exact obs_congr (obs_const sig _) fun _ mz => (pred.static mi me mz mx).symm

end
end IU11121.Spectra.FreshRows
