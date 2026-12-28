import IU11121RowsTrialRead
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

def NearForecast (V : ZFCModel.{0}) (J H w f i x : V.obj) :=
  ∃ K, FiniteSubset V.toSets K J ∧ ∀ z, V.mem z H → SameBits V K z w → Forecast V f z i x

theorem BaseChange.forecast (bc : BaseChange V W ι) :
    Forecast W (ι f) (ι z) (ι i) (ι x) ↔ Forecast V f z i x := by
  constructor
  · rintro ⟨v,m,k⟩
    obtain ⟨j,a,e,eq,rfl⟩ := bc.entry m
    obtain rfl := bc.inject eq
    exact ⟨a,e,(bc.edge _ _ _).mp k⟩
  exact fun ⟨_,m,k⟩ => ⟨_,(bc.edge _ _ _).mpr m,(bc.edge _ _ _).mpr k⟩

theorem WindowPoint.forecast (pt : WindowPoint V W ι J H H₁) :
    LocalTruth V W ι J H H₁ (fun z => Forecast V f z i x) ↔
      NearForecast W (ι J) (ι H) H₁ (ι f) (ι i) (ι x) := by
  constructor
  · rintro ⟨K,fk,m⟩
    refine ⟨ι K,⟨(pt.bc.sub _ _).mpr fk.1,pt.bc.finite fk.2⟩,?_⟩
    intro z mz e
    obtain ⟨u,mu,rfl⟩ := (pt.bc.members _ _).mp mz
    exact pt.bc.forecast.mpr (m u mu e)
  rintro ⟨K,fk,m⟩
  obtain ⟨k,s,rfl⟩ := pt.bc.finite_sub fk.1 fk.2
  exact ⟨k,⟨s,pt.bc.reflect_finite fk.2⟩,fun _ h e =>
    pt.bc.forecast.mp (m _ ((pt.bc.mem _ _).mpr h) e)⟩

namespace UniversalCode

macro "nearForecastCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.sameBitsC | apply UniversalCode.atFilterC | apply UniversalCode.boardC | apply UniversalCode.finiteC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem nearForecastC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => NearForecast M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold NearForecast Forecast FiniteSubset
  nearForecastCProof11121

macro "boardStemCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.nearForecastC | apply UniversalCode.sameBitsC | apply UniversalCode.atFilterC | apply UniversalCode.boardC | apply UniversalCode.finiteC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem boardStemC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => BoardStem M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold BoardStem BoardAt
  boardStemCProof11121


end UniversalCode

theorem read_induction (pt : WindowPoint V W ι J H H₁) (std : StandardApp W)
    (I B f : V.obj) (G D L : W.obj)
    (win : ∀ i, V.mem i I → ∀ x, V.mem x B → OnWindow V J H (fun z => Forecast V f z i x))
    (step : ∀ i, V.mem i I →
      (∀ j, V.mem j I → V.mem j i → ∀ x, V.mem x B →
        ReadsAt pt (fun z => Forecast V f z j x) (BoardStem W G D L (ι j) (ι x))) →
      ∀ x, V.mem x B →
        ReadsAt pt (fun z => Forecast V f z i x) (BoardStem W G D L (ι i) (ι x))) :
    ∀ i, V.mem i I → ∀ x, V.mem x B →
      ReadsAt pt (fun z => Forecast V f z i x) (BoardStem W G D L (ι i) (ι x)) := by
  obtain ⟨A,d⟩ := W.cut (ι I) (push (ι B) (push (ι J) (push (ι H) (push H₁
      (push (ι f) (push G (push D (W.env L))))))))
    (fun u => ¬∀ x, W.mem x (u 1) →
      (NearForecast W (u 2) (u 3) (u 4) (u 5) (u 0) x ↔ BoardStem W (u 6) (u 7) (u 8) (u 0) x))
    (ZFCModel.D.neg (ZFCModel.D.every ((ZFCModel.D.atom W 0 2).imp
      (((UniversalCode.nearForecastC 3 4 5 6 1 0).asD std).iff
        ((UniversalCode.boardStemC 7 8 9 1 0).asD std)))))
  have bad (i) : W.mem (ι i) A ↔ V.mem i I ∧ ¬∀ x, V.mem x B →
      ReadsAt pt (fun z => Forecast V f z i x) (BoardStem W G D L (ι i) (ι x)) := by
    refine (d _).trans ?_
    change (W.mem (ι i) (ι I) ∧ ¬∀ x, W.mem x (ι B) →
      (NearForecast W (ι J) (ι H) H₁ (ι f) (ι i) x ↔ BoardStem W G D L (ι i) x)) ↔ _
    rw [pt.bc.mem]
    apply and_congr_right;intro mi
    apply not_congr
    constructor
    · exact fun u x mx => ⟨win _ mi _ mx,pt.forecast.trans (u _ ((pt.bc.mem _ _).mpr mx))⟩
    intro a x m
    obtain ⟨x,mx,rfl⟩ := (pt.bc.members _ _).mp m
    exact pt.forecast.symm.trans (a x mx).2
  intro i mi
  by_contra no
  obtain ⟨j,mj,min⟩ := W.laws.foundation A (nonempty_set ((bad _).mpr ⟨mi,no⟩))
  have jI : W.mem j (ι I) := ((d _).mp mj).1
  obtain ⟨j,mem,rfl⟩ := (pt.bc.members _ _).mp jI
  exact ((bad _).mp mj).2 (step j mem (fun k mk kj => Classical.byContradiction fun miss =>
    min _ ((pt.bc.mem _ _).mpr kj) ((bad _).mpr ⟨mk,miss⟩)))

end
end IU11121.Spectra.FreshRows
