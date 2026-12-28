import IU11121RowsWindowProducts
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

def PatternWindow (V : ZFCModel.{0}) (J H I B f : V.obj) :=
  ∀ y S, V.sub S I → FiniteSet V S → V.Map y S B →
    OnWindow V J H (fun z => MatchesStems V (Forecast V f z) y)

theorem patterns_shield (law : Data V J X b c g μ) (si : V.AtMost I V.omega)
    (sb : V.AtMost B V.omega)
    (h : ∀ i, V.mem i I → ∀ x, V.mem x B →
      IU11122.Observed V X b (fun z => Forecast V f z i x)) :
    Shield V X J b (fun H => PatternWindow V J H I B f) := by
  obtain ⟨L,sl,pr⟩ := small_box si sb
  obtain ⟨A,sa,ma⟩ := IU11122.finite_alphabet sl
  obtain ⟨D,d⟩ := V.cut A (push I (push B (V.env V.omega))) (fun u =>
    ∃ S, V.sub S (u 1) ∧ V.Map (u 0) S (u 2) ∧ ∃ n, V.mem n (u 3) ∧ V.Equinum S n) (by sets16410)
  have sd : V.AtMost D V.omega := ZFCModel.trans (sub_bound (fun _ m => ((d _).mp m).1)) sa
  have q : Question V X D (fun y z => MatchesStems V (Forecast V f z) y) :=
    V.relate D X (V.env f) (fun e => MatchesStems V (Forecast V (e 2) (e 1)) (e 0))
      (by unfold MatchesStems Forecast;sets16410)
  have ev (y) (m : V.mem y D) : IU11122.Observed V X b (fun z => MatchesStems V (Forecast V f z) y) := by
    obtain ⟨_,S,sub,my,fs⟩ := (d _).mp m
    exact observe_matches law.probability.1 y my fs (fun _ l => h _ (sub _ l))
  refine (q.shield law.alg.1 sd ev).mono ?_
  intro H _ w y S sub fin my
  apply w
  refine (d _).mpr ⟨(ma _).mpr ⟨?_,IU11122.finite_graph fin my⟩,S,sub,my,fin⟩
  intro a m
  obtain ⟨j,mj,e⟩ := my.1 _ m
  exact (pr _).mpr ⟨_,_,sub _ mj,(my.2 _ mj).1,e⟩

theorem ReadContext.matches (ctx : ReadContext pt X b c g μ)
    (window : PatternWindow V J H I B f) (sub : V.sub S I) (fin : FiniteSet V S)
    (my : V.Map y S B) (test : V.obj → V.obj → Prop)
    (e : ∀ j, V.mem j S → ∀ x, V.mem x B →
      ReadsAt pt (fun z => Forecast V f z j x) (test j x)) :
    ReadsAt pt (fun z => MatchesStems V (Forecast V f z) y) (MatchesStems V test y) := by
  have d : Question V X S (fun j z => ∃ x, V.atPair y j x ∧ Forecast V f z j x) :=
    V.relate S X (push y (V.env f)) (fun u =>
      ∃ x, V.atPair (u 2) (u 0) x ∧ Forecast V (u 3) (u 1) (u 0) x)
      (by unfold Forecast;sets16410)
  have eq (t : V.obj → V.obj → Prop) :
      MatchesStems V t y ↔ ∀ j, V.mem j S → ∃ x, V.atPair y j x ∧ t j x := by
    constructor
    · exact fun a j m => ⟨_,(my.2 _ m).2,a _ _ (my.2 _ m).2⟩
    intro a j x k
    obtain ⟨w,h,u⟩ := a j (pair_domain my k).1
    exact (map_at my h).symm.trans (map_at my k) ▸ u
  have hp (t : V.obj → V.obj → Prop) j (m : V.mem j S) :
      t j (V.app y j) ↔ ∃ x, V.atPair y j x ∧ t j x :=
    ⟨fun k => ⟨_,(my.2 _ m).2,k⟩,fun ⟨_,a,k⟩ => (map_at my a).symm ▸ k⟩
  have w := (window y S sub fin my).congr (fun _ _ => eq _)
  exact (ctx.all (r₃:=fun j => ∃ x, V.atPair y j x ∧ test j x) d w
    (fun j m => (e j m _ (my.2 _ m).1).congr (fun _ _ => hp _ j m) (hp _ j m))).congr
      (fun _ _ => (eq _).symm) (eq _).symm

end
end IU11121.Spectra.FreshRows
