import IU11121RowsDigitFormula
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

def Forecast (V : ZFCModel.{0}) (f z i x : V.obj) :=
  ∃ v, V.atPair f i v ∧ V.atPair v z x

def Recurs (V : ZFCModel.{0}) (R T f z i x : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ l, V.mem l V.omega ∧ V.sub n l ∧
    QueryAt V R (V.succ l) x ∧ ∃ y, V.atPair T i (V.ordered l y) ∧
      MatchesStems V (Forecast V f z) y

def Deck (V : ZFCModel.{0}) (C R T f z i p : V.obj) :=
  ∀ x, V.mem x p ↔ V.mem x C ∧ Recurs V R T f z i x

def ForecastAnswer (V : ZFCModel.{0}) (C R T A E U f z i x : V.obj) :=
  (V.mem i E ∧ ∃ p, Deck V C R T f z i p ∧
    ∀ a, V.mem a x → ReadDigit V p (V.app A i) z a) ∨
    (¬V.mem i E ∧ V.atPair U i x)

macro "recursFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem recursFD (_std : StandardApp V) (u0 u1 u2 u3 u4 u5 : Nat) :
    V.D (fun e => Recurs V (e u0) (e u1) (e u2) (e u3) (e u4) (e u5)) := by
  unfold Recurs QueryAt MatchesStems Forecast
  recursFDProof11121 _std

theorem recursFLift (std : StandardApp V) {t0 t1 t2 t3 t4 t5 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) (h4 : Term V t4) (h5 : Term V t5) :
    V.D (fun e => Recurs V (t0 e) (t1 e) (t2 e) (t3 e) (t4 e) (t5 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ ∃ x4, x4 = t4 e ∧ ∃ x5, x5 = t5 e ∧ Recurs V x0 x1 x2 x3 x4 x5) := by
    apply D.some;apply D.both (h0 1 0)
    apply D.some;apply D.both (h1 2 0)
    apply D.some;apply D.both (h2 3 0)
    apply D.some;apply D.both (h3 4 0)
    apply D.some;apply D.both (h4 5 0)
    apply D.some;apply D.both (h5 6 0)
    exact recursFD std 5 4 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

macro "deckFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply recursFLift $h | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem deckFD (std : StandardApp V) (u0 u1 u2 u3 u4 u5 u6 : Nat) :
    V.D (fun e => Deck V (e u0) (e u1) (e u2) (e u3) (e u4) (e u5) (e u6)) := by
  unfold Deck 
  deckFDProof11121 std

theorem deckFLift (std : StandardApp V) {t0 t1 t2 t3 t4 t5 t6 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) (h4 : Term V t4) (h5 : Term V t5) (h6 : Term V t6) :
    V.D (fun e => Deck V (t0 e) (t1 e) (t2 e) (t3 e) (t4 e) (t5 e) (t6 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ ∃ x4, x4 = t4 e ∧ ∃ x5, x5 = t5 e ∧ ∃ x6, x6 = t6 e ∧ Deck V x0 x1 x2 x3 x4 x5 x6) := by
    apply D.some;apply D.both (h0 1 0)
    apply D.some;apply D.both (h1 2 0)
    apply D.some;apply D.both (h2 3 0)
    apply D.some;apply D.both (h3 4 0)
    apply D.some;apply D.both (h4 5 0)
    apply D.some;apply D.both (h5 6 0)
    apply D.some;apply D.both (h6 7 0)
    exact deckFD std 6 5 4 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

macro "answerFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply deckFLift $h | apply readFLift $h | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem answerFD (std : StandardApp V) (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : Nat) :
    V.D (fun e => ForecastAnswer V (e u0) (e u1) (e u2) (e u3) (e u4) (e u5) (e u6) (e u7) (e u8) (e u9)) := by
  unfold ForecastAnswer 
  answerFDProof11121 std

theorem answerFLift (std : StandardApp V) {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) (h4 : Term V t4) (h5 : Term V t5) (h6 : Term V t6) (h7 : Term V t7) (h8 : Term V t8) (h9 : Term V t9) :
    V.D (fun e => ForecastAnswer V (t0 e) (t1 e) (t2 e) (t3 e) (t4 e) (t5 e) (t6 e) (t7 e) (t8 e) (t9 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ ∃ x4, x4 = t4 e ∧ ∃ x5, x5 = t5 e ∧ ∃ x6, x6 = t6 e ∧ ∃ x7, x7 = t7 e ∧ ∃ x8, x8 = t8 e ∧ ∃ x9, x9 = t9 e ∧ ForecastAnswer V x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) := by
    apply D.some;apply D.both (h0 1 0)
    apply D.some;apply D.both (h1 2 0)
    apply D.some;apply D.both (h2 3 0)
    apply D.some;apply D.both (h3 4 0)
    apply D.some;apply D.both (h4 5 0)
    apply D.some;apply D.both (h5 6 0)
    apply D.some;apply D.both (h6 7 0)
    apply D.some;apply D.both (h7 8 0)
    apply D.some;apply D.both (h8 9 0)
    apply D.some;apply D.both (h9 10 0)
    exact answerFD std 9 8 7 6 5 4 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

end
end IU11121.Spectra.FreshRows
