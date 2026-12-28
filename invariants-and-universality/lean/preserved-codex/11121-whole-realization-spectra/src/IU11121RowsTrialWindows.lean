import IU11121RowsDeckBook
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
macro "solveRead11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.orderedEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftsub | apply liftatPair | apply readFLift $h | apply pickFLift $h | apply reachFLift $h | apply walkFLift $h | apply cellReadFLift $h | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

def HasLevel (V : ZFCModel.{0}) (p t z i : V.obj) :=
  ∃ s, Dom V.toSets p s ∧ Dom V.toSets s i ∧ BitWalk V p t z s

def HasDigit (V : ZFCModel.{0}) (p t z a : V.obj) :=
  ∃ s, Dom V.toSets p s ∧ V.mem a s ∧ BitWalk V p t z s

def SkipsTrials (V : ZFCModel.{0}) (p f z n : V.obj) :=
  ∀ m, V.mem m n → ¬Reaches V p (V.app f m) z

theorem observe_has_level (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h) (mt : V.Map t K J) (i : V.obj) :
    IU11122.Observed V X b (fun z => HasLevel V (V.app h z) t z i) := by
  have sig := law.probability.1
  refine observe_some_stem std sig d ?_
    (fun s _ => obs_and sig (obs_const sig _) (observe_walk std law sm d mt s))
  intro S
  exact V.relate S X (push i (push h (V.env t))) (fun e => Dom V.toSets (e 0) (e 2) ∧
    BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0)) (by unfold Forcing.Dom;solveRead11121 std)

theorem observe_has_digit (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h) (mt : V.Map t K J) (a : V.obj) :
    IU11122.Observed V X b (fun z => HasDigit V (V.app h z) t z a) := by
  have sig := law.probability.1
  refine observe_some_stem std sig d ?_
    (fun s _ => obs_and sig (obs_const sig _) (observe_walk std law sm d mt s))
  intro S
  exact V.relate S X (push a (push h (V.env t))) (fun e => V.mem (e 2) (e 0) ∧
    BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0)) (by solveRead11121 std)

theorem observe_skips (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h)
    (rows : WalkingRows V K J f) (mn : V.mem n V.omega) :
    IU11122.Observed V X b (fun z => SkipsTrials V (V.app h z) f z n) := by
  have sig := law.probability.1
  have q : Question V X n (fun m z => Reaches V (V.app h z) (V.app f m) z) :=
    V.relate n X (push h (V.env f)) (fun e =>
      Reaches V (V.app (e 2) (e 1)) (V.app (e 3) (e 0)) (e 1)) (by solveRead11121 std)
  exact q.neg.all sig (sub_bound (V.omega_ord.1 _ mn))
    (fun m k => obs_not sig (observe_reaches std law sm d (rows _ (V.omega_ord.1 _ mn _ k))))

end
end IU11121.Spectra.FreshRows
