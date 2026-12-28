import IU11121RowsLocalConnectives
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


macro "walkFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem walkFD (_std : StandardApp V) (u0 u1 u2 u3 : Nat) :
    V.D (fun e => BitWalk V (e u0) (e u1) (e u2) (e u3)) := by
  unfold BitWalk 
  walkFDProof11121 _std

theorem walkFLift (std : StandardApp V) {t0 t1 t2 t3 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) :
    V.D (fun e => BitWalk V (t0 e) (t1 e) (t2 e) (t3 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ BitWalk V x0 x1 x2 x3) := by
    apply ZFCModel.D.some;apply ZFCModel.D.both (h0 1 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h1 2 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h2 3 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h3 4 0)
    exact walkFD std 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

macro "reachFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply walkFLift $h | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem reachFD (std : StandardApp V) (u0 u1 u2 : Nat) :
    V.D (fun e => Reaches V (e u0) (e u1) (e u2)) := by
  unfold Reaches Forcing.Dom
  reachFDProof11121 std

theorem reachFLift (std : StandardApp V) {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => Reaches V (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ Reaches V x0 x1 x2) := by
    apply ZFCModel.D.some;apply ZFCModel.D.both (h0 1 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h1 2 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h2 3 0)
    exact reachFD std 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

macro "pickFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply reachFLift $h | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem pickFD (std : StandardApp V) (u0 u1 u2 u3 : Nat) :
    V.D (fun e => PickTrial V (e u0) (e u1) (e u2) (e u3)) := by
  unfold PickTrial 
  pickFDProof11121 std

theorem pickFLift (std : StandardApp V) {t0 t1 t2 t3 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) :
    V.D (fun e => PickTrial V (t0 e) (t1 e) (t2 e) (t3 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ PickTrial V x0 x1 x2 x3) := by
    apply ZFCModel.D.some;apply ZFCModel.D.both (h0 1 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h1 2 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h2 3 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h3 4 0)
    exact pickFD std 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

macro "readFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply pickFLift $h | apply walkFLift $h | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem readFD (std : StandardApp V) (u0 u1 u2 u3 : Nat) :
    V.D (fun e => ReadDigit V (e u0) (e u1) (e u2) (e u3)) := by
  unfold ReadDigit Forcing.Dom
  readFDProof11121 std

theorem readFLift (std : StandardApp V) {t0 t1 t2 t3 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) :
    V.D (fun e => ReadDigit V (t0 e) (t1 e) (t2 e) (t3 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ ReadDigit V x0 x1 x2 x3) := by
    apply ZFCModel.D.some;apply ZFCModel.D.both (h0 1 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h1 2 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h2 3 0)
    apply ZFCModel.D.some;apply ZFCModel.D.both (h3 4 0)
    exact readFD std 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

end
end IU11121.Spectra.FreshRows
