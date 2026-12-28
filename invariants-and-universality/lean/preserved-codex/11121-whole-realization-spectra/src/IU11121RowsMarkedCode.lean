import IU11121RowsRenewAdvance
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

def MoveFormula (κ : Measured.Kind) (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ z, φ.holds M.mem z ↔
    TreeMove M κ (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

def MoveCode (V : ZFCModel.{0}) (φ : Formula) (e u x y a p q j : V.obj) :=
  Interpret V e (push x (push y (push a (push p (push q (V.env j))))))
    (stableSentence φ) u

theorem moveCodeD (V : ZFCModel.{0}) (φ : Formula) (e u x y a p q j : Nat) :
    V.D (fun z => MoveCode V φ (z e) (z u) (z x) (z y) (z a) (z p) (z q) (z j)) := by
  refine (dInterpret V (stableSentence φ) e u
    (push x (push y (push a (push p (push q (fun _ => j))))))).congr ?_
  intro z
  have eq : (fun t => z (push x (push y (push a (push p (push q (fun _ => j))))) t)) =
      push (z x) (push (z y) (push (z a) (push (z p) (push (z q) (V.env (z j)))))) := by
    funext t
    match t with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  rw [eq]
  exact Iff.rfl

theorem move_code_iff [Countable V.obj] (P : Presentation O) (code : MoveFormula κ φ)
    (hu : O.valid u) (hc : Checked V P.carrier j k) :
    MoveCode V φ P.edges u x y a p q k ↔ CoordinateMove P κ u x y a p q j := by
  unfold MoveCode
  rw [always_iff P hu]
  refine forall_congr' fun _ => forall_congr' fun g => forall_congr' fun _ => ?_
  rw [check_eq P g hc]
  exact code _ (normalized P g) (g.name ∘ push x (push y (push a (push p (push q (V.env k))))))

def Marked (V : ZFCModel.{0}) (φ ψ : Formula) (Z C E A S h p q i : V.obj) :=
  ∃ c e a x y b t j k u, V.atPair C i c ∧ V.atPair E i e ∧ V.atPair A i a ∧
    V.atPair S i (V.ordered x y) ∧ V.atPair p i b ∧ V.atPair q i t ∧ V.atPair h i j ∧
    Checked V c j k ∧ Forcing.Prefix V.toSets q i u ∧
    (V.mem i Z → MoveCode V φ e u x y a b t k) ∧
    (¬V.mem i Z → MoveCode V ψ e u x y a b t k)

theorem markedD (V : ZFCModel.{0}) (φ ψ : Formula) (Z C E A S h p q i : Nat) :
    V.D (fun z => Marked V φ ψ (z Z) (z C) (z E) (z A) (z S) (z h) (z p) (z q) (z i)) := by
  unfold Marked
  repeat' first | apply moveCodeD | apply dChecked | apply prefixD | apply D.atPair |
    apply D.some | apply D.both | apply D.neg | apply D.imp | apply D.atom
  unfold IU16410.Sets.atPair
  repeat' first | apply liftatom | apply tOrdered | apply tIndex

end
end IU11121.Spectra.FreshRows
