import IU11121RowsStoppingBound
import IU11121RowsFiniteLast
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

def RationalGap (V : ZFCModel.{0}) (x y a b : V.obj) :=
  PosRat V.toSets a ∧ PosRat V.toSets b ∧ RatLT V.toSets x a ∧
    RatLT V.toSets a b ∧ RatLT V.toSets b y

def GapStep (V : ZFCModel.{0}) : GroundStep V :=
  fun z n g w => ∀ i, V.mem i (z 0) → V.atPair (z 1) i n →
    ∃ a b, w = V.ordered a b ∧ RationalGap V (z 2) (z 3) a b ∧
      ∀ j m q r t, V.mem j (z 0) → V.atPair (z 1) j m → V.atPair g m t →
        t = V.ordered q r → (V.mem i j → RatLT V.toSets r a) ∧ (V.mem j i → RatLT V.toSets b q)

theorem gapStepD (V : ZFCModel.{0}) : StepCode V (GapStep V) := by
  intro e n g w
  unfold GapStep RationalGap
  repeat' first | apply dLt | apply dRat | apply D.orderedEq | apply D.atPair | apply D.imp |
    apply D.atom | apply D.both | apply D.every | apply D.some

def GapRun (V : ZFCModel.{0}) (I f x y n g : V.obj) :=
  History V (GapStep V) (push I (push f (push x (V.env y)))) n g

def GapValue (V : ZFCModel.{0}) (f g i a b : V.obj) :=
  V.app g (V.app f i) = V.ordered a b

theorem GapValue.unique (v : GapValue V f g i a b) (u : GapValue V f g i q r) :
    a=q ∧ b=r := ordered_inj (M:=V) (v.symm.trans u)

theorem GapRun.value (run : GapRun V I f x y n g)
    (onum : V.Ordinal n) (mf : V.Map f I V.omega) (mi : V.mem i I) (mn : V.mem (V.app f i) n) :
    ∃ a b, GapValue V f g i a b ∧ RationalGap V x y a b ∧
      ∀ j q r, V.mem j I → V.mem (V.app f j) (V.app f i) → GapValue V f g j q r →
        (V.mem i j → RatLT V.toSets r a) ∧ (V.mem j i → RatLT V.toSets b q) := by
  obtain ⟨_,mg⟩ := run.1
  obtain ⟨p,hp⟩ := prefix_exists V g (V.app f i)
  obtain ⟨a,b,e,gap,ok⟩ := History.step run mn hp i mi (mf.2 _ mi).2
  refine ⟨a,b,e,gap,?_⟩
  intro j q r mj l v
  exact ok j _ q r _ mj (mf.2 _ mj).2
    ((prefix_at hp).mpr ⟨(mg.2 _ (onum.1 _ mn _ l)).2,l⟩) v

end
end IU11121.Spectra.FreshRows
