import IU11122NestedSignedCells

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def RawBoxCell (V : ZFCModel.{0}) (b d n i l r : V.obj) :=
  V.mem n V.omega ∧ V.mem i V.omega ∧ ∃ w t k, V.atPair d n w ∧
    NatMul V.toSets b w t ∧ NatAdd V.toSets t t k ∧ V.mem i k ∧
    RawTick V i t w l ∧ RawTick V (V.succ i) t w r

theorem dRawBoxCell (V : ZFCModel.{0}) (b d n i l r : Nat) :
    V.D (fun z => RawBoxCell V (z b) (z d) (z n) (z i) (z l) (z r)) := by
  have next (i t w r : Nat) :
      V.D (fun z => RawTick V (V.succ (z i)) (z t) (z w) (z r)) := by
    unfold RawTick
    repeat' first | apply liftNatAdd | apply D.some | apply D.either | apply D.both |
      apply D.neg | apply lifteq | apply liftatom | apply tIndex | apply tEmpty |
      apply tOrdered | apply tOmega | apply tOne | apply tSucc
  unfold RawBoxCell
  repeat' first | apply codeNatMul | apply codeNatAdd | apply dRawTick | apply next |
    apply D.atPair | apply D.some | apply D.both | apply liftatom | apply tIndex | apply tOmega

theorem raw_box_cell_iff (dy : Dyadic V d) :
    RawBoxCell V B.val d K.val A.val l r ↔ BoxCell B (dy.width K) A l r := by
  constructor
  · rintro ⟨_,_,w,t,k,edge,mul,ad,lt,left,right⟩
    have ew : (dy.width K).val = w := map_at dy.map edge
    subst w
    obtain rfl := (mul_iff (A := B) (B := dy.width K)).mp mul
    obtain rfl := add_iff.mp ad
    rw [← next_val] at right
    exact ⟨N.lt.mpr lt,raw_tick_iff.mp left,raw_tick_iff.mp right⟩
  rintro ⟨lt,left,right⟩
  refine ⟨K.num,A.num,(dy.width K).val,_,_,(dy.map.2 _ K.num).2,
    (mul_iff (A := B) (B := dy.width K)).mpr rfl,plus_spec _ _,N.lt.mp lt,
    raw_tick_iff.mpr left,?_⟩
  rw [← next_val]
  exact raw_tick_iff.mpr right

def CellInside (V : ZFCModel.{0}) (S u l r : V.obj) :=
  ∀ y, V.mem y S → HalfHit V l r y → V.mem y u

def EligibleLevel (V : ZFCModel.{0}) (S u b d y n : V.obj) :=
  ∃ i l r, RawBoxCell V b d n i l r ∧ HalfHit V l r y ∧ CellInside V S u l r

theorem dEligibleLevel (V : ZFCModel.{0}) (S u b d y n : Nat) :
    V.D (fun z => EligibleLevel V (z S) (z u) (z b) (z d) (z y) (z n)) := by
  unfold EligibleLevel CellInside HalfHit
  repeat' first | apply dRawBoxCell | apply D.atom | apply D.some | apply D.both |
    apply D.neg | apply D.imp | apply D.every

/-- A level and a horizontal index, together coding a cell, are selected
if some signed point of the cell has no earlier eligible level. -/
def MaximalMark (V : ZFCModel.{0}) (S u b d t : V.obj) :=
  ∃ n i l r y, t = V.ordered n i ∧ RawBoxCell V b d n i l r ∧ CellInside V S u l r ∧
    V.mem y S ∧ HalfHit V l r y ∧ ∀ k, V.mem k n → ¬ EligibleLevel V S u b d y k

theorem dMaximalMark (V : ZFCModel.{0}) (S u b d t : Nat) :
    V.D (fun z => MaximalMark V (z S) (z u) (z b) (z d) (z t)) := by
  unfold MaximalMark CellInside HalfHit
  repeat' first | apply dRawBoxCell | apply dEligibleLevel | apply D.orderedEq |
    apply D.atom | apply D.some | apply D.both | apply D.neg | apply D.imp | apply D.every

theorem maximal_catalog (S u b d : V.obj) :
    ∃ T, V.AtMost T V.omega ∧ ∀ t, V.mem t T ↔ MaximalMark V S u b d t := by
  obtain ⟨W,pw⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,read⟩ := V.cut W (push S (push u (push b (V.env d))))
    (fun z => MaximalMark V (z 1) (z 2) (z 3) (z 4) (z 0)) (dMaximalMark V 1 2 3 4 0)
  have sub : V.sub T W := fun _ h => ((read _).mp h).1
  refine ⟨T,ZFCModel.trans (sub_bound sub)
    (pair_count pw (V.refl_bound _) (V.refl_bound _)),fun t =>
      (read t).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,i,l,r,y,e,h,_⟩
  exact (pw _).mpr ⟨_,_,h.1,h.2.1,e⟩

end
end IU11122
