import IU11122GrowingBoxes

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

def BoxPrice (V : ZFCModel.{0}) (m b t : V.obj) :=
  ∃ a k g h, NatAdd V.toSets V.one b a ∧ NatMul V.toSets a a k ∧
    NatAdd V.toSets k k g ∧ NatAdd V.toSets g g h ∧ NatMul V.toSets m h t

theorem dBoxPrice (V : ZFCModel.{0}) (m b t : Nat) :
    V.D (fun z => BoxPrice V (z m) (z b) (z t)) := by
  unfold BoxPrice
  repeat' first | apply codeNatMul | apply codeNatAdd | apply liftNatAdd | apply D.some | apply D.both | apply tOne | apply tIndex

theorem boxPrice_iff : BoxPrice V M.val B.val t ↔ t = (M*boxScale B).val := by
  let k := (1+B)*(1+B)
  have eq : boxScale B = k+k+(k+k) := by unfold boxScale k; ring
  rw [eq]
  constructor
  · rintro ⟨a,h,i,j,ad,mul,sum,sum',prod⟩
    obtain rfl := (add_iff (A:=(1:N V)) (B:=B)).mp ad
    obtain rfl := mul_iff.mp mul
    obtain rfl := add_iff.mp sum
    obtain rfl := add_iff.mp sum'
    exact mul_iff.mp prod
  rintro rfl
  exact ⟨_,_,_,_,plus_spec 1 B,mul_iff.mpr rfl,plus_spec k k,plus_spec _ _,mul_iff.mpr rfl⟩

def BoxBudget (V : ZFCModel.{0}) (S η Z d m n u : V.obj) :=
  ∃ b l r w h t, b = V.succ n ∧ l = V.ordered V.one (V.ordered b V.one) ∧
    r = V.ordered V.empty (V.ordered b V.one) ∧ V.atPair d b w ∧
    NatMul V.toSets m w h ∧ BoxPrice V h b t ∧ GuardedSmall V η u t ∧
    OpenOnLine V S u ∧ (∀ y, V.mem y u → OpenTest V l r y) ∧
    ∀ y, V.mem y Z → OpenTest V l r y → V.mem y u

theorem dBoxBudget (V : ZFCModel.{0}) (S η Z d m n u : Nat) :
    V.D (fun z => BoxBudget V (z S) (z η) (z Z) (z d) (z m) (z n) (z u)) := by
  unfold BoxBudget
  repeat' first | apply dBoxPrice | apply dGuardedSmall | apply dOpenOnLine | apply dOpenTest | apply D.atPair | apply codeNatMul | apply D.both | apply D.every | apply D.atom | apply D.some | apply D.imp | apply lifteq | apply tSucc | apply tIndex | apply tEmpty | apply tOrdered

theorem box_budget_iff (pr : Probability V.toSets S c η) (mu : V.mem u c)
    (dy : Dyadic V d) :
    BoxBudget V S η Z d M.val A.val u ↔
      OpenOnLine V S u ∧ Small V η u (M*dy.width (A+1)*boxScale (A+1)).val ∧
      (∀ y, V.mem y u → OpenTest V (minusQ (A+1) 1) (plusQ (A+1) 1) y) ∧
      ∀ y, V.mem y Z → OpenTest V (minusQ (A+1) 1) (plusQ (A+1) 1) y → V.mem y u := by
  unfold BoxBudget
  rw [← next_val]
  constructor
  · rintro ⟨_,_,_,w,_,_,rfl,rfl,rfl,edge,mul,cost,sm,op,lo,hi⟩
    have ew : (dy.width (A+1)).val = w := map_at dy.map edge
    subst w
    obtain rfl := mul_iff.mp mul
    obtain rfl := boxPrice_iff.mp cost
    exact ⟨op,(guarded_small_iff pr mu).mp sm,lo,hi⟩
  rintro ⟨op,sm,lo,hi⟩
  exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,(dy.map.2 _ (A+1).num).2,
    (mul_iff (A:=M) (B:=dy.width (A+1))).mpr rfl,boxPrice_iff.mpr rfl,
    (guarded_small_iff pr mu).mpr sm,op,lo,hi⟩

theorem collect_clipped_open (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (ma : V.mem a c) (zero : V.app η a = V.empty) (sub : V.sub Z a)
    (dy : Dyadic V d) (hm : 0 < M) :
    ∃ f, V.Map f V.omega c ∧ ∀ n, V.mem n V.omega → BoxBudget V S η Z d M.val n (V.app f n) := by
  obtain ⟨r,rel⟩ := V.relate V.omega c (push S (push η (push Z (push d (V.env M.val)))))
    (fun z => BoxBudget V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dBoxBudget V 5 6 7 8 9 0 1)
  change V.Rel V.omega c r (BoxBudget V S η Z d M.val) at rel
  apply select rel
  intro n mn
  let k : N V := ⟨n,mn⟩
  obtain ⟨u,mu,h⟩ := clipped_open hs rc law ma zero sub (next_pos k) (times_pos hm (dy.pos (k+1)))
  exact ⟨_,mu,(box_budget_iff (M:=M) (A:=k) law.1 mu dy).mpr h⟩

end
end IU11122
