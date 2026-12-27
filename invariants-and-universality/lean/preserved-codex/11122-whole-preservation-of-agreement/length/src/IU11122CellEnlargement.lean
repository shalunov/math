import IU11122ScaledLength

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

def boxScale (B : N V) := ((1+1)*(1+1))*((1+B)*(1+B))

theorem box_scale_pos (B : N V) : 0 < boxScale B := by
  have h := double_pos (N.one_pos (V:=V))
  have b := add_pos_of_pos_of_nonneg N.one_pos (N.nonneg B)
  exact times_pos (times_pos h h) (times_pos b b)

def DoubleEnd (V : ZFCModel.{0}) (b d t w : V.obj) :=
  ∃ n i g k a, t = V.ordered n i ∧ V.atPair d n g ∧ NatMul V.toSets b g k ∧
    a = V.succ (V.succ i) ∧ RawTick V a k g w

theorem dDoubleEnd (V : ZFCModel.{0}) (b d t w : Nat) :
    V.D (fun z => DoubleEnd V (z b) (z d) (z t) (z w)) := by
  unfold DoubleEnd
  repeat' first | apply dRawTick | apply codeNatMul | apply D.atPair | apply D.orderedEq | apply D.both | apply D.some | apply lifteq | apply tIndex | apply tSucc

theorem doubleEnd_iff (dy : Dyadic V d) :
    DoubleEnd V B.val d (V.ordered K.val A.val) w ↔ BoxTick B (dy.width K) (A+(1+1)) w := by
  have eq : (A+(1+1)).val = V.succ (V.succ A.val) := by rw [← add_assoc,next_val,next_val]
  constructor
  · rintro ⟨n,i,g,k,a,t,edge,mul,rfl,tick⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
    have e : (dy.width K).val = g := map_at dy.map edge
    subst g
    obtain rfl := (mul_iff (A:=B) (B:=dy.width K)).mp mul
    rw [← eq] at tick
    exact raw_tick_iff.mp tick
  exact fun h => ⟨_,_,_,_,_,rfl,(dy.map.2 _ K.num).2,
    (mul_iff (A:=B) (B:=dy.width K)).mpr rfl,eq,raw_tick_iff.mpr h⟩

def HalfEvent (V : ZFCModel.{0}) (S l r e : V.obj) :=
  ∀ y, V.mem y e ↔ V.mem y S ∧ HalfHit V l r y

theorem half_event (rc : Rays V S c) (l r : V.obj) :
    ∃ e, V.mem e c ∧ HalfEvent V S l r e :=
  realize_observed rc.1 (obs_and rc.1 (obs_ray rc l) (obs_not rc.1 (obs_ray rc r)))

theorem box_tick_step (hd : 0 < D) (left : BoxTick B D A l)
    (right : BoxTick B D (A+K) r) (hp : 0 < K) : LessQ V l r :=
  (box_tick_lt hd hd left right).mpr (times_lt (plus_incr _ hp) hd)

theorem enlarged_length_bound (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (hd : 0 < D) (a : BoxCell B D A l r) (b : BoxTick B D (A+(1+1)) w)
    (me : V.mem e c) (half : HalfEvent V S l r e)
    (len : OpenLength V (openPair V l w) x) :
    ScaledLength (boxScale B) x (V.app η e) := by
  obtain ⟨v,⟨mv,dec⟩,_⟩ := open_event_unique rc l r
  have sub : V.sub v e := by
    intro y my
    obtain ⟨sy,hit,s,lt,no⟩ := (dec y).mp my
    exact (half _).mpr ⟨sy,hit,fun mr => no (((hs y).mp sy).2.2.2 s r
      (lessQ_iff.mp lt).1 mr (lessQ_iff.mp lt).2.2)⟩
  obtain ⟨i,j,side,bd⟩ := cell_span N.one_pos a.2.1 a.2.2
  obtain ⟨hi,hj⟩ := bd (step_le.mpr a.1)
  obtain ⟨lo,_,wl,_,le,_⟩ := signed_box_bounds hs law
    (box_tick_step hd a.2.1 a.2.2 N.one_pos) mv (decode_pair_iff.mpr dec) hd hd side hi hj
  obtain ⟨u,wu⟩ := low_set (1+1) (D*boxScale B)
  have pb := add_pos_of_pos_of_nonneg N.one_pos (N.nonneg B)
  have cmp := weight_cross_bound (times_pos hd (box_scale_pos B))
    (times_pos (times_pos (times_pos hd hd) (double_pos N.one_pos)) (times_pos pb pb))
    wu wl (le_of_eq (by unfold boxScale; ring))
  exact ⟨_,_,hd,tick_open_length hd (double_pos N.one_pos) a.2.1 b len,u,wu,
    fun q m => measure_mono law.1 mv me sub q (le q (cmp _ m))⟩

end
end IU11122
