import IUPrinted15127ActualThreeTaskBooleanControlsAndZeroTripleProductMasks
import Mathlib.Algebra.Group.Pi.Basic

/-! Realization in the genuine direct power of the same actual D₈.
All references are the two fixed reflections at every physical coordinate.
Both triple product masks are actual functions, including the unequal
nonzero product on the chosen common zero run. -/

namespace InvariantsUniversality.OneHornD8

universe u
noncomputable section

def fixedD8RefA : ActualD8 := DihedralGroup.sr 0
def fixedD8RefB : ActualD8 := DihedralGroup.sr 1

def d8MaskOfBit (b : Bool) : ActualD8×ActualD8 :=
  if b then (fixedD8RefA,fixedD8RefB) else (1,1)

theorem d8MaskOfBit_guard :
    ∀ b : Bool, maskGuard (fixedD8RefA,fixedD8RefB) (d8MaskOfBit b) := by
  unfold maskGuard
  decide

theorem d8MaskOfBit_e :
    ∀ b : Bool,maskE (fixedD8RefA,fixedD8RefB) (d8MaskOfBit b)=d8CentralBit b := by
  decide

theorem d8MaskOfBit_m :
    ∀ a b : Bool,maskM (d8MaskOfBit a) (d8MaskOfBit b)=d8CentralBit (a&&b) := by
  decide

variable {I : Type u}

def fixedPowerRefs : (I→ActualD8)×(I→ActualD8) :=
  (fun _=>fixedD8RefA,fun _=>fixedD8RefB)

def d8PowerMaskOfBits (s : I→Bool) : (I→ActualD8)×(I→ActualD8) :=
  (fun i=>(d8MaskOfBit (s i)).1,fun i=>(d8MaskOfBit (s i)).2)

theorem d8PowerMaskOfBits_guard (s : I→Bool) :
    maskGuard fixedPowerRefs (d8PowerMaskOfBits s) :=
  ⟨funext fun i=>(d8MaskOfBit_guard (s i)).1,
    funext fun i=>(d8MaskOfBit_guard (s i)).2.1,
    funext fun i=>(d8MaskOfBit_guard (s i)).2.2⟩

theorem d8PowerMaskOfBits_e (s : I→Bool) :
    maskE fixedPowerRefs (d8PowerMaskOfBits s)=fun i=>d8CentralBit (s i) :=
  funext fun i=>d8MaskOfBit_e (s i)

theorem d8PowerMaskOfBits_m (s t : I→Bool) :
    maskM (d8PowerMaskOfBits s) (d8PowerMaskOfBits t)=fun i=>d8CentralBit (s i&&t i) :=
  funext fun i=>d8MaskOfBit_m (s i) (t i)

variable {X : Type u} [LinearOrder X] (f : X→X→Bool)

def actualRunMaskBits (i : X) (s : Fin 9) : ActualZeroRunCoordinates f→Bool :=
  match s.val with
  | 0 => runPC f i
  | 1 => runPC f i
  | 2 => fun _=>false
  | 3 => runPC f i
  | 4 => runWU f i
  | 5 => runWU f i
  | 6 => runControlu f i
  | _ => runControlvt f i

def actualD8PowerRunPacket (i : X) : IntervalMaskPacket (ActualZeroRunCoordinates f→ActualD8) :=
  ⟨fixedPowerRefs,fun s=>d8PowerMaskOfBits (actualRunMaskBits f i s)⟩

theorem actualD8PowerRunPacket_guarded (i : X) : (actualD8PowerRunPacket f i).guarded :=
  fun s=>d8PowerMaskOfBits_guard (actualRunMaskBits f i s)

theorem actualD8PowerRunPacket_phiZero {i j : X} (hij : i<j) (h : f i j=false) :
    IntervalMaskPacket.phiFalse (actualD8PowerRunPacket f i) (actualD8PowerRunPacket f j) := by
  refine ⟨rfl,actualD8PowerRunPacket_guarded f i,actualD8PowerRunPacket_guarded f j,?_⟩
  change maskM (d8PowerMaskOfBits (runPC f i)) (d8PowerMaskOfBits (runControlu f j)) =
    maskE fixedPowerRefs (d8PowerMaskOfBits (fun _=>false))
  simp only [d8PowerMaskOfBits_m,d8PowerMaskOfBits_e]
  exact funext fun q=>congrArg d8CentralBit (actualRun_phiZero_pair f hij h q)

theorem actualD8PowerRunPacket_phiOne {i j : X} (hij : i<j) (h : f i j=true) :
    IntervalMaskPacket.phiTrue (actualD8PowerRunPacket f i) (actualD8PowerRunPacket f j) := by
  refine ⟨rfl,actualD8PowerRunPacket_guarded f i,actualD8PowerRunPacket_guarded f j,?_,?_,?_⟩
  · change maskM (d8PowerMaskOfBits (runPC f j)) (d8PowerMaskOfBits (runControlvt f i)) =
      maskE fixedPowerRefs (d8PowerMaskOfBits (runPC f j))
    simp only [d8PowerMaskOfBits_m,d8PowerMaskOfBits_e]
    exact funext fun q=>congrArg d8CentralBit (actualRun_phiOne_C_pair f hij h q)
  · change maskM (d8PowerMaskOfBits (runControlu f i)) (d8PowerMaskOfBits (runWU f j)) =
      maskM (d8PowerMaskOfBits (runControlvt f i)) (d8PowerMaskOfBits (runWU f j))
    simp only [d8PowerMaskOfBits_m]
    exact funext fun q=>congrArg d8CentralBit (actualRun_phiOne_W_pair f hij h q).1
  · change maskM (d8PowerMaskOfBits (runControlvt f i)) (d8PowerMaskOfBits (runWU f j)) =
      maskM (d8PowerMaskOfBits (runWU f j)) (d8PowerMaskOfBits (runControlvt f i))
    simp only [d8PowerMaskOfBits_m]
    exact funext fun q=>congrArg d8CentralBit (actualRun_phiOne_W_pair f hij h q).2

def actualRunLeftProductMask : ((ActualZeroRunCoordinates f→ActualD8)×(ActualZeroRunCoordinates f→ActualD8)) :=
  d8PowerMaskOfBits (fun _=>false)

def actualRunRightProductMask (j k : X) :
    ((ActualZeroRunCoordinates f→ActualD8)×(ActualZeroRunCoordinates f→ActualD8)) :=
  d8PowerMaskOfBits (runProductMaskRight f j k)

theorem actualD8PowerRunPacket_psiBody_exact_witnesses {i j k : X} (hij : i<j) (hjk : j<k)
    (hZ : ∀ t∈Set.Icc i j,f t k=false) :
    IntervalMaskPacket.psiBody (actualD8PowerRunPacket f i) (actualD8PowerRunPacket f j)
      (actualD8PowerRunPacket f k) (actualRunLeftProductMask f) (actualRunRightProductMask f j k) := by
  refine ⟨d8PowerMaskOfBits_guard _,d8PowerMaskOfBits_guard _,?_,?_,?_,?_⟩
  · change maskM (d8PowerMaskOfBits (runPC f i)) (d8PowerMaskOfBits (runWU f k)) =
      maskM (d8PowerMaskOfBits (runPC f j)) (d8PowerMaskOfBits (runWU f k))
    simp only [d8PowerMaskOfBits_m]
    exact funext fun q=>congrArg d8CentralBit (actualRun_zero_triple_field_equality f hij hjk hZ q)
  · change maskM (d8PowerMaskOfBits (fun _=>false)) (d8PowerMaskOfBits (runWU f k)) =
      maskE fixedPowerRefs (d8PowerMaskOfBits (fun _=>false))
    simp only [d8PowerMaskOfBits_m,d8PowerMaskOfBits_e,Bool.false_and]
  · change maskM (d8PowerMaskOfBits (runPC f j)) (d8PowerMaskOfBits (runWU f k)) =
      maskE fixedPowerRefs (d8PowerMaskOfBits (runProductMaskRight f j k))
    simp only [d8PowerMaskOfBits_m,d8PowerMaskOfBits_e,runProductMaskRight]
  · change maskE fixedPowerRefs (d8PowerMaskOfBits (fun _=>false)) ≠
      maskE fixedPowerRefs (d8PowerMaskOfBits (runProductMaskRight f j k))
    intro he
    simp only [d8PowerMaskOfBits_e] at he
    obtain ⟨q,hq⟩ := actualRun_zero_triple_product_masks_separate f hij hjk hZ
    have hr := d8CentralBit_injective (congrFun he q)
    exact Bool.noConfusion (hr.trans hq)

theorem actualD8PowerRunPacket_psi {i j k : X} (hij : i<j) (hjk : j<k)
    (hZ : ∀ t∈Set.Icc i j,f t k=false) :
    IntervalMaskPacket.psi (actualD8PowerRunPacket f i) (actualD8PowerRunPacket f j)
      (actualD8PowerRunPacket f k) :=
  ⟨rfl,rfl,actualD8PowerRunPacket_guarded f i,actualD8PowerRunPacket_guarded f j,
    actualD8PowerRunPacket_guarded f k,actualRunLeftProductMask f,actualRunRightProductMask f j k,
    actualD8PowerRunPacket_psiBody_exact_witnesses f hij hjk hZ⟩

theorem actualD8PowerRunPackets_realize :
    IU.Root.Ch17.JointGroups.IntervalRealizes
      IntervalMaskPacket.phi IntervalMaskPacket.psi f (actualD8PowerRunPacket f) := by
  constructor
  · intro i j hij
    cases h : f i j with
    | false => exact actualD8PowerRunPacket_phiZero f hij h
    | true => exact actualD8PowerRunPacket_phiOne f hij h
  · intro i j k hij hjk hZ
    exact actualD8PowerRunPacket_psi f hij hjk hZ

end
end InvariantsUniversality.OneHornD8
