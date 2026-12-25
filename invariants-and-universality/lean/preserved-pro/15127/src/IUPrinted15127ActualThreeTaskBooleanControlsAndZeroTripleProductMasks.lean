import IUPrinted15127ActualConvexZeroRunCoordinatesAndThreeTaskExclusion

/-! Actual Boolean role assignments and every original pair/zero-triple
row on the same run-coordinate bank. No group extension or support
assumption is hidden inside these row computations. -/

namespace InvariantsUniversality.OneHornD8

universe u
noncomputable section

variable {X : Type u} [LinearOrder X] (f : X→X→Bool)

def originalRoleBit (p : Prop) : Bool := by classical exact decide p

theorem originalRoleBit_true {p : Prop} (h : p) : originalRoleBit p=true := by
  classical
  simp [originalRoleBit,h]

theorem originalRoleBit_false {p : Prop} (h : ¬p) : originalRoleBit p=false := by
  classical
  simp [originalRoleBit,h]

def runPC (i : X) (q : ActualZeroRunCoordinates f) : Bool :=
  originalRoleBit (coordinateHasRole f q i)

def runWU (i : X) (q : ActualZeroRunCoordinates f) : Bool :=
  originalRoleBit (q.1=i)

def runControlu (i : X) (q : ActualZeroRunCoordinates f) : Bool :=
  ((!originalRoleBit (needsTaskA f q i)) && originalRoleBit (needsTaskC f q i)) &&
    originalRoleBit (needsTaskW f q i)

def runControlvt (i : X) (q : ActualZeroRunCoordinates f) : Bool :=
  originalRoleBit (needsTaskC f q i)

def runProductMaskRight (j k : X) (q : ActualZeroRunCoordinates f) : Bool :=
  runPC f j q && runWU f k q

theorem actualRun_control_agrees_on_W (β : X) (q : ActualZeroRunCoordinates f)
    (hw : needsTaskW f q β) : runControlu f β q=runControlvt f β q := by
  classical
  by_cases hc : needsTaskC f q β
  · have ha : ¬ needsTaskA f q β := fun h => original_three_tasks_never_coincide f q β h hc hw
    simp only [runControlu,runControlvt,originalRoleBit_false ha,originalRoleBit_true hc,
      originalRoleBit_true hw] <;> rfl
  · simp only [runControlu,runControlvt,originalRoleBit_false hc,Bool.and_false,Bool.false_and]

theorem actualRun_phiZero_pair {i j : X} (hij : i<j) (h : f i j=false)
    (q : ActualZeroRunCoordinates f) :
    (runPC f i q && runControlu f j q)=false := by
  classical
  by_cases hi : coordinateHasRole f q i
  · have ha : needsTaskA f q j := ⟨i,hi,hij,h⟩
    simp only [runPC,runControlu,originalRoleBit_true hi,originalRoleBit_true ha] <;> rfl
  · unfold runPC
    rw [originalRoleBit_false hi] <;> rfl

theorem actualRun_phiOne_C_pair {i j : X} (hij : i<j) (h : f i j=true)
    (q : ActualZeroRunCoordinates f) :
    (runPC f j q && runControlvt f i q)=runPC f j q := by
  classical
  by_cases hj : coordinateHasRole f q j
  · have hc : needsTaskC f q i := ⟨j,hj,hij,h⟩
    simp only [runPC,runControlvt,originalRoleBit_true hj,originalRoleBit_true hc] <;> rfl
  · unfold runPC
    rw [originalRoleBit_false hj] <;> rfl

theorem actualRun_phiOne_W_pair {i j : X} (hij : i<j) (h : f i j=true)
    (q : ActualZeroRunCoordinates f) :
    ((runControlu f i q && runWU f j q)=(runControlvt f i q && runWU f j q)) ∧
    ((runControlvt f i q && runWU f j q)=(runWU f j q && runControlvt f i q)) := by
  refine ⟨?_,Bool.and_comm _ _⟩
  classical
  by_cases hs : q.1=j
  · have hw : needsTaskW f q i := ⟨hs.symm ▸ hij,hs.symm ▸ h⟩
    rw [actualRun_control_agrees_on_W f i q hw]
  · simp only [runWU,originalRoleBit_false hs,Bool.and_false]

theorem actualRun_zero_triple_field_equality {i j k : X} (hij : i<j) (hjk : j<k)
    (hZ : ∀ t∈Set.Icc i j,f t k=false) (q : ActualZeroRunCoordinates f) :
    (runPC f i q && runWU f k q)=(runPC f j q && runWU f k q) := by
  classical
  by_cases hq : q.1=k
  · have span : zeroSpan f k i j := by
      simpa only [zeroSpan,min_eq_left hij.le,max_eq_right hij.le] using hZ
    have hR := coordinate_agrees_on_zero_span f (q:=q) (hq.symm ▸ hij.trans hjk)
      (hq.symm ▸ hjk) (hq.symm ▸ span)
    have he : runPC f i q=runPC f j q := congrArg originalRoleBit (propext hR)
    rw [he]
  · simp only [runWU,originalRoleBit_false hq,Bool.and_false]

theorem actualRun_zero_triple_product_masks_separate {i j k : X} (hij : i<j) (hjk : j<k)
    (hZ : ∀ t∈Set.Icc i j,f t k=false) :
    ∃ q : ActualZeroRunCoordinates f,runProductMaskRight f j k q=true := by
  let o : ZeroSeed f k := ⟨i,hij.trans hjk,hZ i ⟨le_rfl,hij.le⟩⟩
  let q : ActualZeroRunCoordinates f :=
    ⟨k,⟨zeroRunAround f k o,⟨o,rfl⟩⟩⟩
  have hj : coordinateHasRole f q j := by
    refine ⟨hjk,?_⟩
    change zeroSpan f k i j
    simpa only [zeroSpan,min_eq_left hij.le,max_eq_right hij.le] using hZ
  exact ⟨q,by
    unfold runProductMaskRight runPC runWU
    rw [originalRoleBit_true hj,originalRoleBit_true (show q.1=k from rfl)] <;> rfl⟩

end
end InvariantsUniversality.OneHornD8
