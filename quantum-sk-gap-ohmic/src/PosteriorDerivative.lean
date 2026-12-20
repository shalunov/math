module
public import PosteriorResolvent


/-! Moving -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

structure MovingX (u : ℕ → TestX n) (v : TestX n) : Prop where
  cont : Continuous v.val
  bdd : ∃ C : ℝ, ∀ m x, |(u m).val x| ≤ C
  lim : ∀ {φ : ℕ → ℕ} {y : ℕ → Field n} {x : Field n},
    Tendsto φ atTop atTop → Tendsto y atTop (𝓝 x) →
    Tendsto (fun m => (u (φ m)).val (y m)) atTop (𝓝 (v.val x))

theorem movesConst {v : TestX n} (m : Continuous v.val) : MovingX (fun _ => v) v := by
  obtain ⟨_,C,b⟩ := v.property
  exact ⟨m,⟨C,fun _ => b⟩,fun _ h => m.continuousAt.tendsto.comp h⟩

theorem movesCompact {u : ℕ → TestX n} {v : TestX n} (m : MovingX u v)
    (K : Set (Field n)) (a : IsCompact K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ r in atTop, ∀ x ∈ K, |(u r).val x - v.val x| ≤ ε := by
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  push Not at h
  choose b p x k z using h
  obtain ⟨y,_,φ,q,d⟩ := a.tendsto_subseq k
  have w := (tendsto_atTop_mono p tendsto_id).comp q.tendsto_atTop
  have t := ((m.lim w d).sub (m.cont.continuousAt.tendsto.comp d)).abs
  rw [sub_self,abs_zero] at t
  exact (not_le_of_gt e) (ge_of_tendsto t (Eventually.of_forall fun i => (z (φ i)).le))

variable (D : MeshData n)
theorem oneLife (x : Field n) : 1 ≤ lifeX D x := (capOne D).trans (le_add_of_nonneg_left (sqNN _))
theorem normLife (x : Field n) : ‖x‖ ≤ lifeX D x := by
  apply (pi_norm_le_iff_of_nonneg (lifePos D x).le).mpr
  intro i
  have e : x i^2 ≤ sqX x := by
    rw [sqExpand]
    exact single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs]
  unfold lifeX
  nlinarith [sq_abs (x i),capOne D,sq_nonneg (|x i|-1)]

theorem movesWeight {u : ℕ → TestX n} {v : TestX n} (m : MovingX u v)
    {ε : ℝ} (e : 0 < ε) : ∀ᶠ r in atTop, ∀ x, |(u r).val x - v.val x| ≤ ε*lifeX D x := by
  obtain ⟨C,b⟩ := m.bdd
  obtain ⟨_,A,k⟩ := v.property
  let K := Metric.closedBall (0 : Field n) ((C+A)/ε)
  filter_upwards [movesCompact m K (isCompact_closedBall _ _) e] with r h x
  by_cases l : x ∈ K
  · exact (h x l).trans (le_mul_of_one_le_right e.le (oneLife D x))
  simp only [K,Metric.mem_closedBall,dist_zero_right,not_le] at l
  exact ((abs_sub _ _).trans (add_le_add (b r x) (k x))).trans
    (by rw [mul_comm]; exact (div_le_iff₀ e).mp (l.le.trans (normLife D x)))

theorem lifeCont : Continuous (lifeX D) := by unfold lifeX sqX dotProduct; fun_prop

end Marked
end
end

/-! MoveLimits -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem tinyFactor {g f : ℕ → ℝ} {a : ℝ} (h : Tendsto g atTop (𝓝 a))
    (l : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, |f m| ≤ ε * g m) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have p : 0 < |a|+1 := by positivity
  have t : a < |a|+1 := (le_abs_self _).trans_lt (lt_add_one _)
  filter_upwards [l (ε/(|a|+1)) (by positivity),h.eventually (gt_mem_nhds t)] with m b q
  rw [Real.dist_eq,sub_zero]
  exact b.trans_lt ((mul_lt_mul_of_pos_left q (div_pos e p)).trans_eq (div_mul_cancel₀ _ p.ne'))

variable (D : MeshData n)

theorem slotMoving (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0))
    {t : ℝ} (p : 0 < t) {v : TestX n} (b : Continuous v.val)
    {y : ℕ → Field n} {x : Field n} (q : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun m => slotX D (d m) v (y m) t) atTop (𝓝 ((flowX D H t v).val x)) := by
  obtain ⟨C,c,h⟩ := testCapX v
  have r := (tickClock a l p).prodMk_nhds q
  have e := ((errorCont D C).continuousAt.tendsto.comp r).mul (unitRateLimit.comp (tickTop a l p))
  rw [mul_zero] at e
  have w := (flowCont D H b p x).tendsto.comp r
  have g : Tendsto (fun m => slotX D (d m) v (y m) t -
      (flowX D H (tickX (d m) t * d m) v).val (y m)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ e
    filter_upwards [(tickTop a l p).eventually (eventually_gt_atTop 0)] with m z
    rw [sub_zero,Real.norm_eq_abs]
    exact familyRateStep D H z (a m) c h (y m)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using g.add w

theorem slotMovingBoth (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m)
    (l : Tendsto d atTop (𝓝 0)) {t : ℝ} (p : 0 < t)
    {u : ℕ → TestX n} {v : TestX n} (b : MovingX u v)
    {y : ℕ → Field n} {x : Field n} (q : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun m => slotX D (d m) (u m) (y m) t) atTop (𝓝 ((flowX D H t v).val x)) := by
  have g := ((lifeCont D).continuousAt.tendsto.comp q).add ((tickClock a l p).mul_const (capX D))
  have z : Tendsto (fun m => slotX D (d m) (u m) (y m) t - slotX D (d m) v (y m) t)
      atTop (𝓝 0) := by
    apply tinyFactor g
    intro ε e
    filter_upwards [movesWeight D b e] with m h
    have s := powerMajor D (a m).le (v:=u m) (w:=v) (c:=0) e.le
      (fun x => by rw [add_zero]; linarith [(abs_le.mp (h x)).2]) (tickX (d m) t) (y m)
    have r := powerMajor D (a m).le (v:=v) (w:=u m) (c:=0) e.le
      (fun x => by rw [add_zero]; linarith [(abs_le.mp (h x)).1]) (tickX (d m) t) (y m)
    simp only [Function.comp_apply,add_zero] at s r ⊢
    unfold slotX
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [sub_add_cancel,zero_add] using z.add (slotMoving D H a l p b.cont q)

theorem movingSubseq {u : ℕ → TestX n} {v : TestX n} (b : MovingX u v)
    {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : MovingX (u ∘ φ) v := by
  obtain ⟨C,k⟩ := b.bdd
  exact ⟨b.cont,⟨C,fun m => k (φ m)⟩,fun a x => b.lim (h.comp a) x⟩

end Marked
end
end

/-! Param -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def TX (H : FineX D) := averagedOp (stationaryX D H)
theorem txKeeps (H : FineX D) : KeepsX (TX D H) := by
  have := gap_probability
  intro v C b x
  exact boundAvg (μ:=gaps) (f:=fun t => (flowX D H t v).val x)
    fun t => longBound D H b t x

theorem txCont (H : FineX D) {v : TestX n} (a : Continuous v.val) :
    Continuous (TX D H v).val := by
  have := gap_probability
  obtain ⟨C,_,b⟩ := testCapX v
  refine continuous_of_dominated (μ:=gaps) (F:=fun x t => (flowX D H t v).val x)
    (bound:=fun _ => C) (fun x => (action_int (stationaryX D H) v x).1)
    (fun x => ae_of_all _ fun t => (Real.norm_eq_abs _).le.trans (longBound D H b t x))
    (integrable_const _) ?_
  filter_upwards [gap_positive] with t h
  apply continuous_iff_continuousAt.mpr
  intro x
  have p : ContinuousAt (fun y : Field n => (t,y)) x := continuous_const.continuousAt.prodMk_nhds
    continuousAt_id
  have j := (flowCont D H a h x).comp p
  simpa only [Function.comp_def] using j

theorem clockMoves (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m)
    (l : Tendsto d atTop (𝓝 0)) {u : ℕ → TestX n} {v : TestX n} (b : MovingX u v) :
    MovingX (fun m => clockX D (d m) (u m)) (TX D H v) := by
  have := gap_probability
  obtain ⟨C,k⟩ := b.bdd
  refine ⟨txCont D H b.cont,⟨C,fun m => clockKeeps D (d m) (u m) C (k m)⟩,?_⟩
  intro φ y x r s
  refine tendsto_integral_of_dominated_convergence (μ:=gaps)
    (F:=fun m t => slotX D (d (φ m)) (u (φ m)) (y m) t)
    (f:=fun t => (flowX D H t v).val x)
    (fun _ => C) (fun m => (slotMeas D _ _ _).aestronglyMeasurable)
    (integrable_const _)
    (fun m => ae_of_all _ fun t => (Real.norm_eq_abs _).le.trans
      (powerBound D (d (φ m)) (tickX (d (φ m)) t) (k (φ m)) (y m))) ?_
  filter_upwards [gap_positive] with t p
  exact slotMovingBoth D H (fun m => a (φ m)) (l.comp r) p (movingSubseq b r) s

theorem evolveMoves {d : ℕ → ℝ} (l : Tendsto d atTop (𝓝 0))
    {u : ℕ → TestX n} {v : TestX n} (b : MovingX u v) :
    MovingX (fun m => evolveX D (d m) (u m)) v := by
  have := gaussian_prob n
  obtain ⟨C,k⟩ := b.bdd
  refine ⟨b.cont,⟨C,fun m => evolveBound D _ (k m)⟩,?_⟩
  intro φ y x r s
  have e (z : Field n) :
      Tendsto (fun m => nextX D (d (φ m)) (y m) z) atTop (𝓝 x) := by
    have g := ((nextCont D z).continuousAt (x:=(0,x))).tendsto.comp ((l.comp r).prodMk_nhds s)
    change Tendsto _ _ (𝓝 (nextX D 0 x z)) at g
    rw [show nextX D 0 x z = x from stepStatic le_rfl _ _ _] at g
    exact g
  have j := tendsto_integral_of_dominated_convergence (μ:=gaussian n)
    (F:=fun m z => (u (φ m)).val (nextX D (d (φ m)) (y m) z))
    (f:=fun _ => v.val x) (fun _ => C) (fun m => (nextInt D _ _ _).1)
    (integrable_const _) (fun m => ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (k (φ m) _))
    (ae_of_all _ fun z => b.lim r (e z))
  rw [integral_const,probReal_univ,one_smul] at j
  exact j

end Marked
end
end

/-! TermApprox -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def ColMoves (u : ℕ → ColX n) (v : ColX n) := ∀ i, MovingX (fun k => u k i) (v i)
theorem movingAdd {a b : ℕ → TestX n} {v w : TestX n}
    (h : MovingX a v) (g : MovingX b w) :
    MovingX (fun k => a k + b k) (v+w) := by
  obtain ⟨A,p⟩ := h.bdd
  obtain ⟨B,q⟩ := g.bdd
  exact ⟨h.cont.add g.cont,⟨A+B,fun m x =>
    (abs_add_le _ _).trans (add_le_add (p m x) (q m x))⟩,
    fun s t => (h.lim s t).add (g.lim s t)⟩

theorem movingZero : MovingX (fun _ => (0 : TestX n)) 0 :=
  movesConst continuous_const

theorem movingSum {I : Type} (s : Finset I) {a : ℕ → I → TestX n} {v : I → TestX n}
    (k : ∀ i, MovingX (fun m => a m i) (v i)) :
    MovingX (fun m => ∑ i ∈ s, a m i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using movingZero (n:=n)
  | @insert i s b ih =>
    simp_rw [sum_insert b]
    exact movingAdd (k i) ih

variable (D : MeshData n)
theorem cxCont (i j : SiteX n) : Continuous (fun x => CX D x i j) := by
  have m := (fieldDiffX D).continuous
  have l (b : Spins n) := ((differentiable_law D.a D.d D.h b).comp (fieldDiffX D)).continuous
  simp only [Function.comp_def] at l
  simp only [CX,responseAt,of_apply,cov,centered,av]
  fun_prop

theorem colStartMoves (H : FineX D) (j : SiteX n) :
    ColMoves (fun _ => colStart D H j) (colStart D H j) := by
  intro i
  apply movesConst
  rw [show (colStart D H j i).val = fun x => CX D x i j from funext fun x => startColAt D H _ x _]
  exact cxCont _ _ _

theorem movingLink (H : FineX D) {u : ℕ → ColX n} {v : ColX n} 
    {A : ℕ → MoveOp n} {T : MoveOp n}
    (a : ∀ i, MovingX (fun k => A k (u k i)) (T (v i))) :
    ColMoves (fun k => linkX D H (A k) (u k)) (linkX D H T v) := by
  have b (i : SiteX n) : MovingX (fun k => actX (BX D) (liftX (A k) (u k)) i)
      (actX (BX D) (liftX T v) i) := by
    apply movingSum
    intro j
    obtain ⟨C,h⟩ := (a j).bdd
    refine ⟨continuous_const.mul (a j).cont,⟨|BX D i j| * C,?_⟩,?_⟩
    · intro r x
      change |BX D i j * (A r (u r j)).val x| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)
    · exact fun q t => ((a j).lim q t).const_mul _
  intro i
  simp only [linkX,multX]
  apply movingSum
  intro j
  obtain ⟨C,h⟩ := (b j).bdd
  have e (g : TestX n) : (appliedX D H i j g).val = fun x => CX D x i j * g.val x :=
    funext fun x => applied _ _ _ _ _ i j g x
  refine ⟨?_,⟨eX D*C,?_⟩,?_⟩
  · rw [e]
    exact (cxCont _ _ _).mul (b j).cont
  · intro r x
    rw [e,abs_mul]
    have l := initialCap D H j x i
    rw [startColAt] at l
    exact mul_le_mul l (h r x) (abs_nonneg _) (marginX D H).e0
  · intro φ y x r s
    simp only [e]
    exact ((cxCont D i j).continuousAt.tendsto.comp s).mul ((b j).lim r s)

end Marked
end
end

/-! Picard -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def approxX (H : FineX D) (A : MoveOp n) (j : SiteX n) (r : ℕ) : ColX n :=
  Nat.rec 0 (fun _ v => colStart D H j + linkX D H A v) r

def finiteT (h : ℝ) := evolveX D h * clockX D h
def approxGrad (H : FineX D) (h : ℝ) (j : SiteX n) (r : ℕ) :=
  liftX (clockX D h) (approxX D H (finiteT D h) j r)
def idealGrad (H : FineX D) (j : SiteX n) (r : ℕ) :=
  liftX (TX D H) (approxX D H (TX D H) j r)

theorem approxNext (H : FineX D) (A : MoveOp n) (j : SiteX n) (r : ℕ) :
    approxX D H A j (r+1) = colStart D H j + linkX D H A (approxX D H A j r) := rfl

theorem approxMoves (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0))
    (j : SiteX n) (r : ℕ) : ColMoves (fun m => approxX D H (finiteT D (d m)) j r)
      (approxX D H (TX D H) j r) := by
  induction r with
  | zero => exact fun _ => movingZero
  | succ r ih =>
    have q := movingLink D H (u:=fun m => approxX D H (finiteT D (d m)) j r)
      (v:=approxX D H (TX D H) j r) (A:=fun m => finiteT D (d m)) (T:=TX D H)
      (fun i => evolveMoves D l (clockMoves D H a l (ih i)))
    exact fun i => movingAdd (colStartMoves D H j i) (q i)

theorem approxGradMoves (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m)
    (l : Tendsto d atTop (𝓝 0)) (j : SiteX n) (r : ℕ) :
    ColMoves (fun m => approxGrad D H (d m) j r) (idealGrad D H j r) :=
  fun i => clockMoves D H a l (approxMoves D H a l j r i)

theorem linkSubtract (H : FineX D) (A : MoveOp n) (v w : ColX n) :
    linkX D H A (v-w) = linkX D H A v - linkX D H A w := by
  funext i
  simp only [linkX,multX,liftX,actX,Pi.sub_apply,map_sub,smul_sub,sum_sub_distrib]

theorem tailCap (H : FineX D) {h : ℝ} (a : 0 < h) (j : SiteX n) (N r : ℕ) :
    ColCap (gradSum D H h j N - approxGrad D H h j r)
      (thetaX D^r * opBoundX D + dampX D h ^N * opBoundX D) := by
  induction r with
  | zero =>
    have e : approxGrad D H h j 0 = 0 := by
      funext i
      exact map_zero (clockX D h)
    rw [e,sub_zero,pow_zero,one_mul]
    exact fun x i => (gradCap D H h j N x i).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg (dampRange D H a).1 N) (opBoundNN D H)))
  | succ r ih =>
    let z := gradSum D H h j N
    let y := approxGrad D H h j r
    let w := evolvedCol D H h j N
    have e : z - approxGrad D H h j (r+1) = liftX (clockX D h)
        (linkX D H (evolveX D h) (z-y) - w) := by
      refine (congrArg (· - approxGrad D H h j (r+1)) (gradientResolvent D H a j N)).trans ?_
      rw [linkSubtract]
      funext i
      simp only [approxGrad,approxNext,liftX,Pi.sub_apply,Pi.add_apply,map_sub,map_add]
      change _ - (clockX D h (colStart D H j i) +
        clockX D h (linkX D H (evolveX D h) y i)) = _
      unfold z w
      abel
    change ColCap (z-_) _
    rw [e]
    apply capTransfer (clockKeeps D h)
    intro x i
    have t := thetaNN D H
    have u := opBoundNN D H
    have k := (dampRange D H a).1
    have p := afterLinkCap D H (keepsEvolve D h) (by positivity) ih x i
    have q := evolvedCap D H a j N x i
    have g : (1-thetaX D)*opBoundX D = eX D :=
      mul_div_cancel₀ _ (sub_pos.mpr H.fine).ne'
    change |atX (linkX D H (evolveX D h) (z-y)) x i - atX w x i| ≤ _
    refine ((abs_sub _ _).trans (add_le_add p q)).trans ?_
    rw [← g]
    exact le_of_eq (by ring)

end Marked
end
end

/-! GradLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem doubleLimit {u v a b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (p : Tendsto a atTop (𝓝 0)) (q : Tendsto b atTop (𝓝 0))
    (h : ∀ r, Tendsto (w r) atTop (𝓝 (v r)))
    (z : ∀ r m, |u m-w r m| ≤ a r + b m) :
    Tendsto u atTop (𝓝 (limUnder atTop v)) ∧ Tendsto v atTop (𝓝 (limUnder atTop v)) := by
  have k : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    have d : 0 < ε/6 := by positivity
    obtain ⟨r,l⟩ := (p.eventually (gt_mem_nhds d)).exists
    obtain ⟨N,g⟩ := eventually_atTop.1
      ((q.eventually (gt_mem_nhds d)).and (Metric.tendsto_nhds.mp (h r) _ d))
    refine ⟨N,fun i hi j hj => ?_⟩
    have t (m : ℕ) (f : N ≤ m) : dist (u m) (v r) < ε/2 := by
      have s := (dist_triangle (u m) (w r m) (v r))
      rw [Real.dist_eq (u m) (w r m)] at s
      linarith [(g m f).1,(g m f).2,z r m]
    linarith [dist_triangle_right (u i) (u j) (v r),t i hi,t j hj]
  obtain ⟨y,g⟩ := cauchySeq_tendsto_of_complete k
  have e (r : ℕ) : |y-v r| ≤ a r := by
    have l := le_of_tendsto_of_tendsto ((g.sub (h r)).abs) (q.const_add (a r))
      (Eventually.of_forall (z r))
    simpa using l
  have f : Tendsto v atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun r => by rw [dist_comm,Real.dist_eq]; exact e r) p
  rw [f.limUnder_eq]
  exact ⟨g,f⟩

variable (D : MeshData n)
structure RunX (D : MeshData n) where
  h : ℕ → ℝ
  N : ℕ → ℕ
  pos : ∀ m, 0 < h m
  small : Tendsto h atTop (𝓝 0)
  kill : Tendsto (fun m => dampX D (h m) ^ N m) atTop (𝓝 0)

theorem getRun (H : FineX D) : Nonempty (RunX D) := by
  have a (m : ℕ) : 0 < meshX 1 m := div_pos zero_lt_one (dyPos _)
  have e (m : ℕ) : ∃ k : ℕ, dampX D (meshX 1 m)^k < meshX 1 m :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (dampRange D H (a m)).1
      (dampRange D H (a m)).2).eventually (gt_mem_nhds (a m))).exists
  choose N b using e
  exact ⟨meshX 1,N,a,meshZero 1,squeeze_zero
    (fun m => pow_nonneg (dampRange D H (a m)).1 _) (fun m => (b m).le) (meshZero 1)⟩

def limitCol (H : FineX D) (j : SiteX n) (x : Field n) (i : SiteX n) :=
  limUnder atTop (fun r => atX (idealGrad D H j r) x i)

theorem columnLimits (H : FineX D) (R : RunX D) (j i : SiteX n) {x : Field n}
    {y : ℕ → Field n} (l : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun m => atX (gradSum D H (R.h m) j (R.N m)) (y m) i) atTop
      (𝓝 (limitCol D H j x i)) ∧
    Tendsto (fun r => atX (idealGrad D H j r) x i) atTop (𝓝 (limitCol D H j x i)) := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (thetaNN D H)
    (show thetaX D < 1 from H.fine)).mul_const (opBoundX D)
  have b := R.kill.mul_const (opBoundX D)
  rw [zero_mul] at a b
  exact doubleLimit (u:=fun m => atX (gradSum D H (R.h m) j (R.N m)) (y m) i)
    (v:=fun r => atX (idealGrad D H j r) x i)
    (w:=fun r m => atX (approxGrad D H (R.h m) j r) (y m) i)
    a b (fun r => (approxGradMoves D H R.pos R.small j r i).lim tendsto_id l)
    (fun r m => tailCap D H (R.pos m) j (R.N m) r _ _)

theorem limitCap (H : FineX D) (j i : SiteX n) (x : Field n) :
    |limitCol D H j x i| ≤ opBoundX D := by
  obtain ⟨R⟩ := getRun D H
  exact le_of_tendsto (columnLimits D H R j i (tendsto_const_nhds (x:=x))).1.abs
    (Eventually.of_forall fun m => gradCap D H (R.h m) j (R.N m) x i)

end Marked
end
end

#print Marked.MovingX
#print Marked.RunX
#check Marked.movesConst
#print axioms Marked.movesConst
#check Marked.movesCompact
#print axioms Marked.movesCompact
#check Marked.oneLife
#print axioms Marked.oneLife
#check Marked.normLife
#print axioms Marked.normLife
#check Marked.movesWeight
#print axioms Marked.movesWeight
#check Marked.lifeCont
#print axioms Marked.lifeCont
#check Marked.tinyFactor
#print axioms Marked.tinyFactor
#check Marked.slotMoving
#print axioms Marked.slotMoving
#check Marked.slotMovingBoth
#print axioms Marked.slotMovingBoth
#check Marked.movingSubseq
#print axioms Marked.movingSubseq
#check Marked.txKeeps
#print axioms Marked.txKeeps
#check Marked.txCont
#print axioms Marked.txCont
#check Marked.clockMoves
#print axioms Marked.clockMoves
#check Marked.evolveMoves
#print axioms Marked.evolveMoves
#check Marked.movingAdd
#print axioms Marked.movingAdd
#check Marked.movingZero
#print axioms Marked.movingZero
#check Marked.movingSum
#print axioms Marked.movingSum
#check Marked.cxCont
#print axioms Marked.cxCont
#check Marked.colStartMoves
#print axioms Marked.colStartMoves
#check Marked.movingLink
#print axioms Marked.movingLink
#check Marked.approxNext
#print axioms Marked.approxNext
#check Marked.approxMoves
#print axioms Marked.approxMoves
#check Marked.approxGradMoves
#print axioms Marked.approxGradMoves
#check Marked.linkSubtract
#print axioms Marked.linkSubtract
#check Marked.tailCap
#print axioms Marked.tailCap
#check Marked.doubleLimit
#print axioms Marked.doubleLimit
#check Marked.getRun
#print axioms Marked.getRun
#check Marked.columnLimits
#print axioms Marked.columnLimits
#check Marked.limitCap
#print axioms Marked.limitCap
