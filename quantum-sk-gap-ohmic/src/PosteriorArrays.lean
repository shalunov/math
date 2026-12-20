module
public import PosteriorRelax


/-! Stable -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

structure StableX (u : ℕ → TestX n) (v : TestX n) : Prop where
  moves : MovingX u v
  lip : ∃ L, 0 ≤ L ∧ ∀ m, LipsX (u m) L

theorem keepsPower {A : MoveOp n} (k : KeepsX A) (r : ℕ) : KeepsX (A^r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih =>
    intro v C b
    rw [pow_succ',Module.End.mul_apply]
    exact k _ _ (ih v C b)

theorem slotStable (H : FineX D) {u : ℕ → TestX n} {v : TestX n} (a : StableX u v)
    {t : ℝ} (p : 0 < t) :
    StableX (fun m => (rawX D (fineTick m) ^ tickX (fineTick m) t) (u m)) (flowX D H t v) := by
  obtain ⟨L,c,b⟩ := a.lip
  obtain ⟨C,k⟩ := a.moves.bdd
  refine ⟨⟨?_,⟨C,fun m => keepsPower (tickKeeps D _ _) _ _ _ (k m)⟩,?_⟩,⟨L,c,?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    have m : ContinuousAt (fun y : Field n => (t,y)) x :=
      continuous_const.continuousAt.prodMk_nhds continuousAt_id
    have j := (flowCont D H a.moves.cont p x).comp m
    simpa only [Function.comp_def] using j
  · intro φ y x l w
    have m := slotMovingBoth D H (fun r => fineTickPos (φ r)) (fineTickLimit.comp l)
      p (movingSubseq a.moves l) w
    have e := ((scaleZero D fineTickLimit).comp l).const_mul L
    rw [mul_zero] at e
    exact closeSeqX m (fun r => rawCompare D H (fineTickPos (φ r)) _ c (b _) (y r)) e
  · intro m x y
    have e := tickLipPower D H (fineTickPos m) (actualAmp (fineTick m)) c (b m)
      (tickX (fineTick m) t) x y
    have k : Real.sqrt (dampX D (fineTick m)) ≤ 1 :=
      Real.sqrt_le_one.mpr (dampRange D H (fineTickPos m)).2.le
    exact e.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left c (pow_le_one₀ (Real.sqrt_nonneg _) k)) (magNN _))

def obsOp (H : FineX D) := op (WX D) D.a D.d H.m D.h
def obsX (i j : SiteX n) (x : Field n) := link D.Γ D.δ D.h D.x (fieldOf (WX D) x) i j
theorem obsVal (H : FineX D) (i j : SiteX n) (v : TestX n) (x : Field n) :
    (obsOp D H i j v).val x = obsX D i j x * v.val x := rfl

theorem obsLip (H : FineX D) (i j : SiteX n) :
    ∃ L, 0 ≤ L ∧ ∀ x y, |obsX D i j x - obsX D i j y| ≤ L * magX (x-y) := by
  let W := WX D
  let R := fun a => ∑ k, |W a k|
  let w := fun k => Real.sqrt D.δ * smear D.Γ (D.x j - D.x i) (D.x k - D.x i)
  have h (z : Field n) (k : SiteX n) :
      |partials (fun u => link D.Γ D.δ D.h D.x u i j) z k| ≤ w k := by
    obtain ⟨_,g,b⟩ := normalized_mark D.a D.d H.m D.h z i j k
    rw [(partial_deriv (link_diff D.a D.d D.h D.x i j) z k).unique g]
    exact b
  have p := sum_nonneg (s:=univ) fun k _ => (abs_nonneg _).trans (h 0 k)
  have r (k : SiteX n) : 0 ≤ R k := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ k, w k) * (∑ k, R k),mul_nonneg p (sum_nonneg fun _ _ => r _),?_⟩
  intro x y
  rw [mul_assoc]
  apply segment_bound (link_diff D.a D.d D.h D.x i j) _ h
  intro k
  unfold fieldOf
  rw [← Pi.sub_apply,← mulVec_sub]
  have a (s : SiteX n) : |(x-y) s| ≤ magX (x-y) := by
    rw [magX,sqExpand,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ s))
  exact (mulBoundX W (magNN _) a k).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=R) (fun l _ => r l) (mem_univ k)) (magNN _))

end Marked
end
end

/-! Ordered -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem stableUnit :
    StableX (fun _ => constTest (Field n)) (constTest _) := by
  refine ⟨movesConst continuous_const,⟨0,le_rfl,?_⟩⟩
  intro m x y
  simp [constTest]

theorem obsStable (H : FineX D) (i j : SiteX n) {u : ℕ → TestX n} {v : TestX n}
    (h : StableX u v) : StableX (fun k => obsOp D H i j (u k)) (obsOp D H i j v) := by
  obtain ⟨C,b⟩ := h.moves.bdd
  obtain ⟨L,p,k⟩ := h.lip
  obtain ⟨B,q,l⟩ := obsLip D H i j
  have m : Continuous (obsX D i j) :=
    (link_diff D.a D.d D.h D.x i j).continuous.comp (fieldDiffX D).continuous
  have z (x : Field n) : |obsX D i j x| ≤ 1 := by
    have t := link_unit D.a D.d H.m D.h (fieldOf (WX D) x) i j
    rw [abs_of_nonneg (show 0 ≤ obsX D i j x from t.1)]
    exact t.2
  have cp : 0 ≤ C := (abs_nonneg _).trans (b 0 0)
  refine ⟨⟨m.mul h.moves.cont,⟨C,?_⟩,?_⟩,L+B*C,by positivity,?_⟩
  · intro r x
    rw [obsVal,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (z x)).trans (b r x)
  · exact fun h' s => (m.continuousAt.tendsto.comp s).mul (h.moves.lim h' s)
  intro r x y
  rw [obsVal,obsVal,show obsX D i j x * _ - obsX D i j y * _ =
      obsX D i j x * ((u r).val x - (u r).val y) +
      (obsX D i j x-obsX D i j y)*(u r).val y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul,mul_right_comm B]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (z x)).trans (k r x y))
    (mul_le_mul (l x y) (b r y) (abs_nonneg _) (mul_nonneg q (magNN _)))

def rawKernel (m : ℕ) (t : ℝ) :=
  rawX D (fineTick m) ^ tickX (fineTick m) t

variable (H : FineX D) (i j : ℕ → SiteX n) (u : ℕ → ℝ)
def orderedX (A : ℝ → MoveOp n) (r s : ℕ) : TestX n :=
  (obsOp D H (i r) (j r) * later A (fun k => obsOp D H (i k) (j k)) u r s) (constTest _)

theorem orderedSame (A : ℝ → MoveOp n) (r : ℕ) :
    orderedX D H i j u A r r = obsOp D H (i r) (j r) (constTest _) := by
  simp [orderedX,later]

theorem orderedStep (A : ℝ → MoveOp n) {r s : ℕ} (l : r < s) :
    orderedX D H i j u A r s =
    obsOp D H (i r) (j r) (A (u r) (orderedX D H i j u A (r+1) s)) := by
  unfold orderedX later
  rw [show s-r = s-(r+1)+1 by omega]
  rfl

theorem orderedStable (p : ∀ k, 0 < u k) {r s : ℕ} (l : r ≤ s) :
    StableX (fun m => orderedX D H i j u (rawKernel D m) r s)
      (orderedX D H i j u (flowX D H) r s) := by
  induction l using Nat.decreasingInduction with
  | self =>
    simp_rw [orderedSame]
    exact obsStable D H _ _ stableUnit
  | of_succ r hr ih =>
    simp_rw [orderedStep D H i j u _ hr]
    exact obsStable D H _ _ (slotStable D H ih (p r))

end Marked
end
end

/-! Schedule -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def waitX (u : ℕ → ℝ) (m r : ℕ) := ∑ k ∈ range r, tickX (fineTick m) (u k)
def timeX (u : ℕ → ℝ) (m r : ℕ) := burnX m + waitX u m r
def horizon (m : ℕ) := burnX m + burnX m

theorem timeNext (u : ℕ → ℝ) (m r : ℕ) :
    timeX u m (r+1) = timeX u m r + tickX (fineTick m) (u r) := by
  rw [timeX,timeX,waitX,waitX,sum_range_succ,add_assoc]

theorem timeMono (u : ℕ → ℝ) (m : ℕ) : Monotone (timeX u m) :=
  monotone_nat_of_le_succ fun r => by rw [timeNext]; exact Nat.le_add_right _ _

theorem timeFits (u : ℕ → ℝ) (p : ∀ k, 0 < u k) (r : ℕ) :
    ∀ᶠ m in atTop, timeX u m r ≤ horizon m := by
  filter_upwards [longTop.eventually (eventually_ge_atTop (∑ i ∈ range r, u i))] with m h
  unfold timeX horizon
  apply Nat.add_le_add_left
  have e : (waitX u m r : ℝ) * fineTick m ≤ (burnX m:ℝ)*fineTick m := by
    rw [burnTime,waitX,Nat.cast_sum,Finset.sum_mul]
    refine (sum_le_sum fun i _ => ?_).trans h
    exact (le_div_iff₀ (fineTickPos m)).mp (Nat.floor_le (div_pos (p i) (fineTickPos m)).le)
  exact_mod_cast le_of_mul_le_mul_right e (fineTickPos m)

theorem prefixMove (H : FineX D) (u : ℕ → ℝ) (p : ∀ k, 0 < u k)
    {w : ℕ → TestX n} {v : TestX n} (a : StableX w v) (r : ℕ) :
    ∃ z : TestX n, StableX (fun m => (rawX D (fineTick m) ^ waitX u m r) (w m)) z ∧
      (∫ x, z.val x ∂lawX D) = ∫ x, v.val x ∂lawX D := by
  induction r with
  | zero =>
    refine ⟨v,?_,rfl⟩
    simp only [waitX,range_zero,sum_empty,pow_zero,Module.End.one_apply]
    exact a
  | succ r ih =>
    obtain ⟨z,k,e⟩ := ih
    refine ⟨flowX D H (u r) z,?_,(stationaryLaw D H _ _).trans e⟩
    have b (m : ℕ) : waitX u m (r+1) = tickX (fineTick m) (u r)+waitX u m r := by
      rw [waitX,waitX,sum_range_succ,add_comm]
    simp_rw [b,pow_add,Module.End.mul_apply]
    exact slotStable D H k (p r)

theorem chronologicalX (H : FineX D) (i j : ℕ → SiteX n) (u : ℕ → ℝ)
    (p : ∀ k, 0 < u k) {r s : ℕ} (l : r ≤ s) :
    letI := lawX_prob D
    let F := stationaryX D H
    Tendsto (fun m => ((rawX D (fineTick m)^timeX u m r)
      (orderedX D H i j u (rawKernel D m) r s)).val 0) atTop
      (𝓝 (timedBlock (posterior (sampledStation F)) F.U
        (fun k => obsOp D H (i k) (j k)) u r s)) := by
  intro F
  obtain ⟨z,a,e⟩ := prefixMove D H u p (orderedStable D H i j u p l) r
  obtain ⟨_,q,b⟩ := a.lip
  have w := rawMix D H a.moves q b
  rw [e] at w
  rw [timedBlock,if_pos l]
  simp only [timeX,pow_add,Module.End.mul_apply]
  exact w

end Marked
end
end

/-! SwapRow -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L) (j : Fin L)
def replaceRow (z : Field N × Field n) (i : SiteX N) :=
  if (p.σ.symm i).1 = j then z.2 (p.σ.symm i).2 else z.1 i

def exchangeRow : (Field N × Field n) →ₗ[ℝ] (Field N × Field n) where
  toFun z := (replaceRow p j z,fun i => z.1 (p.σ (j,i)))
  map_add' := by
    intro x y
    ext i <;> simp [replaceRow]
    split <;> rfl
  map_smul' := by
    intro a z
    ext i <;> simp [replaceRow]

theorem atRow (z : Field N × Field n) (k : Fin L) (i : SiteX n) :
    replaceRow p j z (p.σ (k,i)) = if k = j then z.2 i else z.1 (p.σ (k,i)) := by
  simp [replaceRow]

theorem exchangeTwice (z : Field N × Field n) : exchangeRow p j (exchangeRow p j z) = z := by
  apply Prod.ext
  · funext i
    obtain ⟨⟨k,i⟩,rfl⟩ := p.σ.surjective i
    change replaceRow p j (exchangeRow p j z) (p.σ (k,i)) = _
    rw [atRow]
    by_cases h : k = j
    · subst k; rw [if_pos rfl]; rfl
    rw [if_neg h]
    exact (atRow p j z k i).trans (if_neg h)
  · funext i
    exact (atRow p j z j i).trans (if_pos rfl)

theorem exchangeVolume :
    Measure.map (exchangeRow p j) (volume : Measure (Field N × Field n)) = volume := by
  let A := exchangeRow p j
  have e : A.comp A = LinearMap.id := LinearMap.ext (exchangeTwice p j)
  have v := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_id] at v
  have a : |LinearMap.det A| = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (a:=LinearMap.det A) (b:=(1:ℝ)) (by simpa [sq]) with h|h <;> simp [h]
  have d : LinearMap.det A ≠ 0 := by intro z; rw [z,abs_zero] at a; norm_num at a
  have : (volume : Measure (Field N × Field n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Field N)) (volume : Measure (Field n))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ d,abs_inv,a,inv_one,ENNReal.ofReal_one,one_smul]

def twoDensity (z : Field N × Field n) := white z.1 * white z.2
theorem exchangeWhite (z : Field N × Field n) :
    twoDensity (exchangeRow p j z) = twoDensity z := by
  let s := Finset.univ.image (fun i : SiteX n => p.σ (j,i))
  let rem := Finset.univ \ s
  have h (v : Field N) : white v = (∏ i ∈ rem, gauss (v i)) *
      ∏ k, gauss (v (p.σ (j,k))) := by
    have a := prod_sdiff (f:=fun i => gauss (v i)) (Finset.subset_univ s)
    unfold s at a
    rw [prod_image (by
      intro x _ y _ e
      exact congrArg Prod.snd (p.σ.injective e))] at a
    exact a.symm
  have g : (∏ i ∈ rem, gauss (replaceRow p j z i)) = ∏ i ∈ rem, gauss (z.1 i) := by
    apply prod_congr rfl
    intro i l
    obtain ⟨⟨k,i⟩,rfl⟩ := p.σ.surjective i
    have t : k ≠ j := by
      intro r
      subst k
      exact (Finset.mem_sdiff.mp l).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [atRow,if_neg t]
  change white (replaceRow p j z) * white (fun i => z.1 (p.σ (j,i))) = white z.1 * white z.2
  rw [h,h z.1,g]
  simp only [atRow,if_true,white]
  ring

end Marked
end
end

/-! Product -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ}
theorem mixedEval {f : Field N × Field n → ℝ} (a : Measurable f) {C : ℝ} (h : ∀ z, |f z| ≤ C) :
    (∫ x, ∫ y, f (x,y) ∂gaussian n ∂gaussian N) =
    ∫ z, twoDensity z * f z := by
  have b : Integrable (twoDensity (N:=N) (n:=n)) :=
    (white_normal N).1.mul_prod (white_normal n).1
  have l : Integrable (fun z => twoDensity z * f z) := by
    simp_rw [mul_comm _ (f _)]
    exact b.bdd_mul a.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (h z))
  rw [Measure.volume_eq_prod] at l
  rw [Measure.volume_eq_prod,integral_prod _ l,gaussian_eval]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussian_eval,← integral_const_mul]
  simp only [twoDensity,mul_assoc]

theorem swapDraw (p : Scheme n N L) (j : Fin L) (v : TestX N) :
    (∫ u, v.val u ∂gaussian N) =
      ∫ u, ∫ z, v.val (replaceRow p j (u,z)) ∂gaussian n ∂gaussian N := by
  have := gaussian_prob n
  let f := fun z : Field N × Field n => v.val z.1
  obtain ⟨a,C,b⟩ := v.property
  have m : Measurable f := a.comp measurable_fst
  have e := (exchangeRow p j).continuous_of_finiteDimensional.measurable
  have l := mixedEval (m.comp e) (C:=C) (fun _ => b _)
  have q : Measurable (twoDensity (N:=N) (n:=n)) := by unfold twoDensity white gauss; fun_prop
  have r := integral_map (μ:=volume) e.aemeasurable (q.mul m).aestronglyMeasurable
  rw [exchangeVolume] at r
  refine Eq.trans ?_ l.symm
  have t := mixedEval m (C:=C) (fun _ => b _)
  have u : (∫ x, v.val x ∂gaussian N) = ∫ z, twoDensity z * f z := by
    simpa only [show ∀ x y, f (x,y) = v.val x from fun _ _ => rfl,
      integral_const,probReal_univ,one_smul] using t
  rw [u]
  simpa only [Pi.mul_apply,exchangeWhite,Function.comp_def] using r

theorem pastDraw (p : Scheme n N L) (j : Fin L) (u : Field N) (z : Field n)
    (t : ℕ) (h : t < j.val) :
    p.draw t (replaceRow p j (u,z)) = p.draw t u := by
  have e : t < L := h.trans j.isLt
  have d : (⟨t,e⟩ : Fin L) ≠ j := fun l => h.ne (congrArg Fin.val l)
  ext i
  simp [Scheme.draw,dif_pos e,atRow,d]

theorem newDraw (p : Scheme n N L) (j : Fin L) (u : Field N) (z : Field n) :
    p.draw j.val (replaceRow p j (u,z)) = z := by
  ext i
  simp [Scheme.draw,j.isLt,atRow]

end Marked
end
end

/-! Simulation -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n) (H : FineX D) (h : ℝ) {N L : ℕ}
variable (e : Fin L × SiteX n ≃ SiteX N)

def simX : Scheme n N L where
  Γ := D.Γ
  δ := D.δ
  d := dropX h
  h := D.h
  x := D.x
  K := D.K
  σ := e
  init := 0
  a := D.a
  b := D.d
  sk := D.sk
  mesh := H.m
  dt := ⟨dropNN h,sub_le_self _ (decayRange h).1.le⟩

def whiteX (r : ℕ) (u : Field N) : Field n :=
  Nat.rec (motive:=fun _ => Field n) 0 (fun t x =>
    tickPt D h (actualAmp h) x ((simX D H h e).draw t u)) r

theorem whiteSucc (r : ℕ) (u : Field N) :
    whiteX D H h e (r+1) u = tickPt D h (actualAmp h) (whiteX D H h e r u)
      ((simX D H h e).draw r u) := rfl

theorem whiteMeasX (r : ℕ) : Measurable (whiteX D H h e r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    exact (tickM D h (actualAmp h)).comp
      (ih.prodMk (draw_diff (simX D H h e) r).continuous.measurable)

theorem physical (r : ℕ) (u : Field N) :
    (simX D H h e).state r u = fieldOf (WX D) (whiteX D H h e r u) := by
  induction r with
  | zero =>
    change (0 : Field n) = (WX D).mulVec 0
    rw [mulVec_zero]
  | succ r ih =>
    let g := whiteX D H h e r u
    let z := (simX D H h e).draw r u
    rw [whiteSucc]
    ext i
    rw [state_succ,ih]
    change (1-dropX h)*((WX D).mulVec g i) +
      dropX h * (BX D).mulVec (force D.Γ D.δ D.h (fieldOf (WX D) g)) i +
      actualAmp h * (WX D).mulVec z i = (WX D).mulVec (tickPt D h (actualAmp h) g z) i
    have q : (WX D).mulVec (centerX D g) =
        (BX D).mulVec (force D.Γ D.δ D.h (fieldOf (WX D) g)) := by
      rw [← factorX,← mulVec_mulVec]
      rfl
    rw [tickPt,meanMove,mulVec_add,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,q]
    simp [dropX,smul_eq_mul]

theorem simMark (r : ℕ) (i j : SiteX n) (u : Field N) :
    observe (simX D H h e) i j r u = obsX D i j (whiteX D H h e r u) := by
  rw [observe,physical]
  rfl

theorem stablePast (k : Fin L) (u : Field N) (z : Field n) {r : ℕ} (l : r ≤ k.val) :
    whiteX D H h e r (replaceRow (simX D H h e) k (u,z)) = whiteX D H h e r u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [whiteSucc,whiteSucc,ih (by omega),pastDraw _ _ _ _ _ l]

def AdaptedX (s : ℕ) (F : TestX N) :=
  ∀ k : Fin L, s ≤ k.val → ∀ u z, F.val (replaceRow (simX D H h e) k (u,z)) = F.val u

def sampleX (r : ℕ) (F : TestX N) (v : TestX n) : TestX N :=
  ⟨fun u => F.val u * v.val (whiteX D H h e r u), by
    obtain ⟨a,C,b⟩ := F.property
    obtain ⟨k,M,q⟩ := v.property
    refine ⟨a.mul (k.comp (whiteMeasX D H h e r)),C*M,fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (b x) (q _) (abs_nonneg _) ((abs_nonneg _).trans (b x))⟩

end Marked
end
end

/-! Iterated -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n) (H : FineX D) (h : ℝ) {N L : ℕ}
variable (e : Fin L × SiteX n ≃ SiteX N)

def pathAvg (r : ℕ) (F : TestX N) (v : TestX n) :=
  ∫ u, F.val u * v.val (whiteX D H h e r u) ∂gaussian N

theorem takeStep {s : ℕ} {F : TestX N} (a : AdaptedX D H h e s F)
    (v : TestX n) (r : ℕ) (b : s ≤ r) (c : r < L) :
    pathAvg D H h e (r+1) F v = pathAvg D H h e r F (rawX D h v) := by
  let p := simX D H h e
  let j : Fin L := ⟨r,c⟩
  refine (swapDraw p j (sampleX D H h e (r+1) F v)).trans ?_
  unfold pathAvg
  apply integral_congr_ae
  filter_upwards with u
  rw [rawX,tickVal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change F.val (replaceRow p j (u,z)) * v.val (whiteX D H h e (j.val+1)
    (replaceRow p j (u,z))) = _
  rw [a j b,whiteSucc,stablePast _ _ _ _ _ _ _ le_rfl,newDraw]

theorem takeSteps {s : ℕ} {F : TestX N} (a : AdaptedX D H h e s F)
    (v : TestX n) (k : ℕ) (c : s+k ≤ L) :
    pathAvg D H h e (s+k) F v = pathAvg D H h e s F ((rawX D h ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,takeStep D H h e a v (s+k) (by omega) (by omega),ih _ (by omega),
      pow_succ,Module.End.mul_apply]

theorem fromStart (v : TestX n) (k : ℕ) (c : k ≤ L) :
    pathAvg D H h e k (constTest _) v = ((rawX D h^k) v).val 0 := by
  have := gaussian_prob N
  have a : AdaptedX D H h e 0 (constTest _) := fun _ _ _ _ => rfl
  have q := takeSteps D H h e a v k (by omega)
  rw [Nat.zero_add] at q
  rw [q,pathAvg]
  change (∫ _ : Field N, 1*((rawX D h^k) v).val 0 ∂gaussian N) = _
  simp

theorem markPast {s : ℕ} {F : TestX N} (a : AdaptedX D H h e s F)
    (i j : SiteX n) (r : ℕ) (b : s ≤ r) :
    AdaptedX D H h e r (sampleX D H h e s F (obsOp D H i j (constTest _))) := by
  intro k l u z
  simp only [sampleX,a k (b.trans l),stablePast D H h e k u z (b.trans l)]

theorem markValue (r : ℕ) (F : TestX N) (i j : SiteX n) (u : Field N) :
    (sampleX D H h e r F (obsOp D H i j (constTest _))).val u =
      F.val u * observe (simX D H h e) i j r u := by
  simp [sampleX,obsVal,simMark,constTest]

end Marked
end
end

/-! Moments -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n) (H : FineX D) {N L : ℕ}
variable (e : Fin L × SiteX n ≃ SiteX N)
variable (m : ℕ) (i j : ℕ → SiteX n) (u : ℕ → ℝ)

theorem peelObs (p : Scheme n N L) (t : ℕ → ℕ) (r s : ℕ) (l : r ≤ s) (x : Field N) :
    observable p i j t (Finset.Ico r (s+1)) x =
    observe p (i r) (j r) (t r) x * observable p i j t (Finset.Ico (r+1) (s+1)) x := by
  unfold observable
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (Nat.lt_succ_of_le l),
    prod_insert (by simp)]
  rfl

theorem pathMoment {r s : ℕ} (l : r ≤ s) (c : timeX u m s ≤ L)
    (F : TestX N) (a : AdaptedX D H (fineTick m) e (timeX u m r) F) :
    (∫ x, F.val x * observable (simX D H (fineTick m) e) i j (timeX u m)
      (Finset.Ico r (s+1)) x ∂gaussian N) =
    pathAvg D H (fineTick m) e (timeX u m r) F
      (orderedX D H i j u (rawKernel D m) r s) := by
  induction l using Nat.decreasingInduction generalizing F with
  | self =>
    rw [orderedSame,pathAvg]
    apply integral_congr_ae
    filter_upwards with x
    rw [peelObs _ _ _ _ s _ le_rfl,Finset.Ico_self,simMark,obsVal]
    simp [observable,constTest]
  | of_succ r l ih =>
    let v := obsOp D H (i r) (j r) (constTest _)
    let f := sampleX D H (fineTick m) e (timeX u m r) F v
    have b : AdaptedX D H (fineTick m) e (timeX u m r) f :=
      markPast D H _ e a _ _ _ le_rfl
    have z := ih f (markPast D H _ e a _ _ _ (timeMono u m (Nat.le_succ r)))
    refine Eq.trans ?_ (z.trans ?_)
    · apply integral_congr_ae
      filter_upwards with x
      rw [peelObs _ _ _ _ _ _ (Nat.le_of_succ_le l)]
      unfold f v
      rw [markValue,mul_assoc]
    · have t := (timeMono u m l).trans c
      rw [timeNext] at t
      rw [timeNext,takeSteps D H _ _ b _ _ t,orderedStep D H i j u _ l,pathAvg,pathAvg]
      apply integral_congr_ae
      filter_upwards with x
      unfold f v
      rw [markValue,simMark,obsVal,mul_assoc]
      rfl

theorem simMoment {r s : ℕ} (l : r ≤ s) (c : timeX u m s ≤ L) :
    moments (simX D H (fineTick m) e) i j (timeX u m) r s =
      ((rawX D (fineTick m)^timeX u m r) (orderedX D H i j u (rawKernel D m) r s)).val 0 := by
  rw [← fromStart D H _ e _ _ ((timeMono u m l).trans c),
    ← pathMoment D H e m i j u l c _ (fun _ _ _ _ => rfl)]
  simp [moments,constTest]

end Marked
end
end

/-! Arrays -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def countX (n m : ℕ) := horizon m * (n+1) - 1

def arrayX (n m : ℕ) : Fin (horizon m) × SiteX n ≃ SiteX (countX n m) :=
  Fintype.equivOfCardEq (by
    have p : 1 ≤ horizon m * (n+1) := by
      show 0 < horizon m * (n+1)
      unfold horizon burnX
      positivity
    simp only [Fintype.card_prod,Fintype.card_fin,SiteX,countX,Nat.sub_add_cancel p])

variable (D : MeshData n) (H : FineX D)
def schemeX (m : ℕ) : Scheme n (countX n m) (horizon m) :=
  simX D H (fineTick m) (arrayX n m)

theorem stepZero : Tendsto (fun m => (schemeX D H m).d) atTop (𝓝 0) := by
  have c : Continuous dropX := by unfold dropX decayX; fun_prop
  have e : dropX 0 = 0 := by simp [dropX,decayX]
  have h := (c.tendsto 0).comp fineTickLimit
  rw [e] at h
  exact h

def clipX (u : ℕ → ℝ) (m r : ℕ) := min (timeX u m r) (horizon m)

theorem clipMoment (i j : ℕ → SiteX n) (u : ℕ → ℝ) (m r s : ℕ)
    (c : timeX u m s ≤ horizon m) :
    moments (schemeX D H m) i j (clipX u m) r s =
    moments (schemeX D H m) i j (timeX u m) r s := by
  apply integral_congr_ae
  filter_upwards with x
  apply prod_congr rfl
  intro k h
  have l := (timeMono u m (Nat.le_of_lt_succ (Finset.mem_Ico.mp h).2)).trans c
  rw [observations,observations,clipX,min_eq_left l]

theorem schemeMoments (i j : ℕ → SiteX n) (u : ℕ → ℝ) (p : ∀ k, 0 < u k) (r s : ℕ) :
    letI := lawX_prob D
    let F := stationaryX D H
    Tendsto (fun m => moments (schemeX D H m) i j (clipX u m) r s) atTop
      (𝓝 (timedBlock (posterior (sampledStation F)) F.U
        (fun k => obsOp D H (i k) (j k)) u r s)) := by
  intro F
  by_cases l : r ≤ s
  · apply (chronologicalX D H i j u p l).congr'
    filter_upwards [timeFits u p s] with m w
    rw [clipMoment D H i j u m r s w]
    exact (simMoment D H (arrayX n m) m i j u l w).symm
  rw [timedBlock,if_neg l]
  apply tendsto_const_nhds.congr'
  filter_upwards with m
  have := gaussian_prob (countX n m)
  simp [moments,observable,Finset.Ico_eq_empty_of_le (show s+1 ≤ r by omega)]

theorem signedPosterior (i j : ℕ → SiteX n) {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    letI := lawX_prob D
    let c := posterior (sampledStation (stationaryX D H))
    |signed c (fun r => obsOp D H (i r) (j r)) q| ≤ min 1 (cutCost (schemeX D H 0) i j k q) := by
  exact posterior_cut (schemeX D H) i j (stationaryX D H) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (stepZero D H) H.fine H.hi hk h
    (fun u p => ⟨clipX u,fun _ _ => min_le_right _ _,schemeMoments D H i j u p⟩)

end Marked
end
end

/-! JointTarget -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem sameFamily : ∀ {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Marked.Field n}
    (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ) (sk : Spectral K),
    Integrable K → eu Γ δ * bu K δ < 1 →
    letI := posterior_probability a d h sk x
    ∃ F : Family (noiseLaw Γ δ h K x), Marked.remainder a d m h F = 0 ∧
      ∃ (U R : ℕ → ℕ) (P : ∀ a, Scheme n (U a) (R a)),
        (∀ a, (P a).x = x ∧ (P a).K = K ∧ (P a).Γ = Γ ∧
          (P a).δ = δ ∧ (P a).h = h) ∧
        Tendsto (fun a => (P a).d) atTop (𝓝 0) ∧
        ∀ i j : ℕ → Fin (n+1), ∀ u : ℕ → ℝ, (∀ l, 0 < u l) →
        ∃ t : ℕ → ℕ → ℕ, (∀ a l, t a l ≤ R a) ∧
          ∀ r s, Tendsto (fun a => moments (P a) i j (t a) r s) atTop
            (𝓝 (timedBlock (posterior (sampledStation F)) F.U
              (fun v => op (root x δ K) a d m h (i v) (j v)) u r s)) := by
  intro n Γ δ K x a d m h sk hi fine
  let D : MeshData n := ⟨Γ,δ,h,K,x,a,d,sk⟩
  let H : FineX D := ⟨m,hi,fine⟩
  refine ⟨stationaryX D H,zeroResidual D H,countX n,horizon,schemeX D H,?_,stepZero D H,?_⟩
  · exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact fun i j u p => ⟨clipX u,fun _ _ => min_le_right _ _,schemeMoments D H i j u p⟩

end Marked
end
end

#print Marked.StableX
#check Marked.keepsPower
#print axioms Marked.keepsPower
#check Marked.slotStable
#print axioms Marked.slotStable
#check Marked.obsVal
#print axioms Marked.obsVal
#check Marked.obsLip
#print axioms Marked.obsLip
#check Marked.stableUnit
#print axioms Marked.stableUnit
#check Marked.obsStable
#print axioms Marked.obsStable
#check Marked.orderedSame
#print axioms Marked.orderedSame
#check Marked.orderedStep
#print axioms Marked.orderedStep
#check Marked.orderedStable
#print axioms Marked.orderedStable
#check Marked.timeNext
#print axioms Marked.timeNext
#check Marked.timeMono
#print axioms Marked.timeMono
#check Marked.timeFits
#print axioms Marked.timeFits
#check Marked.prefixMove
#print axioms Marked.prefixMove
#check Marked.chronologicalX
#print axioms Marked.chronologicalX
#check Marked.atRow
#print axioms Marked.atRow
#check Marked.exchangeTwice
#print axioms Marked.exchangeTwice
#check Marked.exchangeVolume
#print axioms Marked.exchangeVolume
#check Marked.exchangeWhite
#print axioms Marked.exchangeWhite
#check Marked.mixedEval
#print axioms Marked.mixedEval
#check Marked.swapDraw
#print axioms Marked.swapDraw
#check Marked.pastDraw
#print axioms Marked.pastDraw
#check Marked.newDraw
#print axioms Marked.newDraw
#check Marked.whiteSucc
#print axioms Marked.whiteSucc
#check Marked.whiteMeasX
#print axioms Marked.whiteMeasX
#check Marked.physical
#print axioms Marked.physical
#check Marked.simMark
#print axioms Marked.simMark
#check Marked.stablePast
#print axioms Marked.stablePast
#check Marked.takeStep
#print axioms Marked.takeStep
#check Marked.takeSteps
#print axioms Marked.takeSteps
#check Marked.fromStart
#print axioms Marked.fromStart
#check Marked.markPast
#print axioms Marked.markPast
#check Marked.markValue
#print axioms Marked.markValue
#check Marked.peelObs
#print axioms Marked.peelObs
#check Marked.pathMoment
#print axioms Marked.pathMoment
#check Marked.simMoment
#print axioms Marked.simMoment
#check Marked.stepZero
#print axioms Marked.stepZero
#check Marked.clipMoment
#print axioms Marked.clipMoment
#check Marked.schemeMoments
#print axioms Marked.schemeMoments
#check Marked.signedPosterior
#print axioms Marked.signedPosterior
#check Marked.sameFamily
#print axioms Marked.sameFamily
