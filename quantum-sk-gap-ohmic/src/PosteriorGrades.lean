module
public import PosteriorParcel


/-! RelaySum -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixLimit (M : ℕ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) :=
  ∀ i j, HasSum (fun m => M m i j) (C i j)

variable {M : ℕ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
omit [DecidableEq ι] in
theorem relayLeft (A : Matrix ι ι ℝ) (h : matrixLimit M C) :
    matrixLimit (fun m => A * M m) (A * C) := by
  intro i j
  simp only [mul_apply]
  exact hasSum_sum (f:=fun k m => A i k * M m k j) fun k _ => (h k j).mul_left _

omit [DecidableEq ι] in
theorem relayRight (A : Matrix ι ι ℝ) (h : matrixLimit M C) :
    matrixLimit (fun m => M m * A) (C * A) := by
  intro i j
  simp only [mul_apply]
  exact hasSum_sum (f:=fun k m => M m i k * A k j) fun k _ => (h i k).mul_right _

variable {N L : ℕ} (p : Scheme n N L)
theorem fullRelay (hi : Integrable p.K) (f : ratioX p < 1) (q r s : ℕ) (i j : SiteX n) :
    HasSum (fun m : ℕ => ((m:ℝ)+1)*relayed p r (q-s) m i j) (shortened p q r s i j) := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh f
  have h : matrixLimit (noiseTerm p.E p.B) (noiseX p) :=
    fun u v => (noise_series (free_positive p) (bath_positive p) m u v).hasSum
  have a := relayRight (suffixX p (q-s))
    (relayLeft (prefixX p r) (relayRight (slowX p) (relayLeft (slowX p) h))) i j
  simpa only [noiseTerm,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    relayed,shortened,rerouteX] using a

def passage (g : Grid) (h : Sizes p.Γ p.K) (q r s m : ℕ) (x : ℝ) :=
  (portHom p.δ (noiseBag g h (s-r-1) (r+(q-s)+m))).μ {x}

theorem passOrder (g : Grid) (h : Sizes p.Γ p.K) (f : ratioX p < 1)
    (q k r s : ℕ) (hr : r < k) (hs : k ≤ s) (ht : s ≤ q) (a b : SiteX n) :
    ENNReal.ofReal (net q a b (fun i j => bypassX p i j q k r s)) ≤
      ∑' m : ℕ, ENNReal.ofReal (4*((m:ℝ)+1)) * passage p g h q r s m (p.x b-p.x a) := by
  let c := slowTotal p * ratioX p ^ (s-r-1)
  have u : 0 ≤ ratioX p := mul_nonneg (by unfold unitTotal eu; have := p.b; have := p.a; positivity)
    (add_nonneg (integral_nonneg h.p.nn) (mul_nonneg p.b.le (h.p.nn _)))
  have v : 0 ≤ c := mul_nonneg (slowPos p) (pow_nonneg u _)
  have w := (fullRelay p h.p.int f q r s a b).mul_left (4*c)
  have j (m : ℕ) := coverRelay p g h r (q-s) m
  apply (ENNReal.ofReal_le_ofReal (savedPair p h.p.int f q k r s hr hs ht a b)).trans
  rw [← w.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun m =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) ((j m).pos a b))) w.summable]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [passage,noisePort g h p.b,Measure.smul_apply,smul_eq_mul]
  change _ ≤ _ * (ENNReal.ofReal c * _)
  rw [show 4*c*(((m:ℝ)+1)*relayed p r (q-s) m a b) =
    4*((m:ℝ)+1)*(c*relayed p r (q-s) m a b) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul v]
  exact mul_le_mul_right (mul_le_mul_right (coverAtom p (j m) a b) _) _

end Marked
end
end

/-! Grades -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)

def quotaX (q : ℕ) : ℝ := 1024*((q:ℝ)+1)^7
def countX4 (l m : ℕ) : ℝ := (2*((l:ℝ)+1)^2) * (4*((m:ℝ)+1))

def freeStage (q : ℕ) : Route := scaleRoute ((q:ℝ)+1) (chainBag g h q).route

def crossings (l m : ℕ) : Route :=
  poolX (Finset.Ico 1 (l+1)) (fun k =>
    poolX (range k) (fun r => poolX (Finset.Ico k (l+1)) (fun s =>
      (noiseBag g h (s-r-1) (r+(l-s)+m)).route)))

def bathStage (l m : ℕ) : Route := scaleRoute (countX4 l m) (crossings g h l m)
def bathAll (q : ℕ) : Route := poolX (range (q+1)) (fun m => bathStage g h (q+1-m) m)
def rawStage (q : ℕ) := addRoute (freeStage g h q) (bathAll g h q)
def gradeX (q : ℕ) := scaleRoute (1/quotaX q) (rawStage g h q)

theorem quotaPos (q : ℕ) : 0 < quotaX q := by unfold quotaX; positivity
theorem countPos (l m : ℕ) : 0 ≤ countX4 l m := by unfold countX4; positivity

theorem rawOK (q : ℕ) : RouteOK g (rawStage g h q) :=
  addOK (tiltOK _ (chainBag g h q).ok)
    (poolOK (fun _ _ => tiltOK _ (poolOK fun _ _ => poolOK fun _ _ => poolOK fun _ _ =>
      (noiseBag g h _ _).ok)))

theorem gradeOK (q : ℕ) : RouteOK g (gradeX g h q) := tiltOK _ (rawOK g h q)

theorem reachCross (l m : ℕ) (d : ℝ) (x : Set ℝ) :
    reachX (crossings g h l m) d x ≤
      ENNReal.ofReal ((l:ℝ)*((l:ℝ)+1)^2) * (reachHom d (fullBag g h (l-1+m))).μ x := by
  let w := (reachHom d (fullBag g h (l-1+m))).μ x
  have z (k r s : ℕ) (e : r < k) (f : k ≤ s) (o : s ≤ l) :
      reachX (noiseBag g h (s-r-1) (r+(l-s)+m)).route d x = w := by
    change (reachHom d _).μ x = _
    rw [noiseReach,show s-r-1+(r+(l-s)+m) = l-1+m by omega]
  unfold crossings reachX
  simp only [poolValue measurable_snd,Measure.finsetSum_apply]
  calc
    _ ≤ ∑ k ∈ Finset.Ico 1 (l+1), ∑ _r ∈ range k, ∑ _s ∈ Finset.Ico k (l+1), w := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro r er
      apply sum_le_sum
      intro s es
      exact (z k r s (mem_range.mp er) (Finset.mem_Ico.mp es).1
        (Nat.le_of_lt_succ (Finset.mem_Ico.mp es).2)).le
    _ ≤ ∑ _k ∈ Finset.Ico 1 (l+1), ∑ _r ∈ range (l+1), ∑ _s ∈ range (l+1), w := by
      apply sum_le_sum
      intro k ek
      apply le_trans _ (sum_le_sum_of_subset (f:=fun _ => ∑ _ ∈ range (l+1), w)
        (range_mono (Finset.mem_Ico.mp ek).2.le))
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset fun s e => mem_range.mpr (Finset.mem_Ico.mp e).2
    _ = _ := by
      simp only [sum_const,card_range,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one,
        Nat.cast_add,Nat.cast_one,pow_two]
      simp only [w,mul_assoc]

end Marked
end
end

/-! Accounts -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
theorem reachBath (l m : ℕ) (d : ℝ) (x : Set ℝ) :
    reachX (bathStage g h l m) d x ≤
      ENNReal.ofReal (markedCost l m) * (reachHom d (fullBag g h (l-1+m))).μ x := by
  rw [reachX,bathStage,scaleRoute,Measure.map_smul _ measurable_snd.aemeasurable,Measure.smul_apply,smul_eq_mul]
  apply (mul_le_mul_right (reachCross g h l m d x) _).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul (countPos _ _)]
  exact le_of_eq (congrArg (fun v => ENNReal.ofReal v * _) (show countX4 l m *
    ((l:ℝ)*((l:ℝ)+1)^2) = markedCost l m by unfold markedCost countX4; ring))

theorem reachGroup (q : ℕ) (d : ℝ) (x : Set ℝ) :
    reachX (bathAll g h q) d x ≤
      ENNReal.ofReal (quotaX q) * (reachHom d (fullBag g h q)).μ x := by
  rw [reachX,bathAll,poolValue measurable_snd,Measure.finsetSum_apply]
  have p (m) (_ : m ∈ range (q+1)) : 0 ≤ markedCost (q+1-m) m := by unfold markedCost; positivity
  have u : ∑ m ∈ range (q+1), markedCost (q+1-m) m ≤ quotaX q :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (q:ℝ)+1)).trans (choice_count q)
  apply le_trans _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal u) _)
  rw [ENNReal.ofReal_sum_of_nonneg p,Finset.sum_mul]
  apply sum_le_sum
  intro m e
  have v := mem_range.mp e
  have c := reachBath g h (q+1-m) m d x
  rwa [show q+1-m-1+m = q by omega] at c

def meshWalk (Γ : ℝ) (K : ℝ → ℝ) (d : ℝ) :=
  walk (extent (free (2*Γ)) d) (extent K d) (extent (free Γ) d)

theorem reachGrade (q : ℕ) (d : ℝ) :
    reachX (gradeX g h q) d ≤ meshWalk Γ K d q := by
  apply Measure.le_iff.mpr
  intro x hx
  have u : (q:ℝ)+1 ≤ quotaX q := by
    refine le_trans ?_ (choice_count q)
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold markedCost; positivity)
  have p := quotaPos q
  have v : reachX (freeStage g h q) d x ≤
      ENNReal.ofReal (quotaX q) * (reachHom d (chainBag g h q)).μ x := by
    rw [reachX,freeStage,scaleRoute,Measure.map_smul _ measurable_snd.aemeasurable,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal u) _
  have w := add_le_add v (reachGroup g h q d x)
  rw [← mul_add,← Measure.add_apply (μ₁:=(reachHom d (chainBag g h q)).μ),uniformWalk] at w
  rw [reachX,gradeX,scaleRoute,Measure.map_smul _ measurable_snd.aemeasurable,Measure.smul_apply,smul_eq_mul,rawStage,addRoute,
    Measure.map_add _ _ measurable_snd,Measure.add_apply]
  apply (mul_le_mul_right w (ENNReal.ofReal (1/quotaX q))).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ p.ne',
    ENNReal.ofReal_one,one_mul]
  exact le_rfl

theorem reachLine (q : ℕ) : reachX (gradeX g h q) 0 ≤ paths Γ K q := by
  simpa [meshWalk,paths,extent,meshMu,lengths] using reachGrade g h q 0

end Marked
end
end

/-! Fares -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (h : Sizes Γ K)
def ticketMap (q : ℕ) (z : Track) : Record := (z.1,z.1/span q,z.2)
def records (d : ℝ) (q : ℕ) := (gradeX g h q d).map (ticketMap q)
def paid (d : ℝ) (q : ℕ) := charge Γ K q (records g h d q)
def paidSum (d : ℝ) := Measure.sum (paid g h d)

def rebate (Γ : ℝ) (K : ℝ → ℝ) (t : ℝ) := free Γ t + K t
def residualCost (Γ : ℝ) (K : ℝ → ℝ) (q : ℕ) (x : ℝ) := ENNReal.ofReal (rebate Γ K (x/span q))

theorem spanPos (q : ℕ) : 0 < span q := by unfold span; positivity
theorem mapCont (q) : Continuous (ticketMap q) := by unfold ticketMap; fun_prop

theorem ticketLoc (d : ℝ) (q : ℕ) : ∀ᵐ z ∂records g h d q, localize q z := by
  rw [records,ae_map_iff (mapCont q).measurable.aemeasurable (by
    unfold localize; simp only [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_) <;> apply measurableSet_le <;> fun_prop)]
  filter_upwards [(gradeOK g h q).loc d] with z hz
  have p := spanPos q
  have a : 1 ≤ span q := by unfold span; linarith [Nat.cast_nonneg (α:=ℝ) q]
  refine ⟨?_,hz,?_⟩
  · change |z.1| ≤ span q * |z.1 / span q|
    rw [abs_div,abs_of_pos p,mul_div_cancel₀ _ p.ne']
  · change |z.1 / span q| ≤ z.2
    rw [abs_div,abs_of_pos p]
    exact (div_le_self (abs_nonneg _) a).trans hz

theorem ticketLength (q : ℕ) :
    (records g h 0 q).map (fun z => z.2.2) ≤ paths Γ K q := by
  rw [records,Measure.map_map (by fun_prop) (mapCont q).measurable]
  exact reachLine g h q

theorem specContinuous (sk : Spectral K) : Continuous K := by
  obtain ⟨μ,i,p,e⟩ := sk
  rw [e]
  by_cases z : μ = 0
  · rw [z,show line 0 = fun _ => 0 by ext; simp [line]]; exact continuous_const
  exact continuous_line (show Inelastic μ from ⟨p,z⟩)

include h in
theorem rebateNN (x : ℝ) : 0 ≤ rebate Γ K x := add_nonneg (Real.exp_pos _).le (h.p.nn _)

include h in
theorem feeLess (q t : ℕ) (l : q ≤ t+1) (x : ℝ) :
    ENNReal.ofReal (rebate Γ K (keptX q x)) ≤ residualCost Γ K t x := by
  have w : 0 < widthX q := by unfold widthX; positivity
  have v : widthX q ≤ span t := by
    unfold widthX span
    linarith [show (q:ℝ) ≤ t+1 by exact_mod_cast l,Nat.cast_nonneg (α:=ℝ) t]
  have u : |x / span t| ≤ |keptX q x| := by
    rw [keptX,abs_div,abs_div,abs_of_pos (spanPos _),abs_of_pos w]
    exact div_le_div_of_nonneg_left (abs_nonneg _) w v
  exact ENNReal.ofReal_le_ofReal (add_le_add ((free_profile h.a).dec u) (h.p.dec u))

theorem paidAtom (sk : Spectral K) (d : ℝ) (q : ℕ) (x : ℝ) :
    paid g h d q {x} = residualCost Γ K q x * centreX (rawStage g h q) d {x} := by
  have m : Measurable (fun z => ENNReal.ofReal (fee Γ K q z)) := by
    have := specContinuous sk
    unfold fee free
    fun_prop
  have j : MeasurableSet ((Prod.fst : Record → ℝ) ⁻¹' {x}) := (measurableSet_singleton x).preimage measurable_fst
  have a : MeasurableSet ((Prod.fst : Track → ℝ) ⁻¹' {x}) := (measurableSet_singleton x).preimage measurable_fst
  rw [paid,charge,Measure.map_apply measurable_fst (measurableSet_singleton _),withDensity_apply _ j,
    records,setLIntegral_map j m (mapCont q).measurable]
  change (∫⁻ z in Prod.fst ⁻¹' {x}, ENNReal.ofReal (fee Γ K q (ticketMap q z))
    ∂gradeX g h q d) = _
  have b := quotaPos q
  rw [setLIntegral_congr_fun a (g:=fun _ => ENNReal.ofReal (quotaX q * rebate Γ K (x/span q)))
    (by intro z (e : z.1 = x); rw [← e]; rfl), setLIntegral_const,gradeX,scaleRoute,Measure.smul_apply,
    smul_eq_mul,centreX,Measure.map_apply measurable_fst (measurableSet_singleton _),
    ← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg b.le (rebateNN h _)),
    mul_comm (quotaX q),mul_assoc, mul_one_div_cancel b.ne',mul_one]
  rfl

end Marked
end
end

/-! Diag -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem swapFinite {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' m, f i m = ∑' m, ∑ i ∈ s, f i m := by
  exact (hasSum_sum (f:=f) (s:=s) fun i _ => ENNReal.summable.hasSum).tsum_eq.symm

theorem collectX (f : ℕ → ℕ → ℝ≥0∞) (e : ∀ m, f 0 m = 0) :
    (∑' l, ∑' m, f l m) ≤ ∑' t : ℕ, ∑ m ∈ range (t+1), f (t+1-m) m := by
  let w := fun m l t : ℕ => if 0 < l ∧ t+1 = l+m then f l m else 0
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' m, ∑' l, ∑' t, w m l t := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply ENNReal.tsum_le_tsum
      intro l
      by_cases z : l = 0
      · simp [z,e]
      exact le_trans (le_of_eq (show f l m = w m l (l+m-1) by unfold w; rw [if_pos (by omega)]))
        (ENNReal.le_tsum _)
    _ = ∑' m, ∑' t, ∑' l, w m l t := tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro t
      rw [tsum_eq_sum (s:=range (t+1))]
      · apply sum_congr rfl
        intro m hm
        have := mem_range.mp hm
        rw [tsum_eq_single (t+1-m)]
        · unfold w; rw [if_pos (by omega)]
        · intro l ne
          unfold w; rw [if_neg (by omega)]
      · intro m hm
        rw [Finset.mem_range] at hm
        have z (l) : w m l t = 0 := by unfold w; rw [if_neg (by omega)]
        simp [z]

variable {ι : Type} [Fintype ι]
theorem netNN {f : Toll ι} (q : ℕ) (a b : ι) (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ net q a b f := by
  have e := netMul q a b 0 (fun _ _ => 1)
  simp only [mul_zero] at e
  exact e.ge.trans (netEndpoints fun i j _ _ => h i j)

theorem netLeft (q : ℕ) (a b : ι) (v : ℝ) (f : Toll ι) :
    net q a b (fun i j => v * f i j) = v * net q a b f := by
  simp only [mul_comm v,netMul]

end Marked
end
end

/-! Major -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable (g : Grid) (h : Sizes p.Γ p.K) (q : ℕ) (a b : SiteX n)
def freePeak := net q a b (fun i j => ∑ r ∈ range (q+1), shortFreeX p i j q r)
def bathPeak := net q a b (fun i j => ∑ k ∈ Finset.Ico 1 (q+1), cutsX p i j q k)

theorem smallPeakNN : 0 ≤ freePeak p q a b :=
  netNN _ _ _ fun _ _ => sum_nonneg fun _ _ => shortNN _ _ _ _ _
theorem largePeakNN : 0 ≤ bathPeak p q a b :=
  netNN _ _ _ fun _ _ => sum_nonneg fun _ _ => cutsNN _ _ _ _ _

theorem freePeakBound :
    ENNReal.ofReal (freePeak p q a b) ≤ centreX (freeStage g h q) p.δ {p.x b-p.x a} := by
  rw [freePeak,netSum _ _ _ _ (fun r i j => shortFreeX p i j q r),
    ENNReal.ofReal_sum_of_nonneg (fun r _ => netNN _ _ _ (fun i j => shortNN p i j q r))]
  have z (r : ℕ) (l : r ∈ range (q+1)) :
      ENNReal.ofReal (net q a b fun i j => shortFreeX p i j q r) ≤
        (portHom p.δ (chainBag g h q)).μ {p.x b-p.x a} := by
    have v := Nat.le_of_lt_succ (mem_range.mp l)
    rw [extractFree p a b q r v]
    have o := coverPlain p g h r (q-r)
    rw [Nat.add_sub_of_le v] at o
    exact coverAtom p o a b
  apply (sum_le_sum z).trans
  rw [centreX,freeStage,scaleRoute,Measure.map_smul _ measurable_fst.aemeasurable,Measure.smul_apply,smul_eq_mul,
    sum_const,card_range,nsmul_eq_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one,Nat.cast_add,Nat.cast_one]
  exact le_rfl

theorem crossValue (m : ℕ) (x : ℝ) :
    centreX (crossings g h q m) p.δ {x} =
      ∑ k ∈ Finset.Ico 1 (q+1), ∑ r ∈ range k, ∑ s ∈ Finset.Ico k (q+1),
        passage p g h q r s m x := by
  unfold centreX crossings
  simp only [poolValue measurable_fst,Measure.finsetSum_apply]
  rfl

theorem bathPeakBound (f : ratioX p < 1) :
    ENNReal.ofReal (bathPeak p q a b) ≤
      ∑' m, centreX (bathStage g h q m) p.δ {p.x b-p.x a} := by
  rw [bathPeak,netSum _ _ _ _ (fun k i j => cutsX p i j q k),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => netNN _ _ _ (fun i j => cutsNN p i j q k))]
  have e (m : ℕ) : centreX (bathStage g h q m) p.δ {p.x b-p.x a} =
      ∑ k ∈ Finset.Ico 1 (q+1), ENNReal.ofReal (2*((q:ℝ)+1)^2) *
        (∑ r ∈ range k, ∑ s ∈ Finset.Ico k (q+1),
          ENNReal.ofReal (4*((m:ℝ)+1)) * passage p g h q r s m (p.x b-p.x a)) := by
    rw [bathStage,centreX,scaleRoute,Measure.map_smul _ measurable_fst.aemeasurable,Measure.smul_apply,smul_eq_mul,
      countX4,ENNReal.ofReal_mul (by positivity),mul_assoc]
    change _ * (_ * centreX _ _ _) = _
    rw [crossValue]
    simp only [Finset.mul_sum]
  simp_rw [e]
  rw [← swapFinite]
  apply sum_le_sum
  intro k hk
  have h0 (r s) := netNN (f:=fun i j => bypassX p i j q k r s) q a b
    (fun i j => bypassNN p i j q k r s)
  unfold cutsX straddle
  rw [netLeft,ENNReal.ofReal_mul (by positivity),ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  rw [netSum _ _ _ _ (fun r i j => ∑ s ∈ Finset.Ico k (q+1), bypassX p i j q k r s),
    ENNReal.ofReal_sum_of_nonneg (fun r _ => netNN _ _ _ (fun i j =>
      sum_nonneg fun s _ => bypassNN p i j q k r s)), ← swapFinite]
  apply sum_le_sum
  intro r hr
  rw [netSum _ _ _ _ (fun s i j => bypassX p i j q k r s),
    ENNReal.ofReal_sum_of_nonneg (fun s _ => h0 r s), ← swapFinite]
  exact sum_le_sum fun s hs => passOrder p g h f q k r s (mem_range.mp hr)
    (Finset.mem_Ico.mp hs).1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hs).2) a b

end Marked
end
end

/-! PaidDom -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable (g : Grid) (h : Sizes p.Γ p.K)

theorem splitMajor (f : ratioX p < 1) (q : ℕ) (a b : SiteX n) :
    let x := p.x b - p.x a
    let w := ENNReal.ofReal (rebate p.Γ p.K (keptX q x))
    ENNReal.ofReal (majorX p q a b) ≤
      w * centreX (freeStage g h q) p.δ {x} +
        ∑' m, w * centreX (bathStage g h q m) p.δ {x} := by
  intro x w
  have z : majorX p q a b =
      rebate p.Γ p.K (keptX q x) * (freePeak p q a b + bathPeak p q a b) := by
    rw [majorX,mul_comm]
    unfold allLoads
    rw [netAdd]
    rfl
  rw [z,ENNReal.ofReal_mul (rebateNN h _),
    ENNReal.ofReal_add (smallPeakNN p q a b) (largePeakNN p q a b),mul_add,ENNReal.tsum_mul_left]
  exact add_le_add (mul_le_mul_right (freePeakBound p g h q a b) _)
    (mul_le_mul_right (bathPeakBound p g h q a b f) _)

theorem paidGroup (f : ratioX p < 1) (a b : SiteX n) :
    (∑' q, ENNReal.ofReal (majorX p q a b)) ≤ paidSum g h p.δ {p.x b-p.x a} := by
  let x := p.x b - p.x a
  let w := fun q => ENNReal.ofReal (rebate p.Γ p.K (keptX q x))
  let V := fun q m => w q * centreX (bathStage g h q m) p.δ {x}
  have z : ∀ m, V 0 m = 0 := by
    intro m
    simp [V,centreX,bathStage,scaleRoute,crossings,poolX]
  have o (t) : paid g h p.δ t {x} =
      residualCost p.Γ p.K t x * centreX (freeStage g h t) p.δ {x} +
      ∑ m ∈ range (t+1), residualCost p.Γ p.K t x *
        centreX (bathStage g h (t+1-m) m) p.δ {x} := by
    rw [paidAtom g h p.sk,rawStage,centreX,addRoute,Measure.map_add _ _ measurable_fst,
      Measure.add_apply,mul_add,bathAll,poolValue measurable_fst,Measure.finsetSum_apply,Finset.mul_sum]
    rfl
  apply (ENNReal.tsum_le_tsum fun q => splitMajor p g h f q a b).trans
  change (∑' q, (w q * centreX (freeStage g h q) p.δ {x} + ∑' m, V q m)) ≤ paidSum g h p.δ {x}
  rw [ENNReal.tsum_add,paidSum,Measure.sum_apply _ (measurableSet_singleton _)]
  apply le_trans (add_le_add le_rfl (collectX V z))
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro t
  rw [o]
  exact add_le_add (mul_le_mul_left (feeLess h t t (by omega) x) _)
    (sum_le_sum fun m _ => mul_le_mul_left (feeLess h (t+1-m) t (by omega) x) _)

theorem paidCover [IsFiniteMeasure (paidSum g h p.δ)] (f : ratioX p < 1) (a : SiteX n) :
    Measure.sum (fun q => atoms (fun j => p.x j-p.x a) (majorX p q a)) ≤ paidSum g h p.δ := by
  let u := fun j => p.x j-p.x a
  have t (j) := paidGroup p g h f a j
  apply Measure.le_iff.mpr
  intro S m
  rw [Measure.sum_apply _ m]
  simp only [atoms,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  rw [← swapFinite]
  simp_rw [ENNReal.tsum_mul_right]
  have z : atoms u (fun j => ((paidSum g h p.δ) {u j}).toReal) ≤ paidSum g h p.δ :=
    atomic_order (fun _ _ e => regular_inj p.b p.mesh (sub_left_inj.mp e))
      (fun _ => ENNReal.ofReal_toReal_le)
  have w := z S
  simp only [atoms,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul] at w
  apply le_trans _ w
  apply sum_le_sum
  intro j _
  apply mul_le_mul_left
  have v := t j
  rw [ENNReal.ofReal_toReal]
  · exact v
  · exact (measure_lt_top _ _).ne

end Marked
end
end


#check Marked.relayLeft
#print axioms Marked.relayLeft
#check Marked.relayRight
#print axioms Marked.relayRight
#check Marked.fullRelay
#print axioms Marked.fullRelay
#check Marked.passOrder
#print axioms Marked.passOrder
#check Marked.quotaPos
#print axioms Marked.quotaPos
#check Marked.countPos
#print axioms Marked.countPos
#check Marked.rawOK
#print axioms Marked.rawOK
#check Marked.gradeOK
#print axioms Marked.gradeOK
#check Marked.reachCross
#print axioms Marked.reachCross
#check Marked.reachBath
#print axioms Marked.reachBath
#check Marked.reachGroup
#print axioms Marked.reachGroup
#check Marked.reachGrade
#print axioms Marked.reachGrade
#check Marked.reachLine
#print axioms Marked.reachLine
#check Marked.spanPos
#print axioms Marked.spanPos
#check Marked.mapCont
#print axioms Marked.mapCont
#check Marked.ticketLoc
#print axioms Marked.ticketLoc
#check Marked.ticketLength
#print axioms Marked.ticketLength
#check Marked.specContinuous
#print axioms Marked.specContinuous
#check Marked.rebateNN
#print axioms Marked.rebateNN
#check Marked.feeLess
#print axioms Marked.feeLess
#check Marked.paidAtom
#print axioms Marked.paidAtom
#check Marked.swapFinite
#print axioms Marked.swapFinite
#check Marked.collectX
#print axioms Marked.collectX
#check Marked.netNN
#print axioms Marked.netNN
#check Marked.netLeft
#print axioms Marked.netLeft
#check Marked.smallPeakNN
#print axioms Marked.smallPeakNN
#check Marked.largePeakNN
#print axioms Marked.largePeakNN
#check Marked.freePeakBound
#print axioms Marked.freePeakBound
#check Marked.crossValue
#print axioms Marked.crossValue
#check Marked.bathPeakBound
#print axioms Marked.bathPeakBound
#check Marked.splitMajor
#print axioms Marked.splitMajor
#check Marked.paidGroup
#print axioms Marked.paidGroup
#check Marked.paidCover
#print axioms Marked.paidCover
