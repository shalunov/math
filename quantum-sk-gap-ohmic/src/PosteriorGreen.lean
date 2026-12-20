module
public import PosteriorDerivative


/-! GradJet -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def jetX {v : TestX n} {w : ColX n} (a : TangentX v w) : Jet n where
  f := v.val
  grad := atX w
  C := max (testCapX v).choose (testSumCap w).choose
  pos := (testCapX v).choose_spec.1.le.trans (le_max_left _ _)
  meas := v.property.1
  dm i := (w i).property.1
  bound x := ((testCapX v).choose_spec.2 x).trans (le_max_left _ _)
  dbound x i := ((testSumCap w).choose_spec.2 x i).trans (le_max_right _ _)
  chain h := by
    have d := along a.diff h
    simp_rw [a.grad] at d
    exact d

structure JetLimitX (g : ℕ → Jet n) (G : Field n → Field n) : Prop where
  bdd : ∃ A : ℝ, 0 ≤ A ∧ ∀ m x i, |(g m).grad x i| ≤ A
  lim : ∀ {y : ℕ → Field n} {x : Field n}, Tendsto y atTop (𝓝 x) →
    ∀ i, Tendsto (fun m => (g m).grad (y m) i) atTop (𝓝 (G x i))

theorem jetLimitMeas {g : ℕ → Jet n} {G : Field n → Field n}
    (h : JetLimitX g G) (i : SiteX n) : Measurable (fun x => G x i) :=
  measurable_of_tendsto_metrizable (fun m => (g m).dm i) (tendsto_pi_nhds.mpr fun _ =>
    h.lim tendsto_const_nhds i)

theorem mulBoundX (A : Sq n) {B : ℝ} (_p : 0 ≤ B) {v : Field n} (b : ∀ i, |v i| ≤ B)
    (i : SiteX n) : |A.mulVec v i| ≤ (∑ j, |A i j|) * B := by
  change |∑ j, A i j * v j| ≤ _
  rw [Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _))

variable (D : MeshData n)
def seedX (H : FineX D) (i : SiteX n) := jetX (seedTangent D H i)
def poissonX (H : FineX D) (R : RunX D) (j : SiteX n) (m : ℕ) :=
  jetX (potentialTangent D H (R.h m) j (R.N m))
def fullGrad (H : FineX D) (j : SiteX n) (x : Field n) :=
  (WX D)ᵀ.mulVec (limitCol D H j x)

theorem poissonLimit (H : FineX D) (R : RunX D) (j : SiteX n) :
    JetLimitX (poissonX D H R j) (fullGrad D H j) := by
  let L := fun i => ∑ k, |(WX D)ᵀ i k|
  have u (i : SiteX n) : 0 ≤ L i := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨⟨(∑ i, L i) * opBoundX D,mul_nonneg (sum_nonneg fun i _ => u i) (opBoundNN D H),
    fun m x i => ?_⟩,?_⟩
  · simp only [poissonX,jetX,actAt]
    exact (mulBoundX _ (opBoundNN D H) (gradCap D H _ _ _ x) i).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => u k) (mem_univ i)) (opBoundNN D H))
  · intro y x l i
    simp only [poissonX,jetX,actAt,fullGrad,mulVec,dotProduct]
    exact tendsto_finsetSum _ fun k _ => (columnLimits D H R j k l).1.const_mul _

end Marked
end
end

/-! PriceLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
def energyPair (f : Jet n) (G : Field n → Field n) (x : Field n) := f.grad x ⬝ᵥ G x
def angleX (h : ℝ) := arcsin (decayX h)

theorem priceMean (f g : Jet n) {h : ℝ} (a : 0 < h) :
    ∃ r ∈ Set.Ioo (angleX h) (π/2),
      (interpolate f g (π/2) - interpolate f g (angleX h)) / dropX h =
        ∫ z, paired f g z.1 (mix r z) ∂pairLaw n := by
  have p := dropPos a
  have l : angleX h < π/2 := by
    unfold angleX
    exact arcsin_lt_pi_div_two.mpr (sub_pos.mp p)
  have m : Continuous (interpolate f g) :=
    continuous_iff_continuousAt.mpr fun r => (price f g r).continuousAt
  obtain ⟨r,b,u⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (interpolate f g)
    (fun r => cos r * ∫ z, paired f g z.1 (mix r z) ∂pairLaw n) l m.continuousOn
    (fun r _ => price f g r) sin cos continuous_sin.continuousOn (fun r _ => hasDerivAt_sin r)
  have c := decayRange h
  have s : sin (angleX h) = decayX h :=
    sin_arcsin (by linarith [c.1]) c.2
  have k : 0 < cos r := cos_pos_of_mem_Ioo
    ⟨lt_of_le_of_lt (neg_pi_div_two_le_arcsin (decayX h)) b.1,b.2⟩
  rw [sin_pi_div_two,s] at u
  refine ⟨r,b,?_⟩
  rw [div_eq_iff p.ne']
  apply mul_right_cancel₀ k.ne'
  unfold dropX
  rw [← u]
  ring

theorem angleLimit {d : ℕ → ℝ} (l : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m => angleX (d m)) atTop (𝓝 (π/2)) := by
  have h : Continuous angleX := by unfold angleX decayX; fun_prop
  have g := h.continuousAt.tendsto.comp l
  simpa [angleX,decayX,Function.comp_def] using g

theorem priceLimit (f : Jet n) {g : ℕ → Jet n} {G : Field n → Field n}
    (k : JetLimitX g G) {d : ℕ → ℝ} (p : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m => (interpolate f (g m) (π/2) - interpolate f (g m) (angleX (d m))) /
       dropX (d m)) atTop (𝓝 (∫ z, energyPair f G z ∂gaussian n)) := by
  have := pair_prob n
  choose r h e using fun m => priceMean f (g m) (p m)
  have v := tendsto_of_tendsto_of_tendsto_of_le_of_le (angleLimit l)
    (tendsto_const_nhds (x:=π/2)) (f:=r) (fun m => (h m).1.le) (fun m => (h m).2.le)
  have zt (z : Pair n) : Tendsto (fun m => mix (r m) z) atTop (𝓝 z.1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [mix,Function.comp_def] using (((continuous_sin.tendsto _).comp v).mul_const
      (z.1 i)).add (((continuous_cos.tendsto _).comp v).mul_const (z.2 i))
  obtain ⟨B,_,b⟩ := k.bdd
  simp_rw [e]
  rw [gaussian_eval,← first_white]
  apply tendsto_integral_of_dominated_convergence (μ:=pairLaw n)
    (F:=fun m z => paired f (g m) z.1 (mix (r m) z))
    (f:=fun z => energyPair f G z.1) (fun _ => ∑ _i : SiteX n, f.C*B)
  · intro m
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((f.dm i).comp measurable_fst).mul (((g m).dm i).comp (mix_meas _))
  · exact integrable_const _
  · intro m
    filter_upwards with z
    rw [Real.norm_eq_abs,paired]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (f.dbound _ _) (b _ _ _) (abs_nonneg _) f.pos)
  · filter_upwards with z
    exact tendsto_finsetSum _ fun i _ => (k.lim (zt z) i).const_mul _

end Marked
end
end

/-! BalanceLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem offsetLimit {g : ℕ → Jet n} {G : Field n → Field n} (a : JetLimitX g G) (s : Field n) :
    JetLimitX (fun m => offset (g m) s) (fun x => G (x+s)) := by
  obtain ⟨B,p,b⟩ := a.bdd
  exact ⟨⟨B,p,fun m x i => b _ _ _⟩,fun l => a.lim (l.add_const s)⟩

def asTest (f : Jet n) : TestX n := ⟨f.f,f.meas,f.C,f.bound⟩

theorem spinAvg (D : MeshData n) (v : TestX n) :
    (∫ u, v.val u ∂lawX D) = ∑ b, spinX D b * (∫ z, v.val (z+atomX D b) ∂gaussian n) := by
  obtain ⟨m,C,h⟩ := v.property
  have e := jointTest D (f:=fun _ => v.val) (fun _ => m) (C:=C) (fun _ => h)
  simpa only [← Finset.sum_mul,draw_sum,one_mul] using e

theorem jetProduct (f g : Jet n) :
    ∃ v : TestX n, v.val = fun x => f.f x * g.f x := by
  refine ⟨⟨_,f.meas.mul g.meas,f.C*g.C,fun x => ?_⟩,rfl⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (f.bound _) (g.bound _) (abs_nonneg _) f.pos

theorem pairAtAngle (f g : Jet n) (s : Field n) (h : ℝ) :
    (∫ u, f.f (u+s) * (∫ z, g.f (ouPt s (decayX h) (kickX h) (u+s) z)
      ∂gaussian n) ∂gaussian n) = interpolate (offset f s) (offset g s) (angleX h) := by
  have := pair_prob n
  have m : Measurable (fun z : Pair n => (offset f s).f z.1 *
      (offset g s).f (mix (angleX h) z)) :=
    ((offset f s).meas.comp measurable_fst).mul ((offset g s).meas.comp (mix_meas _))
  have k := boundInt (μ:=pairLaw n) m (C:=f.C*g.C) (fun z => by
    rw [abs_mul]
    exact mul_le_mul (f.bound _) (g.bound _) (abs_nonneg _) f.pos)
  have e (u z : Field n) : ouPt s (decayX h) (kickX h) (u+s) z = mix (angleX h) (u,z) + s := by
    have t := decayRange h
    rw [ouPt,add_sub_cancel_right,add_comm]
    ext i
    simp [mix,angleX,kickX,Real.cos_arcsin,Real.sin_arcsin (by linarith [t.1] : -1 ≤ decayX h) t.2]
  rw [interpolate,← twoWhite k]
  simp_rw [e,← integral_const_mul]
  rfl

theorem energyTest (f : Jet n) {g : ℕ → Jet n} {G : Field n → Field n} (k : JetLimitX g G) :
    ∃ v : TestX n, v.val = energyPair f G := by
  obtain ⟨B,_,b⟩ := k.bdd
  refine ⟨⟨energyPair f G,?_,∑ _i : SiteX n, f.C*B,?_⟩,rfl⟩
  · unfold energyPair dotProduct
    apply Finset.measurable_fun_sum
    exact fun i _ => (f.dm i).mul (jetLimitMeas k i)
  · intro x
    unfold energyPair dotProduct
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (f.dbound _ _) (le_of_tendsto (k.lim (tendsto_const_nhds (x:=x)) i).abs
      (Eventually.of_forall fun m => b m x i)) (abs_nonneg _) f.pos

end Marked
end
end

/-! DirichletLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def gapFormX (f : Jet n) (v : TestX n) (A : MoveOp n) (t : ℝ) :=
  (innerTest (lawX D) (asTest f) v - innerTest (lawX D) (asTest f) (A v)) / dropX t

theorem gapFormAngle (f g : Jet n) (h : ℝ) :
    gapFormX D f (asTest g) (refreshed D h) h =
      ∑ b, spinX D b * ((interpolate (offset f (atomX D b)) (offset g (atomX D b)) (Real.pi/2) -
        interpolate (offset f (atomX D b)) (offset g (atomX D b)) (angleX h)) / dropX h) := by
  obtain ⟨v,k⟩ := jetProduct f g
  have r : innerTest (lawX D) (asTest f) (asTest g) = ∫ x, v.val x ∂lawX D := by
    rw [k]; rfl
  rw [gapFormX,r,spinAvg,refreshed,refreshPair,← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro b _
  simp only [k,asTest,← mul_sub,← mul_div_assoc,pairAtAngle]
  rw [(endpoints _ _).2]
  rfl

theorem priceGreen (f : Jet n) {g : ℕ → Jet n} {G : Field n → Field n}
    (k : JetLimitX g G) {d : ℕ → ℝ} (p : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m => gapFormX D f (asTest (g m)) (refreshed D (d m)) (d m)) atTop
      (𝓝 (∫ x, energyPair f G x ∂lawX D)) := by
  obtain ⟨v,e⟩ := energyTest f k
  have h := spinAvg D v
  rw [e] at h
  simp_rw [gapFormAngle,h]
  exact tendsto_finsetSum _ fun b _ =>
    (priceLimit (offset f (atomX D b)) (offsetLimit k (atomX D b)) p l).const_mul _

end Marked
end
end

/-! Quotients -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def atomAbs (i : SiteX n) := ∑ b, |atomX D b i|
def diffAtom (x : Field n) (b : Spins n) := atomX D b - centerX D x
def adjustX (g : Jet n) (h : ℝ) (x : Field n) (b : Spins n) (z : Field n) :=
  (g.f (moveX h (atomX D b) x z) - g.f (nextX D h x z)) / dropX h

theorem centeredSource (x : Field n) (i : SiteX n) :
    ∑ b, draw D x b * diffAtom D x b i = 0 := by
  simp only [diffAtom,Pi.sub_apply,mul_sub,sum_sub_distrib,
    ← Finset.sum_mul,← centerAvg,draw_sum,one_mul,sub_self]

theorem sourceBound (x : Field n) (b : Spins n) (i : SiteX n) :
    |diffAtom D x b i| ≤ 2*atomAbs D i := by
  have u (v : Spins n) : |atomX D v i| ≤ atomAbs D i :=
    single_le_sum (f:=fun b => |atomX D b i|) (fun _ _ => abs_nonneg _) (mem_univ v)
  have g : |centerX D x i| ≤ atomAbs D i := by
    rw [centerAvg]
    exact draw_bound D _ u
  exact (abs_sub _ _).trans ((add_le_add (u b) g).trans_eq (two_mul _).symm)

theorem sourceStep (h : ℝ) (x : Field n) (b : Spins n) (z : Field n) :
    moveX h (atomX D b) x z = nextX D h x z + dropX h • diffAtom D x b := by
  unfold nextX diffAtom dropX
  rw [moveExpand,moveExpand,smul_sub]
  abel

theorem changeMean (g : Jet n) {h : ℝ} (p : 0 < h) (x : Field n) (b : Spins n) (z : Field n) :
    ∃ r ∈ Set.Ioo (0:ℝ) (dropX h), adjustX D g h x b z =
      g.grad (nextX D h x z + r • diffAtom D x b) ⬝ᵥ diffAtom D x b := by
  let y := fun r : ℝ => nextX D h x z + r • diffAtom D x b
  have t (r : ℝ) : HasDerivAt y (diffAtom D x b) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (diffAtom D x b)).const_add (nextX D h x z)
  have a (r : ℝ) := g.chain (t r)
  obtain ⟨r,i,q⟩ := exists_hasDerivAt_eq_slope (fun u => g.f (y u))
    (fun u => g.grad (y u) ⬝ᵥ diffAtom D x b) (dropPos p)
    (continuous_iff_continuousAt.mpr (fun u => (a u).continuousAt)).continuousOn (fun u _ => a u)
  refine ⟨r,i,?_⟩
  rw [adjustX,sourceStep]
  simpa only [y,zero_smul,add_zero,sub_zero] using q.symm

theorem adjustBound {g : Jet n} {B : ℝ} (k : ∀ x i, |g.grad x i| ≤ B) {h : ℝ} (p : 0 < h)
    (x : Field n) (b : Spins n) (z : Field n) :
    |adjustX D g h x b z| ≤ ∑ i, B*(2*atomAbs D i) := by
  obtain ⟨r,_,q⟩ := changeMean D g p x b z
  rw [q,dotProduct]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (k _ _) (sourceBound _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (k x i))

theorem adjustLimit {g : ℕ → Jet n} {G : Field n → Field n} (k : JetLimitX g G)
    {d : ℕ → ℝ} (p : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0))
    (x : Field n) (b : Spins n) (z : Field n) :
    Tendsto (fun m => adjustX D (g m) (d m) x b z) atTop (𝓝 (G x ⬝ᵥ diffAtom D x b)) := by
  choose r t e using fun m => changeMean D (g m) (p m) x b z
  have h : Tendsto r atTop (𝓝 0) := squeeze_zero (fun m => (t m).1.le)
    (fun m => (t m).2.le.trans (decayShort (p m).le)) l
  have a := ((nextCont D z).tendsto (0,x)).comp (l.prodMk_nhds (tendsto_const_nhds (x:=x)))
  have u : Tendsto (fun m => nextX D (d m) x z + r m • diffAtom D x b) atTop (𝓝 x) := by
    have q := a.add (h.smul_const (diffAtom D x b))
    simpa only [Function.comp_def,nextX,stepStatic le_rfl,zero_smul,add_zero] using q
  simp_rw [e]
  exact tendsto_finsetSum _ fun i _ => (k.lim u i).mul_const _

end Marked
end
end

/-! Cancel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def biasX (g : Jet n) (h : ℝ) (x : Field n) :=
  (((refreshed D h) (asTest g)).val x - (evolveX D h (asTest g)).val x) / dropX h

theorem biasSum (g : Jet n) (h : ℝ) (x : Field n) :
    biasX D g h x = ∑ b, draw D x b * ∫ z, adjustX D g h x b z ∂gaussian n := by
  have l (b : Spins n) :
      (∫ z, adjustX D g h x b z ∂gaussian n) =
      ((∫ z, g.f (moveX h (atomX D b) x z) ∂gaussian n)
        - (evolveX D h (asTest g)).val x) / dropX h := by
    unfold adjustX
    rw [integral_div]
    have r := integral_sub (ouInt (atomX D b) (decayX h) (kickX h) x (asTest g))
      (nextInt D h x (asTest g))
    exact congrArg (· / dropX h) r
  simp only [l,← mul_div_assoc,mul_sub,← Finset.sum_div,sum_sub_distrib]
  rw [← Finset.sum_mul,draw_sum,one_mul]
  rfl

theorem biasBound {g : Jet n} {B : ℝ} (k : ∀ x i, |g.grad x i| ≤ B) {h : ℝ} (p : 0 < h)
    (x : Field n) : |biasX D g h x| ≤ ∑ i, B*(2*atomAbs D i) := by
  have := gaussian_prob n
  rw [biasSum]
  exact draw_bound D x (fun _ => boundAvg fun _ => adjustBound D k p _ _ _)

theorem biasLimit {g : ℕ → Jet n} {G : Field n → Field n} (k : JetLimitX g G)
    {d : ℕ → ℝ} (p : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) (x : Field n) :
    Tendsto (fun m => biasX D (g m) (d m) x) atTop (𝓝 0) := by
  have := gaussian_prob n
  obtain ⟨B,_,a⟩ := k.bdd
  have w : ∑ b, draw D x b * (G x ⬝ᵥ diffAtom D x b) = 0 := by
    simp only [dotProduct,Finset.mul_sum,mul_left_comm (draw D x _) (G x _)]
    rw [sum_comm]
    simp only [← Finset.mul_sum,centeredSource,mul_zero,sum_const_zero]
  simp_rw [biasSum]
  rw [← w]
  apply tendsto_finsetSum
  intro b _
  apply Tendsto.const_mul
  have e (m : ℕ) : Integrable (adjustX D (g m) (d m) x b) (gaussian n) :=
    ((ouInt (atomX D b) (decayX (d m)) (kickX (d m)) x (asTest (g m))).sub'
      (nextInt D (d m) x (asTest (g m)))).div_const _
  have r := tendsto_integral_of_dominated_convergence (μ:=gaussian n)
    (F:=fun m => adjustX D (g m) (d m) x b) (f:=fun _ => G x ⬝ᵥ diffAtom D x b)
    (fun _ => ∑ i, B*(2*atomAbs D i)) (fun m => (e m).1)
    (integrable_const _) (fun m => ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans
      (adjustBound D (a m) (p m) _ _ _)) (ae_of_all _ (adjustLimit D k p l x b))
  simpa only [integral_const,probReal_univ,one_smul] using r

end Marked
end
end

/-! Green -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem gapSplit (f g : Jet n) (h : ℝ) :
    gapFormX D f (asTest g) (evolveX D h) h =
      gapFormX D f (asTest g) (refreshed D h) h + ∫ x, f.f x * biasX D g h x ∂lawX D := by
  have := lawX_prob D
  have r := integral_sub (inner_integrable (lawX D) (asTest f) (refreshed D h (asTest g)))
    (inner_integrable (lawX D) (asTest f) (evolveX D h (asTest g)))
  have e : (∫ x, f.f x * biasX D g h x ∂lawX D) =
      (innerTest (lawX D) (asTest f) (refreshed D h (asTest g)) -
       innerTest (lawX D) (asTest f) (evolveX D h (asTest g))) / dropX h := by
    simp only [biasX,← mul_div_assoc,mul_sub,integral_div]
    exact congrArg (· / dropX h) r
  rw [e,gapFormX,gapFormX]
  ring

theorem eulerGreen (f : Jet n) {g : ℕ → Jet n} {G : Field n → Field n}
    (k : JetLimitX g G) {d : ℕ → ℝ} (p : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m => gapFormX D f (asTest (g m)) (evolveX D (d m)) (d m)) atTop
      (𝓝 (∫ x, energyPair f G x ∂lawX D)) := by
  have := lawX_prob D
  obtain ⟨B,_,a⟩ := k.bdd
  have m (j : ℕ) : Measurable (biasX D (g j) (d j)) :=
    (((refreshed D (d j) (asTest (g j))).property.1.sub
      (evolveX D (d j) (asTest (g j))).property.1).div_const _)
  have z := tendsto_integral_of_dominated_convergence (μ:=lawX D)
    (F:=fun j x => f.f x * biasX D (g j) (d j) x) (f:=fun _ => (0:ℝ))
    (fun _ => f.C * ∑ i, B*(2*atomAbs D i))
    (fun j => (f.meas.mul (m j)).aestronglyMeasurable) (integrable_const _)
    (fun j => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (f.bound x) (biasBound D (a j) (p j) x) (abs_nonneg _) f.pos)
    (ae_of_all _ fun x => by simpa using (biasLimit D k p l x).const_mul (f.f x))
  simp_rw [gapSplit]
  simpa only [integral_zero,add_zero] using (priceGreen D f k p l).add z

end Marked
end
end

/-! Decorrelate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem flattenX (H : FineX D) (R : RunX D) (j : SiteX n) (x : Field n) :
    Tendsto (fun m =>
      ((evolveX D (R.h m) ^ R.N m) (observableX D j)).val x -
      ((evolveX D (R.h m) ^ R.N m) (observableX D j)).val 0) atTop (𝓝 0) := by
  let L := fun i => ∑ k, |(WX D)ᵀ i k|
  let C := fun m => dampX D (R.h m) ^ R.N m * eX D
  have l := ((R.kill.mul_const (eX D)).const_mul (∑ i, L i)).mul_const ‖x‖
  rw [zero_mul,mul_zero,zero_mul] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ l
  intro m
  rw [sub_zero,Real.norm_eq_abs,Finset.sum_mul]
  have k := powerTangent D H (R.h m) j (R.N m)
  have p : 0 ≤ C m := mul_nonneg (pow_nonneg (dampRange D H (R.pos _)).1 _) (marginX D H).e0
  refine segment_bound k.diff (fun i => L i*C m) ?_ ?_
  · intro y i
    rw [k.grad,actAt]
    exact mulBoundX _ p (evolvedCap D H (R.pos m) j (R.N m) y) _
  · intro i
    simpa using norm_le_pi_norm x i

theorem innerDrop (H : FineX D) (R : RunX D) (i j : SiteX n) :
    Tendsto (fun m => innerTest (lawX D) (observableX D i)
      ((evolveX D (R.h m) ^ R.N m) (observableX D j))) atTop (𝓝 0) := by
  have := lawX_prob D
  let f := observableX D i
  let v := fun m => (evolveX D (R.h m) ^ R.N m) (observableX D j)
  let F := fun m x => f.val x * ((v m).val x - (v m).val 0)
  obtain ⟨A,a,b⟩ := testCapX f
  obtain ⟨B,_,c⟩ := testCapX (observableX D j)
  have q (m : ℕ) (x : Field n) : |(v m).val x| ≤ B := powerBound D _ _ c x
  have e (m : ℕ) : innerTest (lawX D) f (v m) = ∫ x, F m x ∂lawX D := by
    simp only [F,mul_sub]
    rw [integral_sub (inner_integrable (lawX D) f (v m))
      ((Marked.test_int (lawX D) f).mul_const _),integral_mul_const,
      show (∫ x, f.val x ∂lawX D) = 0 from observableMean _ _,zero_mul,sub_zero]
    rfl
  have r := tendsto_integral_of_dominated_convergence (μ:=lawX D) (F:=F) (f:=fun _ => (0:ℝ))
    (fun _ => A * (B+B))
    (fun m => (f.property.1.mul ((v m).property.1.sub measurable_const)).aestronglyMeasurable)
    (integrable_const _)
    (fun m => ae_of_all _ fun x => by
      unfold F
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (b x) ((abs_sub _ _).trans (add_le_add (q _ _) (q _ _)))
        (abs_nonneg _) a.le)
    (ae_of_all _ fun x => by simpa [F,v] using (flattenX D H R j x).const_mul (f.val x))
  rw [integral_zero] at r
  exact r.congr' (Eventually.of_forall fun m => (e m).symm)

end Marked
end
end

/-! GreenIdentity -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem finiteGreen (H : FineX D) (R : RunX D) (i j : SiteX n) (m : ℕ) :
    gapFormX D (seedX D H i) (asTest (poissonX D H R j m)) (evolveX D (R.h m)) (R.h m) =
    innerTest (lawX D) (observableX D i) (observableX D j) -
    innerTest (lawX D) (observableX D i) ((evolveX D (R.h m) ^ R.N m) (observableX D j)) := by
  have := lawX_prob D
  let f := observableX D i
  let P := potentialX D (R.h m) j (R.N m)
  let Q := evolveX D (R.h m)
  let g := observableX D j
  have sub (v w : TestX n) :
      innerTest (lawX D) f v - innerTest (lawX D) f w = innerTest (lawX D) f (v-w) := by
    rw [innerTest,innerTest,← integral_sub (inner_integrable (lawX D) f v)
      (inner_integrable (lawX D) f w)]
    exact integral_congr_ae (ae_of_all _ fun x => (mul_sub _ _ _).symm)
  have sm (c : ℝ) (v : TestX n) :
      innerTest (lawX D) f (c • v) = c * innerTest (lawX D) f v := by
    rw [innerTest,innerTest,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  change (innerTest (lawX D) f P - innerTest (lawX D) f (Q P)) / dropX (R.h m) =
    innerTest (lawX D) f g - innerTest (lawX D) f ((Q ^ R.N m) g)
  rw [sub,sub,show P-Q P = dropX (R.h m) • (g - (Q ^ R.N m) g) from potentialResidual D _ j _,
    sm,mul_div_cancel_left₀ _ (dropPos (R.pos m)).ne']

theorem covarianceGreen (H : FineX D) (i j : SiteX n) :
    innerTest (lawX D) (observableX D i) (observableX D j) =
    ∫ x, energyPair (seedX D H i) (fullGrad D H j) x ∂lawX D := by
  obtain ⟨R⟩ := getRun D H
  have w := eulerGreen D (seedX D H i) (poissonLimit D H R j) R.pos R.small
  simp_rw [finiteGreen] at w
  have r := (innerDrop D H R i j).const_sub (innerTest (lawX D) (observableX D i) (observableX D j))
  rw [sub_zero] at r
  exact tendsto_nhds_unique r w

end Marked
end
end

#print Marked.JetLimitX
#check Marked.jetLimitMeas
#print axioms Marked.jetLimitMeas
#check Marked.mulBoundX
#print axioms Marked.mulBoundX
#check Marked.poissonLimit
#print axioms Marked.poissonLimit
#check Marked.priceMean
#print axioms Marked.priceMean
#check Marked.angleLimit
#print axioms Marked.angleLimit
#check Marked.priceLimit
#print axioms Marked.priceLimit
#check Marked.offsetLimit
#print axioms Marked.offsetLimit
#check Marked.spinAvg
#print axioms Marked.spinAvg
#check Marked.jetProduct
#print axioms Marked.jetProduct
#check Marked.pairAtAngle
#print axioms Marked.pairAtAngle
#check Marked.energyTest
#print axioms Marked.energyTest
#check Marked.gapFormAngle
#print axioms Marked.gapFormAngle
#check Marked.priceGreen
#print axioms Marked.priceGreen
#check Marked.centeredSource
#print axioms Marked.centeredSource
#check Marked.sourceBound
#print axioms Marked.sourceBound
#check Marked.sourceStep
#print axioms Marked.sourceStep
#check Marked.changeMean
#print axioms Marked.changeMean
#check Marked.adjustBound
#print axioms Marked.adjustBound
#check Marked.adjustLimit
#print axioms Marked.adjustLimit
#check Marked.biasSum
#print axioms Marked.biasSum
#check Marked.biasBound
#print axioms Marked.biasBound
#check Marked.biasLimit
#print axioms Marked.biasLimit
#check Marked.gapSplit
#print axioms Marked.gapSplit
#check Marked.eulerGreen
#print axioms Marked.eulerGreen
#check Marked.flattenX
#print axioms Marked.flattenX
#check Marked.innerDrop
#print axioms Marked.innerDrop
#check Marked.finiteGreen
#print axioms Marked.finiteGreen
#check Marked.covarianceGreen
#print axioms Marked.covarianceGreen
