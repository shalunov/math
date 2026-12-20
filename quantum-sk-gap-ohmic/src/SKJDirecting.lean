module
public import SKJGram

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKJRepeat


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {τ : ProbabilityMeasure FullBlocks} {σ : ProbabilityMeasure GramSample}

def jDrop (n : ℕ) : ℕ ↪ ℕ := ⟨fun i => i+n,fun _ _ h => Nat.add_right_cancel h⟩

theorem j_iter (n : ℕ) (z : GramSample) (i : ℕ) : (jShift (jDrop 1))^[n] z i = z (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n h =>
    rw [Function.iterate_succ_apply']
    change (jShift (jDrop 1))^[n] z (i+1) = _
    rw [h,show i+1+n = i+(n+1) by omega]

theorem j_return (e : JInvariant σ) :
    ∀ᵐ z ∂σ.toMeasure, ∃ p : ℕ → ℕ, (∀ n, p n ≠ 0) ∧ Tendsto (fun n => z (p n)) atTop (𝓝 (z 0)) := by
  filter_upwards [(e (jDrop 1)).conservative.ae_frequently_mem_of_mem_nhds] with z h
  obtain ⟨V,u⟩ := (𝓝 z).exists_antitone_basis
  choose p w b using fun n => ((h _ (u.mem n)).and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨p,fun n => (b n).ne',?_⟩
  simpa only [j_iter,zero_add] using tendsto_pi_nhds.mp (u.tendsto w) 0

theorem j_residual (hb : 0 < β) (b : GramPoint) (v : ‖b.1‖ ≤ 1)
    (e : jPair b.2 b.2 (inner ℝ b.1 b.1 • probeMark hb 0)) : admissiblePoint hb b := by
  refine ⟨v,e.1,fun u w => ?_,fun u => ?_⟩
  · rw [inner_sub_right,inner_sub_right,e.2.1,real_inner_smul_right,real_inner_smul_right,
      static_projector,static_projector,mul_comm (∫ t, u t ∂clock)]
  · rw [inner_sub_right,gramRadius,← real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr ((le_abs_self _).trans (by linarith only [e.2.2 u]))
end SKJRepeat

section SKJMark3


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 190000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
theorem j_adm_closed (hb : 0 < β) : IsClosed {b : GramPoint | admissiblePoint hb b} := by
  unfold admissiblePoint positiveClock gramRadius
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter
    (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))))

theorem j_adm_limit (hb : 0 < β) (z : GramSample) (v : ‖(z 0).1‖ ≤ 1)
    (b : ∀ i, jPair (z 0).2 (z i).2 (gramBlocks hb z (0,i)))
    (e : ∃ p : ℕ → ℕ, (∀ n, p n ≠ 0) ∧ Tendsto (fun n => z (p n)) atTop (𝓝 (z 0))) :
    admissiblePoint hb (z 0) := by
  obtain ⟨f,w,c⟩ := e
  let g : GramPoint → Kern × Kern × Kern :=
    fun y => ((z 0).2,y.2,inner ℝ (z 0).1 y.1 • probeMark hb 0)
  have k : Continuous g := by unfold g; fun_prop
  have r : ∀ᶠ n in atTop, g (z (f n)) ∈ {t : Kern × Kern × Kern | jPair t.1 t.2.1 t.2.2} := by
    filter_upwards with n
    have h := b (f n)
    simp only [gramBlocks,if_neg (w n).symm] at h
    exact h
  have lim : Tendsto (fun n => g (z (f n))) atTop (𝓝 (g (z 0))) := (k.tendsto _).comp c
  have h := j_pair_closed.mem_of_tendsto lim r
  exact j_residual hb (z 0) v h

theorem j_is_mark {τ : ProbabilityMeasure FullBlocks}
    (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) {A : FullBlocks} (g : A ∈ τ.toMeasure.support)
    (l : ∀ i j, gramBlocks hb (jZ hb A) (i,j) = A (2*i+1,2*j+1)) :
    ∀ i, jPair (jZ hb A 0).2 (jZ hb A i).2 (gramBlocks hb (jZ hb A) (0,i)) := by
  intro i
  rw [l 0 i]
  exact j_pair a p u g (2*0+1) (2*i+1)

theorem j_recurrent {τ : ProbabilityMeasure FullBlocks} (hb : 0 < β)
    (u : realizesPanels τ Λ) :
    ∀ᵐ A ∂τ.toMeasure, ∃ f : ℕ → ℕ, (∀ n, f n ≠ 0) ∧
      Tendsto (fun n => jZ hb A (f n)) atTop (𝓝 (jZ hb A 0)) := by
  have v := j_return (j_invariant hb u)
  change ∀ᵐ z ∂τ.toMeasure.map (jZ hb), _ at v
  exact ae_of_ae_map (j_z_meas hb).aemeasurable v

theorem j_admissible_in {τ : ProbabilityMeasure FullBlocks}
    (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) :
    ∀ᵐ A ∂τ.toMeasure, admissiblePoint hb (jZ hb A 0) := by
  filter_upwards [j_recurrent hb u,Measure.support_mem_ae,j_blocks a p u] with A w g l
  exact j_adm_limit hb (jZ hb A) (j_vec_bound (j_positive a p u g) 0) (j_is_mark a p u g l) w

theorem j_admissible {τ : ProbabilityMeasure FullBlocks}
    (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) :
    ∀ᵐ z ∂(jLaw hb τ).toMeasure, admissiblePoint hb (z 0) := by
  have k : MeasurableSet {z : GramSample | admissiblePoint hb (z 0)} :=
    (j_adm_closed hb).measurableSet.preimage (measurable_pi_apply 0)
  have w := (ae_map_iff (μ:=τ.toMeasure) (p:=fun z => admissiblePoint hb (z 0))
    (j_z_meas hb).aemeasurable k).mpr (j_admissible_in a p u)
  exact w
end SKJMark3

section SKJTail


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {σ : ProbabilityMeasure GramSample}
open scoped ProbabilityTheory

def jK (σ : ProbabilityMeasure GramSample) : Kernel GramSample GramPoint :=
  condDistrib (fun z : GramSample => z 0) (jShift (jDrop 1)) σ.toMeasure

instance (σ : ProbabilityMeasure GramSample) : IsMarkovKernel (jK σ) := by
  unfold jK; infer_instance

def jDelay (n : ℕ) : ℕ ↪ ℕ := ⟨fun i => if i = 0 then 0 else i+n,by
  intro i j e
  dsimp only at e
  split_ifs at e <;> omega⟩

theorem j_split (e : JInvariant σ) (n : ℕ) :
    σ.toMeasure.map (fun z => (jShift (jDrop (n+1)) z,z 0)) = σ.toMeasure ⊗ₘ jK σ := by
  have m : Measurable (fun z : GramSample => (jShift (jDrop 1) z,z 0)) :=
    (e _).measurable.prodMk (measurable_pi_apply _)
  have w : σ.toMeasure ⊗ₘ jK σ = σ.toMeasure.map (fun z => (jShift (jDrop 1) z,z 0)) := by
    have k := compProd_map_condDistrib (mβ:=inferInstanceAs (MeasurableSpace GramSample)) (μ:=σ.toMeasure) (X:=jShift (jDrop 1))
      (e (jDrop 1)).measurable.aemeasurable
      (show Measurable (fun z : GramSample => z 0) from measurable_pi_apply _).aemeasurable
    rw [(e _).map_eq] at k
    exact k
  rw [w]
  conv_rhs => rw [← (e (jDelay n)).map_eq,Measure.map_map m (e _).measurable]
  congr 1
  funext z
  apply Prod.ext
  · funext i
    change z (i+(n+1)) = z (if i+1=0 then 0 else i+1+n)
    rw [if_neg (by omega),show i+(n+1)=i+1+n by omega]
  · rfl

def jQ (σ : ProbabilityMeasure GramSample) (f : GramPoint → ℝ) (z : GramSample) :=
  ∫ b, f b ∂jK σ z

theorem j_q_tame (σ : ProbabilityMeasure GramSample) {f : GramPoint → ℝ} (h : Tame f) :
    Tame (jQ σ f) :=
  kernel_tame (jK σ) (pair_tame h measurable_snd)

theorem j_cond (e : JInvariant σ) (n : ℕ) {f : GramPoint → ℝ} {g : GramSample → ℝ}
    (h : Tame f) (b : Tame g) :
    (∫ z, f (z 0)*g (jShift (jDrop (n+1)) z) ∂σ.toMeasure) =
    ∫ z, jQ σ f z*g z ∂σ.toMeasure := by
  let H : GramSample × GramPoint → ℝ := fun x => f x.2*g x.1
  have r : Tame H := tame_mul (pair_tame h measurable_snd) (pair_tame b measurable_fst)
  have w := integral_map ((e (jDrop (n+1))).measurable.prodMk (measurable_pi_apply 0)).aemeasurable
    (μ:=σ.toMeasure) r.1.aestronglyMeasurable
  rw [j_split e n,Measure.integral_compProd (tame_int r)] at w
  rw [← w]
  simp only [H,jQ,integral_mul_const]

theorem j_q_shift (e : JInvariant σ) (n : ℕ) {f : GramPoint → ℝ} (h : Tame f) :
    ∀ᵐ z ∂σ.toMeasure, jQ σ f (jShift (jDrop n) z) = jQ σ f z := by
  let v := jQ σ f
  let g := fun z => v (jShift (jDrop n) z)
  have b : Tame v := j_q_tame σ h
  have c : Tame g := pair_tame b (e _).measurable
  have m : (∫ z, g z * g z ∂σ.toMeasure) = ∫ z, v z*v z ∂σ.toMeasure := by
    have w := integral_map (e (jDrop n)).measurable.aemeasurable
      (μ:=σ.toMeasure) (tame_mul b b).1.aestronglyMeasurable
    rw [(e _).map_eq] at w
    exact w.symm
  have t : (∫ z, v z*g z ∂σ.toMeasure) = ∫ z, v z*v z ∂σ.toMeasure := by
    rw [← j_cond e 0 h c,← j_cond e n h b]
    apply integral_congr_ae
    filter_upwards with z
    have l : jShift (jDrop n) (jShift (jDrop (0+1)) z) = jShift (jDrop (n+1)) z := by
      funext i
      change z (i+n+1) = z (i+(n+1))
      rw [Nat.add_assoc]
    unfold g
    rw [l]
  have i : Integrable (fun z => g z*g z + v z*v z - 2*(v z*g z)) σ.toMeasure :=
    ((tame_int (tame_mul c c)).add (tame_int (tame_mul b b))).sub
      ((tame_int (tame_mul b c)).const_mul _)
  have w := (integral_eq_zero_iff_of_nonneg (fun z => by
    change (0:ℝ) ≤ g z*g z + v z*v z - 2*(v z*g z)
    nlinarith [sq_nonneg (g z-v z)]) i).mp (by
      rw [integral_sub (show Integrable (fun z => g z*g z + v z*v z) σ.toMeasure from ((tame_int (tame_mul c c)).add (tame_int (tame_mul b b))))
        ((tame_int (tame_mul b c)).const_mul (2:ℝ)),integral_add (tame_int (tame_mul c c))
        (tame_int (tame_mul b b)),integral_const_mul,m,t]
      ring)
  filter_upwards [w] with z l
  change g z*g z + v z*v z - 2*(v z*g z) = 0 at l
  change g z = v z
  nlinarith only [l]
end SKJTail

section SKJChain


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {σ : ProbabilityMeasure GramSample}
open scoped ProbabilityTheory

theorem j_product {f : Fin d → P → ℝ} (h : ∀ i, Tame (f i)) :
    Tame fun z => ∏ i, f i z := by
  induction d with
  | zero => simpa using (tame_const (P:=P) 1)
  | succ d ih =>
    simp only [Fin.prod_univ_succ]
    exact tame_mul (h 0) (ih (f:=fun i => f i.succ) (fun i => h i.succ))

theorem j_chain (e : JInvariant σ) {f : Fin d → GramPoint → ℝ} (h : ∀ i, Tame (f i))
    {g : GramSample → ℝ} (b : Tame g) :
    (∫ z, (∏ i, f i (z i.val))*g (jShift (jDrop d) z) ∂σ.toMeasure) =
    ∫ z, (∏ i, jQ σ (f i) z)*g z ∂σ.toMeasure := by
  induction d generalizing g with
  | zero => simp [jShift,jDrop,Function.comp_def]
  | succ d ih =>
    let R := fun z : GramSample => ∏ i : Fin d, f i.succ (z i.val)
    let t := fun z => jShift (jDrop d) z
    let y := jQ σ (f 0)
    have o : Tame R := j_product (fun i : Fin d => pair_tame (h i.succ) (measurable_pi_apply i.val))
    have v : Tame y := j_q_tame σ (h 0)
    have k := j_cond e 0 (h 0) (tame_mul o (pair_tame b (e (jDrop d)).measurable))
    have r (z : GramSample) : jShift (jDrop d) (jShift (jDrop (0+1)) z) = jShift (jDrop (d+1)) z := by
      funext i
      change z (i+d+1) = z (i+(d+1))
      rw [Nat.add_assoc]
    simp only [Fin.prod_univ_succ,mul_assoc]
    simp only [r] at k
    refine k.trans (Eq.trans ?_ (Eq.trans (ih (f:=fun i => f i.succ) (fun i => h i.succ)
      (tame_mul v b)) ?_))
    · apply integral_congr_ae
      filter_upwards [j_q_shift e d (h 0)] with z l
      change y z * (R z * g (t z)) = R z * (y (t z)*g (t z))
      change y (t z) = y z at l
      rw [l,mul_left_comm]
    · apply integral_congr_ae
      filter_upwards with z
      unfold y
      rw [mul_left_comm]

def jAtom (S : Set GramPoint) : GramPoint → ℝ := S.indicator (fun _ => 1)

theorem j_atom {S : Set GramPoint} (s : MeasurableSet S) : Tame (jAtom S) := by
  refine ⟨measurable_const.indicator s,1,fun x => ?_⟩
  unfold jAtom
  by_cases h : x ∈ S <;> simp [h]

theorem j_pi (e : JInvariant σ) (B : Fin d → Set GramPoint) (h : ∀ i, MeasurableSet (B i)) :
    ((σ.toMeasure.map (jHead d)).real (Set.univ.pi B)) =
    ∫ z, (iidPaths (jK σ z) d).real (Set.univ.pi B) ∂σ.toMeasure := by
  have w := j_chain e (f:=fun i => jAtom (B i)) (fun i => j_atom (h i)) (tame_const 1)
  simp only [mul_one] at w
  rw [Measure.real,Measure.map_apply (j_head_meas d) (MeasurableSet.univ_pi h),
    ← Measure.real,← integral_indicator_one ((MeasurableSet.univ_pi h).preimage (j_head_meas d))]
  refine Eq.trans ?_ (w.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    by_cases u : ∀ i, z i.val ∈ B i
    · have a : z ∈ jHead d ⁻¹' Set.univ.pi B := fun i _ => u i
      simp [a,jAtom,u]
    · have a : z ∉ jHead d ⁻¹' Set.univ.pi B := fun m => u fun i => m i trivial
      obtain ⟨i,j⟩ := not_forall.mp u
      rw [Set.indicator_of_notMem a,Finset.prod_eq_zero (mem_univ i) (by simp [jAtom,j])]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [jQ,jAtom,Measure.real,iidPaths,Measure.pi_pi,
      ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => integral_indicator_one (h i)
end SKJChain

section SKJMixture


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {σ : ProbabilityMeasure GramSample}
open scoped ProbabilityTheory

def jSamples (κ : Kernel P GramPoint) [IsMarkovKernel κ] (d : ℕ) : Kernel P (Fin d → GramPoint) :=
  ⟨fun z => iidPaths (κ z) d, finite_iid_meas κ (Fin d)⟩

instance (κ : Kernel P GramPoint) [IsMarkovKernel κ] (d : ℕ) :
    IsMarkovKernel (jSamples κ d) := ⟨fun z => by
  change IsProbabilityMeasure (iidPaths (κ z) d); infer_instance⟩

theorem j_mix_map (e : JInvariant σ) (d : ℕ) :
    σ.toMeasure.map (jHead d) =
    (σ.toMeasure ⊗ₘ jSamples (jK σ) d).map Prod.snd := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) generateFrom_pi.symm
    isPiSystem_pi ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0,trivial⟩
  · intro i
    refine ⟨fun _ : Fin d => (Set.univ : Set GramPoint),?_,?_⟩
    · intro j _; change MeasurableSet (Set.univ : Set GramPoint); exact MeasurableSet.univ
    · ext; simp
  rintro _ ⟨B,h,rfl⟩
  have s : ∀ i, MeasurableSet (B i) := fun i => h i trivial
  have g := MeasurableSet.univ_pi s
  let κ := jSamples (jK σ) d
  have w : Measurable fun z => κ z (Set.univ.pi B) := κ.measurable_coe g
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply measurable_snd g,Measure.compProd_apply (g.preimage measurable_snd)]
  have v := j_pi e B s
  unfold Measure.real at v
  exact v.trans (integral_toReal w.aemeasurable (Eventually.of_forall fun z => measure_lt_top _ _))

def jDirect (σ : ProbabilityMeasure GramSample) (z : GramSample) : ProbabilityMeasure GramPoint :=
  ⟨jK σ z,inferInstance⟩

theorem j_direct_meas (σ : ProbabilityMeasure GramSample) : Measurable (jDirect σ) :=
  (jK σ).measurable.subtype_mk

def jXi (σ : ProbabilityMeasure GramSample) := σ.map (jDirect σ)

theorem j_mixture (e : JInvariant σ) {f : (Fin d → GramPoint) → ℝ} (b : Tame f) :
    (∫ x, f x ∂σ.toMeasure.map (jHead d)) =
    ∫ ω, ∫ x, f x ∂iidPaths ω.toMeasure d ∂(jXi σ).toMeasure := by
  have g : Measurable fun ω : ProbabilityMeasure GramPoint => ∫ x, f x ∂iidPaths ω.toMeasure d :=
    (b.1.stronglyMeasurable.integral_kernel (κ:=jSamples directingKernel d)).measurable
  change _ = ∫ ω, ∫ x, f x ∂iidPaths ω.toMeasure d ∂σ.toMeasure.map (jDirect σ)
  rw [j_mix_map e,integral_map measurable_snd.aemeasurable b.1.aestronglyMeasurable,
    integral_map (j_direct_meas σ).aemeasurable g.aestronglyMeasurable]
  exact Measure.integral_compProd (tame_int (pair_tame b measurable_snd))
end SKJMixture

section SKJDirect


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
theorem j_adm_event (hb : 0 < β) :
    MeasurableSet {ω : ProbabilityMeasure GramPoint | ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b} := by
  simp only [ae_iff]
  exact ((Measure.measurable_coe (j_adm_closed hb).measurableSet.compl).comp
    (show Measurable (fun ω : ProbabilityMeasure GramPoint => ω.toMeasure) from measurable_subtype_coe))
      (measurableSet_singleton 0)

theorem j_adm_mix {σ : ProbabilityMeasure GramSample} (e : JInvariant σ)
    (h : ∀ᵐ z ∂σ.toMeasure, admissiblePoint hb (z 0)) :
    ∀ᵐ ω ∂(jXi σ).toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b := by
  have a : ∀ᵐ y ∂σ.toMeasure ⊗ₘ jK σ, admissiblePoint hb y.2 := by
    rw [← j_split e 0]
    exact (ae_map_iff ((e _).measurable.prodMk (measurable_pi_apply _)).aemeasurable
      (p:=fun y => admissiblePoint hb y.2) ((j_adm_closed hb).measurableSet.preimage measurable_snd)).mpr h
  have b := Measure.ae_ae_of_ae_compProd a
  exact (ae_map_iff (μ:=σ.toMeasure) (j_direct_meas σ).aemeasurable
    (p:=fun ω => ∀ᵐ x ∂ω.toMeasure, admissiblePoint hb x) (j_adm_event hb)).mpr b

theorem deleted_directing :
    ∀ {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {M φ : ℕ → ℕ}
    {ν : ProbabilityMeasure (GridSpace β)} {ρ : ProbabilityMeasure CloneRetained}
    {η : ProbabilityMeasure (R102RetainedGrid β)} {Λ : JointPanels},
    atLastSite hg hb M ν ρ η → deletedConvergence hg hb M φ Λ →
    ∃ ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint),
      (∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) ∧
      ∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b := by
  intro Γ β hg hb M φ ν ρ η Λ a p
  obtain ⟨τ,u⟩ := deleted_array p
  have e := j_invariant hb u
  refine ⟨jXi (jLaw hb τ),fun d F => ?_,j_adm_mix e (j_admissible a p u)⟩
  rw [← j_panels a p u d,integral_map (j_gram_cont hb).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  exact j_mixture e (f:=fun x => F (gramPanel hb x))
    ⟨(F.continuous.comp (j_gram_cont hb)).measurable,‖F‖,fun x => by
      simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (gramPanel hb x)⟩
end SKJDirect

-- REPORTS
end SK
end
end
#check SK.j_iter
#print axioms SK.j_iter
#check SK.j_return
#print axioms SK.j_return
#check SK.j_residual
#print axioms SK.j_residual
#check SK.j_adm_closed
#print axioms SK.j_adm_closed
#check SK.j_adm_limit
#print axioms SK.j_adm_limit
#check SK.j_is_mark
#print axioms SK.j_is_mark
#check SK.j_recurrent
#print axioms SK.j_recurrent
#check SK.j_admissible_in
#print axioms SK.j_admissible_in
#check SK.j_admissible
#print axioms SK.j_admissible
#check SK.j_split
#print axioms SK.j_split
#check SK.j_q_tame
#print axioms SK.j_q_tame
#check SK.j_cond
#print axioms SK.j_cond
#check SK.j_q_shift
#print axioms SK.j_q_shift
#check SK.j_product
#print axioms SK.j_product
#check SK.j_chain
#print axioms SK.j_chain
#check SK.j_atom
#print axioms SK.j_atom
#check SK.j_pi
#print axioms SK.j_pi
#check SK.j_mix_map
#print axioms SK.j_mix_map
#check SK.j_direct_meas
#print axioms SK.j_direct_meas
#check SK.j_mixture
#print axioms SK.j_mixture
#check SK.j_adm_event
#print axioms SK.j_adm_event
#check SK.j_adm_mix
#print axioms SK.j_adm_mix
#check SK.deleted_directing
#print axioms SK.deleted_directing
