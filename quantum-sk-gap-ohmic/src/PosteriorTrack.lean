module
public import PosteriorCut


/-! Laws -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

abbrev Track := ℝ × ℝ
abbrev Route := ℝ → Measure Track

def supportX (μ : Measure Track) := ∀ᵐ z ∂μ, |z.1| ≤ z.2
structure RouteOK (g : Grid) (A : Route) : Prop where
  fin : ∀ d, IsFiniteMeasure (A d)
  loc : ∀ d, supportX (A d)
  weak : ∀ (f : ℕ → Track → ℂ) (v : Track → ℂ),
    (∀ n, Measurable (f n)) → Measurable v →
    (∃ B : ℝ, (∀ n x, ‖f n x‖ ≤ B) ∧ (∀ x, ‖v x‖ ≤ B)) →
    (∀ {u : ℕ → Track} {a : Track}, Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => f n (u n)) atTop (𝓝 (v a))) →
    Tendsto (fun n => ∫ x, f n x ∂A (g.step n)) atTop (𝓝 (∫ x, v x ∂A 0))

variable {g : Grid} {A B : Route}

theorem stableMass (h : RouteOK g A) :
    Tendsto (fun n => (A (g.step n)).real univ) atTop (𝓝 ((A 0).real univ)) := by
  have z := h.weak (fun _ _ => 1) (fun _ => 1) (fun _ => measurable_const) measurable_const
    ⟨1,fun _ _ => by simp,fun _ => by simp⟩ (fun _ => tendsto_const_nhds)
  simpa [Function.comp_def,integral_const,Complex.real_smul] using (Complex.continuous_re.tendsto _).comp z

theorem supportConv {μ ν : Measure Track} [SFinite ν] (a : supportX μ) (b : supportX ν) :
    supportX (μ ∗ ν) := by
  rw [supportX,Measure.conv,ae_map_iff (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop)),Measure.ae_prod_iff_ae_ae
    (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [a] with x hx
  filter_upwards [b] with y hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem trackInt {μ : Measure Track} [IsFiniteMeasure μ] {f : Track → ℂ} {c : ℝ}
    (m : Measurable f) (b : ∀ x, ‖f x‖ ≤ c) : Integrable f μ :=
  (integrable_const c).mono' m.aestronglyMeasurable (ae_of_all _ b)

def followX (A B : Route) : Route := fun d => A d ∗ B d

theorem stableConv (a : RouteOK g A) (b : RouteOK g B) : RouteOK g (followX A B) := by
  have := a.fin
  have := b.fin
  have w (d) : IsFiniteMeasure (followX A B d) := by unfold followX Measure.conv; infer_instance
  refine ⟨w,fun d => supportConv (a.loc d) (b.loc d),?_⟩
  intro f v m r h t
  obtain ⟨C,u,y⟩ := h
  have cp : 0 ≤ C := (norm_nonneg _).trans (y 0)
  obtain ⟨D,d⟩ := (stableMass b).bddAbove_range
  let F := fun n x => ∫ z, f n (x+z) ∂B (g.step n)
  let V := fun x => ∫ z, v (x+z) ∂B 0
  have mf (n) : Measurable (F n) := (StronglyMeasurable.integral_prod_right (ν:=B (g.step n))
    (f:=fun x z : Track => f n (x+z)) (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).measurable
  have mv : Measurable V := (StronglyMeasurable.integral_prod_right (ν:=B 0)
    (f:=fun x z : Track => v (x+z)) (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).measurable
  have hh : ∃ L, (∀ n x, ‖F n x‖ ≤ L) ∧ (∀ x, ‖V x‖ ≤ L) := by
    refine ⟨C * max D ((B 0).real univ), fun n x => ?_,fun x => ?_⟩
    · exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => u n _)).trans
        (mul_le_mul_of_nonneg_left ((d (Set.mem_range_self n)).trans (le_max_left _ _)) cp)
    · exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => y _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) cp)
  have h0 : Tendsto (fun n => ∫ x, F n x ∂A (g.step n)) atTop (𝓝 (∫ x, V x ∂A 0)) := by
    apply a.weak F V mf mv hh
    intro l x e
    exact b.weak (fun n z => f n (l n+z)) (fun z => v (x+z))
      (fun _ => by fun_prop) (by fun_prop) ⟨C,fun _ _ => u _ _,fun _ => y _⟩
      (fun p => t (e.add p))
  have iv : Integrable v (followX A B 0) := trackInt r y
  have iw (n) : Integrable (f n) (followX A B (g.step n)) := trackInt (m n) (u n)
  unfold followX at *
  simp_rw [integral_conv iv,fun n => integral_conv (iw n)]
  exact h0

end Marked
end
end

/-! BaseTrack -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def meshMu (f : ℝ → ℝ) (d : ℝ) := if 0 < d then discrete d f else dm f
def trackMap (b : Bool) (x : ℝ) : Track := (if b then x else 0, |x|)
def rail (f : ℝ → ℝ) (b : Bool) : Route := fun d => (meshMu f d).map (trackMap b)

variable {f : ℝ → ℝ}
theorem meshFin (p : Profile f) (d : ℝ) : IsFiniteMeasure (meshMu f d) := by
  unfold meshMu
  split
  · exact discrete_fin p ‹_›
  · exact dm_finite p.int p.nn

theorem trackCont (b) : Continuous (trackMap b) := by cases b <;> unfold trackMap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem snapClose (g : Grid) (x : ℝ) :
    Tendsto (fun n => snap (g.step n) x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact snap_distance (g.pos n) x) g.fine

theorem railOk (g : Grid) (p : Profile f) (b : Bool) : RouteOK g (rail f b) := by
  have := meshFin p
  have := dm_finite p.int p.nn
  have m := (trackCont b).measurable
  refine ⟨fun d => by unfold rail; infer_instance,fun d => ?_,?_⟩
  · rw [supportX,rail,ae_map_iff m.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards with x
    cases b <;> simp [trackMap]
  intro F v h r c t
  obtain ⟨C,u,y⟩ := c
  have a := tendsto_integral_of_dominated_convergence (μ:=dm f)
    (F:=fun n x => F n (trackMap b (snap (g.step n) x)))
    (f:=fun x => v (trackMap b x)) (fun _ => C)
    (fun n => ((h n).comp (m.comp (snap_meas _))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => u _ _)
    (ae_of_all _ fun x => t (((trackCont b).tendsto _).comp (snapClose g x)))
  have z : Tendsto (fun n => (g.step n * f 0) • F n (trackMap b 0)) atTop (𝓝 0) := by
    simpa using (g.fine.mul_const (f 0)).smul (t (tendsto_const_nhds (x:=trackMap b 0)))
  rw [rail,integral_map m.aemeasurable r.aestronglyMeasurable,meshMu,if_neg (by simp)]
  apply (show Tendsto _ _ (𝓝 (∫ x, v (trackMap b x) ∂dm f)) from
    (by simpa using a.add z : Tendsto (fun n =>
      (∫ x, F n (trackMap b (snap (g.step n) x)) ∂dm f) + (g.step n*f 0) • F n (trackMap b 0))
        atTop _)).congr
  intro n
  have i : Integrable (F n) (rail f b (g.step n)) := by
    have : IsFiniteMeasure (rail f b (g.step n)) := by unfold rail; infer_instance
    exact trackInt (h n) (u n)
  have j := (integrable_map_measure (h n).aestronglyMeasurable m.aemeasurable).mp i
  rw [rail,integral_map m.aemeasurable (h n).aestronglyMeasurable]
  rw [meshMu,if_pos (g.pos n),discrete] at j ⊢
  simp only [Function.comp_def] at j
  rw [integral_add_measure j.left_of_add_measure j.right_of_add_measure,
    integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (mul_nonneg (g.pos n).le (p.nn _)),
    integral_map (f:=fun x => F n (trackMap b x)) (snap_meas _).aemeasurable ((h n).comp m).aestronglyMeasurable]

end Marked
end
end

/-! MixTrack -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def blankX : Route := fun _ => 0
def addRoute (A B : Route) : Route := fun d => A d + B d
def scaleRoute (c : ℝ) (A : Route) : Route := fun d => ENNReal.ofReal c • A d
def poolX {ι : Type} (s : Finset ι) (A : ι → Route) : Route := fun d => ∑ i ∈ s, A i d

variable {g : Grid} {A B : Route}
theorem blankOK (g : Grid) : RouteOK g blankX :=
  ⟨fun d => by unfold blankX; infer_instance,fun d => by simp [blankX,supportX],
    fun _ _ _ _ _ _ => by simp [blankX]⟩

theorem addOK (a : RouteOK g A) (b : RouteOK g B) : RouteOK g (addRoute A B) := by
  have := a.fin
  have := b.fin
  refine ⟨fun d => by unfold addRoute; infer_instance,
    fun d => ae_add_measure_iff.mpr ⟨a.loc d,b.loc d⟩,?_⟩
  intro f v m r c t
  have h := (a.weak f v m r c t).add (b.weak f v m r c t)
  obtain ⟨C,u,y⟩ := c
  unfold addRoute
  simp_rw [integral_add_measure (trackInt (μ:=A 0) r y) (trackInt (μ:=B 0) r y),
    fun n => integral_add_measure (trackInt (μ:=A (g.step n)) (m n) (u n))
      (trackInt (μ:=B (g.step n)) (m n) (u n))]
  exact h

theorem tiltOK (c : ℝ) (a : RouteOK g A) : RouteOK g (scaleRoute c A) := by
  have := a.fin
  refine ⟨fun d => ⟨by rw [scaleRoute,Measure.smul_apply,smul_eq_mul]
                       exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,fun d => Measure.ae_smul_measure (a.loc d) _,?_⟩
  intro f v m r h t
  simp only [scaleRoute,integral_smul_measure]
  exact (a.weak f v m r h t).const_smul _

variable {ι : Type} {P : ι → Route} {s : Finset ι}
theorem poolOK (h : ∀ i ∈ s, RouteOK g (P i)) : RouteOK g (poolX s P) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [show poolX ∅ P = blankX by funext; simp [blankX,poolX]]; exact blankOK g
  | @insert i s f ih =>
    rw [show poolX (insert i s) P = addRoute (P i) (poolX s P) by
      funext d; simp [poolX,addRoute,sum_insert f]]
    exact addOK (h i (mem_insert_self ..)) (ih fun j l => h j (mem_insert_of_mem l))

theorem poolValue {α : Type} [MeasurableSpace α] {f : Track → α} (m : Measurable f)
    (s : Finset ι) (P : ι → Route) (d : ℝ) :
    (poolX s P d).map f = ∑ i ∈ s, (P i d).map f := by
  classical
  unfold poolX
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s f ih => rw [sum_insert f,sum_insert f,Measure.map_add _ _ m,ih]

def centreX (A : Route) (d : ℝ) := (A d).map Prod.fst
def reachX (A : Route) (d : ℝ) := (A d).map Prod.snd

theorem centreConv (a : RouteOK g A) (b : RouteOK g B) (d : ℝ) :
    centreX (followX A B) d = centreX A d ∗ centreX B d := by
  have := a.fin
  have := b.fin
  exact Measure.map_conv_continuousLinearMap (μ:=A d) (ν:=B d) (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem reachConv (a : RouteOK g A) (b : RouteOK g B) (d : ℝ) :
    reachX (followX A B) d = reachX A d ∗ reachX B d := by
  have := a.fin
  have := b.fin
  exact Measure.map_conv_continuousLinearMap (μ:=A d) (ν:=B d) (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem centreRail (f : ℝ → ℝ) (d : ℝ) : centreX (rail f true) d = meshMu f d := by
  rw [centreX,rail,Measure.map_map measurable_fst (trackCont _).measurable]
  exact Measure.map_id

theorem holdRail (f : ℝ → ℝ) (d : ℝ) :
    centreX (rail f false) d = meshMu f d univ • Measure.dirac 0 := by
  rw [centreX,rail,Measure.map_map measurable_fst (trackCont _).measurable]
  exact Measure.map_const _ _

def extent (f : ℝ → ℝ) (d : ℝ) := (meshMu f d).map (fun x => |x|)

theorem reachRail (f : ℝ → ℝ) (b : Bool) (d : ℝ) :
    reachX (rail f b) d = extent f d := by
  rw [reachX,rail,Measure.map_map measurable_snd (trackCont _).measurable]
  rfl

end Marked
end
end

#print Marked.RouteOK
#check Marked.stableMass
#print axioms Marked.stableMass
#check Marked.supportConv
#print axioms Marked.supportConv
#check Marked.trackInt
#print axioms Marked.trackInt
#check Marked.stableConv
#print axioms Marked.stableConv
#check Marked.meshFin
#print axioms Marked.meshFin
#check Marked.trackCont
#print axioms Marked.trackCont
#check Marked.snapClose
#print axioms Marked.snapClose
#check Marked.railOk
#print axioms Marked.railOk
#check Marked.blankOK
#print axioms Marked.blankOK
#check Marked.addOK
#print axioms Marked.addOK
#check Marked.tiltOK
#print axioms Marked.tiltOK
#check Marked.poolOK
#print axioms Marked.poolOK
#check Marked.poolValue
#print axioms Marked.poolValue
#check Marked.centreConv
#print axioms Marked.centreConv
#check Marked.reachConv
#print axioms Marked.reachConv
#check Marked.centreRail
#print axioms Marked.centreRail
#check Marked.holdRail
#print axioms Marked.holdRail
#check Marked.reachRail
#print axioms Marked.reachRail
