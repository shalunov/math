module
public import SKMWickUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Fin m → ℝ} {Y : J → Fin m → ℝ} {Q : Fin m → Fin m → ℝ}
variable {ν : Measure (Fin m)} [IsProbabilityMeasure ν]

def fieldSpin (β y x : ℝ) := y*x - β^2/2*x^2

def fieldSite (β : ℝ) (X : Kern) (u : Fin n → ℝ) (p : History n) :=
  localMark β X p + ∑ i, fieldSpin β (u i) (timeMean β i p)

def fieldRail (β : ℝ) (X : Kern) (u : Fin n → ℝ) (p : Rail n) :=
  railMark X p + ∑ i, fieldSpin β (u i) (railMean i p)

theorem field_rail_meas (β : ℝ) (X : Kern) (u : Fin n → ℝ) :
    Measurable (fieldRail β X u) :=
  (railMark_m X n).add (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.mul (rail_mean_meas i)).sub (measurable_const.mul ((rail_mean_meas i).pow_const 2)))

theorem field_rail (hb : 0 < β) (X : Kern) (u : Fin n → ℝ) (p : History n) :
    fieldRail β X u (rail β p) = fieldSite β X u p := by
  have e (i : Fin n) : railMean i (rail β p) = timeMean β i p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact congrArg (fun x => s x i) (unrollRail_rail hb.le p ⟨ht.1.le,ht.2⟩)
  simp only [fieldRail,railMark_eq hb.le,e,fieldSite,localMark]

theorem field_stitch (hb : 0 < β) (X : Kern) (hm : 0 < m) (hn : 0 < n)
    (u : Fin (m+n) → ℝ) (p : Duo m n) :
    fieldRail β X u (stitch β p) =
      fieldSite β X (u ∘ Fin.castAdd n) p.1 + fieldSite β X (u ∘ Fin.natAdd m) p.2 := by
  have a (i : Fin m) : railMean (Fin.castAdd n i) (stitch β p) = timeMean β i p.1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [unrollRail_stitch hb.le p ⟨ht.1.le,ht.2⟩]
    simp [s,spin,tensorSite]
  have b (i : Fin n) : railMean (Fin.natAdd m i) (stitch β p) = timeMean β i p.2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [unrollRail_stitch hb.le p ⟨ht.1.le,ht.2⟩]
    simp [s,spin,tensorSite]
  rw [fieldRail,mark_adds hb.le hm hn,Fin.sum_univ_add]
  simp only [a,b,fieldSite,localMark,Function.comp_apply]
  ring

theorem field_factor (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hm : 0 < m) (hn : 0 < n)
    (u : Fin (m+n) → ℝ) :
    expoZ (freeLoops (m+n) Γ β) (fieldSite β X u) =
      expoZ (freeLoops m Γ β) (fieldSite β X (u ∘ Fin.castAdd n)) *
      expoZ (freeLoops n Γ β) (fieldSite β X (u ∘ Fin.natAdd m)) := by
  have := free_prob hg hb m
  have := free_prob hg hb n
  have e : expoZ (freeLoops (m+n) Γ β) (fieldSite β X u) =
      ∫ p, Real.exp (fieldRail β X u p) ∂(freeLoops (m+n) Γ β).map (rail β) := by
    rw [integral_map (rail_m β).aemeasurable (field_rail_meas β X u).exp.aestronglyMeasurable]
    simp_rw [field_rail hb]
    rfl
  rw [e,free_block_law hg hb,integral_map (stitch_m β).aemeasurable
    (field_rail_meas β X u).exp.aestronglyMeasurable]
  simp_rw [field_stitch hb X hm hn,Real.exp_add]
  exact integral_prod_mul (fun p => Real.exp (fieldSite β X (u ∘ Fin.castAdd n) p))
    (fun p => Real.exp (fieldSite β X (u ∘ Fin.natAdd m) p))

theorem terminal_single (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) 
    (u : Fin 1 → ℝ) :
    expoZ (freeLoops 1 Γ β) (fieldSite β X u) =
      Real.exp (∑ i, terminalLog Γ β X 1 (u i)) := by

    have := free_prob hg hb 1
    let B := fun p : History 1 => u 0*timeMean β 0 p + inner ℝ X (Qblock β p)
      - β^2*1/2*timeMean β 0 p^2
    have v : Tame B := by
      have t := mean_tame (n:=1) β 0
      have a : Tame (fun p : History 1 => inner ℝ X (Qblock β p)) := by
        convert local_tilt_tame β X 1 using 1
        funext p
        simp [localMark]
      convert tame_add (tame_add (tame_mul (tame_const (u 0)) t) a)
        (tame_mul (tame_const (-(β^2*1/2))) (tame_mul t t)) using 1
      funext p
      dsimp [B]
      ring
    have e : fieldSite β X u = B := by
      funext p
      simp [B,fieldSite,localMark,fieldSpin]
      ring
    rw [e,Fin.sum_univ_one,terminalLog,Real.exp_log (expo_pos v)]
theorem terminal_product (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n)
    (u : Fin n → ℝ) :
    expoZ (freeLoops n Γ β) (fieldSite β X u) =
      Real.exp (∑ i, terminalLog Γ β X 1 (u i)) := by
  induction n,hn using Nat.le_induction with
  | base => exact terminal_single hg hb X u
  | succ n hn ih =>
    rw [field_factor hg hb X hn one_pos,ih,terminal_single hg hb X,Fin.sum_univ_add,Real.exp_add]
    rfl

-- REPORTS
end SK
end
end
#check SK.field_rail_meas
#print axioms SK.field_rail_meas
#check SK.field_rail
#print axioms SK.field_rail
#check SK.field_stitch
#print axioms SK.field_stitch
#check SK.field_factor
#print axioms SK.field_factor
#check SK.terminal_single
#print axioms SK.terminal_single
#check SK.terminal_product
#print axioms SK.terminal_product
