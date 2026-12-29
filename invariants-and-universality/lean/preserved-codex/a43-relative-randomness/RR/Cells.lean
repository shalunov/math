import RR.Simulation
open MeasureTheory Set Filter
open scoped Classical ENNReal symmDiff
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder bitCylinder_isClopen originalFairPrefix844)
open InvariantsUniversality.InvariantChoice.FiniteHead
namespace RR.Cells
noncomputable section

def cell (n : ℕ) (v : Tape) := bitCylinder (fun i : Fin n => v i)
theorem here (n : ℕ) (v : Tape) : v ∈ cell n v := fun _ => rfl
theorem cell_meas (n : ℕ) (v : Tape) : MeasurableSet (cell n v) :=
  (bitCylinder_isClopen _).1.measurableSet
theorem cell_mass (n : ℕ) (v : Tape) : fairHaar.real (cell n v) = ((2:ℝ)^n)⁻¹ := by
  rw [Measure.real,cell,bitCylinder,originalFairPrefix844]
  simp
theorem same {n : ℕ} {v w : Tape} (h : ∀ i < n, v i = w i) : cell n v = cell n w :=
  congrArg bitCylinder (funext fun i => h i i.isLt)

theorem partition_bound {n : ℕ} {S Z : Set Tape} (s : PrefixDetermined n S)
    (z : MeasurableSet Z) (c : ℝ)
    (h : ∀ v ∈ S, fairHaar.real (Z ∩ cell n v) ≤ c * fairHaar.real (cell n v)) :
    fairHaar.real (Z ∩ S) ≤ c * fairHaar.real S := by
  let D := Finset.univ.filter (fun a : Fin n → Bool => ∃ v ∈ S, ∀ i : Fin n, v i = a i)
  have e : S = ⋃ a ∈ D, bitCylinder a := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro u
      exact ⟨fun i => x i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,u,fun _ => rfl⟩,fun _ => rfl⟩
    rintro ⟨a,t,w⟩
    obtain ⟨v,y,g⟩ := (Finset.mem_filter.mp t).2
    exact (s v x fun i l => (g ⟨i,l⟩).trans (w ⟨i,l⟩).symm).mp y
  have d : (↑D : Set (Fin n → Bool)).PairwiseDisjoint bitCylinder := by
    intro a _ b _ u
    exact Set.disjoint_left.mpr fun x v w => u (funext fun i => (v i).symm.trans (w i))
  have k : (↑D : Set (Fin n → Bool)).PairwiseDisjoint (fun a => Z ∩ bitCylinder a) :=
    fun a ha b hb u => (d ha hb u).mono inter_subset_right inter_subset_right
  have b (a : Fin n → Bool) : MeasurableSet (bitCylinder a) :=
    (bitCylinder_isClopen _).1.measurableSet
  rw [e,inter_iUnion]
  simp only [inter_iUnion]
  rw [measureReal_biUnion_finset k (fun a _ => z.inter (b a)),
    measureReal_biUnion_finset d (fun a _ => b a),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a t
  obtain ⟨v,y,g⟩ := (Finset.mem_filter.mp t).2
  rw [← funext g]
  exact h v y

theorem small_of_local {Z : Set Tape} (z : MeasurableSet Z)
    {c : ℝ} (cp : 0 ≤ c) (cl : c < 1)
    (h : ∀ n v, fairHaar.real (Z ∩ cell n v) ≤ c * fairHaar.real (cell n v)) :
    fairHaar Z = 0 := by
  by_contra u
  have a : 0 < fairHaar.real Z := ENNReal.toReal_pos u (measure_ne_top _ _)
  have p : 0 < (1-c)*fairHaar.real Z/3 := by positivity
  obtain ⟨n,S,d,e⟩ := finite_read_approximates_borel_event z p
  have y : fairHaar.real (Z ∆ S) < (1-c)*fairHaar.real Z/3 := by
    have t := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr e
    rwa [ENNReal.toReal_ofReal p.le] at t
  have i : fairHaar.real Z ≤ fairHaar.real (Z ∩ S) + fairHaar.real (Z ∆ S) :=
    (measureReal_mono (show Z ⊆ (Z ∩ S) ∪ (Z ∆ S) from fun x hx =>
      or_iff_not_imp_left.mpr fun l => .inl ⟨hx,fun g => l ⟨hx,g⟩⟩)).trans (measureReal_union_le _ _)
  have j : fairHaar.real S ≤ fairHaar.real Z + fairHaar.real (Z ∆ S) :=
    (measureReal_mono (show S ⊆ Z ∪ (Z ∆ S) from fun x hx =>
      or_iff_not_imp_left.mpr fun l => .inr ⟨hx,l⟩)).trans (measureReal_union_le _ _)
  have k := (partition_bound d z c (fun v _ => h n v)).trans (mul_le_mul_of_nonneg_left j cp)
  have l := mul_le_mul_of_nonneg_right cl.le (measureReal_nonneg (μ:=fairHaar) (s:=Z ∆ S))
  linarith

variable (D : Set Tape → Prop)
def hit (n : ℕ) := {v | D (cell n v)}
def early (n : ℕ) := {v | ∃ i < n, D (cell i v)}
def accept := {v | ∃ n, D (cell n v)}

theorem hit_prefix (n : ℕ) : PrefixDetermined n (hit D n) := by
  intro x y h
  simp only [hit,Set.mem_ofPred_eq,same h]
theorem early_prefix (n : ℕ) : PrefixDetermined n (early D n) := by
  intro x y h
  exact exists_congr fun i => and_congr_right fun l => by
    rw [same (n:=i) (v:=x) (w:=y) (fun j t => h j (t.trans l))]

theorem accept_meas : MeasurableSet (accept D) := by
  have e : accept D = ⋃ n, hit D n := by ext v; simp [accept,hit]
  rw [e]
  exact MeasurableSet.iUnion fun n => (prefixDetermined_open (hit_prefix D n)).measurableSet

theorem false_bound {Z : Set Tape} (z : MeasurableSet Z) {c : ℝ} (cp : 0 ≤ c)
    (h : ∀ n v, D (cell n v) → fairHaar.real (Z ∩ cell n v) ≤ c * fairHaar.real (cell n v)) :
    fairHaar.real (Z ∩ accept D) ≤ c := by
  have u (n : ℕ) : fairHaar.real (Z ∩ early D n) ≤ c * fairHaar.real (early D n) := by
    induction n with
    | zero => simp [early]
    | succ n ih =>
      let R := hit D n \ early D n
      have t : PrefixDetermined n R := fun x y f =>
        and_congr (hit_prefix D n x y f) (not_congr (early_prefix D n x y f))
      have w := partition_bound t z c (fun v g => h n v g.1)
      have m := (prefixDetermined_open t).measurableSet
      have e : early D (n+1) = early D n ∪ R := by
        ext v
        simp only [early,hit,R,mem_union,Set.mem_sdiff,Set.mem_ofPred_eq]
        rw [Nat.exists_lt_succ_right]
        by_cases g : ∃ i < n, D (cell i v) <;> simp [g]
      have a : Disjoint (early D n) R := disjoint_sdiff_self_right
      rw [e,inter_union_distrib_left,measureReal_union (a.mono inter_subset_right inter_subset_right)
        (z.inter m),measureReal_union a m,mul_add]
      exact add_le_add ih w
  have l : Monotone (fun n => Z ∩ early D n) := by
    rintro i j a x ⟨t,k,g,b⟩
    exact ⟨t,k,g.trans_le a,b⟩
  have e : (⋃ n, Z ∩ early D n) = Z ∩ accept D := by
    ext v
    simp only [mem_iUnion,mem_inter_iff,early,accept,Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,a,i,_,b⟩ => ⟨a,i,b⟩,fun ⟨a,i,b⟩ => ⟨i+1,a,i,Nat.lt_succ_self _,b⟩⟩
  have a := tendsto_measure_iUnion_atTop (μ:=fairHaar) l
  rw [e] at a
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp a)
  exact Eventually.of_forall fun n => (u n).trans (mul_le_of_le_one_right cp
    ((measureReal_mono (subset_univ _)).trans (by simp)))

theorem true_ae {Y : Set Tape} (y : MeasurableSet Y) {c : ℝ} (cp : 0 ≤ c) (cl : c < 1)
    (h : ∀ n v, ¬D (cell n v) → fairHaar.real (Y ∩ cell n v) ≤ c * fairHaar.real (cell n v)) :
    ∀ᵐ v ∂fairHaar, v ∈ Y → v ∈ accept D := by
  have t : fairHaar (Y \ accept D) = 0 := by
    apply small_of_local (y.diff (accept_meas D)) cp cl
    intro n v
    by_cases a : D (cell n v)
    · have g : (Y \ accept D) ∩ cell n v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨⟨_,b⟩,k⟩
        exact b ⟨n,by rwa [same (v:=x) (w:=v) (n:=n) (fun i l => k ⟨i,l⟩)]⟩
      rw [g,measureReal_empty]
      exact mul_nonneg cp measureReal_nonneg
    exact (measureReal_mono (show (Y \ accept D) ∩ cell n v ⊆ Y ∩ cell n v from fun _ hx => ⟨hx.1.1,hx.2⟩)).trans (h n v a)
  rw [ae_iff]
  exact measure_mono_null (fun _ u => not_imp.mp u) t

end
end RR.Cells
