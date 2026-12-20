module
public import SKFBend

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable {L : ℝ}

def inMass (w : ℕ → ℝ) := ∀ i, w i ∈ Set.Icc (0:ℝ) 1

theorem slab_unit [IsProbabilityMeasure α] (k : ℕ) : inMass (slabMass α k) :=
  fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩

theorem tower_cut (w : ℕ → ℝ) (s : ℝ) (F : ℝ → ℝ) {m n : ℕ} (p : m ≤ n) :
    heatTower w (fun _ => s) n F =
      heatTower w (fun _ => s) m (heatTower (fun j => w (j+m)) (fun _ => s) (n-m) F) :=
  (suffix_full _ _ _ p).symm

theorem tower_osc (h : controlledLog C F) (j : bend F L)
    (p : inMass w) (s : ℝ) (m n : ℕ) (x : ℝ) :
    heatTower w (fun _ => s) m F x ≤ heatTower w (fun _ => s) n F x +
      heatModulus (L*Real.sqrt (|((m:ℝ) - n)*s^2|)) := by
  have a (i) : 0 ≤ w i := (p i).1
  have z {l b : ℕ} (e : l ≤ b) :
      |heatTower w (fun _ => s) b F x - heatTower w (fun _ => s) l F x| ≤
        heatModulus (L*Real.sqrt (|((b:ℝ)-l)*s^2|)) := by
    have t : Real.sqrt (|((b:ℝ)-l)*s^2|)^2 = (↑(b-l:ℕ):ℝ)*s^2 := by
      rw [Real.sq_sqrt (abs_nonneg _),Nat.cast_sub e,abs_of_nonneg
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast e)) (sq_nonneg _))]
    have v := bend_steps (w:=fun i => w (i+l)) h j (fun _ => p _) _ t
    rw [tower_cut w s F e]
    obtain ⟨_,g⟩ := heat_tree_control (w:=fun i => w (i+l)) (b-l) (fun _ => s) h (fun _ => a _)
    rw [abs_sub_le_iff]
    constructor
    · exact sub_le_iff_le_add'.mpr (tower_le g h a (fun _ => le_rfl) (fun _ => s) l
        (fun y => sub_le_iff_le_add'.mp (abs_le.mp (v y)).2) x)
    exact sub_le_iff_le_add'.mpr (tower_le h g a (fun _ => le_rfl) (fun _ => s) l
      (fun y => by linarith [(abs_le.mp (v y)).1]) x)
  rcases le_total n m with e|e
  · exact sub_le_iff_le_add'.mp (abs_le.mp (z e)).2
  rw [abs_mul,abs_sub_comm,←abs_mul]
  linarith [(abs_le.mp (z e)).1]

theorem bend_delay (h : controlledLog C F) (j : bend F L) (a : inMass w)
    (k : ℕ) (s x : ℝ) :
    heatTower w (fun _ => s) k F x ≤
      heatTower (delayMass w) (fun _ => s) k F x + 2*heatModulus (L*s) := by
  have p (i) := (a i).1
  obtain ⟨A,g⟩ := heat_tree_control k (fun _ => s) h p
  have b := bend_first g (bend_tower h j p _ _) s x
  have u := delay_nn p
  have e : massStep 0 s (heatTower w (fun _ => s) k F) =
      heatTower (delayMass w) (fun _ => s) (k+1) F := by
    rw [heat_from_left]; rfl
  rw [e] at b
  have t := tower_le (heat_step_bound h s (u k)) h u (fun i => le_rfl) (fun _ => s) k
    (fun y => bend_last h j (u k) (by cases k;exact zero_le_one;exact (a _).2) s y) x
  change heatTower (delayMass w) (fun _ => s) (k+1) F x ≤ _ at t
  linarith only [t,b]

def width (β : ℝ) (k : ℕ) := β/Real.sqrt ((k:ℝ)+1)
def prefixPrice (β : ℝ) (α : Measure ↥Band) (k i : ℕ) (F : ℝ → ℝ) :=
  heatTower (slabMass α k) (fun _ => width β k) i F 0

theorem prefix_cross [IsProbabilityMeasure α] (h : controlledLog C F) (j : bend F L)
    (β : ℝ) (k i m l : ℕ) :
    prefixPrice β α k i F ≤ prefixPrice β α m l F +
      heatModulus (L*Real.sqrt (|((level k i - level m l)*β^2)|)) +
      2*heatModulus (L*width β k) := by
  have a (i) : 0 ≤ slabMass α k i := measureReal_nonneg
  have b (i) : 0 ≤ slabMass α m i := measureReal_nonneg
  have z := subscale β m k
  rw [mul_comm (Real.sqrt ((m:ℝ)+1))] at z
  unfold prefixPrice
  apply (bend_delay h j (slab_unit _) _ _ _).trans
  apply add_le_add_left
  let s := β/(Real.sqrt ((k:ℝ)+1)*Real.sqrt ((m:ℝ)+1))
  have v : (level k i - level m l)*β^2 =
      ((↑(i*(m+1):ℕ):ℝ) - ↑(l*(k+1):ℕ))*s^2 := by
    unfold s level
    rw [div_pow β,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast;field_simp
  unfold width
  rw [← tower_refine h (delay_nn a) _ (subscale β k m),←tower_refine h b _ z,v]
  refine le_trans ?_ (tower_osc h j (w:=repeatMass (k+1) (slabMass α m))
    (fun _ => slab_unit _ _) s (i*(m+1)) (l*(k+1)) 0)
  simpa only [add_zero] using tower_le (w:=repeatMass (m+1) (delayMass (slabMass α k))) h h
    (fun _ => delay_nn a _) (cross_law (α:=α) k m) (fun _ => s) (i*(m+1))
    (E:=0) (fun _ => le_add_of_nonneg_right le_rfl) 0
-- REPORTS
end SK
end
end
#check SK.slab_unit
#print axioms SK.slab_unit
#check SK.tower_cut
#print axioms SK.tower_cut
#check SK.tower_osc
#print axioms SK.tower_osc
#check SK.bend_delay
#print axioms SK.bend_delay
#check SK.prefix_cross
#print axioms SK.prefix_cross
