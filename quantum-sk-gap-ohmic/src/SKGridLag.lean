module
public import SKGridLip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

def origin (hb : 0 < β) : Tick β := ⟨0,⟨le_rfl,hb.le⟩,⟨0,0⟩,by simp [node]⟩
def lastTick (hb : 0 < β) : Tick β := ⟨β,⟨hb.le,le_rfl⟩,⟨0,2^0⟩,node_top β 0⟩

theorem grid_lag (hl : GridLimit hg hb μ) (a b d : Tick β)
    (hd : 0 < d.val) (e : a.val+d.val = b.val) (h : b.val < β) :
    ∀ᵐ z ∂(μ : Measure _), readQ z a b = readQ z (origin hb) d := by
  obtain ⟨N,hN,hT⟩ := hl.subsequence
  let f := fun z : GridSpace β => |readQ z a b-readQ z (origin hb) d|^2
  have hf : Continuous f := ((read_cont a b).sub (read_cont (origin hb) d)).abs.pow 2
  have t := grid_test hT hf
  have l := (original_stationarity hg hd a.property.1.1 (e.trans_lt h)).comp hN
  have eq (n : ℕ) : (∫ p, f (observeGrid β p) ∂annealed n Γ β) =
      ∫ g : Sample n, (∫ p, |sampleY p a d - sampleY p 0 d|^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n := by
    rw [annealed_integral hg hb.le (grid_int hg hb _ hf)]
    have i (p : History n) : f (observeGrid β p) = |sampleY p a d - sampleY p 0 d|^2 := by
      change |Q p a b - Q p 0 d|^2 = _
      rw [← Q_lag,← Q_lag,zero_add,e]
    simp_rw [i]
  simp_rw [eq] at t
  have z := tendsto_nhds_unique t l
  have p := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => show 0 ≤ f x from sq_nonneg _))
    (hf.integrable_of_hasCompactSupport (μ := (μ : Measure _)) (HasCompactSupport.of_compactSpace _))).mp z
  filter_upwards [p] with x hx
  simpa [f,sub_eq_zero] using hx

structure GridGood (Γ : ℝ) (hb : 0 < β) (z : GridSpace β) : Prop where
  sym : ∀ a v, readQ z a v = readQ z v a
  diag : ∀ a, readQ z a a = 1
  seam : ∀ v, readQ z (lastTick hb) v = readQ z (origin hb) v
  lip : ∀ a b v, |readQ z a v-readQ z b v| ≤ 2*Γ*|a.val-b.val|
  lag : ∀ a b d : Tick β, 0 < d.val → a.val+d.val = b.val → b.val < β →
    readQ z a b = readQ z (origin hb) d

theorem grid_good (hl : GridLimit hg hb μ) : ∀ᵐ z ∂(μ : Measure _), GridGood Γ hb z := by
  have s (a v : Tick β) : ∀ᵐ z ∂(μ : Measure _), readQ z a v = readQ z v a :=
    grid_closed hl (isClosed_eq (read_cont a v) (read_cont v a))
      (fun _ _ _ => Eventually.of_forall fun _ => Q_symm ..)
  have i (a : Tick β) : ∀ᵐ z ∂(μ : Measure _), readQ z a a = 1 :=
    grid_closed hl (isClosed_eq (read_cont a a) continuous_const)
      (fun _ hn _ => Eventually.of_forall fun _ => Q_diag hn ..)
  have t (v : Tick β) : ∀ᵐ z ∂(μ : Measure _), readQ z (lastTick hb) v = readQ z (origin hb) v := by
    apply grid_closed hl (isClosed_eq (read_cont _ _) (read_cont _ _))
    intro n hn d
    filter_upwards [closed_history d Γ β] with p hp
    change Q p β v = Q p 0 v
    rw [Q,Q,hp.2.2.1,hp.2.2.2.1]
  have g (a b d : Tick β) : ∀ᵐ z ∂(μ : Measure _), 0 < d.val → a.val+d.val = b.val →
      b.val < β → readQ z a b = readQ z (origin hb) d := by
    simp only [ae_all_iff]
    exact grid_lag hl a b d
  have pair := ae_all_iff.mpr (fun a => ae_all_iff.mpr (s a))
  have l := ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (grid_lip hl a b)))
  have u := ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (g a b)))
  filter_upwards [pair,ae_all_iff.mpr i,ae_all_iff.mpr t,l,u] with z A B C D E
  exact ⟨A,B,C,D,E⟩

-- REPORTS
end SK
end
end
#check SK.grid_lag
#print axioms SK.grid_lag
#check SK.grid_good
#print axioms SK.grid_good
