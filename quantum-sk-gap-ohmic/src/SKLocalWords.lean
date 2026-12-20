module
public import SKThermalMove

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
noncomputable def Word.enlarge (h : T ⊆ S) : Word T → Word S
  | .base A m => .base A (support_mono h m)
  | .mul a b => .mul (a.enlarge h) (b.enlarge h)
  | .adj a => .adj (a.enlarge h)
  | .ad a => .ad (a.enlarge h)

theorem enlarge_eval (Γ : ℝ) (J : Bonds n) (w : Word T) (h : T ⊆ S) :
    (w.enlarge h).eval Γ J = w.eval Γ J := by
  induction w <;> simp_all only [Word.enlarge,Word.eval]

theorem enlarge_order (w : Word T) (h : T ⊆ S) : (w.enlarge h).order = w.order := by
  induction w <;> simp_all only [Word.enlarge,Word.order]

def unitWord (S : Finset (Fin n)) : Word S := .base 1 .one

structure LocalWord (n k : ℕ) where
  atSite : ∀ i : Fin n, Word {i}
  deg : ∀ i, (atSite i).order = k

variable {k l : ℕ}

def LocalWord.next (a : LocalWord n k) : LocalWord n (k+1) :=
  ⟨fun i => .ad (a.atSite i),by intro i;rw [Word.order,a.deg]⟩

def LocalWord.dag (a : LocalWord n k) : LocalWord n k :=
  ⟨fun i => .adj (a.atSite i),a.deg⟩

def LocalWord.times (a : LocalWord n k) (b : LocalWord n l) : LocalWord n (k+l) :=
  ⟨fun i => .mul (a.atSite i) (b.atSite i),by intro i;rw [Word.order,a.deg,b.deg]⟩

def localZ (n : ℕ) : LocalWord n 0 :=
  ⟨fun i => .base (Z i) (.z (by simp)),fun _ => rfl⟩

def LocalWord.mat (a : LocalWord n k) (Γ : ℝ) (J : Bonds n) (i : Fin n) :=
  (a.atSite i).eval Γ J

def LocalWord.avg (a : LocalWord n k) (Γ : ℝ) (J : Bonds n) :=
  (n:ℂ)⁻¹ • ∑ i, a.mat Γ J i

theorem next_avg (a : LocalWord n k) (Γ : ℝ) (J : Bonds n) :
    a.next.avg Γ J = delta Γ J (a.avg Γ J) := by
  simp only [LocalWord.avg,LocalWord.mat,LocalWord.next,Word.eval,delta,Matrix.mul_smul,
    Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,smul_sub]

theorem dag_avg (a : LocalWord n k) (Γ : ℝ) (J : Bonds n) :
    a.dag.avg Γ J = star (a.avg Γ J) := by
  simp only [LocalWord.avg,LocalWord.mat,LocalWord.dag,Word.eval,star_smul,star_sum,
    star_inv₀,star_natCast]

def atPair (a : LocalWord n k) (b : LocalWord n l) (i j : Fin n) :
    Word ({i,j} : Finset (Fin n)) :=
  .mul ((a.atSite i).enlarge (by simp)) ((b.atSite j).enlarge (by simp))

theorem pair_eval (a : LocalWord n k) (b : LocalWord n l) (i j : Fin n) (Γ : ℝ) (J : Bonds n) :
    (atPair a b i j).eval Γ J = a.mat Γ J i * b.mat Γ J j := by
  rw [atPair,Word.eval,enlarge_eval,enlarge_eval];rfl

theorem pair_deg (a : LocalWord n k) (b : LocalWord n l) (i j : Fin n) :
    (atPair a b i j).order = k+l := by
  rw [atPair,Word.order,enlarge_order,enlarge_order,a.deg,b.deg]

theorem pair_size (i j : Fin n) : ({i,j} : Finset (Fin n)).card ≤ 2 := by
  simpa using card_insert_le i ({j} : Finset (Fin n))

def fixedBound (Γ β : ℝ) (k : ℕ) :=
  gevreyC Γ β 2 ^ k * (k.factorial : ℝ)^2 + errorK Γ β 2 k

theorem fixed_nn (Γ β : ℝ) (k : ℕ) : 0 ≤ fixedBound Γ β k :=
  add_nonneg (mul_nonneg (pow_nonneg (gevrey_nn ..) _) (sq_nonneg _)) (error_nn ..)

theorem fixed_word {Γ β : ℝ} (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (w : Word S) (h : S.card ≤ 2) :
    ‖averaged Γ β (fun J => w.eval Γ J)‖ ≤ fixedBound Γ β w.order := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (gevrey_at hn hg hb w h).trans (add_le_add le_rfl (div_le_self (error_nn ..) t))

-- REPORTS
end SK
end
end
#check SK.enlarge_eval
#print axioms SK.enlarge_eval
#check SK.enlarge_order
#print axioms SK.enlarge_order
#check SK.next_avg
#print axioms SK.next_avg
#check SK.dag_avg
#print axioms SK.dag_avg
#check SK.pair_eval
#print axioms SK.pair_eval
#check SK.pair_deg
#print axioms SK.pair_deg
#check SK.pair_size
#print axioms SK.pair_size
#check SK.fixed_nn
#print axioms SK.fixed_nn
#check SK.fixed_word
#print axioms SK.fixed_word
