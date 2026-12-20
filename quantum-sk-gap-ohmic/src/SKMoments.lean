module
public import SKMotionLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
open Matrix
noncomputable def spins (n : ℕ) : (k : ℕ) → LocalWord n k
  | 0 => localZ n
  | k+1 => (spins n k).next

theorem spins_zero (Γ : ℝ) (J : Bonds n) (i : Fin n) : (spins n 0).mat Γ J i = Z i := rfl

theorem spins_succ (Γ : ℝ) (J : Bonds n) (i : Fin n) (k : ℕ) :
    (spins n (k+1)).mat Γ J i = delta Γ J ((spins n k).mat Γ J i) := rfl

theorem delta_product (Γ : ℝ) (J : Bonds n) (A B : Mat (Cube n)) :
    delta Γ J (A*B) = delta Γ J A * B + A * delta Γ J B := by
  simp only [delta,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem product_next {k l : ℕ} (a : LocalWord n k) (b : LocalWord n l) (Γ : ℝ) (J : Bonds n) :
    (a.times b).next.avg Γ J =
      (a.next.times b).avg Γ J + (a.times b.next).avg Γ J := by
  simp only [LocalWord.avg,LocalWord.mat,LocalWord.times,LocalWord.next,Word.eval,
    delta_product,sum_add_distrib,smul_add]

theorem average_leibniz {k l m : ℕ} {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (a : LocalWord n k) (b : LocalWord n l) (c : LocalWord n m) :
    prodAvg Γ β a (b.times c).next =
      prodAvg Γ β a (b.next.times c) + prodAvg Γ β a (b.times c.next) := by
  have e : expectation Γ β (fun J => a.avg Γ J * (b.times c).next.avg Γ J) =
      fun J => expectation Γ β (fun P => a.avg Γ P * (b.next.times c).avg Γ P) J +
        expectation Γ β (fun P => a.avg Γ P * (b.times c.next).avg Γ P) J := by
    funext J
    simp only [expectation,product_next,mul_add,trace_add]
  unfold prodAvg averaged
  rw [e,integral_add (pair_assembly hg hb a (b.next.times c)).1
    (pair_assembly hg hb a (b.times c.next)).1]

abbrev Moments := ℕ → ℕ → ℕ → ℂ

def mom (Γ β : ℝ) (n : ℕ) (alt : Bool) : Moments := fun a b c =>
  mean2 fun i j => averaged Γ β fun J =>
    Z i * ((spins n a).mat Γ J (if alt then j else i) *
      (spins n b).mat Γ J (if alt then i else j)) * (spins n c).mat Γ J j

theorem grouped_mean {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (n a b c : ℕ) :
    mom Γ β n false a b c =
    prodAvg Γ β ((localZ n).times (spins n a)) ((spins n b).times (spins n c)) := by
  rw [(pair_assembly hg hb _ _).2,mom]
  apply congrArg mean2
  funext i j
  rw [pairE]
  apply congrArg (averaged Γ β)
  funext J
  change Z i * ((spins n a).mat Γ J i * (spins n b).mat Γ J j) * (spins n c).mat Γ J j =
    (Z i * (spins n a).mat Γ J i) * ((spins n b).mat Γ J j * (spins n c).mat Γ J j)
  simp only [Matrix.mul_assoc]

theorem shift_moment {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β) (a b c : ℕ) :
    Tendsto (fun n => mom Γ β n false a (b+1) c + mom Γ β n false a b (c+1)) atTop (𝓝 0) := by
  simp_rw [grouped_mean hg hb.le]
  have q := moving_right hg hb (fun n => (localZ n).times (spins n a))
    (fun n => (spins n b).times (spins n c))
  simp_rw [average_leibniz hg hb.le] at q
  exact q


theorem reordering {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a b c : ℕ) :
    Tendsto (fun n => mom Γ β n false a b c - mom Γ β n true b a c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := exchangeCost Γ β (0+(a+b)+c))).div_atTop
      tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let u := fun i j : Fin n => (Word.base (S := {i,j}) (Z i) (.z (by simp)))
  let v := fun i j : Fin n => ((spins n c).atSite j).enlarge
    (show ({j} : Finset (Fin n)) ⊆ {i,j} by simp)
  have q := avg_swap hn hg hb u v (spins n a) (spins n b) (s := 0+(a+b)+c)
    (by intro i j;rw [show (v i j).order = c by unfold v;rw [enlarge_order,LocalWord.deg]];rfl)
  change ‖mom Γ β n false a b c - mom Γ β n true b a c‖ ≤ _
  rw [mom,mom,mean_sub]
  unfold swapGap fourProd at q
  simp only [v,enlarge_eval] at q
  exact q

-- REPORTS
end SK
end
end
#check SK.spins_zero
#print axioms SK.spins_zero
#check SK.spins_succ
#print axioms SK.spins_succ
#check SK.delta_product
#print axioms SK.delta_product
#check SK.product_next
#print axioms SK.product_next
#check SK.average_leibniz
#print axioms SK.average_leibniz
#check SK.grouped_mean
#print axioms SK.grouped_mean
#check SK.shift_moment
#print axioms SK.shift_moment
#check SK.reordering
#print axioms SK.reordering
