module
public import Lipschitz13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo

def speed (n : ℕ) := 2*n+1
def clock (v : Space n) (t : ℝ) (y : Space n) :=
  (t + (∑ j, v j * y j) + (n:ℝ)) / (speed n:ℝ)

variable {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ} {a d : ℝ}

def Signed (v : Space n) (g : ℝ → Space n) (a d : ℝ) :=
  (∀ j, |v j| = 1) ∧ ∀ j, MonotoneOn (fun t => v j * g t j) (Ioo a d)

theorem pick (h : ∀ t ∈ Ioo a d, Clean 0 f x t) : ∃ v, Signed v (f x) a d := by
  have H (j : Fin n) : ∃ c : ℝ, |c| = 1 ∧ MonotoneOn (fun t => c * f x t j) (Ioo a d) := by
    rcases jet_mono h j 0 le_rfl with hm|hm
    · exact ⟨1,abs_one,by simpa [jet] using hm⟩
    refine ⟨-1,by norm_num,fun t ht s hs hts => ?_⟩
    simpa only [neg_one_mul] using neg_le_neg (show f x s j ≤ f x t j from hm ht hs hts)
  choose v hv h' using H
  exact ⟨v,hv,h'⟩

variable {g : ℝ → Space n} {v : Space n} {s t : ℝ}

theorem clock_inside (h : Signed v g a d) (ha : 0 ≤ a) (hd : d ≤ 1)
    (hb : ∀ t ∈ Ioo a d, inBox (g t)) (ht : t ∈ Ioo a d) :
    clock v t (g t) ∈ Icc (0:ℝ) 1 := by
  have he : |∑ j, v j * g t j| ≤ (n:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul,h.1 j,one_mul]; exact hb t ht j
      _ = _ := by simp
  have lo := (abs_le.mp he).1
  have hi := (abs_le.mp he).2
  have hp : (0:ℝ) < speed n := by unfold speed; positivity
  refine ⟨div_nonneg (by linarith [ht.1]) hp.le,(div_le_one hp).mpr ?_⟩
  unfold speed
  push_cast
  linarith [ht.2]

theorem elapsed (h : Signed v g a d) (ht : t ∈ Ioo a d) (hs : s ∈ Ioo a d) (hle : t ≤ s) :
    (speed n:ℝ) * (clock v s (g s) - clock v t (g t)) =
      s-t + ∑ j, |g s j - g t j| := by
  have he (j) : |g s j - g t j| = v j * g s j - v j * g t j := by
    have hm : v j * g t j ≤ v j * g s j := h.2 j ht hs hle
    rw [← abs_of_nonneg (sub_nonneg.mpr hm),← mul_sub,abs_mul,h.1 j,one_mul]
  have hp : (0:ℝ) < speed n := by unfold speed; positivity
  simp_rw [he,Finset.sum_sub_distrib]
  unfold clock
  field_simp
  ring

theorem forward (h : Signed v g a d) :
    StrictMonoOn (fun t => clock v t (g t)) (Ioo a d) := by
  intro t ht s hs hts
  have hp : (0:ℝ) < speed n := by unfold speed; positivity
  have H := elapsed h ht hs hts.le
  have hh : 0 ≤ ∑ j, |g s j - g t j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact sub_pos.mp (pos_of_mul_pos_right (H.symm ▸ add_pos_of_pos_of_nonneg (sub_pos.mpr hts) hh) hp.le)

theorem dominates (h : Signed v g a d) (ht : t ∈ Ioo a d) (hs : s ∈ Ioo a d) (j : Fin n) :
    |g s j - g t j| ≤ (speed n:ℝ) * |clock v s (g s) - clock v t (g t)| := by
  have H {p q} (hp : p ∈ Ioo a d) (hq : q ∈ Ioo a d) (he : p ≤ q) :
      |g q j - g p j| ≤ (speed n:ℝ) * |clock v q (g q) - clock v p (g p)| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((forward h).monotoneOn hp hq he) :
      0 ≤ clock v q (g q) - clock v p (g p)),elapsed h hp hq he]
    exact (Finset.single_le_sum (f := fun i => |g q i - g p i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sub_nonneg.mpr he))
  rcases le_total t s with he|he
  · exact H ht hs he
  rw [abs_sub_comm,abs_sub_comm (clock _ _ _)]
  exact H hs ht he

end EAC.ResultI.Count.HP.Uniform
end
