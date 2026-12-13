module

public import Minkowski50.PackWinner
public import Minkowski50.Torus

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real

variable {A : Mat n}

def okMinor (v : Mark A) (h : Rows n (rep v).k) : Prop :=
    minor (A*(rep v).X) h ≠ 0

def loss (v : Mark A) (h : Rows n (rep v).k) :=
    log |minor (A*(rep v).X) h| - log (((rep v).k.factorial : ℝ)+1)

lemma normal_lb {v : Mark A} {h : Rows n (rep v).k} (hh : okMinor v h)
    (x : Euc n) (hx : x ∈ cut v) : loss v h ≤ ⟪x,normal (rows h)⟫ := by
  have hm := small_bound (cut_small hx) h
  rw [fact_normal x (minor_injective hh)] at hm
  unfold loss
  have hp : 0 < exp (-⟪x,normal (rows h)⟫) * |minor (A*(rep v).X) h| :=
    mul_pos (exp_pos _) (abs_pos.mpr hh)
  have hs := Real.log_le_log hp hm
  rw [Real.log_mul (exp_pos _).ne' (abs_pos.mpr hh).ne',log_exp] at hs
  linarith only [hs]

lemma normal_loss {v : Mark A} {h : Rows n (rep v).k} (hh : okMinor v h)
    {T : ℝ} (ht : (((rep v).k.factorial:ℝ)+1) * exp T < |minor (A*(rep v).X) h|) :
    T ≤ loss v h := by
  unfold loss
  have hs := Real.log_le_log (by positivity) ht.le
  rw [Real.log_mul (by positivity) (exp_pos _).ne',log_exp] at hs
  linarith only [hs]

def normals (n : ℕ) : Finset (Euc n) := (Finset.univ : Finset (Finset (Fin n))).image normal

lemma near_normals (ha : A.det ≠ 0) (T : ℝ) :
    ∃ s : Finset (Mark A), ∀ v ∉ s, ∃ p ∈ normals n, ∀ x ∈ cut v, T ≤ ⟪x,p⟫ := by
  let F := finite_keys A ha (fun r _ => ((r.factorial:ℝ)+1)*exp T)
  refine ⟨F.toFinset,fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset] at hv
  change ¬ ∀ h, |minor (A*(rep v).X) h| ≤ (((rep v).k.factorial:ℝ)+1)*exp T at hv
  push Not at hv
  obtain ⟨h,ht⟩ := hv
  have hh : okMinor v h := abs_pos.mp ((by positivity : 0 <
    (((rep v).k.factorial:ℝ)+1)*exp T).trans ht)
  exact ⟨normal (rows h),Finset.mem_image_of_mem normal (mem_univ _),
    fun x hx => (normal_loss hh ht).trans (normal_lb hh x hx)⟩

lemma rank_flag {x : Euc n} (hn : 0 < n) (ha : |A.det| = 1) {v : Mark A} (hv : x ∈ cut v) :
    0 < (rep v).k ∧ (rep v).k < n :=
  minimal_rank (by rw [dil_det hn,ha]) (cut_small hv)

lemma cmp_flag {x : Euc n} (hn : 0 < n) (ha : A.det ≠ 0) {v w : Mark A}
    (hv : x ∈ cut v) (hw : x ∈ cut w) (hk : (rep w).k ≤ (rep v).k) :
    Over (A*(rep v).X) (A*(rep w).X) ∧ ((rep w).k = (rep v).k → w = v) := by
  obtain ⟨a,hva⟩ := hv
  obtain ⟨b,hwb⟩ := hw
  have hd : (dil A x).det ≠ 0 := by rw [dil_det hn]; exact ha
  refine ⟨(short_nest hd (wins_short hwb) (wins_short hva) hk).left A,fun he => ?_⟩
  by_contra hwv
  have hp := hva.2.2 _ hwv
  have hq := hwb.2.2 _ (Ne.symm hwv)
  unfold score at hp hq
  rw [he] at hp hq
  linarith only [hp,hq]

end Inhomogeneous.Frame
end
