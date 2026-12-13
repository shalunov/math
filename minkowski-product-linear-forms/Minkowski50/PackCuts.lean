module

public import Minkowski50.PackLocal
public import Minkowski50.PackScore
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

lemma score_key {p q : Pack n} (h : key A p = key A q) (x : Euc n) (a : ℝ) :
    score (dil A x) p a = score (dil A x) q a := by
  have he : p.k = q.k := congrArg Sigma.fst h
  rw [score,score,gram_cauchy,gram_cauchy,h,he]

@[simp] lemma score_rep (p : Pack n) (x : Euc n) (a : ℝ) :
    score (dil A x) (rep (mark A p)) a = score (dil A x) p a :=
  score_key (key_rep (mark A p)) x a

lemma score_small {p : Pack n} {a : ℝ} (ha : 0 ≤ a) (h : score A p a < 0) :
    gram A p < 1 := by
  by_contra! hh
  exact h.not_ge (add_nonneg (log_nonneg hh) (mul_nonneg (Nat.cast_nonneg _) ha))

lemma score_cont (hn : 0 < n) (ha : A.det ≠ 0) (p : Pack n) (a : ℝ) :
    Continuous (fun x => score (dil A x) p a) :=
  ((gram_cont A p).log (fun x => (gram_pos (by rw [dil_det hn]; exact ha) p).ne')).add
    continuous_const

def wins (v : Mark A) (x : Euc n) (a : ℝ) :=
  0 < a ∧ score (dil A x) (rep v) a < 0 ∧
  ∀ w : Mark A, w ≠ v → score (dil A x) (rep v) a < score (dil A x) (rep w) a

def cut (v : Mark A) := {x : Euc n | ∃ a, wins v x a}

lemma cut_small {v : Mark A} {x : Euc n} (h : x ∈ cut v) :
    gram (dil A x) (rep v) < 1 := by
  obtain ⟨a,ha,hv,_⟩ := h
  exact score_small ha.le hv

lemma cut_open (hn : 0 < n) (ha : A.det ≠ 0) (v : Mark A) : IsOpen (cut v) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  obtain ⟨a,ha',hv,hm⟩ := hx
  obtain ⟨F,hF⟩ := local_marks ha x
  have hn' : ∀ᶠ y in 𝓝 x, score (dil A y) (rep v) a < 0 :=
    (score_cont hn ha (rep v) a).continuousAt.eventually (Iio_mem_nhds hv)
  have he : ∀ᶠ y in 𝓝 x, ∀ w ∈ F, w ≠ v →
      score (dil A y) (rep v) a < score (dil A y) (rep w) a := by
    apply (eventually_all_finset F).mpr
    intro w _
    by_cases hw : w = v
    · simp [hw]
    · filter_upwards [isOpen_lt (score_cont hn ha (rep v) a)
        (score_cont hn ha (rep w) a) |>.mem_nhds (hm w hw)] with y hy
      exact fun _ => hy
  change ∀ᶠ y in 𝓝 x, y ∈ cut v
  filter_upwards [hF,hn',he] with y hy hy' hy''
  refine ⟨a,ha',hy',fun w hw => ?_⟩
  rcases lt_or_ge (score (dil A y) (rep w) a) 0 with hl|hl
  · exact hy'' _ (hy w (score_small ha'.le hl)) hw
  · exact hy'.trans_le hl

lemma wins_short {v : Mark A} {x : Euc n} {a : ℝ} (h : wins v x a) :
    Short (dil A x) (rep v) a := by
  intro q
  by_cases he : mark A q = v
  · subst v
    have hk : (rep (mark A q)).k = q.k := congrArg Sigma.fst (key_rep (mark A q))
    simp [hk]
  · have hh := h.2.2 _ he
    rw [score_rep] at hh
    exact ⟨hh.le,fun _ => hh⟩

end Inhomogeneous.Frame
end
