import DDLock

/-! Unbounded finite comparisons of consecutive reading stages.
At each round the only restriction on a scored continuation is that
the two actual observed children can play the remaining rounds. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

variable {N : ℕ}

def roundAt (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    (p : Row T n → Row T n → Prop) : Prop :=
  evidence T (DualGauge.actual T e n) (t:=t) ht (code T (n+1) j) (code T (n+1) k)
    (fun x y => p (older T e n j x) (older T e n k y))

theorem round_read (ht : t+1 ≤ Variable.rank T n)
    {j k : Row T (n+1)} {p : Row T n → Row T n → Prop} (h : roundAt T e ht j k p) :
    (∃ g, present T n t g ∧ parity g = 1 ∧ responds T ht j k g) ∧
      ∃ c : (DualGauge.actual T e n).Cell, ∃ x y : (DualGauge.actual T e n).Time,
        p (older T e n j (finProdFinEquiv (c,x))) (older T e n k (finProdFinEquiv (c.rev,y))) := by
  have hn : t ≤ n+1 := by have := TraceGauge.rank_le T n; omega
  obtain ⟨ha,hp⟩ := reverse_readback T (DualGauge.actual T e n) (t:=t) ht hn h
  refine ⟨(columns_iff T e ht j k 1).mp ?_,hp⟩
  simpa only [columnsAgree,read_eq,agrees] using ha

theorem round_full (ht : t+1 ≤ Variable.rank T n)
    {j k : Row T (n+1)} {p : Row T n → Row T n → Prop}
    (ha : columnsAgree T e ht j k 1)
    (hp : ∀ z, p (older T e n j z) (older T e n k z.rev)) : roundAt T e ht j k p := by
  have hw : 3 ≤ (config T n).groups.val := by
    refine le_trans ?_ (groups_large T n)
    have := R_large (n+1)
    nlinarith
  apply evidence_full T (DualGauge.actual T e n) (t:=t) ht hw _ hp
  simpa only [columnsAgree,read_eq,agrees] using ha

def rounds (h : t+1 ≤ Variable.rank T N) :
    (d : ℕ) → Row T (N+d+1) → Row T (N+d+1) → Prop
  | 0, j, k => roundAt T e h j k (fun _ _ => True)
  | d+1, j, k => roundAt T e (h.trans (rank_mono T (Nat.le_add_right N (d+1)))) j k
      (rounds h d)

theorem bounded (h : t+1 ≤ Variable.rank T N) (d : ℕ)
    {j k : Row T (N+d+1)} (hr : rounds T e h d j k) :
    let ht := h.trans (rank_mono T (Nat.le_add_right N d))
    ∃ g, present T N t g ∧ present T (N+d) t g ∧ parity g = 1 ∧ responds T ht j k g := by
  induction d with
  | zero =>
    obtain ⟨⟨g,hg,hp,he⟩,_⟩ := round_read T e h (j:=j) (k:=k) (p:=fun _ _ => True) hr
    exact ⟨g,hg,hg,hp,he⟩
  | succ d ih =>
    let ht := h.trans (rank_mono T (Nat.le_add_right N (d+1)))
    obtain ⟨⟨g,hg,hp,he⟩,c,x,y,hxy⟩ :=
      round_read T e ht (j:=j) (k:=k) (p:=rounds T e h d) hr
    obtain ⟨f,hN,hf,_,hc⟩ := ih hxy
    have eq := forced_same T e ht hg (include_old hf) hp he c x y hc
    subst f
    exact ⟨g,hN,hg,hp,he⟩

end ToralAbC.Nested.Descent.Dual
