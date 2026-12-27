import DGNativeGraphApprox
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Filter
open Feldman Spacer Channel TraceGauge Decoration

theorem projected_rows_descend (T : Trees) (e : Tolerances)
    (t lo hi : Nat) (ht : t ≤ Variable.rank T lo) (hlo : lo≤hi)
    (j k : ∀ n, Row T n) (site : ∀ n, Sites T e n)
    (hj : ∀ n, lo≤n → n<hi → j n = older T e n (j (n+1)) (site n))
    (hk : ∀ n, lo≤n → n<hi → k n = older T e n (k (n+1)) (site n))
    (he : π T (ht.trans (rank_mono T hlo)) (j hi) = π T (ht.trans (rank_mono T hlo)) (k hi)) :
    π T ht (j lo) = π T ht (k lo) := by
  induction hi,hlo using Nat.le_induction with
  | base => exact he
  | succ hi hhi ih =>
    let A := ht.trans (rank_mono T hhi)
    have hi_eq := (inherits T e A (j (hi+1)) (k (hi+1))).mp he (site hi)
    apply ih (fun n hl hh => hj n hl (by omega)) (fun n hl hh => hk n hl (by omega))
    rw [hj hi hhi (by omega),hk hi hhi (by omega)]
    exact hi_eq

theorem central_ancestor_read (T : Trees) (e : Tolerances)
    (m hi : Nat) (hh : m+1≤hi) (hr : Variable.rank T m+1 ≤ Variable.rank T (m+1)) (j k : ∀ n, Row T n) (site : ∀ n, Sites T e n)
    (hj : ∀ n, m≤n → n<hi → j n = older T e n (j (n+1)) (site n))
    (hk : ∀ n, m≤n → n<hi → k n = older T e n (k (n+1)) (site n))
    (he : π T (hr.trans (rank_mono T hh)) (j hi) = π T (hr.trans (rank_mono T hh)) (k hi))
    (hc : Window.central (Scale.p (m+1)) (actual T e m).F.grid.J
      (actual T e m).k (site m).val) :
    j m = k m := by
  have hmid : π T hr (j (m+1)) =
      π T hr (k (m+1)) :=
    projected_rows_descend T e _ (m+1) hi hr hh j k site
      (fun n hl hh => hj n (by omega) hh) (fun n hl hh => hk n (by omega) hh) he
  have hmid' := (at_split T e (n:=m) hr (j (m+1)) (k (m+1))).mp hmid (site m) hc
  rwa [← hj m (Nat.le_refl m) (by omega),← hk m (Nat.le_refl m) (by omega)] at hmid'

theorem cofinal_birth (T : Trees) (N : Nat) :
    ∃ m≥N, Variable.rank T m+1 ≤ Variable.rank T (m+1) := by
  by_contra! h
  have hconst (m : Nat) (hm : N≤m) : Variable.rank T m=Variable.rank T N := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hh := h m hm
      have hi := inc T m
      omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventual_rank T (Variable.rank T N+1))
  have hh := hM (max M N) (le_max_left _ _)
  rw [hconst _ (le_max_right _ _)] at hh
  omega

end ToralAbC.Nested.DualGauge
