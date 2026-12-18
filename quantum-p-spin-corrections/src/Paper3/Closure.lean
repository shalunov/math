module

public import Paper3.Enumerate
@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Paper3.Labels
variable {n p : ℕ}
abbrev Marks (d : Profile n) := Σ i : Fin n, Fin (d i)
def site (d : Profile n) (a : Marks d) := a.1
theorem site_count (d : Profile n) : multiplicity (site d) = d := by
  funext i
  rw [multiplicity,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [site]
  · intro j _ hj; simp [site,hj]
  · simp
theorem marked_walk (V : Spin n → ℝ) (x : Spin n) {k : ℕ} {d : Profile n}
    (hd : d ∈ allCounts n k) {L : ℝ} (hL : 0 ≤ L) :
    (if parity x d = x then reward V (site d) x L else 0) =
      factorials d * walk V x k d x L := by
  let _ : LinearOrder (Marks d) :=
    LinearOrder.lift' (Fintype.equivFin (Marks d)) (Fintype.equivFin _).injective
  have hc : Fintype.card (Marks d) = k := by
    rw [← sum_multiplicity (site d),site_count,mem_counts.mp hd]
  have h := by_profile V x k (site d) hc x hL
  rw [endpoint,finalSpin,site_count] at h
  exact h

theorem closed_iff (d : Profile n) (x : Spin n) :
    parity x d = x ↔ ∀ i, d i % 2 = 0 := by
  constructor
  · intro h i
    have hi := congrFun h i
    unfold parity at hi
    by_contra hn
    have hm : d i % 2 = 1 := by omega
    cases he : x i <;> simp [he,hm] at hi
  · intro h
    funext i; simp [parity,h]

abbrev twice (q : Profile n) : Profile n := fun i => 2*q i
theorem doubled {k : ℕ} {q : Profile n} (hq : q ∈ profiles n k) :
    twice q ∈ allCounts n k := by
  rw [mem_counts]; simp only [twice,← mul_sum,mem_profiles.mp hq]

theorem times_agree (q : Profile n) (x : Spin n) (u : Slots q → ℝ) (t : ℝ) :
    atTime (site (twice q)) x u t = state (pack x q (nest q u)) t := by
  funext i
  unfold atTime parity state value
  dsimp only [pack,encode,nest]
  apply congrArg (fun k : ℕ => xor (x i) (decide (k % 2 = 1)))
  rw [Fintype.sum_sigma]
  have he : (∑ a : Fin n, ∑ b : Fin (twice q a),
      if site (twice q) ⟨a,b⟩ = i ∧ u ⟨a,b⟩ ≤ t then (1:ℕ) else 0) =
      ∑ j : Fin (2*q i), if u ⟨i,j⟩ ≤ t then (1:ℕ) else 0 := by
    rw [sum_eq_single i]
    · simp only [site,true_and]
    · intro j _ hj; simp [site,hj]
    · simp
  rw [he,← Fin.sum_univ_eq_sum_range]
  simp

theorem closed_walk {k : ℕ} {q : Profile n} (hq : q ∈ profiles n k)
    (x : Spin n) (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    rewardBox L g x q / symmetryFactor q = walk (U g) x k (twice q) x L := by
  have h := marked_walk (U g) x (doubled hq) hL
  have hc : parity x (twice q) = x := by rw [closed_iff]; simp [twice]
  rw [if_pos hc] at h
  change rewardBox L g x q / factorials (twice q) = _
  rw [div_eq_iff (factorials_pos _).ne',mul_comm,← h,flat_integral]
  unfold reward
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only [flatReward,work,action]
  simp only [times_agree]

theorem diagonal (g : Couplings n p) (x : Spin n) (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    boxSum L g x k = loopTerm (U g) 1 L x x k := by
  rw [← counts_kernel]
  let S := (allCounts n k).filter fun d => parity x d = x
  have hs : ∑ d ∈ S, walk (U g) x k d x L =
      ∑ d ∈ allCounts n k, walk (U g) x k d x L := by
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have h := marked_walk (U g) x hd hL
    have he : parity x d ≠ x := fun hh => hn (mem_filter.mpr ⟨hd,hh⟩)
    rw [if_neg he] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (factorials_pos d).ne'
  rw [← hs,boxSum]
  apply sum_bij (fun q _ => twice q)
  · intro q hq
    refine mem_filter.mpr ⟨doubled hq,?_⟩
    rw [closed_iff]; simp [twice]
  · intro q _ r _ he
    funext i
    have ha := congrFun he i
    unfold twice at ha; omega
  · intro d hd
    obtain ⟨hk,he⟩ := mem_filter.mp hd
    rw [closed_iff] at he
    let q : Profile n := fun i => d i / 2
    have hh : twice q = d := by
      funext i; change 2*(d i/2) = d i
      have hi := he i; omega
    refine ⟨q,mem_profiles.mpr ?_,hh⟩
    rw [mul_sum]; exact (congrArg (fun z : Profile n => ∑ i, z i) hh).trans (mem_counts.mp hk)
  · intro q hq; exact closed_walk hq x g hL
end Paper3.Labels
