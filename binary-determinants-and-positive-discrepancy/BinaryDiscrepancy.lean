module

public import DiscrepancyMatrix
public import DiscrepancyTables

@[expose] public section

/-! # The exact denominator law for positive discrepancy

For any positive edge size N and any positive s, all N-uniform
hypergraphs with at most s edges can be bisected if and only if
2 times the least common multiple of the realizable denominators
at order s divides N. No asymptotic assumption or determinant
enumeration appears in the proof.

The imported modules are checked in the following order:
* DiscrepancyCore: the packing and obstruction arguments.
* DiscrepancyMatrix: the square minor, index and determinant estimates.
* DiscrepancyVerifier and DiscrepancyTables: the five-row finite proof.
-/

namespace BinaryDiscrepancy

variable {N s n a b : ℕ}

theorem exact_law : ExactLaw := from_two_inputs minor_theorem Tiny.tiny_theorem

theorem all_sizes (hs : 0<s) (hn : 0<N) :
    s < f N ↔ 2 * denomLCM s ∣ N := by
  apply f_lower_iff hs hn
  exact fun n h => (exact_law s n hs (by omega)).mpr

theorem exact_test (hs : 0<s) (hn : 0<N) :
    s < f N ↔ ∀ d, 0<d → t d≤s → 2*d ∣ N := exact_law.test hs hn

theorem exact_minimum (hn : 0<n) :
    (∃ d, 0<d ∧ ¬ d∣n ∧ t d = f (2*n)) ∧
      ∀ d, 0<d → ¬ d∣n → f (2*n) ≤ t d := exact_law.minimum hn

theorem gcd_and_sum (ha : 0<a) (hb : 0<b) :
    f (Nat.gcd a b) = min (f a) (f b) ∧ min (f a) (f b) ≤ f (a+b) :=
  exact_law.gcd_sum ha hb

theorem divides_monotone (ha : 0<a) (hb : 0<b) (h : a ∣ b) : f a ≤ f b := by
  by_contra! h'
  have hs := (f_spec hb).1
  have hl := (all_sizes hs ha).mp h'
  exact (Nat.lt_irrefl _) ((all_sizes hs hb).mpr (dvd_trans hl h))

theorem small_values (hn : 0<N) :
    (1 < f N ↔ 2 ∣ N) ∧ (2 < f N ↔ 2 ∣ N) ∧ (3 < f N ↔ 4 ∣ N) ∧
    (4 < f N ↔ 12 ∣ N) ∧ (5 < f N ↔ 120 ∣ N) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := lcm_examples
  rw [all_sizes (s:=1) (by decide) hn,all_sizes (s:=2) (by decide) hn,
    all_sizes (s:=3) (by decide) hn,all_sizes (s:=4) (by decide) hn,
    all_sizes (s:=5) (by decide) hn,h₁,h₂,h₃,h₄,h₅]
  norm_num

/-- A finite hypergraph with exactly m distinct edges of size N, in which
every red subset leaves some edge unbalanced. -/
def PositiveDiscrepancy (N m : ℕ) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (U : Finset V) (E : Finset (Finset V)),
    E.card = m ∧ (∀ e ∈ E, e ⊆ U) ∧ (∀ e ∈ E, e.card=N) ∧
      ∀ R ⊆ U, ∃ e ∈ E, 2 * (R ∩ e).card ≠ N

theorem positive_lower_bound (hn : 0<N) {m : ℕ} (h : PositiveDiscrepancy N m) :
    f N ≤ m := by
  classical
  obtain ⟨V,inst,U,E,he,hs,hc,hbad⟩ := h
  obtain ⟨e,hee,_⟩ := hbad ∅ (Finset.empty_subset _)
  have hp : 0<m := he ▸ Finset.card_pos.mpr ⟨e,hee⟩
  by_contra! hl
  obtain ⟨hd,hb⟩ := (f_iff hn hp).mp hl
  let g : Fin m ≃ ↥E := (Fintype.equivFinOfCardEq (show Fintype.card ↥E=m by simpa)).symm
  obtain ⟨R,hr,hc'⟩ := hb V U (fun i => (g i).val)
    (fun i => hs _ (g i).property) (fun i => (hc _ (g i).property).trans
      (Nat.mul_div_cancel' hd).symm)
  obtain ⟨x,hx,hbad'⟩ := hbad R hr
  obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
  have hh := hc' i
  rw [hi] at hh
  exact hbad' ((congrArg (fun k => 2*k) hh).trans (Nat.mul_div_cancel' hd))

theorem positive_witness (hn : 0<N) : PositiveDiscrepancy N (f N) := by
  classical
  obtain ⟨hp,hb⟩ := f_spec hn
  by_cases he : 2 ∣ N
  · have h : ¬ AllBalanced (Fin (f N)) (N/2) := fun h => hb ⟨he,h⟩
    unfold AllBalanced at h
    push Not at h
    obtain ⟨V,inst,U,E,hU,hE,hR⟩ := h
    let H := Finset.univ.image E
    have h' : PositiveDiscrepancy N H.card := by
      refine ⟨V,inst,U,H,rfl,?_,?_,?_⟩
      · intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact hU i
      · intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hE i).trans (Nat.mul_div_cancel' he)
      intro R hr
      obtain ⟨i,hi⟩ := hR R hr
      exact ⟨E i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,by omega⟩
    have hle : H.card≤f N := Finset.card_image_le.trans (by simp)
    exact (le_antisymm hle (positive_lower_bound hn h')) ▸ h'
  have hf : f N=1 := by have := (small_values hn).1;omega
  rw [hf]
  let U := (Finset.univ : Finset (Fin N))
  refine ⟨Fin N,inferInstance,U,{U},Finset.card_singleton U,?_,?_,?_⟩
  · intro e h
    rw [Finset.mem_singleton.mp h]
  · intro e h
    rw [Finset.mem_singleton.mp h]; simp [U]
  intro R _
  exact ⟨U,Finset.mem_singleton_self _,fun h => he ⟨_,h.symm⟩⟩

theorem extremal_number (hn : 0<N) :
    PositiveDiscrepancy N (f N) ∧ ∀ m, PositiveDiscrepancy N m → f N ≤ m :=
  ⟨positive_witness hn,fun _ => positive_lower_bound hn⟩

theorem hypergraph_criterion (hs : 0<s) (hn : 0<N) :
    (¬ ∃ m ≤ s, PositiveDiscrepancy N m) ↔ 2 * denomLCM s ∣ N := by
  rw [← all_sizes hs hn]
  exact ⟨fun h => Nat.lt_of_not_ge (fun he => h ⟨_,he,positive_witness hn⟩),
    fun h ⟨_,hle,hp⟩ => (Nat.not_le.mpr h) ((positive_lower_bound hn hp).trans hle)⟩

section FirstMissing

lemma missing_exists (hn : 0<n) : ∃ d, 0<d ∧ ¬ d ∣ n := by
  refine ⟨n+1,by omega,fun h => ?_⟩
  have := Nat.le_of_dvd hn h
  omega

/-- Least positive integer not dividing n, with value zero by convention
only for n=0. -/
noncomputable def firstMissing (n : ℕ) :=
  if h : 0<n then Nat.find (missing_exists h) else 0

lemma firstMissing_spec (hn : 0<n) :
    0<firstMissing n ∧ ¬firstMissing n ∣ n ∧
      ∀ d, 0<d → ¬d ∣ n → firstMissing n ≤ d := by
  rw [firstMissing,dite_eq_left hn]
  obtain ⟨h,h'⟩ := Nat.find_spec (missing_exists hn)
  exact ⟨h,h',fun d hd hnd => Nat.find_min' _ ⟨hd,hnd⟩⟩

theorem firstMissing_double (hn : 0<n) :
    firstMissing n ≤ firstMissing (2*n) ∧ firstMissing (2*n) ≤ 2*firstMissing n := by
  obtain ⟨hd,hnd,h⟩ := firstMissing_spec hn
  obtain ⟨he,hne,h'⟩ := firstMissing_spec (by omega : 0<2*n)
  exact ⟨h _ he (fun h' => hne (dvd_mul_of_dvd_right h' _)),
    h' _ (by omega) (fun h'' => hnd (Nat.dvd_of_mul_dvd_mul_left (by omega) h''))⟩

theorem discrepancy_sandwich (hn : 0<n) :
    firstMissing n ≤ hcap (f (2*n)) ∧ f (2*n) ≤ t (firstMissing n) := by
  obtain ⟨⟨d,hd,hnd,hf⟩,h⟩ := exact_minimum hn
  obtain ⟨he,hne,h'⟩ := firstMissing_spec hn
  refine ⟨?_,h _ he hne⟩
  rw [← hf]
  exact (h' _ hd hnd).trans (minor_theorem _ _ (t_spec hd).1 (t_spec hd).2).le

theorem discrepancy_hadamard (hn : 0<n) :
    (firstMissing n)^2 * 4^(f (2*n)) ≤ (f (2*n) + 1)^(f (2*n) + 1) :=
  hcap_spec.mp (discrepancy_sandwich hn).1

end FirstMissing

end BinaryDiscrepancy
