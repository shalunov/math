import IU1851PrintedCountableSeparation

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- At stage n choose the least index beyond all earlier choices whose
image agrees with p on the first n bits. Agreement of two points on
these bits guarantees agreement of the choices through stage n. -/
theorem actual_successive_least_indices {N : Type*} (e : N → Cantor) (E : ℕ ≃ N) :
    ∃ s : (accumulation e univ) → ℕ → ℕ, Continuous s ∧
      (∀ p, StrictMono (s p)) ∧
      (∀ p n, e (E (s p n)) ∈ prefixNeighborhood p.val n) ∧
      (∀ p n j, (∀ m < n, s p m < j) → e (E j) ∈ prefixNeighborhood p.val n → s p n ≤ j) ∧
      ∀ p q n, q.val ∈ prefixNeighborhood p.val n → s q n = s p n := by
  classical
  let K := accumulation e univ
  have existsHit (p : K) (n b : ℕ) : ∃ j, b ≤ j ∧ e (E j) ∈ prefixNeighborhood p.val n := by
    let V := prefixNeighborhood p.val n
    have hpV : p.val ∈ V := fun _ _ => rfl
    have hp := accumulation_inter_preimage_of_isOpen (isOpen_prefixNeighborhood p.val n)
      hpV p.property
    have hInf : (univ ∩ e ⁻¹' V).Infinite := by
      intro hf
      have hEmpty := accumulationSet_finite_eq_empty (hf.image e)
      exact notMem_empty p.val (hEmpty ▸ hp)
    obtain ⟨i,hi,hout⟩ := hInf.exists_notMem_finite ((finite_lt_nat b).image E)
    exact ⟨E.symm i,le_of_not_gt (fun h => hout ⟨_,h,E.apply_symm_apply i⟩),by
      rw [E.apply_symm_apply]
      exact hi.2⟩
  let pick (p : K) (n b : ℕ) := Nat.find (existsHit p n b)
  have pickCongr (p q : K) (n b : ℕ) (h : q.val ∈ prefixNeighborhood p.val n) :
      pick q n b = pick p n b := by
    apply Nat.find_congr'
    intro j
    exact and_congr_right fun _ =>
      ⟨fun hq k hk => (hq k hk).trans (h k hk),
       fun hp k hk => (hp k hk).trans (h k hk).symm⟩
  let s (p : K) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (pick p 0 0) (fun n j => pick p (n+1) (j+1))
  have stable (p q : K) (n : ℕ) (h : q.val ∈ prefixNeighborhood p.val n) :
      s q n = s p n := by
    induction n with
    | zero => exact pickCongr p q 0 0 h
    | succ n ih =>
      change pick q (n+1) (s q n+1) = pick p (n+1) (s p n+1)
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
      exact pickCongr p q _ _ h
  refine ⟨s,?_,?_,?_,?_,stable⟩
  · apply continuous_pi
    intro n
    apply continuous_iff_continuousAt.2
    intro p
    refine (continuousAt_const (y := s p n)).congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset
      (((isOpen_prefixNeighborhood p.val n).preimage continuous_subtype_val).mem_nhds
        (show p.val ∈ prefixNeighborhood p.val n from fun _ _ => rfl))
      (fun q hq => stable p q n hq)
  · intro p
    exact strictMono_nat_of_lt_succ fun n => (Nat.find_spec (existsHit p (n+1) (s p n+1))).1
  · intro p n
    cases n with
    | zero => exact (Nat.find_spec (existsHit p 0 0)).2
    | succ n => exact (Nat.find_spec (existsHit p (n+1) (s p n+1))).2
  · intro p n j hprev hj
    cases n with
    | zero => exact Nat.find_min' (existsHit p 0 0) ⟨Nat.zero_le j,hj⟩
    | succ n =>
      exact Nat.find_min' (existsHit p (n+1) (s p n+1)) ⟨hprev n (Nat.lt_succ_self _),hj⟩

/-- The index set of the chosen sequence is a continuous bit code on K.
To read bit E(i) only the first i+1 choices can matter. -/
theorem actual_index_set_code {N : Type*} [Countable N] [Infinite N] {e : N → Cantor}
    (he : Injective e) :
    ∃ c : (accumulation e univ) → (N → Bool), Continuous c ∧
      ∀ p, (∃ v : ℕ → N, Injective v ∧ Tendsto (e ∘ v) atTop (𝓝 p.val) ∧
        bitSubset (c p) = range v) ∧ accumulation e (bitSubset (c p)) = {p.val} := by
  classical
  obtain ⟨E⟩ : Nonempty (ℕ ≃ N) := nonempty_equiv_of_countable
  obtain ⟨s,_,hs,hit,_,stable⟩ := actual_successive_least_indices e E
  let K := accumulation e univ
  let v (p : K) := E ∘ s p
  let c (p : K) (i : N) := decide (i ∈ range (v p))
  have hRead (p : K) : bitSubset (c p) = range (v p) := by
    ext i
    simp [bitSubset,c]
  refine ⟨c,?_,?_⟩
  · apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.2
    intro p
    refine (continuousAt_const (y := c p i)).congr_of_eventuallyEq ?_
    refine Filter.mem_of_superset
      (((isOpen_prefixNeighborhood p.val (E.symm i)).preimage continuous_subtype_val).mem_nhds
        (show p.val ∈ prefixNeighborhood p.val (E.symm i) from fun _ _ => rfl)) ?_
    intro q hq
    have bound (r : K) (n : ℕ) (hn : v r n = i) : n ≤ E.symm i := by
      rw [← hn]
      change n ≤ E.symm (E (s r n))
      rw [E.symm_apply_apply]
      exact (hs r).id_le n
    have hEq (n : ℕ) (hn : n ≤ E.symm i) : v q n = v p n :=
      congrArg E (stable p q n (fun k hk => hq k (hk.trans_le hn)))
    have iffMem : i ∈ range (v q) ↔ i ∈ range (v p) := by
      constructor
      · rintro ⟨n,hn⟩
        exact ⟨n,(hEq n (bound q n hn)).symm.trans hn⟩
      · rintro ⟨n,hn⟩
        exact ⟨n,(hEq n (bound p n hn)).trans hn⟩
    change c q i = c p i
    simp only [c,iffMem]
  · intro p
    have hv : Injective (v p) := E.injective.comp (hs p).injective
    have ht : Tendsto (e ∘ v p) atTop (𝓝 p.val) := tendsto_of_mem_prefixNeighborhood (hit p)
    refine ⟨⟨v p,hv,ht,hRead p⟩,?_⟩
    rw [hRead]
    have onlyLimit {q : Cantor} (hq : q ∈ accumulation e (range (v p))) : q = p.val := by
      funext k
      by_contra hne
      have hInf := (accumulation_hits_iff_infinite he (range (v p))
        (isClopen_coordCylinder k (q k))).1 ⟨q,hq,rfl⟩
      apply hInf
      refine ((finite_le_nat k).image (v p)).subset ?_
      rintro _ ⟨⟨n,rfl⟩,hn⟩
      have heq : e (v p n) k = q k := hn
      exact ⟨n,le_of_not_gt (fun h => hne (heq.symm.trans (hit p n k h))),rfl⟩
    obtain ⟨q,hq⟩ := accumulation_nonempty_of_infinite he (infinite_range_of_injective hv)
    exact Set.Subset.antisymm (fun _ h => mem_singleton_iff.2 (onlyLimit h))
      (singleton_subset_iff.2 (onlyLimit hq ▸ hq))

/-- The coanalytic hypothesis applies to the original ideal codes.
The same partition reads the chosen index set on all of K, so its
complementary read has analytic image exactly P. -/
theorem actual_P_analytic {N : Type*} [Countable N] [Infinite N] {I : PrintedIdeal N}
    (R : CantorRepresentation I) (hCo : AnalyticSet (analyticIdealCodes I)ᶜ) :
    AnalyticSet R.P := by
  let K := accumulation R.e univ
  have hK : IsClosed K := accumulationSet_isClosed _
  let _ : PolishSpace Cantor := by constructor
  let _ : PolishSpace K := hK.polishSpace
  obtain ⟨c,hc,hRead⟩ := actual_index_set_code R.injective
  have hH (p : K) : c p ∈ analyticIdealCodes I ↔ p.val ∈ R.H := by
    change bitSubset (c p) ∈ I.carrier ↔ _
    rw [R.ideal_iff, (hRead p).2, singleton_subset_iff]
  have hEq : Subtype.val '' (c ⁻¹' (analyticIdealCodes I)ᶜ) = R.P := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hUnion : p.val ∈ R.H ∪ R.P := by rw [R.full]; exact p.property
      exact hUnion.resolve_left (fun h => hp ((hH p).2 h))
    · intro hq
      have hqK : q ∈ K := by change q ∈ accumulation R.e univ; rw [← R.full]; exact Or.inr hq
      exact ⟨⟨q,hqK⟩,fun h => Set.disjoint_left.1 R.disjoint ((hH ⟨q,hqK⟩).1 h) hq,rfl⟩
  rw [← hEq]
  exact (hCo.preimage hc).image_of_continuous continuous_subtype_val

#print axioms actual_successive_least_indices
#print axioms actual_index_set_code
#print axioms actual_P_analytic

end InvariantsUniversality.Return.CountableSeparation
