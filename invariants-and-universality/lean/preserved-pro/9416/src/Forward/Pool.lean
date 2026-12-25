import Forward.Dense
open Set Function MeasureTheory
namespace InvariantsUniversality.SmoothFiber9416.JumpCode

local instance poolWords : MeasurableSpace (List Bool) := ⊤

private def locks {m : ℕ} (D : (Fin m → PrefixName) → Prop)
    (x : Fin m → PrefixName) (N : ℕ) : Prop :=
  ∀ z : Fin m → PrefixName, (∀ i k, k < N → z i k = x i k) → D z

/-- Each new tuple keeps all decisions on previous tuples. -/
private theorem finite_pool {m : ℕ} {A : Type} [Fintype A]
    {D : (Fin m → PrefixName) → Prop} (hD : DenseWords D) (x : A → PrefixName) (L : ℕ) :
    ∃ (y : A → PrefixName) (N : ℕ), L ≤ N ∧ (∀ a k, k < L → y a k = x a k) ∧
      ∀ a : Fin m → A, Injective a → locks D (y ∘ a) N := by
  classical
  suffices ∀ S : Finset (Fin m → A),
      ∃ (y : A → PrefixName) (N : ℕ), L ≤ N ∧ (∀ a k, k < L → y a k = x a k) ∧
        ∀ a ∈ S, Injective a → locks D (y ∘ a) N by
    obtain ⟨y,N,le,h,H⟩ := this Finset.univ
    exact ⟨y,N,le,h,fun a => H a (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x,L,le_rfl,fun _ _ _ => rfl,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨w,M,le,hw,H⟩ := ih
    by_cases ha : Injective a
    · obtain ⟨v,N,hN,hv,hlock⟩ := hD (w ∘ a) M
      let y := Function.extend a v w
      have hy (u : A) (k : ℕ) (hk : k < M) : y u k = w u k := by
        by_cases h : ∃ i, a i = u
        · obtain ⟨i,rfl⟩ := h
          rw [show y (a i) = v i from ha.extend_apply v w i]
          exact hv i k hk
        · rw [show y u = w u from Function.extend_apply' _ _ _ h]
      refine ⟨y,N,le.trans hN, fun u k hk => (hy u k (hk.trans_le le)).trans (hw u k hk), ?_⟩
      intro b hb hi z hz
      rcases Finset.mem_insert.mp hb with rfl | hb
      · apply hlock
        intro i k hk
        exact (hz i k hk).trans (congrFun (ha.extend_apply v w i) k)
      · exact H b hb hi z (fun i k hk => (hz i k (hk.trans_le hN)).trans (hy (b i) k hk))
    · refine ⟨w,M,le,hw,?_⟩
      intro b hb hi
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (ha hi).elim
      · exact H b hb hi

private abbrev Bank (n : ℕ) := ℕ × ((Fin n → Bool) → PrefixName)
private def firstBits (n : ℕ) (x : Tape) : Fin n → Bool := fun j => x j.val

private theorem separate_bits {m : ℕ} (a : Fin m → Tape) (ha : Injective a) :
    ∃ L, ∀ n ≥ L, Injective (firstBits n ∘ a) := by
  classical
  have hd (p : Fin m × Fin m) : ∃ k : ℕ, p.1 ≠ p.2 → a p.1 k ≠ a p.2 k := by
    by_cases h : p.1 = p.2
    · exact ⟨0,fun h' => (h' h).elim⟩
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp (ha.ne h)
      exact ⟨k,fun _ => hk⟩
  let d := fun p => (hd p).choose
  refine ⟨(Finset.univ.sup d)+1,?_⟩
  intro n hn i j h
  have hl : d (i,j) < n := (Nat.lt_succ_of_le (Finset.le_sup
    (f := d) (Finset.mem_univ (i,j)))).trans_le hn
  by_contra hne
  exact (hd (i,j)).choose_spec hne (congrFun h ⟨d (i,j),hl⟩)


/-- At time n process all distinct n-bit cylinders for the scheduled test.
Each tuple of distinct tapes eventually lies in distinct cylinders. -/
theorem pool {I : Type} [Countable I] [Nonempty I] (m : I → ℕ)
    (D : ∀ i, (Fin (m i) → PrefixName) → Prop) (hD : ∀ i, DenseWords (D i)) :
    ∃ g : Tape → PrefixName, Measurable g ∧
      ∀ i (a : Fin (m i) → Tape), Injective a → D i (g ∘ a) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat I
  let t (n : ℕ) := e n.unpair.1
  have step (n : ℕ) (p : Bank n) : ∃ q : Bank (n+1),
      max p.1 (n+1) ≤ q.1 ∧
      (∀ x k, k < p.1 → q.2 (firstBits (n+1) x) k = p.2 (firstBits n x) k) ∧
      (∀ a : Fin (m (t n)) → Tape, Injective (firstBits n ∘ a) →
        locks (D (t n)) (q.2 ∘ firstBits (n+1) ∘ a) q.1) := by
    obtain ⟨y,N,le,hy,H⟩ := finite_pool (hD (t n)) p.2 (max p.1 (n+1))
    refine ⟨⟨N,fun b => y (fun k => b k.castSucc)⟩,le,?_,?_⟩
    · exact fun x k hk => hy (firstBits n x) k (hk.trans_le (le_max_left _ _))
    · exact fun a ha => H (firstBits n ∘ a) ha
  let s : (n : ℕ) → Bank n := Nat.rec (motive := Bank)
    (0,fun _ _ => []) (fun n p => (step n p).choose)
  let f (n : ℕ) := (s n).2 ∘ firstBits n
  have hs (n : ℕ) : max (s n).1 (n+1) ≤ (s (n+1)).1 := (step n (s n)).choose_spec.1
  have hl (n : ℕ) : n ≤ (s n).1 := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact (le_max_right _ _).trans (hs k)
  have hm : Monotone (fun n => (s n).1) :=
    monotone_nat_of_le_succ fun n => (le_max_left _ _).trans (hs n)
  have hstable (x : Tape) (k a b : ℕ) (h : a ≤ b) (hk : k < (s a).1) :
      f b x k = f a x k := by
    induction b, h using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      exact ((step b (s b)).choose_spec.2.1 x k (hk.trans_le (hm hab))).trans ih
  let g : Tape → PrefixName := fun x k => f (k+1) x k
  have hg (x : Tape) (k n : ℕ) (hk : k < (s n).1) : g x k = f n x k := by
    rcases le_total n (k+1) with h | h
    · exact hstable x k _ _ h hk
    · exact (hstable x k _ _ h (hl (k+1))).symm
  refine ⟨g,measurable_pi_iff.mpr (fun k => ?_),?_⟩
  · have hmeas : Measurable (firstBits (k+1)) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
    exact (measurable_of_countable (fun a => (s (k+1)).2 a k)).comp hmeas
  · intro i a ha
    obtain ⟨l,hl'⟩ := separate_bits a ha
    obtain ⟨j,rfl⟩ := he i
    let n := Nat.pair j l
    have ht : t n = e j := by simp [t,n]
    have hlock : ∀ u : Fin (m (e j)) → Tape, Injective (firstBits n ∘ u) →
        locks (D (e j)) (f (n+1) ∘ u) (s (n+1)).1 := by
      rw [← ht]
      exact (step n (s n)).choose_spec.2.2
    exact hlock a (hl' n (Nat.right_le_pair _ _)) (g ∘ a) (fun i k hk => hg (a i) k (n+1) hk)

end InvariantsUniversality.SmoothFiber9416.JumpCode
#print axioms InvariantsUniversality.SmoothFiber9416.JumpCode.pool
