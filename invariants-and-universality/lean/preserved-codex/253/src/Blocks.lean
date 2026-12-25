import Series

open Set Filter Function
open scoped Topology

namespace LS

variable {J : Type}

/-- Only finitely many cells differ across any fixed finite set of columns. -/
theorem finite_differing {x y : X J} (hp : P x y) {S : Set J} (hS : S.Finite) :
    {c : J × ℕ | c.1 ∈ S ∧ x c ≠ y c}.Finite := by
  refine (hS.biUnion (t := fun j => Prod.mk j '' {m | x (j,m) ≠ y (j,m)}) ?_).subset ?_
  · intro j _
    have hj := hp j
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at hj
    exact hj.image _
  · rintro ⟨j,m⟩ ⟨hj,hm⟩
    exact mem_iUnion₂.mpr ⟨j,hj,m,hm,rfl⟩

theorem finite_owners {ι α : Type} {B : ι → Finset α}
    (h : Pairwise (Disjoint on B)) (d : α) : {i | d ∈ B i}.Finite := by
  apply Set.Subsingleton.finite
  intro i hi j hj
  by_contra hne
  exact Finset.disjoint_left.mp (h hne) hi hj

/-- Each input column occupies finitely many output columns. Within these,
    distinct cells have disjoint finite supports. The unused cells are fixed. -/
theorem blocks_reduction (A : J → Finset J) (D : J × ℕ → Finset (J × ℕ))
    (hA : Pairwise (Disjoint on A)) (hD : Pairwise (Disjoint on D))
    (hDA : ∀ c d, d ∈ D c → d.1 ∈ A c.1) (g : X J → X J)
    (hcell : ∀ x y c, (∀ d ∈ D c, g x d = g y d) ↔ x c = y c)
    (hrest : ∀ x y d, (∀ c, d ∉ D c) → g x d = g y d) :
    Injective g ∧ ∀ x y, P (g x) (g y) ↔ P x y := by
  classical
  refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
  · intro x y h
    funext c
    exact (hcell x y c).mp fun d _ => congrFun h d
  · intro hp j
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    have hf := finite_differing hp (A j).finite_toSet
    have hb := hf.biUnion (t := fun d => {c | d ∈ D c}) fun d _ => finite_owners hD d
    refine (hb.image Prod.snd).subset ?_
    intro m hne
    have h := mt (hcell x y (j,m)).mp hne
    push Not at h
    obtain ⟨d, hd, hxy⟩ := h
    exact ⟨(j,m), mem_iUnion₂.mpr ⟨d, ⟨hDA _ _ hd, hxy⟩, hd⟩, rfl⟩
  · intro hp k
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    have hf := finite_differing hp (finite_owners hA k)
    have hb := hf.biUnion (t := fun c => (D c : Set (J × ℕ))) fun c _ => (D c).finite_toSet
    refine (hb.image Prod.snd).subset ?_
    intro m hne
    have h := mt (hrest x y (k,m)) hne
    push Not at h
    obtain ⟨c,hc⟩ := h
    have hxy : x c ≠ y c := fun he => hne ((hcell x y c).mpr he _ hc)
    exact ⟨(k,m), mem_iUnion₂.mpr ⟨c, ⟨hDA _ _ hc, hxy⟩, hc⟩, rfl⟩

/-- The nested clopen sets translated by the finite sums determine the coding
map bit by bit. A first disagreement is taken within one fixed input cell. -/
theorem limit_reduction
    (A : J → Finset J) (D : J × ℕ → Finset (J × ℕ))
    (hA : Pairwise (Disjoint on A)) (hD : Pairwise (Disjoint on D))
    (hDA : ∀ c d, d ∈ D c → d.1 ∈ A c.1)
    (e : ℕ ≃ (J × ℕ) × ℕ) (B : ℕ → Set (X J))
    (F : ℕ → X J → X J) (t : ℕ → X J)
    (hB : ∀ n, IsClopen (B n)) (hne : ∀ n, (B n).Nonempty)
    (hsmall : ∀ n a, a ∈ B (n+1) → ∀ b ∈ B (n+1), a (e n).1 (e n).2 = b (e n).1 (e n).2)
    (hnest : ∀ n a, a ∈ B (n+1) → a ∈ B n ∧ a + t n ∈ B n)
    (hmark : ∀ n a, a ∈ B (n+1) → ∀ b ∈ B (n+1), ∃ d ∈ D (e n).1, (a + t n) d ≠ b d)
    (ht : ∀ n, t n ∈ H (D (e n).1))
    (h0 : ∀ x, F 0 x = 0)
    (hstep : ∀ n x, F (n+1) x = F n x + (if x (e n).1 (e n).2 = 0 then 0 else t n)) :
    ∃ g : X J → X J, Continuous g ∧ Function.Injective g ∧
      (∀ x y, P (g x) (g y) ↔ P x y) ∧ ∀ n x, g x - F n x ∈ B n := by
  classical
  have hex (x : X J) : ∃ y, ∀ n, y - F n x ∈ B n := by
    let C (n : ℕ) := {y | y - F n x ∈ B n}
    have hc (n : ℕ) : IsClosed (C n) :=
      (hB n).isClosed.preimage (continuous_id.sub continuous_const)
    have hn (n : ℕ) : (C n).Nonempty := by
      obtain ⟨a,ha⟩ := hne n
      exact ⟨a + F n x, show a + F n x - F n x ∈ B n by simpa using ha⟩
    have hd (n : ℕ) : C (n+1) ⊆ C n := by
      intro y hy
      change y - F (n+1) x ∈ B (n+1) at hy
      change y - F n x ∈ B n
      rw [hstep] at hy
      split at hy
      · simpa using (hnest n _ hy).1
      · simpa only [sub_add_eq_sub_sub, sub_add_cancel] using (hnest n _ hy).2
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hd hn (hc 0).isCompact hc
    exact ⟨y, mem_iInter.mp hy⟩
  choose g hg using hex
  have hF (n : ℕ) : Continuous (F n) := by
    induction n with
    | zero => rw [funext h0]; exact continuous_const
    | succ n ih =>
      rw [funext (hstep n)]
      apply ih.add
      exact (continuous_of_discreteTopology
        (f := fun z : ZMod 2 => if z = 0 then (0 : X J) else t n)).comp
        ((continuous_apply (e n).2).comp (continuous_apply (e n).1))
  have hbit (d : J × ℕ) (k : ℕ) (x y : X J) :
      (g x - F (e.symm (d,k) + 1) x) d k = (g y - F (e.symm (d,k) + 1) y) d k := by
    simpa only [Equiv.apply_symm_apply] using
      hsmall (e.symm (d,k)) _ (hg x _) _ (hg y _)
  have hcont : Continuous g := by
    apply continuous_pi
    intro d
    apply continuous_pi
    intro k
    let n := e.symm (d,k) + 1
    have hbit' : (fun x => g x d k) = fun x => (g 0 - F n 0) d k + F n x d k := by
      funext x
      exact sub_eq_iff_eq_add.mp (hbit d k x 0)
    rw [hbit']
    exact (continuous_of_discreteTopology (f := fun z : ZMod 2 => (g 0 - F n 0) d k + z)).comp
      ((continuous_apply k).comp ((continuous_apply d).comp (hF n)))
  -- Earlier bits from other cells cannot affect this output cell.
  have hprev (x y : X J) (d : J × ℕ) (n : ℕ)
      (he : ∀ i < n, d ∈ D (e i).1 → x (e i).1 (e i).2 = y (e i).1 (e i).2) :
      F n x d = F n y d := by
    induction n with
    | zero => rw [h0, h0]
    | succ n ih =>
      rw [hstep, hstep, Pi.add_apply, Pi.add_apply, ih (fun i hi => he i (Nat.lt_succ_of_lt hi))]
      by_cases hd : d ∈ D (e n).1
      · rw [he n (Nat.lt_succ_self n) hd]
      · have hz := (mem_H.mp (ht n)) d hd
        split_ifs <;> simp [hz]
  have hall (x y : X J) (d : J × ℕ)
      (he : ∀ i, d ∈ D (e i).1 → x (e i).1 (e i).2 = y (e i).1 (e i).2) :
      g x d = g y d := by
    funext k
    have h := hbit d k x y
    simp only [Pi.sub_apply, hprev x y d _ (fun i _ => he i), sub_left_inj] at h
    exact h
  have hrest (x y : X J) (d : J × ℕ) (hd : ∀ c, d ∉ D c) : g x d = g y d :=
    hall x y d fun i hi => (hd _ hi).elim
  -- If the two inputs agree on this block up through stage n, a split at n
  -- separates them on the block at the limit.
  have branch (n : ℕ) (x y : X J)
      (hx : x (e n).1 (e n).2 ≠ 0) (hy : y (e n).1 (e n).2 = 0)
      (hxy : ∀ d ∈ D (e n).1, g x d = g y d)
      (hp : ∀ d ∈ D (e n).1, F n x d = F n y d) : False := by
    obtain ⟨d, hd, hbad⟩ := hmark n _ (hg x _) _ (hg y _)
    apply hbad
    rw [hstep, hstep, ite_eq_right hx, ite_eq_left hy, add_zero, sub_add_eq_sub_sub,
      sub_add_cancel, Pi.sub_apply, Pi.sub_apply, hxy d hd, hp d hd]
  have owner (c d : J × ℕ) (hd : d ∈ D c) (i : ℕ) (hi : d ∈ D (e i).1) :
      (e i).1 = c := by
    by_contra h
    exact Finset.disjoint_left.mp (hD h) hi hd
  have hcell (x y : X J) (c : J × ℕ) :
      (∀ d ∈ D c, g x d = g y d) ↔ x c = y c := by
    constructor
    · intro he
      by_contra hne'
      have first : ∃ i, (e i).1 = c ∧ x (e i).1 (e i).2 ≠ y (e i).1 (e i).2 := by
        obtain ⟨k,hk⟩ := Function.ne_iff.mp hne'
        exact ⟨e.symm (c,k), by simpa using hk⟩
      let n := Nat.find first
      have hnc : (e n).1 = c := (Nat.find_spec first).1
      have hnxy : x (e n).1 (e n).2 ≠ y (e n).1 (e n).2 := (Nat.find_spec first).2
      have hp : ∀ d ∈ D (e n).1, F n x d = F n y d := by
        rw [hnc]
        intro d hd
        apply hprev
        intro i hi hid
        by_contra hdiff
        exact Nat.find_min first hi ⟨owner c d hd i hid, hdiff⟩
      rw [← hnc] at he
      by_cases hx : x (e n).1 (e n).2 = 0
      · exact branch n y x (fun hy => hnxy (hx.trans hy.symm)) hx
          (fun d hd => (he d hd).symm) (fun d hd => (hp d hd).symm)
      · exact branch n x y hx (by
          by_contra hy
          exact hnxy (bit_ne_eq hx hy)) he hp
    · intro h d hd
      apply hall
      intro i hi
      rw [owner c d hd i hi, h]
  obtain ⟨hi, hp⟩ := blocks_reduction A D hA hD hDA g hcell hrest
  exact ⟨g, hcont, hi, hp, fun n x => hg x n⟩

/-- One reduction works for both the limit statement and the range restriction
of the given continuous map. The alternatives use only the corresponding
successive finite-stage equalities or separations. -/
theorem finish {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : X J → Y}
    (hf : Continuous f) (p : Prop)
    (A : J → Finset J) (D : J × ℕ → Finset (J × ℕ))
    (hA : Pairwise (Disjoint on A)) (hD : Pairwise (Disjoint on D))
    (hDA : ∀ c d, d ∈ D c → d.1 ∈ A c.1)
    (e : ℕ ≃ (J × ℕ) × ℕ) (B : ℕ → Set (X J))
    (F : ℕ → X J → X J) (t : ℕ → X J)
    (hB : ∀ n, IsClopen (B n)) (hne : ∀ n, (B n).Nonempty)
    (hsmall : ∀ n a, a ∈ B (n+1) → ∀ b ∈ B (n+1), a (e n).1 (e n).2 = b (e n).1 (e n).2)
    (hnest : ∀ n a, a ∈ B (n+1) → a ∈ B n ∧ a + t n ∈ B n)
    (hmark : ∀ n a, a ∈ B (n+1) → ∀ b ∈ B (n+1), ∃ d ∈ D (e n).1, (a + t n) d ≠ b d)
    (ht : ∀ n, t n ∈ H (D (e n).1))
    (h0 : ∀ x, F 0 x = 0)
    (hstep : ∀ n x, F (n+1) x = F n x + (if x (e n).1 (e n).2 = 0 then 0 else t n))
    (hflat : p → ∀ n b a, a ∈ B n → f (a + F n b) = f a)
    (hsep : ¬p → ∀ n z a, a ∈ B (n+1) → ∀ b ∈ B (n+1),
      f (a + F n z + t n) ≠ f (b + F n z)) : Conclusion f := by
  classical
  obtain ⟨g, hc, hi, hp, hg⟩ :=
    limit_reduction A D hA hD hDA e B F t hB hne hsmall hnest hmark ht h0 hstep
  refine ⟨g, hc, hi, hp, ?_⟩
  by_cases h : p
  · left
    refine ⟨f (g 0), ?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨hbase,_,_,hlim⟩ := series_limit e B F t hsmall hnest h0 hstep g hg
    apply tendsto_nhds_unique_of_forall ((hf.tendsto _).comp (hlim x)) tendsto_const_nhds
    exact fun n => hflat h n x _ (hbase n)
  · right
    refine ⟨hf.continuousOn, ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    by_contra hne'
    have first : ∃ i, x (e i).1 (e i).2 ≠ y (e i).1 (e i).2 := by
      have hxy : x ≠ y := fun hxy => hne' (congrArg g hxy)
      obtain ⟨c,hc'⟩ := Function.ne_iff.mp hxy
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hc'
      exact ⟨e.symm (c,k), by simpa using hk⟩
    let n := Nat.find first
    have hpref (m : ℕ) (hm : m ≤ n) : F m x = F m y := by
      induction m with
      | zero => rw [h0, h0]
      | succ m ih =>
        have hem : x (e m).1 (e m).2 = y (e m).1 (e m).2 :=
          not_not.mp (Nat.find_min first hm)
        rw [hstep, hstep, ih (Nat.le_of_succ_le hm), hem]
    have branch (u v : X J) (hu : u (e n).1 (e n).2 ≠ 0) (hv : v (e n).1 (e n).2 = 0)
        (heq : F n v = F n u) : f (g u) ≠ f (g v) := by
      have he' := hsep h n u _ (hg (n+1) u) _ (hg (n+1) v)
      rw [hstep, hstep, ite_eq_right hu, ite_eq_left hv, add_zero, heq, add_assoc,
        sub_add_cancel, sub_add_cancel] at he'
      exact he'
    have hdiff : x (e n).1 (e n).2 ≠ y (e n).1 (e n).2 := Nat.find_spec first
    by_cases hx : x (e n).1 (e n).2 = 0
    · exact branch y x (fun hy => hdiff (hx.trans hy.symm)) hx (hpref n le_rfl) he.symm
    · exact branch x y hx (by
        by_contra hy
        exact hdiff (bit_ne_eq hx hy)) (hpref n le_rfl).symm he

end LS
