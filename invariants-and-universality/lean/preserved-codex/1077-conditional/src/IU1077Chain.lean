import IU1077Approx

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter MeasurableSpace

variable {G D K : Type} [Group G] [Group D] [Group K]

omit [Group G] in
theorem fragments [Infinite G] (n : ℕ) :
    ∃ (s : Finset G) (B : (s → Bool) → Set (Shots G)),
      (∀ v, MeasurableSet (B v)) ∧ (∀ v, (fair G).real (B v) ≤ stepSize n) ∧
      ⋃ v, B v = univ := by
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq G n
  refine ⟨s,fun v => cylinder (α := fun _ : G => Bool) s {v},
    fun v => (measurableSet_singleton v).cylinder s,?_,?_⟩
  · intro v
    rw [measureReal_def,fair,infinitePi_cylinder _ (measurableSet_singleton v),
      pi_singleton]
    simp only [equal_coin,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hs,
      ENNReal.toReal_pow,ENNReal.coe_toReal,unitInterval.coe_toNNReal]
    exact le_rfl
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨s.restrict x,rfl⟩

def Joins (i : D →* G) (c : Cocycle G K) (a b : Pair G → Shots G) : Prop :=
  ∃ φ : Pair G → K, (∀ k, MeasurableSet {p | φ p = k}) ∧
    ∀ d, ∀ᵐ p ∂pairs G, φ (simultaneous (i d) p) =
      c.c (i d) (a p) * φ p * (c.c (i d) (b p))⁻¹

theorem joins_self (i : D →* G) (c : Cocycle G K) (a : Pair G → Shots G) : Joins i c a a := by
  refine ⟨fun _ => 1,fun k => ?_,fun d => ae_of_all _ fun p => by simp⟩
  by_cases hk : (1 : K) = k <;> simp [hk]

theorem joins_trans [Countable K] {i : D →* G} {c : Cocycle G K} {a b r : Pair G → Shots G}
    (h : Joins i c a b) (h' : Joins i c b r) : Joins i c a r := by
  obtain ⟨φ,m,hφ⟩ := h
  obtain ⟨ψ,n,hψ⟩ := h'
  refine ⟨fun p => φ p * ψ p,fun k => ?_,?_⟩
  · let : MeasurableSpace K := ⊤
    let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
    have mφ : Measurable φ := measurable_to_countable' m
    have mψ : Measurable ψ := measurable_to_countable' n
    exact (mφ.mul mψ) (measurableSet_singleton _)
  intro d
  filter_upwards [hφ d,hψ d] with p hp hq
  rw [hp,hq]
  simp only [mul_assoc,inv_mul_cancel_left]

/-- Failure of a bridge produces arbitrarily close pullbacks of the
same cocycle which are not cohomologous. The pullbacks are specifically
the equivariant changes of coordinates constructed in IU1077Mix. -/
theorem close_pair [Infinite G] [Countable K] (i : D →* G) (c : Cocycle G K)
    (h : ∀ φ, ¬ Bridge i c φ) (S : Finset D) (ε : ℝ) (he : 0 < ε) :
    ∃ A B : Set (Shots G), MeasurableSet A ∧ MeasurableSet B ∧
      (∀ d ∈ S, (pairs G).real {p | c.c (i d) (mix A p) ≠ c.c (i d) (mix B p)} < ε) ∧
      ¬ Joins i c (mix A) (mix B) := by
  obtain ⟨n,hn⟩ := ((eventually_all_finset S).mpr
    (fun d _ => step_discrete _ (c.measurable (i d)) ε he)).exists
  obtain ⟨s,B,mB,hB,uB⟩ := fragments (G := G) n
  let T (t : Finset (s → Bool)) := ⋃ v ∈ t, B v
  have mt (t : Finset (s → Bool)) : MeasurableSet (T t) :=
    MeasurableSet.biUnion t.countable_toSet (fun v _ => mB v)
  by_contra no
  have joins (t : Finset (s → Bool)) : Joins i c Prod.fst (mix (T t)) := by
    induction t using Finset.induction_on with
    | empty =>
      have heq : T ∅ = ∅ := by simp [T]
      rw [heq,mix_empty]
      exact joins_self _ _ _
    | @insert v t _ ih =>
      apply joins_trans ih
      by_contra hh
      apply no
      refine ⟨T t,T (insert v t),mt _,mt _,fun d hd => hn d hd _ _ ?_,hh⟩
      refine ⟨mix_preserves (mt _),mix_preserves (mt _),fun g => ?_⟩
      have heq : T (insert v t) = B v ∪ T t := by simp [T]
      rw [heq]
      apply le_trans _ ((mix_step (T t) (B v) (mB v) g).trans (hB v))
      exact measureReal_mono (fun _ hh => Ne.symm hh)
  have hu : T Finset.univ = univ := by simpa [T] using uB
  have j := joins Finset.univ
  rw [hu,mix_all] at j
  obtain ⟨φ,hφ⟩ := j
  exact h φ hφ

end
end IU1077
