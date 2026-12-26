import JumpPositive

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

attribute [local instance] arrayPolish

variable {L : Type} [Countable L] (e : ℕ ≃ (L × ℕ) × ℕ)

/-- The trivial ideal on each finite target. Nonempty sections are
detected by a finite union of the actual point tests. -/
def prefixField (n : ℕ) : Field L where
  Y := Fin n → Bool
  I := fun _ => {A | A = ∅}
  ideal := by
    constructor
    · exact fun _ => rfl
    · intro _ A B h hB
      exact eq_empty_of_subset_empty (h.trans (show B = ∅ from hB).subset)
    · intro _ A h
      change (⋃ i, A i) = ∅
      exact eq_empty_of_subset_empty (iUnion_subset fun i => (show A i = ∅ from h i).subset)
  inv := fun _ _ _ => rfl
  ccc := by
    intro _ B _ _
    exact Set.toFinite B |>.countable
  test := by
    intro D _ _ A hA
    have eq : {q : CellBase L × D | ¬{y | (q.1,q.2,y) ∈ A} = ∅} =
        ⋃ y, (fun q : CellBase L × D => (q.1,q.2,y)) ⁻¹' A := by
      ext q
      simp only [mem_ofPred_eq,← Set.nonempty_iff_ne_empty,mem_iUnion,mem_preimage]
      rfl
    change MeasurableSet {q : CellBase L × D | ¬{y | (q.1,q.2,y) ∈ A} = ∅}
    rw [eq]
    exact MeasurableSet.iUnion fun y =>
      hA.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  R := {q | bits e n q.1 = q.2}
  analytic := by
    have c : Continuous (bits e n) := continuous_pi fun i =>
      (continuous_apply (e i).2).comp (continuous_apply (e i).1)
    exact (isClosed_eq (c.comp continuous_fst) continuous_snd).analyticSet
  positive := fun x => (show {y | bits e n x = y}.Nonempty from ⟨_,rfl⟩).ne_empty

omit [Countable L] in
theorem distinguishes {k : ℕ} (v : Fin k → CellBase L) (hv : Injective v) :
    ∀ᶠ n in atTop, Injective (fun i => bits e n (v i)) := by
  change ∀ᶠ n in atTop, ∀ ⦃i j : Fin k⦄, bits e n (v i) = bits e n (v j) → i = j
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨c,hc⟩ := Function.ne_iff.mp (hv.ne h)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hc
  let t := e.symm (c,b)
  filter_upwards [eventually_gt_atTop t] with n hn
  intro he
  have he' := congrFun he ⟨t,hn⟩
  exact (hb (by simpa only [bits,t,e.apply_symm_apply] using he')).elim

theorem necessary [Nonempty L] {m : ℕ → ℕ} (h : BoundedChoice L m) :
    Tendsto m atTop atTop := by
  obtain ⟨u⟩ : Nonempty (ℕ ≃ (L × ℕ) × ℕ) := nonempty_equiv_of_countable
  obtain ⟨r,hr,D,hD⟩ := h (prefixField u)
  refine tendsto_atTop.2 fun k => ?_
  let x (i : Fin k) : CellBase L := fun _ j => decide (j=i.val)
  have hx : Injective x := by
    intro i j he
    obtain ⟨c⟩ := ‹Nonempty L›
    have he' := congrFun (congrFun he (c,0)) i.val
    exact Fin.ext (by simpa only [x,decide_eq_true_eq,decide_true,true_eq_decide_iff] using he')
  filter_upwards [distinguishes u (r ∘ x) (hr.2.1.comp hx)] with n hn
  let f (i : Fin k) := bits u n (r (x i))
  have hf (i : Fin k) : f i ∈ D n := by
    obtain ⟨y,hy,he⟩ := (hD n).2 (x i)
    exact (show f i = y from he).symm ▸ hy
  have card := Finset.card_le_card_of_injOn (s := Finset.univ) (t := D n) f
    (fun i _ => hf i) hn.injOn
  simpa only [Finset.card_univ,Fintype.card_fin] using card.trans (hD n).1

end InvariantsUniversality.LeastSupports.IdealJumpPortable
