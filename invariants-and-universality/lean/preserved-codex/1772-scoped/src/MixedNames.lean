import ActualSecondSignedDTwo

/-! Counting actual regular-open names for subsets. All index types are
ground sets. Coverage is local below every condition, so the selected
index may be a new ordinal name. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedNames
open Set Cardinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P X : Type u} [Preorder P]

/-- A ground roster of at most c Boolean subsets. Each subset name is
locally equal to an entry on a dense set in the original poset. -/
def Cover (P X : Type u) [Preorder P] (c : Cardinal.{u}) : Prop :=
  ∃ K : Type u, #K ≤ c ∧ ∃ E : K → X → PosetRO P,
    ∀ (G : X → PosetRO P) (p : P), ∃ q ≤ p, ∃ k, ∀ x, ∀ t ≤ q,
      (condition t ≤ G x ↔ condition t ≤ E k x)

/-- A forced injection of the checked index cardinal into the power set. -/
def Separated (P X : Type u) [Preorder P] (c : Cardinal.{u}) : Prop :=
  ∃ E : c.ord.ToType → X → PosetRO P, ∀ i j, i ≠ j → ∀ p : P, ∃ q ≤ p,
    ∃ x, ¬ (condition q ≤ E i x ↔ condition q ≤ E j x)

theorem separated_ground (c : Cardinal.{u}) (h : c ≤ 2 ^ #X) : Separated P X c := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def c.ord.ToType (Set X)).1
    ((mk_ord_toType c).trans_le (h.trans_eq mk_set.symm))
  let E (i : c.ord.ToType) (x : X) : PosetRO P := if x ∈ e i then ⊤ else ⊥
  have he (p : P) (i : c.ord.ToType) (x : X) : condition p ≤ E i x ↔ x ∈ e i := by
    by_cases hx : x ∈ e i
    · simp [hx,E]
    · rw [show E i x = ⊥ from ite_eq_right hx,condition_le_iff]
      exact iff_of_false (roSet_bot p) hx
  refine ⟨E,fun i j hij p => ?_⟩
  by_contra! bad
  exact hij (e.injective (Set.ext fun x => (he p i x).symm.trans
    ((bad p le_rfl x).trans (he p j x))))

theorem cover_restrict {Y : Type u} {c : Cardinal.{u}} (h : Cover P Y c)
    (hle : #X ≤ #Y) : Cover P X c := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def X Y).1 hle
  obtain ⟨K,hK,E,hE⟩ := h
  refine ⟨K,hK,fun k x => E k (e x),fun G p => ?_⟩
  obtain ⟨q,hq,k,h⟩ := hE (Function.extend e G (fun _ => ⊥)) p
  exact ⟨q,hq,k,fun x t ht => by
    simpa only [e.injective.extend_apply] using h (e x) t ht⟩

private def readOption : Option P → PosetRO P
  | none => ⊥
  | some p => condition p

/-- A Boolean value has a deciding antichain of size at most r. Store the
positive part in r slots, using none to represent an unused slot. -/
theorem nice_code {r : Cardinal.{u}}
    (cc : DeltaCount.ChainCondition (succ r) (@SparseNames.Compatible P _))
    (D : PosetRO P) :
    ∃ f : r.ord.ToType → Option P, (⨆ a, readOption (f a)) = D := by
  classical
  have hd : SparseNames.DenseBelow (fun p : P => condition p ≤ D ∨ condition p ≤ Dᶜ) := by
    intro p
    let F (b : Bool) := if b then D else Dᶜ
    have hf : D ⊔ Dᶜ ≤ ⨆ b, F b := sup_le (le_iSup F true) (le_iSup F false)
    rw [sup_compl_eq_top] at hf
    obtain ⟨q,hq,b,hb⟩ := condition_choose (le_top.trans hf : condition p ≤ _)
    cases b
    · exact ⟨q,hq,Or.inr hb⟩
    · exact ⟨q,hq,Or.inl hb⟩
  obtain ⟨A,hA,hinc,hmeet⟩ := SparseNames.exists_deciding_antichain _ hd
  have hs : #A ≤ r := lt_succ_iff.mp (cc A (fun _ hi _ hj => hinc hi hj))
  obtain ⟨e⟩ := (Cardinal.le_def A r.ord.ToType).1 (hs.trans_eq (mk_ord_toType r).symm)
  let g (a : A) := if condition a.val ≤ D then some a.val else none
  let f := Function.extend e g (fun _ => none)
  refine ⟨f, le_antisymm (iSup_le fun i => ?_) ?_⟩
  · by_cases hi : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := hi
      unfold f
      rw [e.injective.extend_apply]
      unfold g
      split
      · exact ‹condition a.val ≤ D›
      · exact bot_le
    · unfold f
      rw [Function.extend_apply' _ _ _ hi]
      exact bot_le
  · intro p hp
    apply (roSet_iSup _ _).2
    intro q hq
    obtain ⟨a,ha,t,ht,hta⟩ := hmeet q
    have hat : condition a ≤ D := by
      rcases hA a ha with ok | bad
      · exact ok
      have hD := (condition_le_iff t D).2 ((D : LowerSet P).lower (ht.trans hq) hp)
      have hfalse := le_inf hD ((condition_mono hta).trans bad)
      rw [inf_compl_eq_bot] at hfalse
      exact (roSet_bot t ((condition_le_iff _ _).1 hfalse)).elim
    refine ⟨t,ht,e ⟨a,ha⟩,(condition_le_iff _ _).1 ?_⟩
    unfold f
    rw [e.injective.extend_apply,show g ⟨a,ha⟩ = some a from ite_eq_left hat]
    exact condition_mono hta

theorem nice_count {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) (gch : (2 : Cardinal) ^ r = succ r)
    (hp : #P ≤ succ r)
    (cc : DeltaCount.ChainCondition (succ r) (@SparseNames.Compatible P _))
    (hx : #X ≤ r) :
    #(X → PosetRO P) ≤ succ r := by
  have hω := hr.trans (lt_succ r).le
  have hp' : #(Option P) ≤ succ r := by
    rw [mk_option]
    exact (add_le_add_left hp 1).trans_eq (add_eq_left hω (one_lt_aleph0.le.trans hω))
  have hro : #(PosetRO P) ≤ succ r := by
    let read (f : r.ord.ToType → Option P) := ⨆ a, readOption (f a)
    have hs : Function.Surjective read := nice_code cc
    apply (mk_le_of_surjective hs).trans
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right hp').trans_eq
      (successor_power_of_gch hr gch le_rfl (aleph0_pos.trans_le hr).ne')
  rw [mk_arrow,lift_id,lift_id]
  apply (power_le_power_right hro).trans
  exact (power_le_power_left (aleph0_pos.trans_le hω).ne' hx).trans_eq
    (successor_power_of_gch hr gch le_rfl (aleph0_pos.trans_le hr).ne')

end MixedNames
