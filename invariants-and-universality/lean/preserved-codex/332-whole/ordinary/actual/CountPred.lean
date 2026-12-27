import CountPad
import IU311OrdinalReadout

namespace InvariantsUniversality.CountArity.Dock.Bind
open Set Function IU311OrdinalReadout
open scoped Classical
noncomputable section

/-- A valid pair consists of two infinite ranges with different underlying sets. -/
def valid (q : PaddedTuple 2) : Prop :=
  (read (q 0)).Infinite ∧ (read (q 1)).Infinite ∧ read (q 0) ≠ read (q 1)

theorem valid_meas : MeasurableSet {q | valid q} :=
  (read_infinite.preimage (measurable_pi_apply 0)).inter
    ((read_infinite.preimage (measurable_pi_apply 1)).inter
      (eq_borel.preimage (f := fun q : PaddedTuple 2 => (q 0,q 1)) ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).compl)

theorem total_value {b : Row} {s : X} (h : read b = s.val) : x (total b) = s := by
  rw [total_eq (show (read b).Infinite from h.symm ▸ s.property.2)]
  exact Subtype.ext h

def query (p : X → X → Bool) (s : Tuple 2) := p (s 0) (s 1)

theorem query_read (p : X → X → Bool)
    (hp : Measurable (fun a : Names × Names => p (x a.1) (x a.2))) :
    readable (query p) := by
  refine ⟨to_countable _,fun d => ?_⟩
  have h : MeasurableSet (fiberRead (query p) d) := by
    apply (valid_meas.inter ((measurableSet_singleton d).preimage
      (hp.comp ((total_meas.comp (measurable_pi_apply 0)).prodMk
        (total_meas.comp (measurable_pi_apply 1)))))).congr
    ext q
    change (valid q ∧ p (x (total (q 0))) (x (total (q 1))) = d) ↔ _
    constructor
    · rintro ⟨⟨h₀,h₁,ne⟩,e⟩
      have diff : x (total (q 0)) ≠ x (total (q 1)) := by
        rw [total_eq h₀,total_eq h₁]
        exact fun a => ne (congrArg Subtype.val a)
      refine ⟨duo _ _ diff,Fin.forall_fin_two.mpr ⟨?_,?_⟩,e⟩
      · rw [duo_zero,total_eq h₀]; rfl
      · rw [duo_one,total_eq h₁]; rfl
    · rintro ⟨s,hs,e⟩
      have h₀ : read (q 0) = (s 0).val := hs 0
      have h₁ : read (q 1) = (s 1).val := hs 1
      rw [total_value h₀,total_value h₁]
      refine ⟨?_,e⟩
      unfold valid
      rw [h₀,h₁]
      exact ⟨(s 0).property.2,(s 1).property.2,fun a =>
        (show (0 : Fin 2) ≠ 1 by decide) (s.injective (Subtype.ext a))⟩
  rw [sameOption]
  exact h

theorem orderFromShape (s t : Hat) :
    s.val ⊆ t.val ↔ ∀ p ∈ Ranked.shape s t, false ∈ p → true ∈ p := by
  constructor
  · rintro h _ ⟨d,sub,rfl⟩ a
    refine mem_sInter.mpr fun p hp => ?_
    have ha := mem_sInter.mp a p hp
    rcases sub hp with rfl|rfl|⟨z,rfl⟩
    · contradiction
    · trivial
    · exact h ha
  · intro h z hz
    have a : Ranked.col s t z ∈ Ranked.shape s t :=
      ⟨{Ranked.col s t z},singleton_subset_iff.mpr (Or.inr (Or.inr ⟨z,rfl⟩)),sInter_singleton _⟩
    exact h _ a hz

theorem shapeSub {s t u v : Hat} (d : s ≠ t) (e : u ≠ v)
    (l : u.val ⊆ v.val → s.val ⊆ t.val) (r : v.val ⊆ u.val → t.val ⊆ s.val) :
    shape (duo s t d) ⊆ shape (duo u v e) := by
  rintro _ (rfl|⟨F,rfl⟩)
  · exact Or.inl rfl
  by_cases hs : (F : Set Cantor) ⊆ s.val <;> by_cases ht : (F : Set Cantor) ⊆ t.val
  · exact Or.inr ⟨∅,Set.ext (Fin.forall_fin_two.mpr (by
      simp [IU311FiniteSymbols.meetColumn,duo_zero,duo_one,hs,ht]))⟩
  · obtain ⟨z,hz,nz⟩ := not_subset.mp (show ¬ u.val ⊆ v.val from fun k => ht (hs.trans (l k)))
    exact Or.inr ⟨{z},Set.ext (Fin.forall_fin_two.mpr (by
      simp [IU311FiniteSymbols.meetColumn,duo_zero,duo_one,hs,ht,hz,nz]))⟩
  · obtain ⟨z,hz,nz⟩ := not_subset.mp (show ¬ v.val ⊆ u.val from fun k => hs (ht.trans (r k)))
    exact Or.inr ⟨{z},Set.ext (Fin.forall_fin_two.mpr (by
      simp [IU311FiniteSymbols.meetColumn,duo_zero,duo_one,hs,ht,hz,nz]))⟩
  · exact Or.inl (Set.ext (Fin.forall_fin_two.mpr (by
      simp [IU311FiniteSymbols.meetColumn,duo_zero,duo_one,hs,ht])))

end
end InvariantsUniversality.CountArity.Dock.Bind
