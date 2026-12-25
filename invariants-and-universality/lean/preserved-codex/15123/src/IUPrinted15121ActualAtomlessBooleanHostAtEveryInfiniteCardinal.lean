import IUPrinted15121ActualResidualFiniteFiberBooleanCofinality

open Set
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.ActualAtomlessBase

universe u
noncomputable section

def pointSeed (I : Type u) : I ⊕ ULift.{u} ℕ → Set (I × (ℕ → Bool))
  | .inl i => {x | x.1 = i}
  | .inr n => {x | x.2 n.down = true}

abbrev Base (I : Type u) := BooleanSubalgebra.closure (Set.range (pointSeed I))

def coord {I : Type u} (i : I ⊕ ULift.{u} ℕ) : Base I :=
  ⟨pointSeed I i,BooleanSubalgebra.mem_closure_of_mem ⟨i,rfl⟩⟩

theorem coordinate_injection (I : Type u) :
    Function.Injective (fun i : I => coord (.inl i)) := by
  intro i j h
  have he := congrArg (fun b : Base I => (b : Set (I × (ℕ → Bool)))) h
  have h₀ : (i,fun _ => false) ∈ (coord (.inl i) : Set (I × (ℕ → Bool))) := rfl
  exact (show (i,fun _ => false) ∈ (coord (.inl j) : Set (I × (ℕ → Bool))) from he ▸ h₀)

theorem cardinal_eq (I : Type u) (hI : Cardinal.aleph0 ≤ #I) : #(Base I : Type u) = #I := by
  apply le_antisymm _ (Cardinal.mk_le_of_injective (coordinate_injection I))
  apply ResidualFiber.closure_card_le_of_le (pointSeed I) #I hI
  simp only [Cardinal.mk_sum,Cardinal.lift_id]
  have hn : #(ULift.{u} ℕ) ≤ #I := by
    simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using hI
  exact Cardinal.add_le_of_le hI le_rfl hn

private def PrefixDependent {I : Type u} (b : Set (I × (ℕ → Bool))) (n : ℕ) : Prop :=
  ∀ i x y, (∀ k < n, x k = y k) → ((i,x) ∈ b ↔ (i,y) ∈ b)

private theorem finite_prefix {I : Type u} {b : Set (I × (ℕ → Bool))}
    (hb : b ∈ Base I) : ∃ n, PrefixDependent b n := by
  refine BooleanSubalgebra.closure_bot_sup_induction
    (p := fun d _ => ∃ n, PrefixDependent d n) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
    | inr n =>
      refine ⟨n.down + 1,fun i x y h => ?_⟩
      change x n.down = true ↔ y n.down = true
      exact Iff.of_eq (congrArg (fun k : Bool => k = true) (h n.down (Nat.lt_succ_self _)))
  · exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  · rintro b _ c _ ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m,fun i x y h => ?_⟩
    exact or_congr (hn i x y (fun k hk => h k (hk.trans_le (le_max_left _ _))))
      (hm i x y (fun k hk => h k (hk.trans_le (le_max_right _ _))))
  · rintro b _ ⟨n,hn⟩
    exact ⟨n,fun i x y h => not_congr (hn i x y h)⟩

theorem nontrivial_base {I : Type u} (hI : Nonempty I) : Nontrivial (Base I) := by
  obtain ⟨i⟩ := hI
  refine ⟨⟨⊥,⊤,fun e => ?_⟩⟩
  have ee := congrArg (fun b : Base I => (b : Set (I × (ℕ → Bool)))) e
  have hi : (i,fun _ => false) ∈ ((⊤ : Base I) : Set (I × (ℕ → Bool))) := trivial
  rw [← ee] at hi
  exact (show False from hi)

/-- A fresh coordinate properly splits every nonzero element of the
actual generated algebra, even over singular sizes. -/
theorem atomless_base {I : Type u} {b : Base I} (hb : b ≠ ⊥) :
    ∃ c : Base I, c ≠ ⊥ ∧ c < b := by
  classical
  let D := I × (ℕ → Bool)
  have hn : ((b : Set D)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.2
    intro e
    exact hb (Subtype.ext e)
  obtain ⟨⟨i,x⟩,hx⟩ := hn
  obtain ⟨n,hd⟩ := finite_prefix b.property
  let yes := Function.update x n true
  let no := Function.update x n false
  have hy : (i,yes) ∈ (b : Set D) := (hd i x yes
    (fun j hj => (Function.update_of_ne hj.ne _ _).symm)).1 hx
  have hr : (i,no) ∈ (b : Set D) := (hd i x no
    (fun j hj => (Function.update_of_ne hj.ne _ _).symm)).1 hx
  let c : Base I := b ⊓ coord (.inr ⟨n⟩)
  refine ⟨c,?_,lt_of_le_of_ne inf_le_left ?_⟩
  · intro e
    have hc : (i,yes) ∈ (c : Set D) := ⟨hy,Function.update_self _ _ _⟩
    rw [e] at hc
    exact hc
  · intro e
    have hc : (i,no) ∈ (c : Set D) := (congrArg (fun z : Base I => (z : Set D)) e).symm ▸ hr
    have hh : no n = true := hc.2
    exact Bool.noConfusion ((Function.update_self n false x).symm.trans hh)

theorem actual_atomless_boolean_base_at_cardinal (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (D : Type u) (inst : BooleanAlgebra D),
      let _ : BooleanAlgebra D := inst
      #D = κ ∧ Nontrivial D ∧ ∀ b : D, b ≠ ⊥ → ∃ c : D, c ≠ ⊥ ∧ c < b := by
  let I := κ.out
  have hI : #I = κ := Cardinal.mk_out κ
  have hInf : Infinite I := Cardinal.aleph0_le_mk_iff.1 (hI.symm ▸ hκ)
  have hN : Nonempty I := hInf.nonempty
  exact ⟨Base I,inferInstance,(cardinal_eq I (hI.symm ▸ hκ)).trans hI,
    nontrivial_base hN,fun _ hb => atomless_base hb⟩

end
end InvariantsUniversality.ResidualDetector.ActualAtomlessBase

#print axioms InvariantsUniversality.ResidualDetector.ActualAtomlessBase.actual_atomless_boolean_base_at_cardinal
