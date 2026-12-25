import IUHaydonTerminal

/-! The weight and cardinality computations for the space constructed
by the recursion. No estimates about the cardinality of P(H) or about
multiplicities on the square occur here. -/

open Set MeasureTheory TopologicalSpace Cardinal
namespace Haydon
noncomputable section

theorem weight_lower {X : Type} [TopologicalSpace X] [m : MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (ht : ℵ₀ < absoluteMeasuredType μ)
    {B : Set (Set X)} (hb : IsTopologicalBasis B) : ℵ₁ ≤ #B := by
  by_contra! h
  let _ := hb.secondCountableTopology (le_aleph0_iff_set_countable.mp
    (lt_aleph_one_iff.mp h))
  obtain ⟨S,hs,he⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X)
  have hg : AbsoluteMeasuredGenerators μ S := by
    constructor
    · intro E hE
      have h1 := MeasurableSpace.measurableSet_generateFrom hE
      rw [← he] at h1
      exact h1
    · intro E hE
      exact ⟨E,by rw [← he]; exact hE,Filter.EventuallyEq.rfl⟩
  exact ht.not_ge ((csInf_le' (s := absoluteMeasuredTypes μ) (a := #S) ⟨S,hg,rfl⟩).trans
    (le_aleph0_iff_set_countable.mpr hs))

variable (V : Index → Node)

theorem terminal_card {c : Calendar} {b : Branch} (hV : Coherent id V)
    (st : ∀ i, Step c b i (fun a => V a.val) (V i)) : #(terminal V) = 𝔠 := by
  classical
  apply le_antisymm
  · choose j hj using point_stage V st
    let f : terminal V → Index × BorelCode := fun x =>
      (j x,(V (j x)).out.code ⟨{atStage V (j x) x},measurableSet_singleton _⟩)
    have inj : Function.Injective f := by
      intro x y he
      have hij : j x = j y := congrArg Prod.fst he
      have eq := congrArg Prod.snd he
      dsimp only [f] at eq
      rw [← hij] at eq
      exact hj x y (singleton_injective (Subtype.mk.inj ((V (j x)).out.code.injective eq)))
    have hc : #BorelCode = 𝔠 := by
      rw [BorelCode,mk_arrow,mk_list_eq_aleph0,mk_nat,lift_aleph0,aleph0_power_aleph0]
    refine (mk_le_of_injective inj).trans ?_
    rw [mk_prod,mk_index,hc,lift_uzero,lift_uzero]
    exact (mul_le_mul' aleph_one_le_continuum le_rfl).trans
      (Cardinal.mul_eq_self aleph0_le_continuum).le
  · have hs : Function.Surjective (atStage V ⊥) :=
      proj_surjective (bond id V) (bond_self _ _) hV.trans hV.surj _
    have hz : (V ⊥).s = Stage.cantor :=
      (st ⊥).base.start ⟨fun a => not_lt_bot (show a.val < ⊥ from a.property)⟩
    have hc : #(V ⊥).s.X = 𝔠 := by
      rw [hz]
      change #(ℕ → Bool) = 𝔠
      rw [mk_arrow,mk_bool,mk_nat,lift_uzero,lift_uzero,two_power_aleph0]
    exact hc.symm.trans_le (mk_le_of_surjective ((V ⊥).forget_onto.comp hs))

#print axioms weight_lower
#print axioms terminal_card
end
end Haydon
