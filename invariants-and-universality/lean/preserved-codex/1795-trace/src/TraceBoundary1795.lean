import TraceBranches1795

/-! Formal boundary of the ordinary receiver. Quantifying over a club
does not remove the countable counterexamples. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension
open scoped Ordinal
universe u
variable {κ θ : Cardinal.{u}}

/-- No choice of ambient host cardinal fixes the join while retaining
the traced cardinal of the ground size bound. The assertion ruled out
here is an external inference, not the printed forcing statement. -/
theorem noEventualBridge (d : CohenSlices κ θ) :
    ¬ (∀ᶠ M in club, ∀ H : FilterOn M (Add κ), ∀ G : Generic M (CohenAlgebra κ),
      Projects (regular (Add κ)) H G → Model G κ θ → InternalSize G (Cantor _) κ →
      Conclusion G κ θ → ∃ a : Cardinal.{u}, a = 𝔠 ∧ IU179.FaceNumbers a (size M θ)) := by
  intro purported
  obtain ⟨M,hm,_,⟨existsH,chooseG⟩,bridge⟩ :=
    cofinal (d.and purported) (Set.countable_empty)
  obtain ⟨H⟩ := existsH hm
  obtain ⟨G,proj,s,_,_,_,hr,_,_⟩ := chooseG H
  obtain ⟨_,rfl,h⟩ := bridge H G proj s.model hr s.conclusion
  exact (s.obstruction hm).2.2.2.2 h

/-- Paired evidence on the exact same projected generic. The ordinary
ground minimum and the internal continuum are both present. The ground
cardinal exceeds the ambient continuum and the trace lies strictly below. -/
theorem twoCarriers (d : CohenSlices κ θ) (hs : κ.IsStrongLimit)
    (hk : ℵ₀ < κ) {a : Hull.{u}} (ha : a.Countable) :
    ∃ (M : Hull.{u}) (H : FilterOn M (Add κ)) (G : Generic M (CohenAlgebra κ)),
      a ⊆ M ∧ M.Countable ∧ Projects (regular (Add κ)) H G ∧
      Slice G κ θ ∧ InternalSize G (Cantor _) κ ∧
      IU179.FaceNumbers κ θ ∧ 𝔠 < κ ∧
      size M κ = ℵ₀ ∧ size M θ = ℵ₀ ∧
      ¬ IU179.FaceNumbers (size M κ) (size M θ) ∧
      ¬ IU179.FaceNumbers 𝔠 (size M θ) := by
  obtain ⟨M,H,G,sub,hm,proj,s,hr,_,no,no'⟩ := countableWitness d ha
  obtain ⟨faces,lt⟩ := groundGap s.conclusion hs hk
  exact ⟨M,H,G,sub,hm,proj,s,hr,faces,lt,(s.countable hm).1,(s.countable hm).2,no,no'⟩

/-- In both Cohen alternatives the proposed ambient inference fails.
The general Boolean alternative retains its internal continuum premise. -/
theorem boundary1795 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenSlices (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω) ∧
      ¬ (∀ᶠ M in club, ∀ G : Generic M (CohenAlgebra (ℵ_ ω₁ : Cardinal.{u})),
        Model G (ℵ_ ω₁) (ℵ_ ω) → Conclusion G (ℵ_ ω₁) (ℵ_ ω) →
          IU179.FaceNumbers 𝔠 (size M (ℵ_ ω)))) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(IU1632.Index B (Color κ)) = κ →
        GeneralSlices B κ (theta κ.ord.cof)) ∧ CohenSlices κ (theta κ.ord.cof) ∧
      ¬ (∀ᶠ M in club, ∀ G : Generic M (CohenAlgebra κ),
        Model G κ (theta κ.ord.cof) → Conclusion G κ (theta κ.ord.cof) →
          IU179.FaceNumbers 𝔠 (size M (theta κ.ord.cof)))) := by
  obtain ⟨jump,general⟩ := scopedBranches.{u}
  constructor
  · intro hg
    refine ⟨jump hg,fun h => noEventualBridge (jump hg) ?_⟩
    exact h.mono fun _ hm _ G _ m _ c => ⟨𝔠,rfl,hm G m c⟩
  · intro k hk hs hc
    obtain ⟨all,cohen⟩ := general k hk hs hc
    refine ⟨all,cohen,fun h => noEventualBridge cohen ?_⟩
    exact h.mono fun _ hm _ G _ m _ c => ⟨𝔠,rfl,hm G m c⟩

end IU1795
