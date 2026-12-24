import IUPrintedFinitePacketGrowthStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem finiteTypedSplitGraph_mono {b : Bool} {C M C' M' : FiniteIndexMatching}
    (hC : C.graph⊆C'.graph) (hM : M.graph⊆M'.graph) (u v : SplitChildDigit b)
    (h : finiteTypedSplitGraph C M u v) : finiteTypedSplitGraph C' M' u v := by
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  cases u <;> cases v <;> simp only [finiteTypedSplitGraph] at h ⊢
  · exact hC h
  · exact hM h

def TypedPairFinitePackets.Includes {a : Ordinal.{u}} (A B : TypedPairFinitePackets a) : Prop :=
  ∀ c : PrintedLocalMatchCell a,(B.cell c).graph⊆(A.cell c).graph

theorem TypedPairFinitePackets.legalLocalGraph_mono {a : Ordinal.{u}}
    {A B : TypedPairFinitePackets a} (h : A.Includes B)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (p : ℕ) (u v : (P.childAt k r s).Digit)
    (hB : B.legalLocalGraph P k r s p u v) :
    A.legalLocalGraph P k r s p u v := by
  unfold TypedPairFinitePackets.legalLocalGraph at hB ⊢
  by_cases h₀ : r.1<k.1
  · rw [dite_eq_left h₀] at hB ⊢
    exact h (.prefixCell r p) hB
  rw [dite_eq_right h₀] at hB ⊢
  by_cases h₁ : r=k
  · rw [dite_eq_left h₁] at hB ⊢
    exact finiteTypedSplitGraph_mono (h (.shared p)) (h (.privateCell s p)) _ _ hB
  rw [dite_eq_right h₁] at hB ⊢
  by_cases h₂ : r.1=k.1+1
  · rw [dite_eq_left h₂] at hB ⊢
    obtain ⟨t,i,j,hK,⟨hs,m,hu,hv⟩ | ⟨hs,l,m,hm,hu,hv⟩⟩ := hB
    · exact ⟨t,i,j,h (.firstClass p t.1) hK,Or.inl ⟨hs,m,hu,hv⟩⟩
    · exact ⟨t,i,j,h (.firstClass p t.1) hK,Or.inr ⟨hs,l,m,h (.firstMember s p t.1 i) hm,hu,hv⟩⟩
  rw [dite_eq_right h₂] at hB ⊢
  by_cases h₃ : r.1=k.1+2 ∧ P.extra s=true
  · rw [dite_eq_left h₃] at hB ⊢
    exact ⟨h (.extraClass s p) hB.1,h (.extraMember s p _) hB.2⟩
  · rw [dite_eq_right h₃] at hB ⊢
    exact h (.ordinary s r p) hB

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.legalLocalGraph_mono
