import IUPrintedFinitePlacementTransportStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Order Ordinal MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The finite sharp arm of Theorem 4.5.3. Every prescribed set of
b levels is attained exactly, not merely bounded above. -/
theorem printed_forced_types_4_5_3_finite_exact {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hb : 0<b) (hba : b≤a) (finite : a<ω)
    (T : Set (Rank a)) (eT : Nonempty (T ≃o Rank b)) :
    ∃ (f : ActualDiagram M→ActualDiagram N),Measurable f ∧
      ∃ red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y),
        range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red)
          = PrintedForcedAlphabet T := by
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp finite
  have hbFinite : b<ω := hba.trans_lt finite
  obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp hbFinite
  subst a
  subst b
  obtain ⟨eT⟩ := eT
  let rM : Fin m ≃o Rank (m : Ordinal.{u}) := printedFiniteRankOrderIso m
  let rN : Fin n ≃o Rank (n : Ordinal.{u}) := printedFiniteRankOrderIso n
  let put (j : Fin m) : Fin n := rN.symm (eT.symm (rM j)).1
  have hi : StrictMono put := by
    intro x y h
    apply rN.symm.strictMono
    exact eT.symm.strictMono (rM.strictMono h)
  have key (j : Fin m) : printedFiniteRank n (put j)=(eT.symm (rM j)).1 :=
    rN.apply_symm_apply (eT.symm (rM j)).1
  have rangeT : range (fun q=>printedFiniteRank n (put q))=T := by
    apply Subset.antisymm
    · rintro _ ⟨q,rfl⟩
      change printedFiniteRank n (put q)∈T
      rw [key]
      exact (eT.symm (rM q)).2
    · intro t ht
      refine ⟨rM.symm (eT ⟨t,ht⟩),?_⟩
      change printedFiniteRank n (put (rM.symm (eT ⟨t,ht⟩)))=t
      rw [key,OrderIso.apply_symm_apply,OrderIso.symm_apply_apply]
  let f := printedFinitePlacement M.schedule N.schedule put
  have red := printedFinitePlacement_reduces M N put hi
  have mf := printedFinitePlacement_measurable M.schedule N.schedule put
  let A := range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M (m : Ordinal.{u})) f red)
  have upper : A⊆PrintedForcedAlphabet T := by
    rintro v ⟨p,rfl⟩
    let q := printedReductionPair N (ActualPrefix M (m : Ordinal.{u})) f red p
    have h := (printedPairSymbol_fibre N.schedule q (printedPairSymbol N.schedule q)).mp rfl
    rw [←rangeT]
    exact printedFinitePlacement_only_forced_alphabet M N put hi p.1.1 p.1.2 _ h.1.1 h.1.2 h.2
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective rN.symm rN.symm.injective
  have cm : Countable (Rank (m : Ordinal.{u})) := rM.symm.injective.countable
  have cn : Countable (Rank (n : Ordinal.{u})) := rN.symm.injective.countable
  obtain ⟨U,⟨eU⟩,lower⟩ := printed_forced_types_4_5_3_lower M N cm cn hb f mf red
  have incl : U⊆T := by
    intro r hr
    let v : PrintedPairSymbols (n : Ordinal.{u}) :=
      ⟨(r,.incomparable),Or.inl (by nofun)⟩
    have hv : v∈PrintedForcedAlphabet U := by
      refine ⟨hr,?_⟩
      intro h
      cases h
    exact (upper (lower hv)).1
  have hm : T.ncard ≤ U.ncard :=
    (Nat.card_congr (eT.toEquiv.trans eU.toEquiv.symm)).le
  have e : U=T := Set.eq_of_subset_of_ncard_le incl hm (Set.toFinite _)
  exact ⟨f,mf,red,Subset.antisymm upper (e ▸ lower)⟩


/-- Theorem 4.5.3 in both literal arms: forced lower alphabets at arbitrary
countable height, and every finite requested alphabet attained exactly. -/
theorem printed_theorem_4_5_3 {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a)) (hb : 0<b) (hba : b≤a) :
    (∀ (f : ActualDiagram M→ActualDiagram N),Measurable f →
      ∀ red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y),
      ∃ T : Set (Rank a),Nonempty (T ≃o Rank b) ∧ PrintedForcedAlphabet T ⊆
        range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red)) ∧
    (a<ω → ∀ (T : Set (Rank a)),Nonempty (T ≃o Rank b) →
      ∃ (f : ActualDiagram M→ActualDiagram N),Measurable f ∧
        ∃ red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y),
          range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red)
          =PrintedForcedAlphabet T) :=
  ⟨printed_forced_types_4_5_3_lower M N hc ha hb,printed_forced_types_4_5_3_finite_exact M N hb hba⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_forced_types_4_5_3_finite_exact

#print axioms InvariantsUniversality.Chapter4.Interval.printed_theorem_4_5_3
