import IUPrintedDegreeTypedPlacementStock
import IUPrintedFinitePairDegreeStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Set Function Order
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- Any natural bound on the canonical palette must accommodate both
always-forced symbols on each distinct level of the source ordinal. -/
theorem printedCanonicalPalette_finite_bound {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b)
    (d : ℕ)
    (h : PrintedPairRestrictionFor N (ActualPrefix M b) d (printedPairSymbol N.schedule)) :
      Finite (Rank b) ∧ 2*Nat.card (Rank b)≤d := by
  obtain ⟨_,_,⟨f,mf,hf,red⟩,t,ht,hC⟩ := h
  obtain ⟨T,⟨e⟩,hT⟩ := printed_forced_types_4_5_3_lower M N cb ca hb f mf red
  have sub : PrintedForcedAlphabet T⊆(↑t : Set (PrintedPairSymbols a)) := by
    intro p hp
    obtain ⟨j,rfl⟩ := hT hp
    exact hC _ (hf (mem_range_self j.1.1)) (hf (mem_range_self j.1.2))
  let A : Bool×Rank b → t := fun v=>by
    let s := (printedForcedAlphabet_equiv T) (.inl (v.1,e.symm v.2))
    exact ⟨s.1,sub s.2⟩
  have iA : Injective A := by
    intro p q h
    have eq : (printedForcedAlphabet_equiv T) (.inl (p.1,e.symm p.2)) =
        (printedForcedAlphabet_equiv T) (.inl (q.1,e.symm q.2)) :=
      Subtype.ext (congrArg (fun v : t=>v.1) h)
    have h' := Sum.inl.inj ((printedForcedAlphabet_equiv T).injective eq)
    exact Prod.ext (congrArg (fun z : Bool×T=>z.1) h') (e.symm.injective (congrArg (fun z : Bool×T=>z.2) h'))
  have le := Nat.card_le_card_of_injective A iA
  rw [Nat.card_prod] at le
  have hBool : Nat.card Bool=2 := by simp
  rw [hBool] at le
  exact ⟨Finite.of_injective (fun r=>A (false,r)) (fun _ _ h=>congrArg Prod.snd (iA h)),
    le.trans (by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using ht)⟩

/-- The printed infinite-height obstruction against every finite
palette bound, using the actual countable canonical color map. -/
theorem printedCanonicalPalette_infinite_lower {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : ω≤b)
    (d : ℕ) :
    ¬PrintedPairRestrictionFor N (ActualPrefix M b) d (printedPairSymbol N.schedule) := by
  intro h
  let f (n : ℕ) : Rank b := ⟨n,(Ordinal.natCast_lt_omega0 n).trans_le hb⟩
  let _ : Infinite (Rank b) := Infinite.of_injective f (fun _ _ he=>Nat.cast_inj.mp (congrArg Subtype.val he))
  exact Finite.false (printedCanonicalPalette_finite_bound M N cb ca (omega0_pos.trans_le hb) d h).1

/-- For finite source height inside any infinite height, placement at
the first positive odd ranks gives exactly the uniform 2m upper bound
even for countably many arbitrary standard Borel colors jointly. -/
theorem printed_pair_degree_4_5_4_infinite_finite_joint {a : Ordinal.{u}}
    {m : ℕ} (_hm : 0<m) (ha : ω≤a)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem a) (ca : Countable (Rank a))
    {J : Type v} [Countable J] {Y : J→Type w}
    [∀ j,MeasurableSpace (Y j)] [∀ j,StandardBorelSpace (Y j)]
    (c : ∀ j,PrintedInequivalentPair (printedDiagramSpec N.schedule)→Y j)
    (hC : ∀ j,PrintedPairColoringValid N (c j)) :
    PrintedPairRestrictionFor N (ActualPrefix M (m : Ordinal.{u})) (2*m) (fun p j=>c j p) := by
  let _ : Countable (Rank (m : Ordinal.{u})) := (printedFiniteRankOrderIso m).symm.injective.countable
  let _ : Finite (Rank (m : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso m).symm
    (printedFiniteRankOrderIso m).symm.injective
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel inferInstance M
  let put (q : Rank (m : Ordinal.{u})) : Rank a :=
    ⟨((2*printedRankNumber m q+1 : ℕ) : Ordinal.{u}),
      (Ordinal.natCast_lt_omega0 _).trans_le ha⟩
  have hp : StrictMono put := by
    intro q r h
    change ((2*printedRankNumber m q+1 : ℕ) : Ordinal.{u}) <
      ((2*printedRankNumber m r+1 : ℕ) : Ordinal.{u})
    have e : printedRankNumber m q<printedRankNumber m r :=
      (printedFiniteRankOrderIso m).symm.strictMono h
    exact Nat.cast_lt.mpr (by omega)
  have hPath (q : Rank (m : Ordinal.{u})) :
      ¬IsSuccLimit (put q).1 := by
    change ¬IsSuccLimit (((2*printedRankNumber m q+1 : ℕ) : Ordinal.{u}))
    rw [Nat.cast_add_one,←Order.succ_eq_add_one]
    exact Order.not_isSuccLimit_succ _
  let T := range put
  let _ : Finite T := (Set.finite_range put).to_subtype
  have hT : T.ncard=m := by
    rw [Set.ncard_range_of_injective hp.injective]
    exact (Nat.card_congr (printedFiniteRankOrderIso m).symm.toEquiv).trans (by simp)
  have adjEmpty : printedAdjacentRanks T=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨i,rfl⟩,_,⟨j,rfl⟩,h⟩
    change (((2*printedRankNumber m j+1 : ℕ) : Ordinal.{u})) =
      (((2*printedRankNumber m i+1 : ℕ) : Ordinal.{u})) + 1 at h
    have he : 2*printedRankNumber m j+1=(2*printedRankNumber m i+1)+1 := by exact_mod_cast h
    omega
  let _ : Finite (printedAdjacentRanks T) := (show (printedAdjacentRanks T).Finite by rw [adjEmpty]; exact finite_empty).to_subtype
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (printedAdjacentRanks T) := Fintype.ofFinite _
  let _ : Finite (PrintedForcedAlphabet T) := Finite.of_equiv _ (printedForcedAlphabet_equiv T)
  have hgT : (PrintedForcedAlphabet T).ncard=2*m := by
    have eq := Nat.card_congr (printedForcedAlphabet_equiv T).symm
    change (PrintedForcedAlphabet T).ncard=Nat.card ((Bool×T)⊕printedAdjacentRanks T) at eq
    rw [Nat.card_sum,Nat.card_prod] at eq
    simpa [hT,adjEmpty] using eq
  obtain ⟨f,mf,red,hs⟩ := printed_degree_typed_placement M N inferInstance ca put hp
    (fun q _ h=>False.elim (hPath q h))
  obtain ⟨B,q,mB,hg,hcolors⟩ := printedJointPairColors_from_reduction N
    (ActualPrefix M (m : Ordinal.{u})) ca (omega0_pos.trans_le ha) c hC f mf red
  let Z := q '' PrintedForcedAlphabet T
  have fZ : Z.Finite := (Set.toFinite _ : (PrintedForcedAlphabet T).Finite).image q
  refine ⟨B,mB,hg,fZ.toFinset,?_,?_⟩
  · rw [←Set.ncard_eq_toFinset_card _ fZ,←hgT]
    exact Set.ncard_image_le (Set.toFinite _)
  · intro p hx hy
    exact fZ.mem_toFinset.mpr (Set.image_mono hs (hcolors p hx hy))

/-- For any smaller positive height, one Borel restriction has a
countable set of joint values, even for countably many maps. -/
theorem printed_pair_degree_4_5_4_joint_countable {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b) (hba : b≤a)
    {J : Type v} [Countable J] {Y : J→Type w}
    [∀ j,MeasurableSpace (Y j)] [∀ j,StandardBorelSpace (Y j)]
    (c : ∀ j,PrintedInequivalentPair (printedDiagramSpec N.schedule)→Y j)
    (hC : ∀ j,PrintedPairColoringValid N (c j)) :
    ∃ (B : Set (ActualDiagram N)) (Z : Set (∀ j,Y j)), MeasurableSet B ∧ Z.Countable ∧
      (∃ g : ActualDiagram M→ActualDiagram N,Measurable g ∧ range g⊆B ∧
        ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (g x) (g y)) ∧
      ∀ (p : PrintedInequivalentPair (printedDiagramSpec N.schedule)),p.1.1∈B→p.1.2∈B→(fun j=>c j p)∈Z := by
  let _ : Countable (Rank b) := cb
  let _ : Countable (Rank a) := ca
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel cb M
  let put (q : Rank b) : Rank a := ⟨q.1,q.2.trans_le hba⟩
  have hp : StrictMono put := fun _ _ h=>h
  obtain ⟨f,mf,red,_⟩ := printed_degree_typed_placement M N cb ca put hp (fun _ _ h=>h)
  obtain ⟨B,q,mB,hg,hcolors⟩ := printedJointPairColors_from_reduction N (ActualPrefix M b)
    ca (hb.trans_le hba) c hC f mf red
  exact ⟨B,q '' range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red),
    mB,(Set.to_countable _).image _,hg,hcolors⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_degree_4_5_4_infinite_finite_joint
#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_degree_4_5_4_joint_countable
#print axioms InvariantsUniversality.Chapter4.Interval.printedCanonicalPalette_infinite_lower
