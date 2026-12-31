import PureDonor.MeasureSigmaJoin

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section FullHullRemoval
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m)
variable [@IsFiniteMeasure Ω m μ]

private theorem rawRelativeHullCount_baseCut_on_ae (E R : Set Ω) (hE : RawMS m E)
    (Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, x ∈ E →
      rawRelativeHullCount (m := m) μ (R ∩ E) Q x = rawRelativeHullCount (m := m) μ R Q x := by
  classical
  have h (i : Fin Q.width) :
      rawBaseHull (m := m) μ ((R ∩ E) ∩ Q.cell i) =ᵐ[μ] E ∩ rawBaseHull (m := m) μ (R ∩ Q.cell i) := by
    rw [show (R ∩ E) ∩ Q.cell i = E ∩ (R ∩ Q.cell i) by
      ext x; simp [and_assoc, and_left_comm]]
    exact rawBaseHull_baseCut_ae (m := m) μ hE
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hxE
  unfold rawRelativeHullCount
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : (x ∈ rawBaseHull (m := m) μ ((R ∩ E) ∩ Q.cell i)) =
      (x ∈ rawBaseHull (m := m) μ (R ∩ Q.cell i)) :=
    (hx i).trans (propext ⟨And.right,fun hu=>⟨hxE,hu⟩⟩)
  simp only [rawHullBit,he]

/-- A measurable original base cut localizes the countable physical
rank test, on that cut. No completion of the ambient sigma-algebra. -/
theorem rawRelativeInfiniteRank_baseCut_on_ae (P : ℕ → RawOutputFinitePartition n)
    (E R : Set Ω) (hE : RawMS m E) :
    ∀ᵐ x ∂μ, x ∈ E →
      (x ∈ rawRelativeInfiniteRank (m := m) μ P (R ∩ E) ↔
        x ∈ rawRelativeInfiniteRank (m := m) μ P R) := by
  filter_upwards [ae_all_iff.mpr (fun j => rawRelativeHullCount_baseCut_on_ae μ E R hE (P j))] with x hx
  intro hxE
  rw [rawRelativeInfiniteRank_spec,rawRelativeInfiniteRank_spec]
  have hfun : (fun j=>rawRelativeHullCount (m := m) μ (R ∩ E) (P j) x) =
      (fun j=>rawRelativeHullCount (m := m) μ R (P j) x) := funext fun j=>hx j hxE
  rw [hfun]

private theorem rawFullHullRemove_candidate_ae (P : ℕ → RawOutputFinitePartition n)
    (R : Set Ω) :
    ∀ᵐ x ∂μ, x ∈ rawRelativeInfiniteRank (m := m) μ P R →
      ∃ j : ℕ, ∃ i : Fin (P j).width,
        x ∈ rawBaseHull (m := m) μ (R ∩ (P j).cell i) ∧
          x ∈ rawRelativeInfiniteRank (m := m) μ P (R \ (R ∩ (P j).cell i)) := by
  classical
  have hc (j : ℕ) :
      ∀ᵐ x ∂μ, ∀ i l : Fin (P j).width, i ≠ l →
        x ∈ rawRelativeInfiniteRank (m := m) μ P (R ∩ (P j).cell i) →
        x ∈ rawRelativeInfiniteRank (m := m) μ P (R \ (R ∩ (P j).cell l)) := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun l => ?_))
    by_cases hil : i = l
    · exact Filter.Eventually.of_forall (fun _ h _ => (h hil).elim)
    · have hs : R ∩ (P j).cell i ⊆ R \ (R ∩ (P j).cell l) := by
        intro x hx
        exact ⟨hx.1, fun h' => Set.disjoint_left.mp ((P j).disjoint hil) hx.2 h'.2⟩
      filter_upwards [rawRelativeInfiniteRank_mono_ae (m := m) μ P hs] with x hx _
      exact hx
  filter_upwards [ae_all_iff.mpr hc,
    ae_all_iff.mpr (fun j => rawRelativeInfiniteRank_finite_cover (m := m) μ P (P j) R)] with x hdrop hinf
  intro hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 2)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hinf j hx)
  have htwo : 1 < (rawRelativeHullActive (m := m) μ R (P j) x).card := by
    rw [←rawRelativeHullCount_filter]
    exact hj
  obtain ⟨l,hl,hle⟩ := Finset.exists_mem_ne htwo i
  exact ⟨j,l,by simpa only [rawRelativeHullActive,Finset.mem_filter,Finset.mem_univ,true_and] using hl,
    hdrop j i l hle.symm hi⟩

/-- Remove one actual sigma-join event with hull exactly the prescribed
base patch. Unlike a uniformly positive-mass cut, this retains the entire
a.e. infinite-rank patch of the remainder. -/
theorem rawFullHullRemove_noRankLoss (P : ℕ → RawOutputFinitePartition n)
    {R U : Set Ω} (hR : RawMS (m ⊔ n) R) (hU : RawMS m U)
    (hInf : U ≤ᵐ[μ] rawRelativeInfiniteRank (m := m) μ P R) :
    ∃ D : Set Ω, RawMS (m ⊔ n) D ∧ D ⊆ R ∩ U ∧
      rawBaseHull (m := m) μ D =ᵐ[μ] U ∧
      rawRelativeInfiniteRank (m := m) μ P (R \ D) =ᵐ[μ] rawRelativeInfiniteRank (m := m) μ P R := by
  classical
  let I := Σ j : ℕ, Fin (P j).width
  let : Encodable I := Encodable.ofCountable I
  let cut (a : I) := R ∩ (P a.1).cell a.2
  let d (k : ℕ) : Set Ω := match (Encodable.decode k : Option I) with
    | none => ∅
    | some a => cut a
  have dm (k : ℕ) : RawMS (m ⊔ n) (d k) := by
    cases hk : (Encodable.decode k : Option I) with
    | none => simpa only [d,hk] using @MeasurableSet.empty Ω (m ⊔ n)
    | some a =>
      have hn : n ≤ m ⊔ n := le_sup_right
      simpa only [d,hk,cut] using hR.inter (hn _ ((P a.1).event a.2))
  have dR (k : ℕ) : d k ⊆ R := by
    cases hk : (Encodable.decode k : Option I) with
    | none => simp only [d,hk,empty_subset]
    | some a => simpa only [d,hk,cut] using (inter_subset_left : R ∩ (P a.1).cell a.2 ⊆ R)
  let H := rawRelativeInfiniteRank (m := m) μ P
  let E (k : ℕ) : Set Ω := U ∩ (rawBaseHull (m := m) μ (d k) ∩ H (R \ d k))
  have Em (k : ℕ) : RawMS m (E k) :=
    hU.inter ((@measurableSet_toMeasurable Ω m μ (d k)).inter
      (rawRelativeInfiniteRank_measurable (m := m) μ P _))
  let B : ℕ → Set Ω := disjointed E
  have Bm (k : ℕ) : RawMS m (B k) := @MeasurableSet.disjointed Ω m E Em k
  have Bsub (k : ℕ) : B k ⊆ E k := disjointed_le E k
  have Bdj : Pairwise (Disjoint on B) := disjoint_disjointed E
  have hBcov : U ≤ᵐ[μ] ⋃ k, B k := by
    rw [show (⋃ k, B k) = ⋃ k, E k from iUnion_disjointed]
    filter_upwards [hInf,rawFullHullRemove_candidate_ae (m := m) μ P R] with x hRinf hCand
    intro hx
    obtain ⟨j,i,hi₁,hi₂⟩ := hCand (hRinf hx)
    let a : I := ⟨j,i⟩
    refine Set.mem_iUnion.mpr ⟨Encodable.encode a,?_⟩
    have hEq : d (Encodable.encode a) = R ∩ (P j).cell i := by
      simp only [d, Encodable.encodek,cut,a]
    exact ⟨hx,by rw [hEq]; exact ⟨hi₁,hi₂⟩⟩
  let D := ⋃ k, B k ∩ d k
  have Dm : RawMS (m ⊔ n) D := by
    have hm : m ≤ m ⊔ n := le_sup_left
    exact @MeasurableSet.iUnion Ω ℕ (m ⊔ n) _ _ (fun k => (hm _ (Bm k)).inter (dm k))
  have Dsub : D ⊆ R ∩ U := by
    intro x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨dR k hk.2,(Bsub k hk.1).1⟩
  have remSub (k : ℕ) : (R \ d k) ∩ B k ⊆ R \ D := by
    intro x hx
    refine ⟨hx.1.1,?_⟩
    intro hD
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hD
    by_cases hkl : k = l
    · exact hx.1.2 (hkl.symm ▸ hl.2)
    · exact Set.disjoint_left.mp (Bdj hkl) hx.2 hl.1
  have onCut (k : ℕ) :
      ∀ᵐ x ∂μ, x ∈ B k → x ∈ rawBaseHull (m := m) μ D ∧ x ∈ H (R \ D) := by
    have hLocal := rawBaseHull_baseCut_ae (m := m) μ (B := B k) (U := d k) (Bm k)
    have hMono := rawBaseHull_mono_ae (m := m) μ (subset_iUnion (fun k => B k ∩ d k) k)
    have hRank := rawRelativeInfiniteRank_baseCut_on_ae (m := m) μ P (B k) (R \ d k) (Bm k)
    have hRem := rawRelativeInfiniteRank_mono_ae (m := m) μ P (remSub k)
    filter_upwards [hLocal,hMono,hRank,hRem] with x hL hM hC hT
    intro hx
    have hUse := (Bsub k hx).2
    exact ⟨hM ((Iff.of_eq hL).mpr ⟨hx,hUse.1⟩),hT ((hC hx).mpr hUse.2)⟩
  have onU : ∀ᵐ x ∂μ, x ∈ U → x ∈ rawBaseHull (m := m) μ D ∧ x ∈ H (R \ D) := by
    filter_upwards [hBcov,ae_all_iff.mpr onCut] with x hx hC
    intro hxu
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hx hxu)
    exact hC k hk
  have dhull : rawBaseHull (m := m) μ D =ᵐ[μ] U := by
    have hc := rawBaseHull_least_ae (m := m) μ hU (Dsub.trans inter_subset_right)
    filter_upwards [hc,onU] with x hx hT
    exact propext ⟨hx,fun hu=>(hT hu).1⟩
  have outside : ∀ᵐ x ∂μ, x ∈ Uᶜ → x ∈ H R → x ∈ H (R \ D) := by
    have hs : R ∩ Uᶜ ⊆ R \ D := fun _ hx=>⟨hx.1,fun hD=>hx.2 ((Dsub hD).2)⟩
    have hl := rawRelativeInfiniteRank_baseCut_on_ae (m := m) μ P Uᶜ R hU.compl
    filter_upwards [hl,rawRelativeInfiniteRank_mono_ae (m := m) μ P hs] with x hx hy
    exact fun hu hR₀=>hy ((hx hu).mpr hR₀)
  refine ⟨D,Dm,Dsub,dhull,?_⟩
  filter_upwards [onU,outside,rawRelativeInfiniteRank_mono_ae (m := m) μ P
    (show R \ D ⊆ R from Set.sdiff_subset)] with x hIn hOut hMon
  refine propext ⟨hMon,fun hR₀=>?_⟩
  by_cases hu : x ∈ U
  · exact (hIn hu).2
  · exact hOut hu hR₀


/-- A common original base patch can be served by countably many pairwise
disjoint original sigma-join events, each with full hull on that patch. -/
theorem rawFullHull_disjoint_sequence_of_rank (P : ℕ → RawOutputFinitePartition n)
    {R U : Set Ω} (hR : RawMS (m ⊔ n) R) (hU : RawMS m U)
    (hInf : U ≤ᵐ[μ] rawRelativeInfiniteRank (m := m) μ P R) :
    ∃ V : ℕ → Set Ω, (∀ j, RawMS (m ⊔ n) (V j)) ∧ Pairwise (Disjoint on V) ∧
      (∀ j, V j ⊆ R ∩ U) ∧ (∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U) := by
  classical
  let H := rawRelativeInfiniteRank (m := m) μ P
  let State := {R : Set Ω // RawMS (m ⊔ n) R ∧ U ≤ᵐ[μ] H R}
  have existsD (s : State) := rawFullHullRemove_noRankLoss (m := m) μ P s.2.1 hU s.2.2
  let d (s : State) := Classical.choose (existsD s)
  have specD (s : State) := Classical.choose_spec (existsD s)
  let next (s : State) : State := ⟨s.1 \ d s,s.2.1.diff (specD s).1,by
    filter_upwards [s.2.2,(specD s).2.2.2] with x hx hT
    exact fun hu => (Iff.of_eq hT).mpr (hx hu)⟩
  let rem : ℕ → State := Nat.rec ⟨R, hR, hInf⟩ (fun _ s => next s)
  let V (j : ℕ) := d (rem j)
  have hNext (j : ℕ) : (rem (j+1)).1 = (rem j).1 \ V j := rfl
  have hm : Antitone (fun j => (rem j).1) := antitone_nat_of_succ_le fun j=>by
    change (rem (j+1)).1 ⊆ (rem j).1
    rw [hNext]
    exact Set.sdiff_subset
  have hV (j : ℕ) : V j ⊆ (rem j).1 ∩ U := (specD (rem j)).2.1
  have hPair (i j : ℕ) (hij : i < j) : Disjoint (V i) (V j) := by
    refine Set.disjoint_left.mpr (fun x hi hj=>?_ )
    have h := hm (Nat.succ_le_of_lt hij) (hV j hj).1
    change x ∈ (rem (i+1)).1 at h
    rw [hNext i] at h
    exact h.2 hi
  refine ⟨V,fun j => (specD (rem j)).1,?_ ,?_ ,fun j => (specD (rem j)).2.2.1⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact hPair i j h
    · exact (hPair j i h).symm
  · intro j x hx
    exact ⟨hm (Nat.zero_le j) (hV j hx).1,(hV j hx).2⟩

/-- Literal full-hull rows on the infinite-rank patch cut out by the
fixed countable family of tests. The events belong to the actual
raw sigma-join, not a quotient or a completion. -/
theorem rawFullHull_disjoint_sequence_infinitePatch (P : ℕ → RawOutputFinitePartition n) :
    let U := rawRelativeInfiniteRank (m := m) μ P (Set.univ : Set Ω)
    ∃ V : ℕ → Set Ω, (∀ j, RawMS (m ⊔ n) (V j)) ∧ Pairwise (Disjoint on V) ∧
      (∀ j, V j ⊆ U) ∧ (∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U) := by
  dsimp only
  let U := rawRelativeInfiniteRank (m := m) μ P (Set.univ : Set Ω)
  obtain ⟨V,hm,hd,hV,hh⟩ := rawFullHull_disjoint_sequence_of_rank (m := m) μ P
    (@MeasurableSet.univ Ω (m ⊔ n)) (rawRelativeInfiniteRank_measurable (m := m) μ P univ)
    (show U ≤ᵐ[μ] U from Filter.Eventually.of_forall fun _ h=>h)
  exact ⟨V,hm,hd,fun j => (hV j).trans inter_subset_right,hh⟩


/-- Cofinality is testwise a.e. This is not any simultaneous assertion
over the potentially uncountable family of original finite tests. -/
def RawHullRankCofinal (P : ℕ → RawOutputFinitePartition n) : Prop :=
  ∀ Q : RawOutputFinitePartition n, ∀ᵐ x ∂μ, ∃ i : ℕ,
    rawFiniteHullCount (m := m) μ Q x ≤ rawFiniteHullCount (m := m) μ (P i) x

omit [IsFiniteMeasure μ] in
theorem rawHullInfinitePatch_cofinal_unique (P Q : ℕ → RawOutputFinitePartition n)
    (hP : RawHullRankCofinal (m := m) μ P) (hQ : RawHullRankCofinal (m := m) μ Q) :
    rawRelativeInfiniteRank (m := m) μ P univ =ᵐ[μ] rawRelativeInfiniteRank (m := m) μ Q univ := by
  have mono (A B : ℕ → RawOutputFinitePartition n) (hB : RawHullRankCofinal (m := m) μ B) :
      rawRelativeInfiniteRank (m := m) μ A univ ≤ᵐ[μ] rawRelativeInfiniteRank (m := m) μ B univ := by
    filter_upwards [ae_all_iff.mpr (fun j => hB (A j))] with x hx
    intro hA
    rw [rawRelativeInfiniteRank_spec] at hA ⊢
    rintro ⟨b,hb⟩
    apply hA
    refine ⟨b,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hij⟩ := hx i
    change rawRelativeHullCount (m := m) μ univ (A i) x ≤ b
    rw [rawRelativeHullCount_univ]
    exact hij.trans (by
      have h := hb (Set.mem_range_self j)
      change rawRelativeHullCount (m := m) μ univ (B j) x ≤ b at h
      simpa only [rawRelativeHullCount_univ] using h)
  filter_upwards [mono P Q hQ,mono Q P hP] with x hPQ hQP
  exact propext ⟨hPQ,hQP⟩

theorem exists_rawHullInfinitePatch_full_sequence :
    ∃ P : ℕ → RawOutputFinitePartition n, RawHullRankCofinal (m := m) μ P ∧
      let U := rawRelativeInfiniteRank (m := m) μ P (Set.univ : Set Ω)
      RawMS m U ∧ ∃ V : ℕ → Set Ω,
        (∀ j, RawMS (m ⊔ n) (V j)) ∧ Pairwise (Disjoint on V) ∧
          (∀ j, V j ⊆ U) ∧ (∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U) := by
  obtain ⟨P,_,_,hP⟩ := rawFiniteHullCount_cofinal_refining (m := m) (n := n) μ
  exact ⟨P,hP,rawRelativeInfiniteRank_measurable (m := m) μ P univ,
    rawFullHull_disjoint_sequence_infinitePatch (m := m) μ P⟩


end FullHullRemoval
end
end InvariantsAndUniversality.MeasureGeometry
#print axioms InvariantsAndUniversality.MeasureGeometry.rawRelativeInfiniteRank_baseCut_on_ae
#print axioms InvariantsAndUniversality.MeasureGeometry.rawFullHullRemove_noRankLoss
#print axioms InvariantsAndUniversality.MeasureGeometry.rawFullHull_disjoint_sequence_infinitePatch
#print axioms InvariantsAndUniversality.MeasureGeometry.rawHullInfinitePatch_cofinal_unique
#print axioms InvariantsAndUniversality.MeasureGeometry.exists_rawHullInfinitePatch_full_sequence
