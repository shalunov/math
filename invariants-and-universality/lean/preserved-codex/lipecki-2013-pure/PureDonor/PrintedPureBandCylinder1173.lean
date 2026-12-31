import PureDonor.MeasureSigmaJoin
import Mathlib.Data.Nat.Pairing

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

abbrev RawPureCubeColumn := ℕ → Bool
abbrev RawPureCubeRow := Σ m : ℕ, (Fin m → Bool) → Bool

def rawPureCubeRowBit (r : RawPureCubeRow) (x : RawPureCubeColumn) : Bool :=
  r.2 (fun j => x j.1)

/-- A finite list of distinct binary columns can be distinguished by
one finite prefix, and hence realizes any assigned pattern in one row. -/
private theorem rawPureCubeRow_pattern (s : Finset RawPureCubeColumn) (b : s → Bool) :
    ∃ r : RawPureCubeRow, ∀ x : s, rawPureCubeRowBit r x.1 = b x := by
  classical
  have hne (x y : s) (h : x ≠ y) : ∃ i : ℕ, x.1 i ≠ y.1 i := by
    by_contra! h'
    exact h (Subtype.ext (funext h'))
  let q (x y : s) : ℕ := if h : x ≠ y then Nat.find (hne x y h) else 0
  let m := (Finset.univ : Finset (s × s)).sup (fun p => q p.1 p.2) + 1
  have hm (x y : s) : q x y < m :=
    Nat.lt_of_le_of_lt (Finset.le_sup (f := fun p : s × s => q p.1 p.2) (Finset.mem_univ (x,y)))
      (Nat.lt_succ_self _)
  let pref (x : s) : Fin m → Bool := fun i => x.1 i.1
  have hp : Injective pref := by
    intro x y hxy
    by_contra hn
    have hq : x.1 (q x y) ≠ y.1 (q x y) := by
      simpa only [q,dite_eq_left hn] using Nat.find_spec (hne x y hn)
    exact hq (congrFun hxy ⟨q x y,hm x y⟩)
  let tbl (v : Fin m → Bool) : Bool := if h : ∃ x : s, pref x = v then b (Classical.choose h) else false
  refine ⟨⟨m,tbl⟩,fun x => ?_⟩
  have h : ∃ y : s, pref y = pref x := ⟨x,rfl⟩
  have hId := hp (Classical.choose_spec h)
  change tbl (pref x) = b x
  simp only [tbl,dite_eq_left h,hId]

/-- One fixed countable supply of Boolean rows realizes every finite
subset of the continuum many columns, arbitrarily far down the supply. -/
theorem exists_rawPureCubeMatrix :
    ∃ A : ℕ → RawPureCubeColumn → Bool,
      ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
        ∃ j ≥ N, ∀ x : s, A j x.1 = b x := by
  classical
  have hS : (Set.univ : Set RawPureCubeRow).Countable := Set.countable_univ
  obtain ⟨e,he⟩ := hS.exists_eq_range ⟨⟨0,fun _ => false⟩, Set.mem_univ _⟩
  refine ⟨fun j => rawPureCubeRowBit (e (Nat.unpair j).1),fun s b N => ?_⟩
  obtain ⟨r,hr⟩ := rawPureCubeRow_pattern s b
  obtain ⟨l,hl⟩ := show r ∈ Set.range e from he ▸ Set.mem_univ r
  refine ⟨Nat.pair l N,Nat.right_le_pair l N,?_⟩
  simpa only [Nat.unpair_pair,hl] using hr

#print axioms exists_rawPureCubeMatrix

section ActualEvents
variable {Ω : Type*}

/-- Literal tail unions, not Stone-space joins. -/
def rawPureTail (V : ℕ → Set Ω) (N : ℕ) : Set Ω :=
  ⋃ j : {j : ℕ // N ≤ j}, V j.1

def rawPureColumnEvent (V : ℕ → Set Ω) (A : ℕ → RawPureCubeColumn → Bool)
    (c : RawPureCubeColumn) : Set Ω :=
  ⋃ j : {j : ℕ // A j c = true}, V j.1

def rawPureTailPattern (V : ℕ → Set Ω) (A : ℕ → RawPureCubeColumn → Bool)
    (N : ℕ) (s : Finset RawPureCubeColumn) (b : s → Bool) : Set Ω :=
  rawPureTail V N ∩ ⋂ c : s,
    if b c then rawPureColumnEvent V A c else (rawPureColumnEvent V A c)ᶜ

theorem rawPureTail_measurable {r : MeasurableSpace Ω} (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS r (V j)) (N : ℕ) :
    RawMS r (rawPureTail V N) :=
  @MeasurableSet.iUnion Ω {j : ℕ // N ≤ j} r _ _ (fun j=>hV j.1)

theorem rawPureColumnEvent_measurable {r : MeasurableSpace Ω} (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS r (V j)) (A : ℕ → RawPureCubeColumn → Bool) (c : RawPureCubeColumn) :
    RawMS r (rawPureColumnEvent V A c) :=
  @MeasurableSet.iUnion Ω {j : ℕ // A j c = true} r _ _ (fun j=>hV j.1)

theorem rawPureTailPattern_measurable {r : MeasurableSpace Ω} (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS r (V j)) (A : ℕ → RawPureCubeColumn → Bool)
    (N : ℕ) (s : Finset RawPureCubeColumn) (b : s → Bool) :
    RawMS r (rawPureTailPattern V A N s b) := by
  refine (rawPureTail_measurable V hV N).inter (@MeasurableSet.iInter Ω s r _ _ (fun c => ?_))
  split
  · exact rawPureColumnEvent_measurable V hV A c.1
  · exact (rawPureColumnEvent_measurable V hV A c.1).compl

theorem rawPureTail_antitone (V : ℕ → Set Ω) : Antitone (rawPureTail V) := by
  intro n m hnm x hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨j.1,hnm.trans j.2⟩,hj⟩

/-- Empty intersection on the original sample space. The corresponding
intersection of Stone clopens need not be empty. -/
theorem rawPureTail_iInter_eq_empty (V : ℕ → Set Ω) (hDj : Pairwise (Disjoint on V)) :
    (⋂ N, rawPureTail V N) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0)
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx (j.1+1))
  exact Set.disjoint_left.mp (hDj (ne_of_lt (Nat.lt_of_succ_le k.2))) hj hk

private theorem rawPureTailPattern_contains_row (V : ℕ → Set Ω) (hDj : Pairwise (Disjoint on V))
    (A : ℕ → RawPureCubeColumn → Bool) (N : ℕ) (s : Finset RawPureCubeColumn) (b : s → Bool)
    (j : ℕ) (hNj : N ≤ j) (hCode : ∀ c : s, A j c.1 = b c) :
    V j ⊆ rawPureTailPattern V A N s b := by
  intro x hx
  refine ⟨Set.mem_iUnion.mpr ⟨⟨j,hNj⟩,hx⟩,Set.mem_iInter.mpr (fun c => ?_)⟩
  by_cases hc : b c = true
  · rw [ite_eq_left hc]
    exact Set.mem_iUnion.mpr ⟨⟨j,(hCode c).trans hc⟩,hx⟩
  · rw [ite_eq_right hc]
    intro hx'
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x ∈ rawPureColumnEvent V A c.1 from hx')
    have hk' : k.1 ≠ j := fun h => hc ((hCode c).symm.trans (h ▸ k.2))
    exact Set.disjoint_left.mp (hDj hk') hk hx

variable {m : MeasurableSpace Ω} (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

/-- Every literal pattern of finitely many columns meets every
tail with full hull on the same original base patch. -/
theorem rawPureTailPattern_fullHull (V : ℕ → Set Ω) (hDj : Pairwise (Disjoint on V))
    {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hV : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x)
    (N : ℕ) (s : Finset RawPureCubeColumn) (b : s → Bool) :
    rawBaseHull (m := m) μ (rawPureTailPattern V A N s b) =ᵐ[μ] U := by
  obtain ⟨j,hNj,hj⟩ := hA s b N
  have hLower := rawBaseHull_mono_ae (m := m) μ (rawPureTailPattern_contains_row V hDj A N s b j hNj hj)
  have hUpper := rawBaseHull_least_ae (m := m) μ hU
    (show rawPureTailPattern V A N s b ⊆ U from fun x hx=>by
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx.1
      exact hVU l.1 hl)
  filter_upwards [hLower,hUpper,hV j] with x hL hT hJ
  exact propext ⟨hT,fun hu=>hL ((Iff.of_eq hJ).mpr hu)⟩

#print axioms rawPureTailPattern_fullHull
#print axioms rawPureTail_iInter_eq_empty

end ActualEvents


end
end InvariantsAndUniversality.MeasureGeometry
