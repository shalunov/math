import MarkedFinal

/-! Invariants and Universality, Lemma 9.4.3 (mr:lookup).
The existing finite-rank lookup returns tagged candidate lists.  Decode
the genuine tags and replace each other entry by the first genuine one.
The decoding acts on the entire ordered code, not on a representative of
the equivalence class. -/

namespace InvariantsUniversality.PrintedMarkedRosterLookup943

open Set Function MeasureTheory
open JPCube (Cantor)
open EPiToken (EPiDomain epi)
open FreshHull (tagValue candidateEncode_measurable candidateEncode_injective
  exists_finite_rank_lookup)

theorem printedInvariantCountableThinning943 {P : Type*}
    [MeasurableSpace P] [StandardBorelSpace P]
    (E : Setoid P) (_hEB : MeasurableSet {p : P × P | E p.1 p.2})
    (h : P → EPiDomain Cantor) (mh : Measurable h)
    (hR : ∀ p q, E p q ↔ epi (h p) (h q))
    (Q : Set (P × Cantor)) (mQ : MeasurableSet Q)
    (hcount : ∀ p : P, {m | (p,m) ∈ Q}.Countable)
    (hne : ∀ p : P, ∃ m, (p,m) ∈ Q)
    (hinv : ∀ p q, E p q → ∀ m, ((p,m) ∈ Q ↔ (q,m) ∈ Q)) :
    ∃ e : P → ℕ → Cantor, Measurable e ∧
      MeasurableSet {p : P × Cantor | p.2 ∈ range (e p.1)} ∧
      (∀ p, (range (e p)).Nonempty) ∧
      (∀ p m, m ∈ range (e p) → (p,m) ∈ Q) ∧
      (∀ p q, E p q → range (e p) = range (e q)) ∧
      ∀ p, (e '' {q | E p q}).Countable := by
  classical
  obtain ⟨j, out, mj, hj, mout, hN, hSub, hInv, hCnt⟩ :=
    exists_finite_rank_lookup E mh hR mQ hcount hne hinv
  let tag : Cantor → Cantor := tagValue j
  have ht : MeasurableEmbedding tag :=
    (candidateEncode_measurable.comp mj).measurableEmbedding
      (candidateEncode_injective.comp hj)
  let S : Set Cantor := range tag
  let d : Cantor → Cantor := Function.extend tag id (fun _ _ => false)
  have md : Measurable d := ht.measurable_extend measurable_id measurable_const
  have hd (m : Cantor) : d (tag m) = m := ht.injective.extend_apply _ _ _
  have hdt (t : Cantor) (htS : t ∈ S) : tag (d t) = t := by
    obtain ⟨m, rfl⟩ := htS
    rw [hd]
  have hRead (k : ℕ) : Measurable (fun p => out p k) :=
    (measurable_pi_apply k).comp mout
  have hGood (k : ℕ) : MeasurableSet {p | out p k ∈ S} :=
    ht.measurableSet_range.preimage (hRead k)
  have hex (p : P) : ∃ k, out p k ∈ S := by
    obtain ⟨m, k, hk⟩ := hN p
    exact ⟨k, m, hk.symm⟩
  let first (p : P) : Cantor := out p (Nat.find (hex p))
  have mfirst : Measurable first := Measurable.find hRead hGood hex
  have hfirst (p : P) : first p ∈ S := Nat.find_spec (hex p)
  let clean (u : ℕ → Cantor) (k : ℕ) : Cantor :=
    if u k ∈ S then d (u k) else
      d (u (if he : ∃ i, u i ∈ S then Nat.find he else 0))
  let e : P → ℕ → Cantor := clean ∘ out
  have hform (p : P) (k : ℕ) :
      e p k = if out p k ∈ S then d (out p k) else d (first p) := by
    simp only [e, Function.comp_apply, clean, dite_eq_left (hex p), first]
  have me : Measurable e := by
    refine measurable_pi_iff.mpr fun k => ?_
    have hh : (fun p => e p k) =
        {p | out p k ∈ S}.piecewise (fun p => d (out p k)) (fun p => d (first p)) :=
      funext fun p => hform p k
    rw [hh]
    exact Measurable.piecewise (hGood k) (md.comp (hRead k)) (md.comp mfirst)
  have ranges (p : P) : range (e p) = {m | tag m ∈ range (out p)} := by
    ext m
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hₖ : out p k ∈ S
      · exact ⟨k, by rw [hform, ite_eq_left hₖ, hdt _ hₖ]⟩
      · exact ⟨Nat.find (hex p), by rw [hform, ite_eq_right hₖ, hdt _ (hfirst p)]⟩
    · rintro ⟨k, hk⟩
      have hₖ : out p k ∈ S := ⟨m, hk.symm⟩
      exact ⟨k, by rw [hform, ite_eq_left hₖ, hk, hd]⟩
  have mb : MeasurableSet {p : P × Cantor | p.2 ∈ range (e p.1)} := by
    have he : {p : P × Cantor | p.2 ∈ range (e p.1)} =
         ⋃ k : ℕ, {p : P × Cantor | e p.1 k = p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_range, mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun (((measurable_pi_apply k).comp me).comp measurable_fst)
        measurable_snd
  refine ⟨e, me, mb, fun p => ⟨e p 0, mem_range_self _⟩, ?_, ?_, ?_⟩
  · intro p m hm
    rw [ranges] at hm
    exact hSub p m hm
  · intro p q hpq
    rw [ranges, ranges, hInv p q hpq]
  · intro p
    apply ((hCnt p).image clean).mono
    rintro w ⟨q, hq, rfl⟩
    exact ⟨out q, ⟨q, hq, rfl⟩, rfl⟩

end InvariantsUniversality.PrintedMarkedRosterLookup943

#print axioms InvariantsUniversality.PrintedMarkedRosterLookup943.printedInvariantCountableThinning943
