import IU921FiniteChecks
open Set Filter MeasureTheory Topology
open scoped ENNReal
open InvariantsUniversality.RowPermutation (Ω μ C)

namespace InvariantsUniversality.TypicalConstantSelection

def cell (s : Bits) : Set Ω := {x | pref (flat x) s.length = s}

theorem cell_open (s : Bits) : IsOpen (cell s) := by
  let b := fun i => s.getD i default
  have h : cell s = tapes ⁻¹' PiNat.cylinder b s.length := by
    rw [pcyl, show pref b s.length = s from fill_pref s]
    rfl
  rw [h]
  exact (PiNat.isOpen_cylinder _ _ _).preimage tapes.continuous

theorem cell_ne (s : Bits) : (cell s).Nonempty :=
  ⟨unflat (fun i => s.getD i default), by
    change pref (flat _) _ = _
    rw [flat_unflat,fill_pref]⟩

theorem cell_sub {u v : Bits} (h : u <+: v) : cell v ⊆ cell u := by
  intro x hx
  change pref (flat x) v.length = v at hx
  change pref (flat x) u.length = u
  rw [← ptake _ h.length_le, hx]
  exact (List.prefix_iff_eq_take.mp h).symm

theorem cell_pref (x : Ω) (n : ℕ) : x ∈ cell (pref (flat x) n) := by
  simp [cell]

theorem cell_mem {x : Ω} {b : C} {n : ℕ} : x ∈ cell (pref b n) ↔
    ∀ i < n, flat x i = b i := by
  simp only [cell, mem_ofPred_eq, plen,pref_eq]

theorem cell_eq_mass (b c : C) (n : ℕ) :
    μ (cell (pref b n)) = μ (cell (pref c n)) := by
  let z := unflat (fun i => b i != c i)
  let f : Ω → Ω := fun x i j => x i j != z i j
  have h : f ⁻¹' cell (pref c n) = cell (pref b n) := by
    ext x
    rw [mem_preimage,cell_mem,cell_mem]
    have e (i : ℕ) : flat (f x) i = (flat x i != (b i != c i)) := by
      change (flat x i != flat z i) = _
      rw [show flat z = _ from flat_unflat _]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    rw [e]
    cases flat x i <;> cases b i <;> cases c i <;> decide
  rw [← h, ← Measure.map_apply (show Measurable f by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (measurable_of_countable (fun a : Bool => a != z i j)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))) (cell_open _).measurableSet]
  rw [show μ.map f = μ from RowCore.xor_law z]

theorem cell_mass_aux (b : C) (n : ℕ) :
    μ (cell (pref b n)) * 2^n = 1 := by
  induction n with
  | zero =>
    have h : cell (pref b 0) = univ := by ext; simp [cell_mem]
    rw [h,measure_univ,pow_zero,mul_one]
  | succ n ih =>
    let U (v : Bool) := cell (pref (Function.update b n v) (n+1))
    have e (v : Bool) (x : Ω) : x ∈ U v ↔ x ∈ cell (pref b n) ∧ flat x n = v := by
      rw [show U v = _ from rfl, cell_mem, cell_mem, Nat.forall_lt_succ_right]
      simp only [Function.update_self]
      exact and_congr_left' (forall_congr' fun i => forall_congr' fun hi => by
        rw [Function.update_of_ne hi.ne])
    have union : cell (pref b n) = U false ∪ U true := by
      ext x
      rw [mem_union,e,e]
      cases flat x n <;> simp
    have dis : Disjoint (U false) (U true) := by
      rw [Set.disjoint_left]
      intro x hf ht
      exact Bool.false_ne_true (((e false x).mp hf).2.symm.trans ((e true x).mp ht).2)
    rw [union,measure_union dis (cell_open _).measurableSet] at ih
    unfold U at ih
    rw [cell_eq_mass _ b,cell_eq_mass (Function.update b n true) b,← mul_two] at ih
    rw [pow_succ',← mul_assoc]
    exact ih

theorem cell_mass (s : Bits) : μ (cell s) * 2^s.length = 1 := by
  have h := cell_mass_aux (fun i => s.getD i default) s.length
  rwa [fill_pref] at h

def cells (S : List Bits) := ⋃ s ∈ S.toFinset, cell s

theorem cells_meas (S : List Bits) : MeasurableSet (cells S) :=
  (isOpen_biUnion fun s _ => cell_open s).measurableSet

theorem cells_mass (S : List Bits) (n : ℕ) (len : ∀ s ∈ S, s.length = n)
    (nd : S.Nodup) : μ (cells S) * 2^n = S.length := by
  have hd : (↑S.toFinset : Set Bits).PairwiseDisjoint cell := by
    intro a ha b hb hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    change pref (flat x) a.length = a at hx
    change pref (flat x) b.length = b at hy
    rw [len a (List.mem_toFinset.mp ha)] at hx
    rw [len b (List.mem_toFinset.mp hb)] at hy
    exact hn (hx.symm.trans hy)
  rw [cells, measure_biUnion_finset hd (fun a _ => (cell_open a).measurableSet), Finset.sum_mul]
  have eq (a : Bits) (ha : a ∈ S.toFinset) : μ (cell a) * 2^n = 1 := by
    rw [← len a (List.mem_toFinset.mp ha)]
    exact cell_mass _
  rw [Finset.sum_congr rfl eq]
  simp [List.toFinset_card_of_nodup nd]

end InvariantsUniversality.TypicalConstantSelection
