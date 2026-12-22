module

public import PriceFieldFinite
public import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Countable, parameter-measurable selection of finite midpoint averages. -/

public section
open scoped Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

inductive MidpointCode
  | leaf : ℕ → MidpointCode
  | mid : MidpointCode → MidpointCode → MidpointCode

namespace MidpointCode

private def encode : MidpointCode → ℕ
  | .leaf n => 2 * n
  | .mid c d => 2 * Nat.pair c.encode d.encode + 1

private theorem encode_injective : Function.Injective encode := by
  intro c
  induction c with
  | leaf n =>
    intro d hd
    cases d with
    | leaf m =>
      simp only [encode] at hd
      obtain rfl : n = m := by omega
      rfl
    | mid a b =>
      simp only [encode] at hd
      omega
  | mid a b ha hb =>
    intro d hd
    cases d with
    | leaf m =>
      simp only [encode] at hd
      omega
    | mid c d =>
      simp only [encode] at hd
      have hpair : Nat.pair a.encode b.encode = Nat.pair c.encode d.encode := by omega
      obtain ⟨hh, hk⟩ := Nat.pair_eq_pair.mp hpair
      rw [ha hh, hb hk]

instance : Countable MidpointCode := encode_injective.countable
instance : Nonempty MidpointCode := ⟨.leaf 0⟩
instance : MeasurableSpace MidpointCode := ⊤
instance : MeasurableSingletonClass MidpointCode := ⟨fun _ => trivial⟩

@[expose] def firstLeaf : MidpointCode → ℕ
  | .leaf n => n
  | .mid c d => min c.firstLeaf d.firstLeaf

@[expose] noncomputable def eval {Z : Type*} (U : ℕ → Z → ℝ) : MidpointCode → Z → ℝ
  | .leaf n => U n
  | .mid c d => fun z => (eval U c z + eval U d z) / 2

theorem measurable_eval {Z : Type*} [MeasurableSpace Z] (U : ℕ → Z → ℝ)
    (hU : ∀ n, Measurable (U n)) (c : MidpointCode) : Measurable (eval U c) := by
  induction c with
  | leaf n => exact hU n
  | mid c d hc hd => exact (hc.add hd).div_const 2

theorem eval_mem_of_tail {Z : Type*} (U : ℕ → Z → ℝ) (P : Set (Z → ℝ)) {n : ℕ}
    (hleaf : ∀ j ≥ n, U j ∈ P)
    (hm : ∀ x ∈ P, ∀ y ∈ P, (fun z => (x z + y z) / 2) ∈ P)
    {c : MidpointCode} (hc : n ≤ c.firstLeaf) : eval U c ∈ P := by
  induction c with
  | leaf j => exact hleaf j hc
  | mid a b ha hb =>
    have h : n ≤ min a.firstLeaf b.firstLeaf := hc
    exact hm _ (ha (h.trans (min_le_left _ _))) _ (hb (h.trans (min_le_right _ _)))

theorem eval_bounds {Z : Type*} (U : ℕ → Z → ℝ) (W : ℝ)
    (hU : ∀ n z, 0 ≤ U n z ∧ U n z ≤ W) (c : MidpointCode) :
    ∀ z, 0 ≤ eval U c z ∧ eval U c z ≤ W := by
  apply eval_mem_of_tail (P := {u | ∀ z, 0 ≤ u z ∧ u z ≤ W}) U
    (fun j _ => hU j) _ (show 0 ≤ c.firstLeaf from Nat.zero_le _)
  intro x hx y hy z
  constructor <;> linarith [(hx z).1, (hx z).2, (hy z).1, (hy z).2]

end MidpointCode

/-- From measurable bounded-below energies on a countable midpoint catalog,
choose measurable tail codes whose individual energies approach the limit of
the tail minima and whose pairwise successive midpoint energy is near that
same lower bound. No parameterized projection or optimizer is chosen. -/
theorem exists_measurable_midpoint_energy_codes {T : Type*} [MeasurableSpace T]
    (Q : MidpointCode → T → ℝ) (hQ : ∀ c, Measurable (Q c))
    (h0 : ∀ c t, 0 ≤ Q c t) (B : T → ℝ) (hB : ∀ c t, Q c t ≤ B t)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ (c : ℕ → T → MidpointCode) (L : T → ℝ),
      (∀ n, Measurable (c n)) ∧ Measurable L ∧
      (∀ n t, n ≤ (c n t).firstLeaf) ∧
      (∀ n t, Q (c n t) t ≤ L t + δ n) ∧
      ∀ n t, L t - δ n - δ (n + 1) ≤ Q (.mid (c n t) (c (n + 1) t)) t := by
  classical
  let C (n : ℕ) := {c : MidpointCode // n ≤ c.firstLeaf}
  have (n : ℕ) : Nonempty (C n) := ⟨⟨.leaf n, le_rfl⟩⟩
  let m (n : ℕ) (t : T) : ℝ := ⨅ c : C n, Q c t
  have hlow (n : ℕ) (t : T) : BddBelow (range fun c : C n => Q c t) :=
    ⟨0, fun _ ⟨c, hc⟩ => hc ▸ h0 c t⟩
  have hmc (n : ℕ) (t : T) (c : MidpointCode) (hc : n ≤ c.firstLeaf) :
      m n t ≤ Q c t := ciInf_le (hlow n t) ⟨c, hc⟩
  have hmm (n : ℕ) : Measurable (m n) := Measurable.iInf (fun c : C n => hQ c)
  have hmono (t : T) : Monotone (fun n => m n t) := by
    intro i j hij
    exact le_ciInf fun c : C j => hmc i t c (hij.trans c.property)
  let L : T → ℝ := fun t => ⨆ n, m n t
  have hLm : Measurable L := Measurable.iSup hmm
  have hBdd (t : T) : BddAbove (range fun n => m n t) :=
    ⟨B t, fun _ ⟨n, hn⟩ => hn ▸ (hmc n t (.leaf n) le_rfl).trans (hB _ t)⟩
  have hL (n : ℕ) (t : T) : m n t ≤ L t := le_ciSup (hBdd t) n
  have hN (n : ℕ) : ∃ k : T → ℕ, Measurable k ∧ ∀ t, n ≤ k t ∧ L t - δ n < m (k t) t := by
    let P : T → ℕ → Prop := fun t j => n ≤ j ∧ L t - δ n < m j t
    have hmP (j : ℕ) : MeasurableSet {t | P t j} := by
      change MeasurableSet {t | n ≤ j ∧ L t - δ n < m j t}
      by_cases hj : n ≤ j
      · simpa only [hj, true_and] using measurableSet_lt (hLm.sub_const (δ n)) (hmm j)
      · simp only [hj, false_and, Set.ofPred_false, MeasurableSet.empty]
    have heP (t : T) : ∃ j, P t j := by
      have hlt : L t - δ n < L t := sub_lt_self _ (hδ n)
      obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨max n j, le_max_left _ _, hj.trans_le (hmono t (le_max_right _ _))⟩
    obtain ⟨k, hk, hkm⟩ := exists_measurable_catalog_choice P hmP heP
    exact ⟨k, hkm id, hk⟩
  choose N hNm hN using hN
  have hchoose (n : ℕ) : ∃ c : T → MidpointCode, Measurable c ∧
      ∀ t, N n t ≤ (c t).firstLeaf ∧ Q (c t) t < L t + δ n := by
    let P : T → MidpointCode → Prop := fun t c => N n t ≤ c.firstLeaf ∧ Q c t < L t + δ n
    have hPm (c : MidpointCode) : MeasurableSet {t | P t c} := by
      exact (measurableSet_le (hNm n) measurable_const).inter
        (measurableSet_lt (hQ c) (hLm.add_const (δ n)))
    have hPe (t : T) : ∃ c, P t c := by
      have hlt : m (N n t) t < L t + δ n := (hL _ _).trans_lt (lt_add_of_pos_right _ (hδ n))
      obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨c, c.property, hc⟩
    obtain ⟨c, hc, hcm⟩ := exists_measurable_catalog_choice P hPm hPe
    exact ⟨c, hcm id, hc⟩
  choose c hcm hc using hchoose
  refine ⟨c, L, hcm, hLm, (fun n t => (hN n t).1.trans (hc n t).1),
    (fun n t => (hc n t).2.le), ?_⟩
  intro n t
  let k := min (N n t) (N (n + 1) t)
  have hk : k ≤ (MidpointCode.mid (c n t) (c (n + 1) t)).firstLeaf :=
    le_min ((min_le_left _ _).trans (hc n t).1) ((min_le_right _ _).trans (hc (n + 1) t).1)
  have hlowk : L t - δ n - δ (n + 1) ≤ m k t := by
    dsimp [k]
    rcases le_total (N n t) (N (n + 1) t) with h | h
    · rw [min_eq_left h]
      linarith [(hN n t).2, hδ (n + 1)]
    · rw [min_eq_right h]
      linarith [(hN (n + 1) t).2, hδ n]
  exact hlowk.trans (hmc _ _ _ hk)

end InvariantsUniversality.Transport.FiniteObservable

