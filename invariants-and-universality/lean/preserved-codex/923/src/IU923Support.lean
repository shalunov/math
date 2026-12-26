import IU923Unique
import IU923Path
import IU923Cuts

/-! A positive-mass path in the closed graph of the unique witness.
Every test of a proposed joint prefix projects over that same witness,
including the test for failure. Hence these are uniform lightface tests
to which the law's positivity predicate applies. -/

open Set MeasureTheory
open Encodable (encode)

namespace IU923
namespace Support

def agrees (y w : B) (k : ℕ) : Prop :=
  w 0 = 1 ∧ ∀ i, i < run .length k → pairB y w i = run .nth (Nat.pair k i)

def query (G : B → B → Prop) (p : B × ℕ) : Prop :=
  ∃ w, G p.1 w ∧ agrees p.1 w p.2

def packed (p : B × B × ℕ) := pairB p.1 (natTag id p.2)

/-- Given the first tagged entry and the entry at index i, read the code
and compare the two components with its ith digit if the index is in range. -/
def atIndex : PR :=
  let k : PR := .comp .snd (.comp .snd (.comp .fst .fst))
  let i : PR := .comp .snd .fst
  let w : PR := .comp .fst (.comp .fst .snd)
  let y : PR := .comp .fst (.comp .snd (.comp .fst .snd))
  .ifZero (.comp .sub (.pair (.comp .length k) i)) .zero
    (.eqTest (.pair y w) (.comp .nth (.pair k i)))

theorem light_agrees : light packed (fun p => agrees p.2.1 p.1 p.2.2) := by
  have hflag : light packed (fun p => p.1 0 = 1) :=
    (light.readAt packed .zero (.eqTest (.comp .fst .fst) (.const 1))).congr
      (by intros; simp [packed, pairB])
  have hi : light (natTag packed) (fun p => p.2 < run .length p.1.2.2 →
      pairB p.1.2.1 p.1.1 p.2 = run .nth (Nat.pair p.1.2.2 p.2)) := by
    refine (light.readAt (natTag packed) .snd atIndex).congr (fun p => ?_)
    simp only [atIndex, PR.run_ifZero, PR.run_comp, PR.run_snd, PR.run_fst, PR.run_pair,
      PR.run_zero, Nat.unpair_pair, packed, pairB, natTag, id_eq, PR.run_sub, Nat.sub_eq_zero_iff_le]
    split
    · rename_i h
      exact iff_of_true rfl (fun hlt => (not_lt.mpr h hlt).elim)
    · rw [PR.run_eqTest]
      simp only [PR.run_pair, PR.run_comp, PR.run_fst, PR.run_snd, Nat.unpair_pair]
      exact (imp_iff_right (lt_of_not_ge (by assumption))).symm
  exact hflag.and (hi.forall_nat (c := packed))

variable {G : B → B → Prop} {ν : Measure B}

theorem light_query (hg : proj (fun p : B × B => pairB p.1 p.2) (fun p => G p.1 p.2))
    (hu : ∀ y, ∃! w, G y w) : light (natTag id) (query G) := by
  have h : proj packed (fun p => G p.2.1 p.1) :=
    (hg.comp (fun p : B × B × ℕ => (p.2.1, p.1))).recode (.pair (.comp .fst .snd) .fst)
      (by intros; simp [packed, natTag, pairB])
  refine ⟨(h.and light_agrees.1).exists_real (c := natTag id), ?_⟩
  refine ((h.and light_agrees.2).exists_real (c := natTag id)).congr fun p => ?_
  constructor
  · rintro ⟨w, hw, hn⟩ ⟨v, hv, hm⟩
    have he : v = w := (hu p.1).unique hv hw
    subst v
    exact hn hm
  · intro hn
    obtain ⟨w, hw⟩ := (hu p.1).exists
    exact ⟨w, hw, fun hm => hn ⟨w, hw, hm⟩⟩

def mass (ν : Measure B) (G : B → B → Prop) (s : List ℕ) : Prop :=
  0 < ν {y | query G (y, encode s)}

theorem agrees_encode {y w : B} {s : List ℕ} :
    agrees y w (encode s) ↔ w 0 = 1 ∧ ∀ i, i < s.length → pairB y w i = s[i]?.getD 0 := by
  simp only [agrees, PR.run_length, PR.run_nth]

theorem child (s : List ℕ) (h : mass ν G s) : ∃ n : ℕ, mass ν G (s ++ [n]) := by
  by_contra hn
  let Q (n : ℕ) := {y | query G (y, encode (s ++ [n]))}
  have hz (n) : ν (Q n) = 0 := not_ne_iff.mp (fun hne => hn ⟨n, pos_iff_ne_zero.mpr hne⟩)
  apply h.ne'
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  rintro y ⟨w, hw, hm⟩
  obtain ⟨h0, he⟩ := agrees_encode.mp hm
  refine mem_iUnion.mpr ⟨pairB y w s.length, w, hw, agrees_encode.mpr ⟨h0, ?_⟩⟩
  intro i hi
  rw [List.getElem?_append]
  by_cases hlt : i < s.length
  · simpa only [hlt, ite_true] using he i hlt
  · simp only [List.length_append, List.length_singleton] at hi
    have hle : i = s.length := by omega
    simp [hle]

def accept (G : B → B → Prop) : Set B := {z |
  G (run .fst ∘ z) (run .snd ∘ z) ∧ (run .snd ∘ z) 0 = 1}

theorem closed_accept (hc : IsClosed {p : B × B | G p.1 p.2}) : IsClosed (accept G) := by
  have hr (t : PR) : Continuous (fun z : B => run t ∘ z) :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := run t)).comp (continuous_apply i)
  exact (hc.preimage ((hr .fst).prodMk (hr .snd))).inter
    (isClosed_eq ((continuous_apply 0).comp (hr .snd)) continuous_const)

theorem accept_of_path (hc : IsClosed {p : B × B | G p.1 p.2}) {z : B}
    (hz : ∀ n, mass ν G (List.ofFn fun i : Fin n => z i)) : z ∈ accept G := by
  rw [← (closed_accept hc).closure_eq]
  refine mem_closure_iff.mpr fun U hu hzu => ?_
  obtain ⟨n, hn⟩ := Unary.basic_neighborhood hu hzu
  obtain ⟨y, w, hw, hm⟩ := nonempty_of_measure_ne_zero (hz n).ne'
  obtain ⟨h0, he⟩ := agrees_encode.mp hm
  refine ⟨pairB y w, hn (PiNat.mem_cylinder_iff.mpr ?_), ?_⟩
  · intro i hi
    simpa only [List.getElem?_ofFn, hi, dite_true, Option.getD_some] using
      he i (by simpa only [List.length_ofFn] using hi)
  · change G (run .fst ∘ pairB y w) (run .snd ∘ pairB y w) ∧ (run .snd ∘ pairB y w) 0 = 1
    rw [fst_pairB, snd_pairB]
    exact ⟨hw, h0⟩

end Support

open Support

/-- A positive lightface set for the given law has a hyperarithmetic member. -/
theorem law_basis {ν : Measure B} (hl : law ν)
    {A : Set B} (h : light id (fun y => y ∈ A)) (hp : 0 < ν A) : ∃ y ∈ A, hyp y := by
  obtain ⟨G, hc, hg, hu, ha⟩ := unique_full_graph h
  have hm : light (fun s : List ℕ => fun _ => encode s) (mass ν G) :=
    (light_law_pos hl (light_query hg hu)).comp_recode encode .ident (by intros; simp)
  have h0 : mass ν G [] := by
    refine hp.trans_le (measure_mono ?_)
    intro y hy
    obtain ⟨w, hw⟩ := (hu y).exists
    exact ⟨w, hw, agrees_encode.mpr ⟨(ha y w hw).mp hy, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨z, hz, hv⟩ := hyp_path hm h0 child
  have he := accept_of_path hc hv
  exact ⟨run .fst ∘ z, (ha _ _ he.1).mpr he.2, hyp_map hz .fst⟩

end IU923
