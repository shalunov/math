module

public import DJKTrace
public import TauRelations

@[expose] public section

open Set Function Filter MeasureTheory

namespace InvariantsUniversality.DJK

abbrev Baire := ℕ → ℕ

/-- One occupied binary position for each natural-valued input coordinate.
Finitely many changed columns change at most two positions per column. -/
def oneHot (f : Baire) (i : ℕ) : Bool :=
  decide (f (Nat.unpair i).1 = (Nat.unpair i).2)

@[simp] theorem oneHot_pair (f : Baire) (n k : ℕ) :
    oneHot f (Nat.pair n k) = decide (f n = k) := by simp [oneHot]

theorem measurable_oneHot : Measurable oneHot := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_of_countable (fun n : ℕ => decide (n = (Nat.unpair i).2))).comp
    (measurable_pi_apply (Nat.unpair i).1)

theorem oneHot_injective : Injective oneHot := by
  intro f g h
  funext n
  have hh := congrFun h (Nat.pair n (f n))
  have hh' : decide (g n = f n) = true := by
    simpa only [oneHot_pair,decide_eq_true rfl,decide_true] using hh.symm
  exact (of_decide_eq_true hh').symm

theorem oneHot_exact (f g : Baire) :
    TauCeti.eZero (oneHot f) (oneHot g) ↔ ∃ N, ∀ n ≥ N, f n = g n := by
  constructor
  · intro h
    rw [TauCeti.eZero_iff,eventually_atTop] at h
    obtain ⟨N,hN⟩ := h
    refine ⟨N,fun n hn => ?_⟩
    have hh := hN (Nat.pair n (f n)) (hn.trans (Nat.left_le_pair n (f n)))
    have hh' : decide (g n = f n) = true := by
      simpa only [oneHot_pair,decide_eq_true rfl,decide_true] using hh.symm
    exact (of_decide_eq_true hh').symm
  · rintro ⟨N,hN⟩
    rw [TauCeti.eZero_iff_finite]
    let Q := {j : ℕ | j < N} ×ˢ (univ : Set Bool)
    let atPos (p : ℕ × Bool) := Nat.pair p.1 (if p.2 then f p.1 else g p.1)
    have hQ : Q.Finite := (finite_lt_nat N).prod (finite_univ : (univ : Set Bool).Finite)
    refine (hQ.image atPos).subset ?_
    intro i hi
    let j := (Nat.unpair i).1
    let k := (Nat.unpair i).2
    have hp : Nat.pair j k = i := Nat.pair_unpair i
    have hi' : decide (f j = k) ≠ (decide (g j = k) : Bool) := by
      change oneHot f i ≠ oneHot g i at hi
      rwa [← hp,oneHot_pair,oneHot_pair] at hi
    have hj : j < N := by
      by_contra hn
      exact hi' (congrArg (fun z => decide (z = k)) (hN j (Nat.le_of_not_gt hn)))
    by_cases hk : f j = k
    · exact ⟨(j,true),⟨hj,mem_univ _⟩,by simpa only [atPos,ite_true,hk] using hp⟩
    · have hg : g j = k := by
        by_contra hn
        exact hi' (by simp [hk,hn])
      exact ⟨(j,false),⟨hj,mem_univ _⟩,by simpa [atPos,hg] using hp⟩

/-- The usual witness: actual finite Borel equivalence stages increasing
to the given relation, not an increasing sequence of arbitrary countable
Borel equivalences. -/
def Hyperfinite {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ F : ℕ → Setoid X, Monotone F ∧
    (∀ n, MeasurableSet {p : X × X | F n p.1 p.2}) ∧
    (∀ n x, {y | F n x y}.Finite) ∧ ∀ x y, E x y ↔ ∃ n, F n x y

def fromEquality {X : Type*} (F : ℕ → Setoid X) : ℕ → Setoid X
  | 0 => Setoid.ker id
  | n+1 => F n

/-- DJK (1994), Theorem 7.1, following Hjorth's proof in Tserunyan's note.
The chosen map is measurable and injective and preserves AND reflects the
given relation. Nothing about the isomorphism classification is used. -/
theorem exists_borel_embedding_eZero_of_hyperfinite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (E : Setoid X) (h : Hyperfinite E) :
    ∃ f : X → Cantor, Measurable f ∧ Injective f ∧
      ∀ x y, E x y ↔ TauCeti.eZero (f x) (f y) := by
  classical
  obtain ⟨G,hG,hGB,hGFin,hExh⟩ := h
  let F := fromEquality G
  have hF : Monotone F := monotone_nat_of_le_succ (fun n => by
    cases n with
    | zero =>
      refine Setoid.le_def.mpr fun {x y} he => ?_
      change x = y at he
      subst y
      exact (G 0).refl x
    | succ n => exact hG (Nat.le_succ n))
  have hB (n : ℕ) : MeasurableSet {p : X × X | F n p.1 p.2} := by
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ n => exact hGB n
  have hFin (n : ℕ) (x : X) : {y | F n x y}.Finite := by
    cases n with
    | zero => exact (finite_singleton x).subset fun y hy => (show x = y from hy).symm
    | succ n => exact hGFin n x
  have hx (x y : X) : E x y ↔ ∃ n, F n x y := by
    constructor
    · intro h
      obtain ⟨n,hn⟩ := (hExh x y).mp h
      exact ⟨n+1,hn⟩
    · rintro ⟨n,hn⟩
      cases n with
      | zero =>
        change x = y at hn
        subst y
        exact E.refl x
      | succ n => exact (hExh _ _).mpr ⟨n,hn⟩
  let d (n : ℕ) := Classical.choice (exists_presentedRows (F n) (hB n) (hFin n))
  obtain ⟨ell,hEll,hEllI⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨c,hc⟩ := exists_injective_nat Packet
  let σ (x : X) (n : ℕ) := c (packet d ell n x)
  have hσ : Measurable σ :=
    measurable_pi_iff.mpr (measurable_packet_code d ell hEll c)
  have hσR (x y : X) : E x y ↔ ∃ N, ∀ n ≥ N, σ x n = σ y n := by
    constructor
    · intro h
      obtain ⟨N,hN⟩ := (hx x y).mp h
      exact ⟨N,fun n hn => congrArg c (packet_same d ell hF (hF hn hN))⟩
    · rintro ⟨N,hN⟩
      exact (hx x y).mpr ⟨N,packet_reflects_from d ell hEllI (fun n hn => hc (hN n hn))⟩
  have hσI : Injective σ := by
    intro x y h
    exact (packet_reflects_from d ell hEllI (N := 0) (x := x) (y := y)
      (fun n _ => hc (congrFun h n)) : F 0 x y)
  exact ⟨oneHot ∘ σ,measurable_oneHot.comp hσ,oneHot_injective.comp hσI,
    fun x y => (hσR x y).trans (oneHot_exact _ _).symm⟩

end InvariantsUniversality.DJK
end
