import Forward.Settle
import Mathlib.Data.Fintype.EquivFin

open Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

open InvariantsUniversality.Chapter8.FixedBorelCounterexample

theorem halt_open (x : Tape) (c : Expr) (i a : ℕ)
    (h : Evaluates (fun j => (x j).toNat) c i a) :
    ∃ N : ℕ, ∀ y : Tape, (∀ k, k < N → x k = y k) →
      Evaluates (fun j => (y j).toNat) c i a := by
  rw [← traceExprAt_address c, evaluates_traceExprAt_iff_hasTrace] at h
  obtain ⟨T,hT,ha⟩ := h
  have bound (S : List NumericEvalRow) : ∃ N : ℕ, ∀ r ∈ S, r.2.1 < N := by
    induction S with
    | nil => simp
    | cons r S ih =>
      obtain ⟨N,hN⟩ := ih
      refine ⟨r.2.1+N+1,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · omega
      · have := hN _ ht
        omega
  obtain ⟨N,hN⟩ := bound T
  refine ⟨N,?_⟩
  intro y hy
  rw [← traceExprAt_address c, evaluates_traceExprAt_iff_hasTrace]
  exact ⟨T,(validNumericEvalTrace_congrAnswer
    (fun r hr => congrArg (fun b : Bool => Option.some b.toNat) (hy _ (hN r hr)))).mp hT,ha⟩

structure State (m : ℕ) where
  words : Fin (m+1) → PrefixName
  pay : Fin m → Tape

namespace State

variable {m : ℕ} (r : Fin m → ℕ) (next : Fin m → Fin 4 → Fin m)

def tape (s : State m) (i : Fin m) (k : ℕ) : Bool :=
  if k.unpair.1 = 0 then false else
    let n := k.unpair.1-1
    columnWord (s.words i.succ n) (s.pay i n) k.unpair.2

def compatible (n : ℕ) (s : State m) : Prop :=
  ∀ i, r i < n → ∀ k, s.pay i k = s.tape (next i (neighborSlot k)) (k / 4)

def chart (n : ℕ) (P : State m → Prop) : View m {s // P s} :=
  ⟨n,r,fun s i => s.val.words i.succ,fun s => s.val.pay⟩

/-- Equality in the finite chart reads the entire initial tape observation,
including repeated vertices and cycles. Each recursive address drops. -/
theorem read_cut {n N : ℕ} {P : State m → Prop} (s t : {u // P u})
    (hs : s.val.compatible r next n) (ht : t.val.compatible r next n)
    (hn : ∀ i, r i < n → ∀ j, r (next i j) ≤ r i + 1)
    (h : (chart r n P).Same s t N) :
    ∀ k, k < N → ∀ i, r i ≤ n → s.val.tape i k = t.val.tape i k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk i hi
    have h1 := Nat.unpair_left_le k
    have h2 := Nat.unpair_right_le k
    by_cases h0 : k.unpair.1 = 0
    · simp [tape,h0]
    simp only [tape,ite_eq_right h0]
    rcases hi.eq_or_lt with he|hl
    · exact h.2 i he _ (by omega) _ (by omega)
    · let a := k.unpair.1-1
      have hA : s.val.words i.succ a = t.val.words i.succ a :=
        h.1 i hl a (by unfold a; omega)
      have hB : s.val.pay i a = t.val.pay i a := by
        rw [hs _ hl,ht _ hl]
        exact ih (a/4) (by unfold a; omega) (by unfold a; omega) (next i (neighborSlot a))
          ((hn i hl _).trans hl)
      rw [hA,hB]

noncomputable def out (b : Tape) (root : Fin m) (n : ℕ) (s : State m) : Tape :=
  (exactNativeJump^[n]) (physicalInterleaveTape b (s.tape root))

variable (b : Tape) (root : Fin m)

def ContinuousCut (n : ℕ) (P : State m → Prop) : Prop :=
  ∀ (s : {u // P u}) (k : ℕ), ∃ N, ∀ t : {u // P u}, (chart r n P).Same s t N →
    out b root n s.val k = out b root n t.val k

def event (n : ℕ) (P : State m → Prop) (e : ℕ) (input : Option ℕ)
    (s : {u // P u}) (j a : ℕ) : Prop :=
  Evaluates (fun i => (out b root n s.val i).toNat) (exprAt e) (input.getD j) a

theorem event_dense {n : ℕ} {P : State m → Prop} (h : ContinuousCut r b root n P)
    (e : ℕ) (input : Option ℕ) :
    DenseWords ((chart r n P).Settles (event b root n P e input)) := by
  apply View.settle_dense
  · exact fun _ _ _ _ ha hb => evaluates_unique ha hb
  intro s j a ha
  obtain ⟨K,hK⟩ := halt_open (out b root n s.val) (exprAt e) (input.getD j) a ha
  have finite (l : ℕ) : ∃ N, ∀ t : {u // P u}, (chart r n P).Same s t N →
      ∀ k, k < l → out b root n s.val k = out b root n t.val k := by
    induction l with
    | zero => exact ⟨0,fun _ _ k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ l ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨B,hB⟩ := h s l
      refine ⟨A+B,?_⟩
      intro t ht k hk
      have mono (N : ℕ) (hN : N ≤ A+B) : (chart r n P).Same s t N :=
        ⟨fun i hi a ha => ht.1 i hi a (by omega),
          fun i hi a ha t ht' => ht.2 i hi a (by omega) t (by omega)⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hl
      · exact hB t (mono _ (by omega))
      · exact hA t (mono _ (by omega)) k hl
  obtain ⟨N,hN⟩ := finite K
  exact ⟨N,fun t ht => hK _ (hN t ht)⟩

/-- The induction commitment at depth n concerns this same root and
same background. The tests only constrain the words. -/
abbrev Tests (m : ℕ) := ℕ → ℕ → (Fin (m+1) → PrefixName) → Prop

def admissible (n : ℕ) (D : Tests m) (s : State m) : Prop :=
  s.compatible r next n ∧ ∀ j k, D j k s.words

theorem continuous_tests (n : ℕ) (hr : r root = 0)
    (hn : ∀ i, r i < n → ∀ j, r (next i j) ≤ r i + 1) :
    ∃ D : Tests m, (∀ j k, DenseWords (D j k)) ∧
      ContinuousCut r b root n (admissible r next n D) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => True, fun _ _ x L => ⟨x,L,le_rfl,fun _ _ _ => rfl,fun _ _ => trivial⟩,?_⟩
    intro s k
    refine ⟨k+1,?_⟩
    intro t he
    have h := read_cut r next s t s.property.1 t.property.1 hn he (k/2)
      (by omega) root hr.le
    simp only [out,Function.iterate_zero_apply,physicalInterleaveTape,h]
  | succ n ih =>
    obtain ⟨D,hD,hC⟩ := ih (fun i hi => hn _ (by omega))
    let P := admissible r next n D
    let test (k : ℕ) :=
      (chart r n P).Settles (event b root n P k.unpair.1 (some k.unpair.2))
    let D' : Tests m := fun j k => Nat.casesOn j (test k) (fun i => D i k)
    refine ⟨D',?_,?_⟩
    · intro j k
      cases j with
      | zero => exact event_dense r b root hC _ _
      | succ i => exact hD i k
    let Q := admissible r next (n+1) D'
    let down : {s // Q s} → {s // P s} := fun s =>
      ⟨s.val, (fun i hi => s.property.1 i (Nat.lt_succ_of_lt hi)),
        (fun j k => s.property.2 (j+1) k)⟩
    intro s k
    have hSet : test k s.val.words := s.property.2 0 k
    obtain ⟨N,hN⟩ := hSet
    obtain ⟨j,_,hEq⟩ := hN (down s) (fun _ _ _ _ => rfl)
    refine ⟨N,?_⟩
    intro t ht
    have hraw : (chart r n P).Reads s.val.words (down t) N :=
      fun i hi k hk => (ht.1 i (Nat.lt_succ_of_le hi) k hk).symm
    have hpay : (chart r n P).SamePay (down s) (down t) N := by
      intro i hi a ha
      change r i = n at hi
      change s.val.pay i a = t.val.pay i a
      rw [s.property.1 i (by omega), t.property.1 i (by omega)]
      exact read_cut r next s t s.property.1 t.property.1 hn ht _ (by omega) _
        ((hn _ (by omega : r i < n+1) _).trans (by omega))
    have hiff := hEq (down t) hraw hpay
    have H (u : {s // Q s}) : out b root (n+1) u.val k = true ↔
        ∃ a, event b root n P k.unpair.1 (some k.unpair.2) (down u) j a := by
      classical
      simp only [out,Function.iterate_succ_apply',exactNativeJump,decide_eq_true_eq]
      rfl
    exact Bool.eq_iff_iff.mpr ((H s).trans ((exists_congr hiff).trans (H t).symm))

theorem separating_tests (n : ℕ) (hr : r root = 0)
    (hn : ∀ i, r i < n → ∀ j, r (next i j) ≤ r i + 1) :
    ∃ D : Tests m, (∀ j k, DenseWords (D j k)) ∧ ∀ s : State m,
      admissible r next n D s →
        ¬ ActualTotalRecursiveIn {physicalTapeOracle (out b root n s)} (fun i => (s.words 0 i).length) := by
  obtain ⟨D,hD,hC⟩ := continuous_tests r next b root n hr hn
  let P := admissible r next n D
  let test (e : ℕ) := (chart r n P).Settles (event b root n P e none)
  let D' : Tests m := fun j k => Nat.casesOn j (test k) (fun i => D i k)
  refine ⟨D',?_,?_⟩
  · intro j k
    cases j with
    | zero => exact event_dense r b root hC _ _
    | succ i => exact hD i k
  intro s hs H
  obtain ⟨c,hc⟩ := (recursiveIn_compile_exact (fun i => (out b root n s i).toNat)).mp H
  let u : {t // P t} := ⟨s,hs.1,fun i k => hs.2 (i+1) k⟩
  have hse : test (exprIndex c) s.words := hs.2 0 (exprIndex c)
  obtain ⟨N,hN⟩ := hse
  obtain ⟨j,hj,_⟩ := hN u (fun _ _ _ _ => rfl)
  apply hj
  unfold event
  rw [exprAt_index]
  exact (hc j _).mpr (Part.mem_some _)

end State
end InvariantsUniversality.SmoothFiber9416.JumpCode
