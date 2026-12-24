import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Filter Function Topology TopologicalSpace
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
universe u
structure ExhaustionMass where
  mass : Set ℕ → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  empty : mass ∅ = 0
  mono : ∀ ⦃s t⦄, s ⊆ t → mass s ≤ mass t
  subadd : ∀ s t, mass (s ∪ t) ≤ mass s + mass t
  positive : ∀ i : ℕ, 0 < mass {i}
  lower : ∀ (s : Set ℕ) (c : ℝ), (∀ n : ℕ, mass (s ∩ Iio n) ≤ c) → mass s ≤ c
namespace ExhaustionMass
variable (M : ExhaustionMass)
def Exh (s : Set ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ n : ℕ, M.mass (s ∩ Ici n) < ε
theorem exh_mono {s t : Set ℕ} (hst : s ⊆ t) (ht : M.Exh t) : M.Exh s := by
  intro ε hε
  obtain ⟨n, hn⟩ := ht ε hε
  exact ⟨n, lt_of_le_of_lt (M.mono (inter_subset_inter_left _ hst)) hn⟩
theorem exh_finite {s : Set ℕ} (hs : s.Finite) : M.Exh s := by
  intro ε hε
  obtain ⟨n, hn⟩ := hs.bddAbove
  refine ⟨n + 1, ?_⟩
  have he : s ∩ Ici (n+1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (Nat.not_succ_le_self n) (hi.2.trans (hn hi.1))
  rwa [he, M.empty]
theorem exh_union {s t : Set ℕ} (hs : M.Exh s) (ht : M.Exh t) : M.Exh (s∪t) := by
  intro ε hε
  obtain ⟨n,hn⟩ := hs (ε/2) (by linarith)
  obtain ⟨m,hm⟩ := ht (ε/2) (by linarith)
  refine ⟨max n m, ?_⟩
  have he : (s∪t) ∩ Ici (max n m) ⊆ (s∩Ici n) ∪ (t∩Ici m) := by
    rintro i ⟨hi,hj⟩
    exact hi.elim (fun hi=>Or.inl ⟨hi,(le_max_left n m).trans hj⟩)
      (fun hi=>Or.inr ⟨hi,(le_max_right n m).trans hj⟩)
  have ha := (M.mono he).trans (M.subadd (s∩Ici n) (t∩Ici m))
  linarith
theorem tail_small_of_exh {s : Set ℕ} (hs : M.Exh s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, M.mass (s ∩ Ici m) < ε := by
  obtain ⟨n, hn⟩ := hs ε hε
  exact ⟨n, fun m hm=>(M.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr hm))).trans_lt hn⟩
end ExhaustionMass

variable {A : Type u} [One A]
def Diff (v w : ℕ → A) : Set ℕ := {i | v i ≠ w i}
def Supp (v : ℕ → A) : Set ℕ := Diff v 1
@[simp] theorem mem_Diff (v w : ℕ → A) (i : ℕ) : i∈Diff v w ↔ v i≠w i := Iff.rfl
@[simp] theorem mem_Supp (v : ℕ → A) (i : ℕ) : i∈Supp v ↔ v i≠1 := Iff.rfl
theorem diff_comm (v w : ℕ → A) : Diff v w = Diff w v := Set.ext fun _ => ne_comm
theorem diff_sub_union (v w z : ℕ → A) : Diff v z ⊆ Diff v w ∪ Diff w z := by
  intro i hi
  by_cases hv : v i=w i
  · exact Or.inr (fun hw=>hi (hv.trans hw))
  · exact Or.inl hv
def Exhausted (M : ExhaustionMass) (A : Type u) [One A] :=
  {v : ℕ → A // M.Exh (Supp v)}
namespace Exhausted
variable (M : ExhaustionMass)
def delta (v w : ℕ → A) : ℝ := M.mass (Diff v w)
theorem delta_small_eq {v w : ℕ → A} {i : ℕ} (hd : delta M v w < M.mass {i}) : v i=w i := by
  by_contra h
  have hle : M.mass {i} ≤ delta M v w := M.mono (singleton_subset_iff.mpr h)
  exact (not_lt_of_ge hle) hd
instance : MetricSpace (Exhausted M A) where
  dist v w := delta M v.val w.val
  dist_self v := by
    have h : Diff v.val v.val = ∅ := by ext i; simp
    rw [delta,h,M.empty]
  dist_comm v w := by
    unfold delta
    rw [diff_comm]
  dist_triangle v w z :=
    (M.mono (diff_sub_union v.val w.val z.val)).trans (M.subadd _ _)
  eq_of_dist_eq_zero := by
    intro v w h
    apply Subtype.ext
    funext i
    apply delta_small_eq M
    exact (show delta M v.val w.val=0 from h) ▸ M.positive i

theorem dist_def (v w : Exhausted M A) : dist v w = delta M v.val w.val := rfl

theorem cauchy_exhausted_limit (v : ℕ → Exhausted M A) (hv : CauchySeq v) :
    ∃ w : Exhausted M A, Tendsto v atTop (𝓝 w) := by
  have hc := Metric.cauchySeq_iff.mp hv
  have hcj (i : ℕ) : ∃ n : ℕ, ∀ m ≥ n, (v m).val i = (v n).val i := by
    obtain ⟨n,hn⟩ := hc _ (M.positive i)
    exact ⟨n,fun m hm=>delta_small_eq M (hn m hm n le_rfl)⟩
  choose Nj hNj using hcj
  let u : ℕ→A := fun i=>(v (Nj i)).val i
  have main (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, delta M (v m).val u ≤ ε := by
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun m hm=>M.lower _ ε fun l=>?_⟩
    let k := max N ((Finset.range l).sup Nj)
    have hLt : Diff (v m).val u ∩ Iio l ⊆ Diff (v k).val (v m).val := by
      rintro i ⟨hi,hil⟩
      have hik : Nj i ≤ k :=
        (Finset.le_sup (f:=Nj) (Finset.mem_range.mpr hil)).trans (le_max_right _ _)
      exact fun h=>hi (h.symm.trans (hNj i k hik))
    exact (M.mono hLt).trans (le_of_lt (hN k (le_max_left _ _) m hm))
  have hU : M.Exh (Supp u) := by
    intro ε hε
    obtain ⟨N,hN⟩ := main (ε/3) (by linarith)
    obtain ⟨n,hn⟩ := (v N).property (ε/3) (by linarith)
    refine ⟨n,?_⟩
    have hsub : Supp u ∩ Ici n ⊆ Diff (v N).val u ∪ (Supp (v N).val ∩ Ici n) := by
      rintro i ⟨hi,hit⟩
      by_cases h : (v N).val i=u i
      · exact Or.inr ⟨fun hz=>hi (h.symm.trans hz),hit⟩
      · exact Or.inl h
    have hle := (M.mono hsub).trans (M.subadd _ _)
    have hm := hN N le_rfl
    change M.mass (Diff (v N).val u) ≤ ε/3 at hm
    linarith
  refine ⟨⟨u,hU⟩, Metric.tendsto_atTop.mpr fun ε hε=>?_⟩
  obtain ⟨N,hN⟩ := main (ε/2) (by linarith)
  exact ⟨N,fun n hn=>(hN n hn).trans_lt (by linarith)⟩

instance : CompleteSpace (Exhausted M A) :=
  Metric.complete_of_cauchySeq_tendsto (cauchy_exhausted_limit M)

def finiteCode (z : Σ n : ℕ, Fin n → A) : Exhausted M A :=
  ⟨fun j=>if h : j<z.1 then z.2 ⟨j,h⟩ else 1,
    M.exh_finite ((finite_Iio z.1).subset fun j hj=>by
      by_contra h
      exact hj (dite_eq_right h))⟩

theorem denseRange_finiteCode : DenseRange (finiteCode (A:=A) M) := by
  apply Metric.denseRange_iff.mpr
  intro w ε hε
  obtain ⟨n,hn⟩ := w.property ε hε
  refine ⟨⟨n, fun j=>w.val j⟩,?_⟩
  change delta M w.val (finiteCode M ⟨n, fun j=>w.val j⟩).val < ε
  refine (M.mono (show Diff w.val (finiteCode M ⟨n,fun j=>w.val j⟩).val ⊆
      Supp w.val ∩ Ici n from ?_)).trans_lt hn
  intro j hj
  by_cases h : j<n
  · exact (hj (by simp [finiteCode,h])).elim
  · exact ⟨fun he=>hj (by simpa [finiteCode,h] using he),not_lt.mp h⟩

instance [Countable A] : SeparableSpace (Exhausted M A) where
  exists_countable_dense :=
    ⟨range (finiteCode (A:=A) M), Set.countable_range _, denseRange_finiteCode M⟩
instance [Countable A] : PolishSpace (Exhausted M A) := inferInstance

end Exhausted
end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.cauchy_exhausted_limit
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.denseRange_finiteCode
