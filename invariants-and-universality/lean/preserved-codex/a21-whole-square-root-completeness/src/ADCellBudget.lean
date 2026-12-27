import ADCoreTicks

/-! Charge bad complete reads to the actual letter errors on a cell,
leaving a large set with genuine clock pairs for further descent. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical


variable {x y : Tape Letter} {q l N : ℕ} {u v : ℤ} {C : Code Letter}
  {w w' : Fin N → List Letter}

theorem core_reads (hq : 0 < q) (hs : short C q)
    (hw : ∀ i, (w i).length = q) (hw' : ∀ i, (w' i).length = q)
    (hx : runAt x u q l w) (hy : runAt y v q l w')
    {i : Fin (N*l)} (hi : i ∈ coreTicks N l (pivot q u v)) :
    inside C x (endAt u q i.val) (w i.divNat) ∧
    turns y (endAt u q i.val) (w' (reflectTick (pivot q u v) i).divNat) := by
  obtain ⟨ht,⟨h₁,h₂⟩,_,h₃⟩ := Finset.mem_filter.mp hi
  exact ⟨inside_at hx hw hs i h₁ h₂,turns_at hy hw' hq _ h₃
    (complements hq (tick_sum ht))⟩

def expense (C : Code Letter) (x y : Tape Letter) (u : ℤ) (q M : ℕ) :=
  ∑ i : Fin M, ((wrong C x y (endAt u q i.val) q).card:ℝ)

def acceptable (C : Code Letter) (x y : Tape Letter) (u : ℤ) (q : ℕ) (δ : ℝ)
    (i : ℕ) := ((wrong C x y (endAt u q i) q).card:ℝ) ≤ q*δ

theorem retain {δ : ℝ} {M : ℕ} (hq : 0 < q) (hd : 0 < δ)
    (D : Finset (Fin M)) (hD : M ≤ 3*D.card)
    (he : 12*expense C x y u q M ≤ M*(q*δ)) :
    M ≤ 4*(D.filter fun i => acceptable C x y u q δ i.val).card := by
  let P (i : Fin M) := acceptable C x y u q δ i.val
  let F := D.filter fun i => ¬P i
  have hh : (F.card:ℝ)*(q*δ) ≤ expense C x y u q M := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (f:=fun i : Fin M => ((wrong C x y (endAt u q i.val) q).card:ℝ))
      (fun _ _ _ => Nat.cast_nonneg _))
    apply Finset.sum_le_sum
    intro i hi
    exact (lt_of_not_ge (show ¬acceptable C x y u q δ i.val from
      (Finset.mem_filter.mp hi).2)).le
  have hm : 12*F.card ≤ M := by
    have hb : (12*(F.card:ℝ))*(q*δ) ≤ M*(q*δ) := by linarith
    have := le_of_mul_le_mul_right hb (by positivity)
    exact_mod_cast this
  have hp : (D.filter P).card + F.card = D.card := Finset.card_filter_add_card_filter_not P
  change M ≤ 4*(D.filter P).card
  omega

theorem expense_budget {a : ℝ} {M b c : ℕ} (hq : 0 < q) (hf : forecasts C x y a)
    (hb : -(b:ℤ) < u) (hc : u+M*(q:ℤ) ≤ c) :
    expense C x y u q M ≤ (b+c:ℝ)*a :=
  packed_budget hf (grid_disjoint hq Finset.univ hb hc)

end ToralAbC.Nested.Descent.Shift
