module
public import Ambient9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Local

variable {n p w : ℕ} {α J : Type} {S : Set (Space n)} {g : Space n → α}

/-- The dimension step uses only image charts and scalar finiteness.
The former supply the latter at the positive-rank parent. -/
theorem growth9 (u : Unary) (h : ∀ j ≤ p, Parametrizes n w j)
    (hc : NoVariation S g) (A : Set (Set (Space n))) (hA : Family true A)
    (hd : ∀ X ∈ A, DimLE p X) : Growth p w A S g := by
  induction p using Nat.strong_induction_on generalizing A with
  | h p ih =>
    apply propagate (carrier_refinement u hA p (show 0 < side p w by unfold side; omega))
      hc (h p le_rfl _ hA hd)
    intro C hC hl
    cases p with
    | zero =>
      refine ⟨0,0,fun N _ X hx _ s hs => ?_⟩
      have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x h => by
        obtain ⟨y,hy,_⟩ := hs x h
        rw [lower_zero (hl X hx)] at hy
        exact hy
      simp [he]
    | succ p =>
      exact ih p (Nat.lt_succ_self p) (fun j hj => h j (Nat.le_succ_of_le hj)) C hC hl

variable [Fintype J] {R : Space n → Output J → Prop}

theorem sheet9 (F : Strip n J) (u : Unary) (h : ∀ p ≤ n, Parametrizes n w p)
    (hn : ¬ F.Moves) :
    ∃ M C : ℕ, ∀ N : ℕ, M ≤ N →
      Size (values (F.sheet F.middle) N w F.S) (C*N^cost n) := by
  have hnv : NoVariation F.S (F.sheet F.middle) := fun _ hsub hreg _ hx _ hy =>
    regular_constant (F.sheet_def F.inside) (F.horizontal _ F.inside)
      (R := fun x u => x ∈ F.S ∧ F.sheet F.middle x = u)
      (fun x h => ⟨h,rfl⟩) (fun ha => hn (.inl ha)) hreg hsub hx hy
  obtain ⟨M,C,hc⟩ := growth9 u h hnv _ (singleton_family F.base) (fun X _ => ambient X)
  exact ⟨M,C,fun N he => hc _ he _ rfl (Subset.refl _)⟩

variable {k : ℕ} {F : Fin k → Strip n J}

theorem total9 (hs : Covers R F) (u : Unary) (h : ∀ p ≤ n, Parametrizes n w p)
    (hn : ∀ i, ¬(F i).Moves) :
    ∃ M C : ℕ, ∀ N : ℕ, M ≤ N → Size (sampled R N w) (C*N^cost n) := by
  classical
  choose M C he using fun i => sheet9 (F i) u h (hn i)
  obtain ⟨m,hm⟩ := Finite.bddAbove_range M
  obtain ⟨c,hc⟩ := Finite.bddAbove_range C
  refine ⟨m,k*c,fun N hN => ?_⟩
  rw [mul_assoc,← Fintype.card_fin k]
  apply Size.cover (fun i : Fin k => values ((F i).sheet (F i).middle) N w (F i).S)
  · rintro u ⟨x,hx,hR⟩
    obtain ⟨i,hi,v,hv,rfl⟩ := (hs _ _).mp hR
    exact ⟨i,x,hi,hx,((F i).collapse (hn i) hi hv).symm⟩
  · exact fun i => (he i N ((hm (mem_range_self _)).trans hN)).mono
      (Nat.mul_le_mul_right _ (hc (mem_range_self _)))

theorem bounded9 {d : ℕ} (hs : Covers R F)
    (u : Unary) (h : ∀ p ≤ n, Parametrizes n (heightExponent n d) p) (hn : ∀ i, ¬ (F i).Moves) :
    ¬Overflow R d := by
  obtain ⟨M,C,hg⟩ := total9 hs u h hn
  intro large
  let c := (C:ℝ)*((M:ℝ)+2)^budget n
  obtain ⟨T,ht,s,he,hgt⟩ := large (1+c) (le_add_of_nonneg_right (by unfold c; positivity))
  obtain ⟨N,hN,_,htN,hNt⟩ := choose_scale n M ht
  have hh := hg N hN s (fun u hu => at_scale ht htN (he u hu))
  apply hgt.not_ge
  calc
    _ ≤ C * (N:ℝ)^cost n := by exact_mod_cast hh
    _ ≤ C * (((M:ℝ)+2)^budget n * T) := mul_le_mul_of_nonneg_left hNt (Nat.cast_nonneg _)
    _ = c*T := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans ht)


variable {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point n → ℂ) →ₐ[ℂ] K} {F0 : fiberRing q} {m : ℕ}

/-- Apply the new refinement at the actual principal-log incidence.
The arc and the changing germ are precisely the imported statements. -/
theorem arc_of_charts (hn : 2 ≤ n)
    (hc : ∀ p, 0 < p → p < n → UnitCharts n p (order p (heightExponent n (12*m))))
    {E : Set (Point n)} (hE : ClosedG E) (D : Display (q := q) F0)
    (P : Pattern (ExpIndex n)) (ho : Overflow (D.incidence E P) (12*m)) :
    HasArc (D.incidence E P) ∧ WitnessArc D P E := by
  let w := heightExponent n (12*m)
  have u : Unary := unary_of_one hn (w := w) (scale_charts (hc 1 (by omega) (by omega)))
  have h : ∀ p ≤ n, Parametrizes n w p := by
    intro p hp
    rcases hp.eq_or_lt with rfl|hpn
    · exact scale_charts (ambient_charts _ _)
    by_cases hz : p = 0
    · subst p; exact zero_of_unary u
    exact scale_charts (hc _ (by omega) hpn)
  obtain ⟨hG,ht⟩ := algebraic_star hE D P
  obtain ⟨_,B,hh,hLive,hcov⟩ := raw_strips P D ht (witness_cells_of_unary u hG ht)
  by_cases hmove : ∃ i, (push (B i) F0.support P (hh i)).Moves
  · obtain ⟨i,hi⟩ := hmove
    exact select_pair (from_motion D P (B i) (hh i) (hLive i) hi)
  exact (bounded9 hcov u h (not_exists.mp hmove) ho).elim
end EAC.ResultI.Count.HP.Geo
end
