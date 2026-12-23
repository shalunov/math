module
public import AntonyanCompactFlipActionExact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical ENat
universe u
namespace IU.FixedGroupHosts
noncomputable section

theorem compact_scalar_tail {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    (A : FixedAction Y) (u : C(Y,unitInterval)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ g, tailGroup m g → ∀ y, dist (u (A.act g y)) (u y) ≤ ε := by
  let B : Set (FlipGroup × Y) := {p | ε ≤ dist (u (A.act p.1 p.2)) (u p.2)}
  have hB : IsClosed B := isClosed_le continuous_const
    ((u.continuous.comp A.continuity).dist (u.continuous.comp continuous_snd))
  let U : Set FlipGroup := (Prod.fst '' B)ᶜ
  have hU : IsOpen U := (isClosedMap_fst_of_compactSpace _ hB).isOpen_compl
  have hz : (0 : FlipGroup) ∈ U := by
    rintro ⟨⟨g,y⟩,hy,hg⟩
    change g = 0 at hg
    subst g
    exact hε.not_ge (by simpa [B,A.zero_act] using hy)
  obtain ⟨m,hm⟩ := tailGroup_neighborhood U (hU.mem_nhds hz)
  refine ⟨m,fun g hg y => le_of_lt (lt_of_not_ge (fun hn => ?_))⟩
  exact hm g hg ⟨(g,y),hn,rfl⟩

def grid (n i : ℕ) : unitInterval :=
  ⟨(min i (n+2) : ℕ)/(n+2 : ℝ),by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr
      have hh := min_le_right i (n+2)
      rw [one_mul]
      exact_mod_cast hh⟩

@[simp] theorem grid_left (n : ℕ) : grid n 0 = 0 := by
  apply Subtype.ext
  simp [grid]

@[simp] theorem grid_right (n : ℕ) : grid n (n+2) = 1 := by
  apply Subtype.ext
  have hn : (n : ℝ)+2 ≠ 0 := by positivity
  simp [grid,hn]

theorem grid_tag_zero (t : FlipTag) : t.horizontal 0 = grid t.n t.i := by
  apply Subtype.ext
  simp [FlipTag.horizontal,grid,min_eq_left t.bound.le]

theorem grid_tag_one (t : FlipTag) : t.horizontal 1 = grid t.n (t.i+1) := by
  apply Subtype.ext
  simp only [FlipTag.horizontal,grid,one_ne_zero,ite_false,min_eq_left (Nat.succ_le_of_lt t.bound),Nat.cast_succ]

def gridTestBudget (n : ℕ) : ℝ := (1/(n+1))/(n+2)

theorem gridTestBudget_pos (n : ℕ) : 0 < gridTestBudget n := by
  unfold gridTestBudget
  positivity

theorem scalar_flip_grid_link {Y : Type u} [TopologicalSpace Y] (A : FixedAction Y)
    (u : C(Y,unitInterval)) (f : ℕ → ℕ) (J : FlipPoint → Y)
    (hJ : Continuous J) (heq : ∀ g p, J ((compactFlipAction f).act g p) = A.act g (J p))
    (n i m : ℕ) (hi : i<n+2) (hfm : m ≤ f n)
    (hU : ∀ g, tailGroup m g → ∀ y, dist (u (A.act g y)) (u y) ≤ gridTestBudget n) :
    dist (u (J (Sum.inl (grid n i)))) (u (J (Sum.inl (grid n (i+1))))) ≤ gridTestBudget n := by
  have hn0 := flipPoint_pair_tendsto n i hi 0
  have hn1 := flipPoint_pair_tendsto n i hi 1
  rw [grid_tag_zero] at hn0
  rw [grid_tag_one] at hn1
  have hh : Continuous fun p => u (J p) := u.continuous.comp hJ
  apply le_of_tendsto' ((hh.continuousAt.tendsto.comp hn0).dist (hh.continuousAt.tendsto.comp hn1))
  intro j
  let t : FlipTag := ⟨n,i,j,hi⟩
  have hmove := hU (tapFlip f t) (tapFlip_tail f t hfm) (J (Sum.inr (t,0)))
  rw [← heq,tapFlip_swaps,dist_comm] at hmove
  exact hmove

theorem scalar_flip_grid_endpoints {Y : Type u} [TopologicalSpace Y]
    (A : FixedAction Y) (u : C(Y,unitInterval)) (f : ℕ → ℕ) (J : FlipPoint → Y)
    (hJ : Continuous J) (heq : ∀ g p, J ((compactFlipAction f).act g p) = A.act g (J p))
    (n m : ℕ) (hfm : m ≤ f n)
    (hU : ∀ g, tailGroup m g → ∀ y, dist (u (A.act g y)) (u y) ≤ gridTestBudget n) :
    dist (u (J (Sum.inl 0))) (u (J (Sum.inl 1))) ≤ 1/(n+1) := by
  let q (i : ℕ) := u (J (Sum.inl (grid n i)))
  have hw (i : ℕ) : i ≤ n+2 → dist (q 0) (q i) ≤ i * gridTestBudget n := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hs := scalar_flip_grid_link A u f J hJ heq n i m (Nat.lt_of_succ_le hi) hfm hU
      change dist (q i) (q (i+1)) ≤ gridTestBudget n at hs
      have hd := dist_triangle (q 0) (q i) (q (i+1))
      have hprev := ih (Nat.le_of_succ_le hi)
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  have ht := hw (n+2) le_rfl
  have he : ((n+2 : ℕ) : ℝ) * gridTestBudget n = 1/(n+1) := by
    unfold gridTestBudget
    have h : (n : ℝ)+2 ≠ 0 := by positivity
    rw [Nat.cast_add,Nat.cast_ofNat,mul_div_left_comm,div_self h,mul_one]
  rw [he] at ht
  simpa only [q,grid_left,grid_right] using ht

theorem scalar_flip_endpoints_equal {Y : Type u} [TopologicalSpace Y]
    (A : FixedAction Y) (u : C(Y,unitInterval)) (f m : ℕ → ℕ) (J : FlipPoint → Y)
    (hJ : Continuous J) (heq : ∀ g p, J ((compactFlipAction f).act g p) = A.act g (J p))
    (hU : ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ gridTestBudget n)
    (hnon : ¬∀ᶠ n in atTop, f n ≤ m n) : u (J (Sum.inl 0)) = u (J (Sum.inl 1)) := by
  by_contra he
  let δ := dist (u (J (Sum.inl 0))) (u (J (Sum.inl 1)))
  have hδ : 0 < δ := dist_pos.mpr he
  apply hnon
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
  by_contra! h
  exact hn.not_ge (scalar_flip_grid_endpoints A u f J hJ heq n (m n) h.le (hU n))

#print axioms scalar_flip_endpoints_equal
end
end IU.FixedGroupHosts
