import InternalClarkson1796

/-! For a jointly listed array of approximants, compute all distances to
the row limits. The first sufficiently close entry in each row is again
listed by a single owned table. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension UniformSpace
universe u v
variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {F : Subfield ℝ} {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

theorem rat_const (r : ℚ) : ∀ᶠ M in club, ∀ G : Generic M B, Rationals G (fun _ => r) := by
  let f : Table B := fun _ q => Ground (r = q) B
  have e (q : ℚ) := truth_ground (B := B) (r = q)
  unfold Truth at e
  filter_upwards [has f,countably e] with M h t G
  exact ⟨_,h,fun _ q => t q G⟩

theorem distances (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P : Presentation G A D),
    ∀ x y, Listed G x → Listed G y →
      Coded G (fun n => dist (P.atLabel (x n)) (P.atLabel (y n))) := by
  filter_upwards [list_action (B := B) A,list_binary (B := B) A,list_length (B := B) A,
    rat_const (B := B) (-1)] with M a b l r G D _ _ P x y hx hy
  have t := a G _ P.smul_code _ _ (r G) hy
  have e := l G _ P.norm_code _ (b G _ P.add_code _ _ hx t)
  simpa only [dist_eq_norm,sub_eq_add_neg,P.add_eq,P.smul_eq,neg_one_smul,
    Presentation.atLabel,← Completion.coe_neg,← Completion.coe_add,Completion.norm_coe] using e

def diagCode (a : Table B) (n k : ℕ) : B :=
  (a (Nat.pair n k) (width n))ᶜ ⊓
    ⨅ i : ℕ, Ground (i < k) B ⇨ a (Nat.pair n i) (width n)

def diagTest (d : ℕ → ℝ) (n k : ℕ) : Prop :=
  d (Nat.pair n k) ≤ (width n : ℝ) ∧
    ∀ i : ℕ, i < k → (width n : ℝ) < d (Nat.pair n i)

theorem diag_uniq {d : ℕ → ℝ} {n k j : ℕ} (h : diagTest d n k) (g : diagTest d n j) :
    k = j := le_antisymm (le_of_not_gt fun e => (h.2 j e).not_ge g.1)
      (le_of_not_gt fun e => (g.2 k e).not_ge h.1)

theorem choose_diag (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ x : ℕ → Trace M A, Listed G x →
    ∀ d, Coded G d → (∀ n, ∃ k, d (Nat.pair n k) ≤ (width n : ℝ)) →
      ∃ k : ℕ → ℕ, Listed G (fun n => x (Nat.pair n (k n))) ∧
        ∀ n, d (Nat.pair n (k n)) ≤ (width n : ℝ) := by
  classical
  let z (a : Table B) (f : Stream A B) : Stream A B :=
    fun n b => ⨆ k, diagCode a n k ⊓ f (Nat.pair n k) b
  have t (a : Table B) (f : Stream A B) (n : ℕ) (b : A) :=
    someCount fun k : ℕ =>
      (((Truth.atom (a (Nat.pair n k) (width n))).neg).and
        (allCount fun i : ℕ => (truth_ground (B := B) (i < k)).imp
          (Truth.atom (a (Nat.pair n i) (width n))))).and (Truth.atom (f (Nat.pair n k) b))
  unfold Truth at t
  filter_upwards [diagonalS fun a => diagonalS fun f =>
    (has (z a f)).and (countably fun n => diagonalS (t a f n))] with M e G x hx d hd h
  obtain ⟨a,ha,ea⟩ := hd
  obtain ⟨f,hf,ef⟩ := hx
  let k (n : ℕ) := Nat.find (h n)
  have hk (n : ℕ) : diagTest d n (k n) :=
    ⟨Nat.find_spec (h n),fun i hi => lt_of_not_ge (Nat.find_min (h n) hi)⟩
  obtain ⟨hz,he⟩ := e a ha f hf
  refine ⟨k,⟨_,hz,fun n b => (he n b.val b.property G).trans ?_⟩,fun n => (hk n).1⟩
  unfold Reads at ea
  simp only [ea,not_lt]
  constructor
  · rintro ⟨j,hj,g⟩
    rw [diag_uniq (hk n) hj]
    exact (ef _ b).mp g
  · intro h'
    exact ⟨k n,hk n,(ef _ b).mpr h'⟩

def Array (P : Presentation G A D) (x : ℕ → Completion D) : Prop :=
  ∃ a : ℕ → Trace M A, Listed G a ∧
    ∀ n, Tendsto (fun k => P.atLabel (a (Nat.pair n k))) atTop (𝓝 (x n))

theorem internal_complete (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P : Presentation G A D),
    ∀ x, Array P x → CauchySeq x → ∃ z, P.Represents z ∧ Tendsto x atTop (𝓝 z) := by
  let left (i : ℕ) := i.unpair.1
  let right (i : ℕ) := Nat.pair i.unpair.1.unpair.1 i.unpair.2
  filter_upwards [list_reindex (B := B) A left,list_reindex (B := B) A right,
    distances.{u,v} (B := B) A,limits (B := B),choose_diag (B := B) A]
    with M l r ds lim sel G D _ _ P x hx hc
  obtain ⟨a,ha,e⟩ := hx
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  let d (i : ℕ) := dist (P.atLabel (a i)) (x i.unpair.1)
  have hd : Coded G d := by
    refine lim G _ d (ds G D P _ _ (l G a ha) (r G a ha)) fun n => ?_
    simp only [Function.comp_apply,left,right,d,Nat.unpair_pair]
    exact tendsto_const_nhds.dist (e _)
  have hh (n : ℕ) : ∃ k, d (Nat.pair n k) ≤ (width n : ℝ) := by
    have w : (0 : ℝ) < width n := by unfold width; positivity
    obtain ⟨k,g⟩ := Metric.tendsto_atTop.mp (e n) _ w
    exact ⟨k,by simpa only [d,Nat.unpair_pair] using (g k le_rfl).le⟩
  obtain ⟨k,hk,t⟩ := sel G _ ha _ hd hh
  refine ⟨z,⟨_,hk,tendsto_iff_dist_tendsto_zero.mpr ?_⟩,hz⟩
  have w : Tendsto (fun n => (width n : ℝ)) atTop (𝓝 0) := by
    simpa only [width,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have s := w.add (tendsto_iff_dist_tendsto_zero.mp hz)
  rw [zero_add] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s
    (fun _ => dist_nonneg) (fun n => ?_)
  apply (dist_triangle _ (x n) _).trans
  apply add_le_add_left
  simpa only [d,Nat.unpair_pair,Function.comp_apply] using t n

end IU1796
