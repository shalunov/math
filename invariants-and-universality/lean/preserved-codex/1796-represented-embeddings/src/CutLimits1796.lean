import CutField1796

/-! Internal completeness. A single power-object name codes the entire
matrix. Its row limits are read from a new name on the same carrier. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

def Pull (G : Generic M B) (f : ℕ → ℕ) : Prop :=
  ∀ x : ℕ → ℝ, Coded G x → Coded G (x ∘ f)

theorem pull (f : ℕ → ℕ) : ∀ᶠ M in club, ∀ G : Generic M B, Pull G f := by
  filter_upwards [diagonalS fun a : Table B => has (a ∘ f)] with M h G x he
  obtain ⟨a,ha,e⟩ := he
  exact ⟨_,h a ha,fun n => e (f n)⟩

theorem terms : ∀ᶠ M in club, ∀ G : Generic M B, ∀ x, Coded G x → ∀ n, RealIn G (x n) := by
  filter_upwards [countably fun n => pull (B := B) (fun _ => n)] with M h G x he n
  exact h n G x he

theorem eventual_cut {s : ℕ → ℝ} {x : ℝ} (h : Tendsto s atTop (𝓝 x)) (q : ℚ) :
    (∃ r : ℚ, q < r ∧ ∃ k : ℕ, ∀ m : ℕ, (r : ℝ) < s (m+k)) ↔ (q : ℝ) < x := by
  constructor
  · rintro ⟨r,hr,k,hk⟩
    apply (Rat.cast_lt.mpr hr).trans_le
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [Nat.sub_add_cancel hn] using (hk (n-k)).le
  · intro hq
    obtain ⟨r,hr,hx⟩ := exists_rat_btwn hq
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 _ hx)
    exact ⟨r,Rat.cast_lt.mp hr,k,fun m => hk _ (Nat.le_add_left k m)⟩

def limTable (a : Table B) : Table B :=
  fun n q => ⨆ r : ℚ, Ground (q < r) B ⊓
    ⨆ k : ℕ, ⨅ m : ℕ, a (Nat.pair n (m+k)) r

def Limits (G : Generic M B) : Prop :=
  ∀ s x : ℕ → ℝ, Coded G s → (∀ n, Tendsto (fun m => s (Nat.pair n m)) atTop (𝓝 (x n))) →
    Coded G x

theorem limits : ∀ᶠ M in club, ∀ G : Generic M B, Limits G := by
  have e (a : Table B) (n : ℕ) (q : ℚ) := someCount fun r : ℚ =>
    (truth_ground (B := B) (q < r)).and
      (someCount fun k : ℕ => allCount fun m : ℕ => Truth.atom (a (Nat.pair n (m+k)) r))
  unfold Truth at e
  filter_upwards [diagonalS fun a : Table B => (has (limTable a)).and
    (countably fun n => countably (e a n))] with M h G s x hs hx
  obtain ⟨a,ha,hr⟩ := hs
  refine ⟨_,(h a ha).1,fun n q => ((h a ha).2 n q G).trans ?_⟩
  unfold Reads at hr
  simp only [hr]
  exact eventual_cut (hx n) q

def Suprema (G : Generic M B) : Prop :=
  ∀ x, Coded G x → BddAbove (Set.range x) → RealIn G (⨆ n, x n)

theorem suprema : ∀ᶠ M in club, ∀ G : Generic M B, Suprema G := by
  let op (a : Table B) : Table B := fun _ q => ⨆ n, a n q
  have t (a : Table B) (q : ℚ) := someCount fun n => Truth.atom (a n q)
  unfold Truth at t
  filter_upwards [diagonalS fun a : Table B => (has (op a)).and (countably (t a))]
    with M h G x hx b
  obtain ⟨a,ha,hr⟩ := hx
  refine ⟨_,(h a ha).1,fun _ q => ((h a ha).2 q G).trans ?_⟩
  unfold Reads at hr
  simp only [hr,lt_ciSup_iff b]

def Converges (G : Generic M B) : Prop :=
  ∀ s : ℕ → ℝ, Coded G s → ∀ x : ℝ, Tendsto s atTop (𝓝 x) → RealIn G x

theorem converges : ∀ᶠ M in club, ∀ G : Generic M B, Converges G := by
  filter_upwards [pull (B := B) (fun n => (Nat.unpair n).2),limits (B := B)] with M p l G s hs x hx
  refine l G _ (fun _ => x) (p G _ hs) fun n => ?_
  simpa only [Function.comp_apply,Nat.unpair_pair] using
    (show Tendsto (fun m => s m) atTop (𝓝 x) from hx)

def RatCauchy (s : ℕ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, |s m - s n| < (q : ℝ)

theorem ratCauchy_iff (s : ℕ → ℝ) : RatCauchy s ↔ CauchySeq s := by
  rw [Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨q,hq,e⟩ := exists_rat_btwn he
    obtain ⟨k,hk⟩ := h q (by exact_mod_cast hq)
    exact ⟨k,fun m hm n hn => (hk m hm n hn).trans e⟩
  · intro h q hq
    exact h q (by exact_mod_cast hq)

theorem complete_on_codes {F : Subfield ℝ} (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
    (c : Converges G) {s : ℕ → ℝ} (hs : Coded G s) (h : RatCauchy s) :
    ∃! x : F, Tendsto s atTop (𝓝 x.val) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete ((ratCauchy_iff s).mp h)
  exact ⟨⟨x,(hf _).mpr (c s hs x hx)⟩,hx,fun _ he => Subtype.ext (tendsto_nhds_unique he hx)⟩

end IU1796
