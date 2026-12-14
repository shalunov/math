module

public import Native

/-! The join of the two incidence graphs. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace Index
open Module
open scoped Classical
variable {F H K X E : Type*} [Field F] [Field H]
    [Field K] [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] {d m n L b c : ℕ}

open Real

def overhead (d n : ℕ) := n * log (24*d) / log 2

lemma overhead_nonneg (hd : 0 < d) (n : ℕ) : 0 ≤ overhead d n := by
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx := log_nonneg (show 1 ≤ 24*(d:ℝ) by linarith)
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold overhead
  positivity

lemma cast_logs {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : log A ≤ log B) : A ≤ B :=
  Nat.cast_le (α:=ℝ) |>.mp ((log_le_log_iff (by positivity) (by positivity)).mp hc)

lemma lengths {q t ℓ : ℕ} (hd : 0 < d) (hl : 1 < q) (hq : q ≤ 24*d)
    (hℓ : ((n:ℝ)/d)*t + overhead d n ≤ ℓ) :
    ∃ r : ℕ, 2^t ≤ (q^d)^r ∧ (q^n)^r ≤ 2^ℓ := by
  have hp : 0 < (d:ℝ) := by positivity
  have ha : 0 < log (q:ℝ) := log_pos (by exact_mod_cast hl)
  have hb : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < (d:ℝ)*log q := mul_pos hp ha
  let w := (t:ℝ)*log 2 / (d*log q)
  let r := ⌈w⌉₊
  have hl' : (t:ℝ)*log 2 ≤ r * (d*log q) := (div_le_iff₀ hc).mp (Nat.le_ceil w)
  have hu' : (r:ℝ)*(d*log q) ≤ t*log 2 + d*log q := by
    have ht : (r:ℝ) - 1 ≤ w := by linarith [show (r:ℝ) < w+1 from Nat.ceil_lt_add_one (show 0 ≤ w by unfold w;positivity)]
    linarith [(le_div_iff₀ hc).mp ht]
  have hq' : log (q:ℝ) ≤ log (24*d) := log_le_log (by positivity) (by exact_mod_cast hq)
  have he : (n:ℝ)*t*log 2 + n*d*log (24*d) ≤ d*(ℓ*log 2) := by
    calc
      _ = (d*log 2)*(((n:ℝ)/d)*t + overhead d n) := by
        unfold overhead
        field_simp
      _ ≤ (d*log 2)*ℓ := mul_le_mul_of_nonneg_left hℓ (by positivity)
      _ = _ := by ring
  refine ⟨r,cast_logs (by positivity) (by positivity) ?_,cast_logs (by positivity) (by positivity) ?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using hl'
  · simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left hq' (show (0:ℝ) ≤ n*(d:ℝ) by positivity)]

theorem binary_packing [Fintype F] {t ℓ : ℕ} (hd : 0 < d) (hf : Size F d)
    (hℓ : ((n:ℝ)/d)*t + overhead d n ≤ ℓ) :
    Binary (component F d n) t ℓ := by
  obtain ⟨r,hi,ho⟩ := lengths hd (Fintype.one_lt_card (α:=F)) hf.2 hℓ
  obtain ⟨f⟩ : Nonempty (Bits t ↪ (Fin r → packets F d)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Bits,packets,Fintype.card_fun,Fintype.card_fin,ZMod.card] using hi)
  obtain ⟨g⟩ : Nonempty ((Fin r → packets F n) ↪ Bits ℓ) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Bits,packets,Fintype.card_fun,Fintype.card_fin,ZMod.card] using ho)
  obtain ⟨C,hC⟩ := native_code F d n
  exact repeat_code hC f g

theorem approaching [Fintype F] [Fintype H] (hd : 0 < d) (hf : Size F d) (hh : Size H d)
    {B : ℝ} (hB : ((2*(d+m):ℕ):ℝ)/d < B) :
    ∃ t ℓ : ℕ, 0 < t ∧ Binary (paired F H d m) t ℓ ∧ (ℓ:ℝ)/t < B := by
  let n := 2*(d+m)
  let r := (n:ℝ)/d
  have hr : 0 < B-r := sub_pos.mpr hB
  have hx := overhead_nonneg hd n
  obtain ⟨t,ht⟩ := exists_nat_gt ((overhead d n+1)/(B-r))
  have hp : 0 < (t:ℝ) := (by positivity : 0 < (overhead d n+1)/(B-r)).trans ht
  have he := (div_lt_iff₀ hr).mp ht
  let ℓ := ⌈r*t + overhead d n⌉₊
  have hℓ : r*t + overhead d n ≤ ℓ := Nat.le_ceil _
  refine ⟨t,ℓ,by exact_mod_cast hp,
    join_binary (binary_packing hd hf hℓ) (binary_packing hd hh hℓ),?_⟩
  apply (div_lt_iff₀ hp).mpr
  have hu : (ℓ:ℝ) < r*t + overhead d n + 1 :=
    Nat.ceil_lt_add_one (by unfold r;positivity)
  linarith

end Index
