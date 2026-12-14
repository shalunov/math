module

public import DiscrepancyWalsh
public import BinaryDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The sharp leading constant for positive discrepancy

The integer inequalities are proved first, using fixed blocks and
base-two logarithms. A separate uniform change-of-base argument works
for every d ≤ m ≤ 2d, so either convention for the first missing
divisor gives the same asymptotic.
-/

namespace BinaryDiscrepancy
namespace Growth

variable {d T L s p k a m b : ℕ}

lemma cube_le (h : 10≤b) : b^3≤2^b := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
  rw [ht,Nat.add_comm]
  exact cube_small _

lemma square_le (h : 10≤b) : b^2≤2^b :=
  (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 2≤3)).trans (cube_le h)

lemma two_large (b : ℕ) : b+1 ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ];omega

lemma walsh_size (hd : 0<d) (hT : T=Nat.log 2 d) (hk : 0<k)
    (ha : a+1=4*2^k) (hbig : a*k≤T) :
    ∃ m, m*a*k≤T ∧ t d ≤ 2+m*(2*a+6)+4*k+2+3*(2*a*k) := by
  have ha₁ : 7≤a := by have := two_large k;omega
  have h₁ : 0<a*k := Nat.mul_pos (by omega) hk
  have h₂ := Nat.div_pos hbig h₁
  let m := T/(a*k)-1
  have hm : T/(a*k) = m+1 := by unfold m;omega
  have hm₁ := Nat.div_mul_le_self T (a*k)
  rw [hm,Nat.succ_mul,← Nat.mul_assoc] at hm₁
  have hm₂ : T < (m+2)*(a*k) := (Nat.div_lt_iff_lt_mul h₁).mp (by omega)
  have hpow : 13+k≤2^(a*k) := by
    have h₃ := Nat.mul_le_mul_right k ha₁
    have h₄ : k+4≤a*k := by omega
    calc
      13+k ≤ 16*(k+1) := by omega
      _ ≤ 16*2^k := Nat.mul_le_mul_left _ (two_large k)
      _ = 2^(k+4) := by rw [pow_add];ring
      _ ≤ 2^(a*k) := Nat.pow_le_pow_right (by decide) h₄
  refine ⟨m,by omega,Walsh.walsh_upper k a m (2*a*k) hk ha ?_ ?_⟩
  · apply (Nat.mul_le_mul_right _ hpow).trans
    rw [← pow_add]
    have hx := Nat.pow_log_le_self 2 hd.ne'
    rw [← hT] at hx
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hx
  have hx := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  rw [← hT] at hx
  apply hx.trans_le
  apply Nat.pow_le_pow_right (by decide)
  rwa [show 2*a*k+m*a*k=(m+2)*(a*k) by ring]

lemma cost_estimate {g : ℕ} (hk : 1≤k) (ha : 1≤a)
    (he : 4*p*(L+2)≤g*k) (hg : g=4*p+5)
    (hbase : m*a*k≤T) (hra : 6*g≤a) (hrb : 14*g*a*k^2≤T)
    (hs : s≤2+m*(2*a+6)+4*k+2+3*(2*a*k)) :
    p*(L+2)*s ≤ (2*p+3)*T := by
  have hmain : g*(2*m*a*k)≤g*(2*T) := by
    rw [show 2*m*a*k=2*(m*a*k) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase)
  have hrow : g*(6*m*k) ≤ T := by
    rw [show g*(6*m*k) = m*(6*g)*k by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hra)).trans hbase
  have h₀ : k≤a*k^2 := by
    have h₁ := Nat.mul_le_mul_right (k^2) ha
    have h₂ := Nat.pow_le_pow_right hk (by decide : 1≤2)
    rw [pow_one] at h₂
    omega
  have h₁ : k^2≤a*k^2 := by simpa using Nat.mul_le_mul_right (k^2) ha
  have hc : g*(4*k+4*k^2+6*a*k^2) ≤ T := by
    apply le_trans _ hrb
    rw [show 14*g*a*k^2=g*(14*(a*k^2)) by ring]
    apply Nat.mul_le_mul_left
    rw [show 6*a*k^2=6*(a*k^2) by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  calc
    4*(p*(L+2)*s) = 4*p*(L+2)*s := by ring
    _ ≤ g*k*(2+m*(2*a+6)+4*k+2+3*(2*a*k)) := Nat.mul_le_mul he hs
    _ = g*(2*m*a*k)+g*(6*m*k)+g*(4*k+4*k^2+6*a*k^2) := by ring
    _ ≤ g*(2*T)+T+T := Nat.add_le_add (Nat.add_le_add hmain hrow) hc
    _ = 4*((2*p+3)*T) := by rw [hg];ring

def budget (p : ℕ) := 56*(4*p+5)*p^2
def threshold (p : ℕ) := (budget p)*(p+1)

lemma budget_large (hp : 1≤p) : 56*(4*p+5) ≤ budget p := by
  unfold budget
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)

lemma discrete_upper (hd : 0<d) (hT : T=Nat.log 2 d) (hL : L=Nat.log 2 T)
    (hp : 1≤p) (hl : threshold p≤L) : p*(L+2)*t d ≤ (2*p+3)*T := by
  let b := L/(p+1)
  let k := p*b
  let a := 4*2^k-1
  let g := 4*p+5
  have he : g = 4*p+5 := rfl
  have hb : budget p≤b := (Nat.le_div_iff_mul_le (by omega)).mpr hl
  have h₀ := budget_large hp
  have hb' : 10≤b := by omega
  have hk₁ : b≤k := Nat.le_mul_of_pos_left _ hp
  have hk : 1≤k := by omega
  have ha : a+1=4*2^k := Nat.sub_add_cancel (by have := two_large k;omega)
  have h₂ := two_large k
  have ha₁ : 1≤a := by omega
  have hra : 6*g≤a := by omega
  have hbk : b+k≤L := by
    rw [show b+k=b*(p+1) by unfold k;ring]
    exact Nat.div_mul_le_self _ _
  have hbk' : L < (b+1)*(p+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<p+1)).mp (Nat.lt_succ_self _)
  have hT₀ : 0<T := by have := Nat.log_le_self 2 T;omega
  have hpg : 4*p*(L+2)≤g*k := by
    have he₁ : L+2 ≤ b*(p+1)+(p+3) := by rw [Nat.succ_mul] at hbk';omega
    calc
      _ ≤ 4*p*(b*(p+1)+(p+3)) := Nat.mul_le_mul_left _ he₁
      _ = 4*(p+1)*k+p*(4*(p+3)) := by unfold k;ring
      _ ≤ 4*(p+1)*k+p*b := Nat.add_le_add_left (Nat.mul_le_mul_left p (by omega)) _
      _ = g*k := by rw [he];unfold k;ring
  have hrb : 14*g*a*k^2≤T := by
    have hbs : budget p*b^2≤2^b := by
      apply le_trans _ (cube_le hb')
      rw [show b^3=b*b^2 by ring]
      exact Nat.mul_le_mul_right _ hb
    calc
      _ ≤ 14*g*(4*2^k)*k^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = budget p*b^2*2^k := by rw [he];unfold budget k;ring
      _ ≤ 2^b * 2^k := Nat.mul_le_mul_right _ hbs
      _ = 2^(b+k) := (pow_add _ _ _).symm
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hbk
      _ ≤ T := by rw [hL];exact Nat.pow_log_le_self _ hT₀.ne'
  have hbig : a*k ≤ T := by
    apply le_trans _ hrb
    rw [show 14*g*a*k^2=a*k*(14*g*k) by ring]
    exact Nat.le_mul_of_pos_right _ (by unfold g;positivity)
  obtain ⟨m,hbase,hs⟩ := walsh_size hd hT hk ha hbig
  exact cost_estimate hk ha₁ hpg he hbase hra hrb hs

lemma hadamard_log (hd : 0<d) (hT : T=Nat.log 2 d) (hL : L=Nat.log 2 T)
    (hh : MeetsHadamard s d) : 2*T ≤ (L+2)*(s+1) := by
  by_cases hs : 2*T≤s
  · rw [Nat.add_mul];omega
  have hd' := Nat.pow_log_le_self 2 hd.ne'
  rw [← hT] at hd'
  have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) T
  rw [← hL] at ht
  have hbase : s+1 ≤ 2^(L+2) := by
    rw [show L+2=L.succ+1 by omega,pow_succ]
    omega
  have hpow : 2^(2*T)≤2^((L+2)*(s+1)) := by
    rw [Nat.mul_comm 2 T,pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left hd' 2).trans <|
      (Nat.le_mul_of_pos_right (d^2) (Nat.pow_pos (by decide : 0<4))).trans <|
        hh.trans (Nat.pow_le_pow_left hbase _)
  by_contra! he
  have := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [pow_succ] at this
  have h₂ : 0<2^((L+2)*(s+1)) := by positivity
  omega

lemma discrete_lower (hd : 0<d) (hT : T=Nat.log 2 d) (hL : L=Nat.log 2 T)
    (hp : 1≤p) (hl : threshold p≤L) (hh : MeetsHadamard s d) :
    2*p*(T+2) ≤ p*(L-1)*s+(T+2) := by
  have h₀ : budget p ≤ L := (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans hl
  have h₁ := budget_large hp
  have hl₁ : 24*p≤L-1 := by omega
  have ht : 0<T := by have := Nat.log_le_self 2 T;omega
  have hsq : L^2≤T := (square_le (by omega : 10≤L)).trans
    (by rw [hL];exact Nat.pow_log_le_self _ ht.ne')
  have h₃ : L-1+1=L := by omega
  by_cases hsmall : 6*p*s≤T
  · have haux : 2*p*(L+6)≤T := by
      apply le_trans _ hsq
      calc
        _ ≤ 2*p*(2*L) := Nat.mul_le_mul_left _ (by omega)
        _ = 4*p*L := by ring
        _ ≤ L*L := Nat.mul_le_mul_right _ (by omega)
        _ = L^2 := (sq _).symm
    have h := Nat.mul_le_mul_left p (hadamard_log hd hT hL hh)
    have he : p*(L-1)*s+p*s=p*L*s := by
      calc
        _ = p*(L-1+1)*s := by ring
        _ = _ := by rw [h₃]
    nlinarith only [haux,hsmall,h,he]
  have h := Nat.mul_le_mul_right (p*s) hl₁
  have h' := Nat.mul_le_mul_left (4*p) (Nat.le_of_lt (Nat.lt_of_not_ge hsmall))
  have h'' := Nat.mul_le_mul_left p (show 2≤T by have := Nat.log_le_self 2 T;omega)
  nlinarith only [h,h',h'']

lemma log_two_range : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  have h' := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor <;> linarith

lemma log_fence (hd : 0<d) (hT : T=Nat.log 2 d) (hL : L=Nat.log 2 T)
    (hl : 2≤L) (hm : d≤m) (hm' : m≤2*d) :
    T*Real.log 2 ≤ Real.log m ∧ Real.log m ≤ (T+2)*Real.log 2 ∧
    ((L-1:ℕ):ℝ)*Real.log 2 ≤ Real.log (Real.log m) ∧
    Real.log (Real.log m) ≤ (L+2)*Real.log 2 := by
  have ht : 2≤T := by have := Nat.log_le_self 2 T;omega
  have hm₀ : 0<m := by omega
  have hd₁ := Nat.pow_log_le_self 2 hd.ne'
  have hd₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  rw [← hT] at hd₁ hd₂
  have hT₁ := Nat.pow_log_le_self 2 (by omega : T≠0)
  have hT₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) T
  rw [← hL] at hT₁ hT₂
  have hm₁ : T*Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hd₁.trans hm)
  have hm₂ : Real.log m ≤ (T+2)*Real.log 2 := by
    have h : m≤2^(T+2) := by
      rw [show T+2=T.succ+1 by omega,pow_succ]
      omega
    have he := Real.log_le_log (by positivity : 0<(m:ℝ)) (by exact_mod_cast h : (m:ℝ)≤2^(T+2))
    simpa [Real.log_pow] using he
  obtain ⟨hc,hc'⟩ := log_two_range
  have hlo : (2:ℝ)^(L-1) ≤ Real.log m := by
    have h : 2^(L-1)*2 ≤ T := by rwa [← pow_succ,Nat.sub_add_cancel (by omega)]
    have h' : (2:ℝ)^(L-1)*2 ≤ T := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) T)
    linarith
  have hup : Real.log m ≤ (2:ℝ)^(L+2) := by
    have h : T+2≤2^(L+2) := by
      rw [show L+2=L.succ+1 by omega,pow_succ]
      omega
    have h' : (T:ℝ)+2 ≤ 2^(L+2) := by exact_mod_cast h
    exact hm₂.trans ((mul_le_of_le_one_right (by positivity) hc').trans h')
  refine ⟨hm₁,hm₂,?_,?_⟩
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  have he := Real.log_le_log ((by positivity : 0<(2:ℝ)^(L-1)).trans_le hlo) hup
  simpa [Real.log_pow] using he

lemma uniform_bound (hp : 1≤p) (hd : 2^(2^threshold p) ≤ d)
    (hm : d≤m) (hm' : m≤2*d) (hh : MeetsHadamard s d) (hs : s≤t d) :
    |(s:ℝ) * Real.log (Real.log m) / Real.log m - 2| ≤ 3/(p:ℝ) := by
  let T := Nat.log 2 d
  let L := Nat.log 2 T
  have hl : threshold p ≤ L := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) hd)
  have h₀ := budget_large hp
  have h₁ : budget p ≤ L := (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans hl
  have hd₀ : 0<d := (by positivity : 0<2^(2^threshold p)).trans_le hd
  have hT : T=Nat.log 2 d := rfl
  have hL : L=Nat.log 2 T := rfl
  have ht : 2≤T := by have := Nat.log_le_self 2 T;omega
  have hcl : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨f₁,f₂,f₃,f₄⟩ := log_fence hd₀ hT hL (by omega) hm hm'
  have hlm : 0<Real.log m := (by positivity : 0<(T:ℝ)*Real.log 2).trans_le f₁
  have hp₀ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  have hu : p*(L+2)*s ≤ (2*p+3)*T :=
    (Nat.mul_le_mul_left _ hs).trans (discrete_upper hd₀ hT hL hp hl)
  have hd' := discrete_lower hd₀ hT hL hp hl hh
  have hu' : (p:ℝ)*(L+2)*s ≤ (2*p+3)*T := by exact_mod_cast hu
  have hd'' : 2*(p:ℝ)*(T+2) ≤ (p:ℝ)*((L-1:ℕ):ℝ)*s+(T+2) := by exact_mod_cast hd'
  have hx : (p:ℝ)*s*Real.log (Real.log m) ≤ (2*p+3)*Real.log m := by
    calc
      _ ≤ (p:ℝ)*s*((L+2)*Real.log 2) := mul_le_mul_of_nonneg_left f₄ (by positivity)
      _ = (p:ℝ)*(L+2)*s*Real.log 2 := by ring
      _ ≤ (2*p+3)*T*Real.log 2 := mul_le_mul_of_nonneg_right hu' hcl.le
      _ = (2*p+3)*((T:ℝ)*Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left f₁ (by positivity)
  have hy : (2*(p:ℝ)-1)*Real.log m ≤ (p:ℝ)*s*Real.log (Real.log m) := by
    calc
      _ ≤ (2*(p:ℝ)-1)*((T+2)*Real.log 2) := mul_le_mul_of_nonneg_left f₂ (by linarith)
      _ = (2*(p:ℝ)-1)*(T+2)*Real.log 2 := by ring
      _ ≤ (p:ℝ)*((L-1:ℕ):ℝ)*s*Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hd'']) hcl.le
      _ = (p:ℝ)*s*(((L-1:ℕ):ℝ)*Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left f₃ (by positivity)
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [hx,hy,hlm]

open Filter
open scoped Topology

lemma uniform_limit {α : Type*} {F : Filter α} (D M S : α → ℕ)
    (hd : Tendsto D F atTop)
    (hg : ∀ x, 0<D x → D x≤M x ∧ M x≤2*D x ∧ MeetsHadamard (S x) (D x) ∧ S x≤t (D x)) :
    Tendsto (fun x => (S x:ℝ) * Real.log (Real.log (M x)) / Real.log (M x)) F (𝓝 2) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p,hp⟩ := exists_nat_gt (3/ε)
  have hp' : (0:ℝ)<p := (by positivity : (0:ℝ)<3/ε).trans hp
  have hp₀ : 0<p := by exact_mod_cast hp'
  have he : 3/(p:ℝ)<ε := by
    rw [div_lt_iff₀ hp']
    rw [div_lt_iff₀ hε] at hp
    rwa [mul_comm]
  refine (tendsto_atTop.mp hd (2^(2^threshold p))).mono ?_
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg x ((by positivity : 0<2^(2^threshold p)).trans_le hx)
  rw [Real.dist_eq]
  exact (uniform_bound hp₀ hx h₁ h₂ h₃ h₄).trans_lt he

end Growth

open Filter
open scoped Topology

/-- The least order for a prescribed nonnegative denominator has leading
constant two for all h, not only for powers or a subsequence. -/
theorem denominator_limit :
    Tendsto (fun d : ℕ => (t d:ℝ) * Real.log (Real.log d) / Real.log d) atTop (𝓝 2) := by
  refine Growth.uniform_limit id id t tendsto_id ?_
  intro d hd
  obtain ⟨hs,ht⟩ := t_spec hd
  exact ⟨le_rfl,by simp;omega,hcap_spec.mp (minor_theorem _ _ hs ht).le,le_rfl⟩

lemma firstMissing_nonzero {n : ℕ} (hn : 0<firstMissing n) : 0<n := by
  by_contra! he
  have he₀ : n=0 := by omega
  simp [he₀,firstMissing] at hn

/-- Sharp asymptotic along *any* family of even sizes N = 2*n, with d
the least positive integer not dividing n. The hypothesis is d → ∞;
n → ∞ on its own would not suffice. -/
theorem discrepancy_limit {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (n x)) F atTop) :
    Tendsto (fun x => (f (2*n x):ℝ) * Real.log (Real.log (firstMissing (n x))) /
      Real.log (firstMissing (n x))) F (𝓝 2) := by
  refine Growth.uniform_limit _ _ _ h ?_
  intro x hx
  have hn := firstMissing_nonzero hx
  exact ⟨le_rfl,by omega,discrepancy_hadamard hn,(discrepancy_sandwich hn).2⟩

/-- Equivalently one may normalize by the first integer not dividing
the edge size itself. -/
theorem discrepancy_limit_full {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (2*n x)) F atTop) :
    Tendsto (fun x => (f (2*n x):ℝ) * Real.log (Real.log (firstMissing (2*n x))) /
      Real.log (firstMissing (2*n x))) F (𝓝 2) := by
  have h' : Tendsto (fun x => firstMissing (n x)) F atTop := by
    rw [tendsto_atTop]
    intro b
    refine (tendsto_atTop.mp h (2*b+1)).mono ?_
    intro x hx
    have hn := firstMissing_nonzero (show 0<firstMissing (2*n x) by omega)
    have := (firstMissing_double (show 0<n x by omega)).2
    omega
  refine Growth.uniform_limit _ _ _ h' ?_
  intro x hx
  have hn := firstMissing_nonzero hx
  exact ⟨(firstMissing_double hn).1,(firstMissing_double hn).2,
    discrepancy_hadamard hn,(discrepancy_sandwich hn).2⟩

end BinaryDiscrepancy
