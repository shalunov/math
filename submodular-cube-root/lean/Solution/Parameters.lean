import Solution.Expansion

/-! ## Explicit sizes and the three rank obstructions -/
noncomputable section
open Finset Cube.Stat Real
namespace Cube.Labels

def lowRank (n D : ℕ) : ℕ := ⌈100*(D:ℝ)*log n⌉₊
def blockSize (n r : ℕ) : ℕ := ⌊((n:ℝ)*r^2/256)^((1:ℝ)/3)⌋₊
def obstruction (n D : ℕ) : ℝ := ((n:ℝ)/(2097152*D*log n))^((1:ℝ)/3)

variable {n D r d : ℕ}

lemma cubert {x : ℝ} (h : 0 ≤ x) : (x ^ ((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

lemma size_parameters (hD : 5 ≤ D) (hn : (100000*D)^2 ≤ n)
    (er : r = lowRank n D) :
    1 < n ∧ 1 ≤ log n ∧ 0 < r ∧ 256*r ≤ n ∧ (r:ℝ) ≤ 101*D*log n ∧
    ((n^D:ℕ):ℝ)*exp (-(r:ℝ)/4) ≤ 1/4 ∧ rounds (1/((n^D:ℕ):ℝ)) n := by
  have ns : 1000000 ≤ n := by
    have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_left 100000 hD) 2
    omega
  have ns' : (1000000:ℝ) ≤ n := by exact_mod_cast ns
  have np : (0:ℝ) < n := by linarith
  have hd : (5:ℝ) ≤ D := by exact_mod_cast hD
  have hdp : (0:ℝ) < D := by linarith
  have he : exp 1 ≤ 4 := by
    have h : exp (1/2) ≤ 2 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  have hl : 1 ≤ log n := by
    rw [← exp_le_exp,exp_log np]
    linarith
  have hx : 5 ≤ (D:ℝ)*log n := by nlinarith
  have ht : 50000*(D:ℝ)*log n ≤ n := by
    let t := (n:ℝ)^((1:ℝ)/2)
    have pt : 0 < t := by unfold t; positivity
    have eq : t^2 = n := by unfold t;rw [← rpow_mul_natCast np.le];norm_num
    have lo : 100000*(D:ℝ) ≤ t := by
      rw [← pow_le_pow_iff_left₀ (by positivity) pt.le (by decide : 2 ≠ 0),eq]
      exact_mod_cast hn
    have u : log n ≤ 2*t := by
      have j := log_le_rpow_div np.le (by norm_num : (0:ℝ) < 1/2)
      change log n ≤ t / (1/2) at j
      linarith
    linarith only [mul_le_mul_of_nonneg_right lo pt.le,
      mul_le_mul_of_nonneg_left u hdp.le,eq]
  have rg : 100*(D:ℝ)*log n ≤ r := er.symm ▸ Nat.le_ceil _
  have ru : (r:ℝ) ≤ 101*D*log n := by
    rw [er,lowRank]
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 100*D*log n by linarith)]
  have rp : (0:ℝ) < r := by linarith
  have nm : 0 < (n:ℝ)^D := by positivity
  refine ⟨by omega,hl,by exact_mod_cast rp,?_,ru,?_,?_⟩
  · exact_mod_cast (show 256*(r:ℝ) ≤ n by linarith)
  · push_cast
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,
      ← log_le_iff_le_exp (by positivity),log_mul nm.ne' (by norm_num),log_pow]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · unfold rounds
    push_cast
    rw [div_div_eq_mul_div,div_one, log_mul (by norm_num) nm.ne',log_pow]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]

lemma block_parameters (hr : 0 < r) (hn : 256*r ≤ n) (ed : d = blockSize n r) :
    r ≤ d ∧ d ≤ n ∧ 256*d^3 ≤ n*r^2 ∧ n*r^2 ≤ 2048*d^3 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : 256*(r:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  let t := ((n:ℝ)*r^2/256)^((1:ℝ)/3)
  have tp : 0 < t := by unfold t;positivity
  have et : t^3 = (n:ℝ)*r^2/256 := cubert (by positivity)
  have hd : (d:ℝ) ≤ t := by rw [ed];exact Nat.floor_le (by positivity)
  have rd : r ≤ d := by
    rw [ed]
    apply Nat.le_floor
    change (r:ℝ) ≤ t
    rw [← pow_le_pow_iff_left₀ hr'.le tp.le (by decide : 3 ≠ 0),et]
    linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (r:ℝ))]
  have dn : (d:ℝ) ≤ n := by
    apply hd.trans
    rw [← pow_le_pow_iff_left₀ tp.le np.le (by decide : 3 ≠ 0),et]
    have rr := pow_le_pow_left₀ hr'.le (show (r:ℝ) ≤ n by linarith) 2
    linarith [mul_le_mul_of_nonneg_left rr np.le,pow_pos np 3]
  have td : t ≤ 2*(d:ℝ) := by
    have dp : (1:ℝ) ≤ d := by exact_mod_cast hr.trans_le rd
    have tu : t < (d:ℝ)+1 := by rw [ed];exact Nat.lt_floor_add_one _
    linarith
  refine ⟨rd,by exact_mod_cast dn,?_,?_⟩
  · have h : 256*(d:ℝ)^3 ≤ n*(r:ℝ)^2 := by
      linarith [pow_le_pow_left₀ (by positivity) hd 3]
    exact_mod_cast h
  · have h : (n:ℝ)*r^2 ≤ 2048*(d:ℝ)^3 := by
      linarith [pow_le_pow_left₀ tp.le td 3]
    exact_mod_cast h

lemma ratio_bound (hl : 1 ≤ log n) (hr : 0 < r) (hd : 0 < D)
    (hu : (r:ℝ) ≤ 101*D*log n) (hb : n*r^2 ≤ 2048*d^3) :
    obstruction n D ≤ (d:ℝ)/(2*r) := by
  have pp : 0 < log n := by linarith
  have h : (n:ℝ)*r^2 ≤ 2048*(d:ℝ)^3 := by exact_mod_cast hb
  unfold obstruction
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),
    cubert (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have u : 8*(2048:ℝ)*r ≤ 2097152*D*log n := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  linarith only [mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ (d:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) r)]

lemma enough_space (hr : 0 < r) (hd : r ≤ d) (ht : 256*d^3 ≤ n*r^2) :
    ∃ L, 4*d ≤ r*L ∧ 12*(L+1)*d^2 ≤ n*r := by
  let L := 4*d/r+1
  have hl : r*(L+1) ≤ 6*d := by
    have he := Nat.div_add_mod (4*d) r
    unfold L
    rw [Nat.mul_add r, Nat.mul_add r]
    omega
  refine ⟨L,(Nat.lt_mul_div_succ _ hr).le,?_⟩
  apply le_of_mul_le_mul_left _ hr
  have hh := Nat.mul_le_mul_right (12*d^2) hl
  linarith [Nat.zero_le (d^3)]

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def rankValue (M : Matroid V) (S : Finset V) : ℝ := (M.eRk (S : Set V)).toNat

lemma rank_target (M : Matroid V) : Cube.Target (rankValue M) := by
  have ht (S : Set V) : M.eRk S ≠ ⊤ := (M.isRkFinite_set S).eRk_lt_top.ne
  constructor
  · simp [rankValue]
  · intro A B h
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (M.eRk_mono (coe_subset.mpr h)) (ht _))
  · intro A B
    have h := M.eRk_inter_add_eRk_union_le (A : Set V) (B : Set V)
    have e := ENat.toNat_le_toNat h (by simp only [ne_eq, ENat.add_eq_top]; exact not_or.mpr ⟨ht _,ht _⟩)
    rw [ENat.toNat_add (ht _) (ht _),ENat.toNat_add (ht _) (ht _),add_comm] at e
    simp only [rankValue,coe_union,coe_inter]
    exact_mod_cast e

/-- All three lower bounds at the same explicit scale. The law and the
    prediction rule in the sample bound can include arbitrary finite coins. -/
theorem matroid_lower (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (hv : Fintype.card V = n) (hi : Fintype.card I = n^D)
    (hD : 5 ≤ D) (hn : (100000*D)^2 ≤ n) :
    ∃ A : I → Finset V,
      (∃ M : Matroid V, M.E = Set.univ ∧ Cube.Target (rankValue M) ∧
         ¬ ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ ∀ S, rankValue M S ≤ coverage w S ∧
           coverage w S ≤ obstruction n D * rankValue M S) ∧
      (∀ (C : Type) [Fintype C] (decode : C → I → ℝ),
         (∀ M : Matroid V, M.E = Set.univ →
          ∃ c, ∀ i, correct (obstruction n D) (rankLabel A M i) (decode c i)) →
           2 ^ (n^D) ≤ Fintype.card C) ∧
      (∀ (m : ℕ), 4*m ≤ n^D → ∀ (Y : Type) [Fintype Y] (ν : Law Y)
            (z : Y → Fin m → I) (run : Y → (Fin m → ℕ) → I → ℝ),
         ∃ M : Matroid V, M.E = Set.univ ∧ 1/8 ≤ ν.mean (fun y =>
           bit (((n^D:ℕ):ℝ)/4 < errors (obstruction n D) (rankLabel A M)
             (run y (rankLabel A M ∘ z y))))) := by
  let r := lowRank n D
  let d := blockSize n r
  obtain ⟨hn1,hl,hr,hrn,hu,hm,ha⟩ := size_parameters hD hn (show r = _ from rfl)
  obtain ⟨hrd,hdn,hs,hb⟩ := block_parameters hr hrn (show d = _ from rfl)
  obtain ⟨L,hL,hS⟩ := enough_space hr hrd hs
  have hv0 : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hv0
  have hi0 : 0 < Fintype.card I := by rw [hi];exact pow_pos (by omega) D
  rw [← hi] at hm ha
  obtain ⟨A,he⟩ := exists_expansion (V := V) (I := I) hr
    (show d = r + (d-r) by omega) (by omega) hL (by rw [hv];exact hS) hm
  have bnd := ratio_bound hl hr (by omega : 0 < D) hu hb
  have hp : 0 < log n := by linarith
  have pos : 0 ≤ obstruction n D := by unfold obstruction;positivity
  have sep : obstruction n D * r < (d:ℝ) := by
    have hd : (0:ℝ) < d := by exact_mod_cast hr.trans_le hrd
    rw [le_div_iff₀ (by positivity)] at bnd
    linarith
  refine ⟨A,?_,?_,?_⟩
  · have many : Fintype.card V * n < Fintype.card I := by
      rw [hv,hi,← pow_two]
      exact Nat.pow_lt_pow_right hn1 (by omega)
    obtain ⟨M,eg,hno⟩ := coverage_lower he hi0 ha many
    refine ⟨M,eg,rank_target M,?_⟩
    rintro ⟨w,hw,hw'⟩
    apply hno
    refine ⟨w,hw,fun i => ⟨(hw' (A i)).1,?_⟩⟩
    exact (hw' (A i)).2.trans (mul_le_mul_of_nonneg_right bnd ((rank_target M).nn _))
  · intro C _ dec ok
    rw [← hi]
    exact sketch_lower he pos sep C dec ok
  · intro m hm' Y _ ν z run
    rw [← hi] at hm' ⊢
    exact sample_lower he pos sep hi0 hm' ν z run

end Cube.Labels

