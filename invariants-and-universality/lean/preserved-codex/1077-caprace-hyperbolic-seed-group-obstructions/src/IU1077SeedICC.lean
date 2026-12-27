import IU1077SeedStrip
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

open Set

theorem commute_pow_of_finite {z : Seed} (h : (range (conjBy z)).Finite) (a : Seed) :
    ∃ i : ℕ, 0 < i ∧ Commute (a^i) z := by
  have := h.to_subtype
  let u : ℕ → range (conjBy z) := fun i => ⟨_,mem_range_self (a^i)⟩
  obtain ⟨m,n,k,e⟩ := Finite.exists_ne_map_eq_of_infinite u
  have aux {i j} (l : i < j) (he : u i = u j) :
      ∃ r : ℕ, 0 < r ∧ Commute (a^r) z := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨r,by omega,?_⟩
    have t : a^i*z*(a^i)⁻¹ = a^j*z*(a^j)⁻¹ := congrArg Subtype.val he
    rw [hr,pow_add,mul_inv_rev,← mul_assoc] at t
    have v := mul_right_cancel t
    rw [mul_assoc (a^i) (a^r),mul_assoc (a^i)] at v
    exact (mul_inv_eq_iff_eq_mul.mp (mul_left_cancel v).symm)
  rcases lt_or_gt_of_ne k with lt|gt
  · exact aux lt e
  exact aux gt e.symm

theorem long_power {z : Seed} (h : z ≠ 1) (R : ℕ) : ∃ i : ℕ, R ≤ d 1 (z^i) := by
  by_contra! hn
  have := (seedWords.ball_finite R).to_subtype
  let pow : ℕ → seedWords.ball R := fun i => ⟨z^i,by
    have t := seedWords.d_le.mp (hn i).le
    simpa only [inv_one,one_mul] using t⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite pow
  have eq' : z^i = z^j := congrArg Subtype.val eq
  have aux {a b : ℕ} (k : a < b) (e : z^a = z^b) : False := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le k.le
    rw [hl,pow_add] at e
    exact h (no_torsion z (isOfFinOrder_iff_pow_eq_one.mpr ⟨l,by omega,
      mul_left_cancel (e.symm.trans (mul_one _).symm)⟩))
  exact (lt_or_gt_of_ne ne).elim (fun k => aux k eq') (fun k => aux k eq'.symm)

theorem grid_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    Injective (fun v : ℕ × ℕ => (seedStep false ^ i)^v.1 * (seedStep true ^ j)^v.2) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ h
  dsimp only at h
  simp only [← pow_mul] at h
  have t := congrArg (fun x : Seed => x.val) h
  simp only [coe_mul,step_pow] at t
  have he := free_words (show value (List.replicate (Seed.index*(j*b)) true ++
      List.replicate (Seed.index*(i*a)) false) = value (List.replicate (Seed.index*(j*e)) true ++
      List.replicate (Seed.index*(i*c)) false) by rw [replicate,replicate,Straight.powers,Straight.powers]; exact t)
  have h₁ := congrArg (List.count false) he
  have h₂ := congrArg (List.count true) he
  simp [List.count_replicate] at h₁ h₂
  have := index_pos
  exact Prod.ext (show a = c from by omega) (show b = e from by omega)

theorem word_pow (g : Seed) (n : ℕ) : d 1 (g^n) ≤ n*d 1 g := by
  induction n with
  | zero => rw [pow_zero,d0,zero_mul]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    have e : d (g^n) (g^n*g) = d 1 g := by
      simpa only [mul_one] using seedWords.d_left (g^n) 1 g
    exact (dt _ _ _).trans (Nat.add_le_add ih e.le)

theorem seed_icc : icc Seed := by
  intro z hz hf
  obtain ⟨i,hi,hu⟩ := commute_pow_of_finite hf (seedStep false)
  obtain ⟨j,hj,hv⟩ := commute_pow_of_finite hf (seedStep true)
  let u := seedStep false ^ i
  let v := seedStep true ^ j
  obtain ⟨δ,hh⟩ := seed_hyperbolic
  let c := Nat.card (seedWords.ball (6*δ))
  let A := d 1 u + d 1 v
  let n := 2*A*c+c+1
  let R := n*A
  obtain ⟨k,hk⟩ := long_power hz (4*R+4*δ+2)
  let b := fun w : Fin n × Fin n => u^w.1.val * v^w.2.val
  have inj : Injective b := by
    intro a t h
    have e := grid_inj i j hi hj (a₁ := (a.1.val,a.2.val)) (a₂ := (t.1.val,t.2.val)) h
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have comm (w) : Commute (b w) (z^k) :=
    ((hu.pow_left w.1.val).mul_left (hv.pow_left w.2.val)).pow_right k
  have h (w : Fin n × Fin n) : d 1 (b w) ≤ R := by
    have e : d (u^w.1.val) (b w) = d 1 (v^w.2.val) := by
      simpa only [mul_one] using seedWords.d_left (u^w.1.val) 1 (v^w.2.val)
    unfold R A
    rw [Nat.mul_add]
    apply (dt 1 (u^w.1.val) (b w)).trans
    rw [e]
    exact Nat.add_le_add ((word_pow ..).trans (Nat.mul_le_mul_right _ w.1.isLt.le))
      ((word_pow ..).trans (Nat.mul_le_mul_right _ w.2.isLt.le))
  have he := strip_card hh hk b inj comm h
  rw [Nat.card_prod,Nat.card_fin] at he
  change n*n ≤ (2*(n*A)+1)*c at he
  have eq : n*n = (2*(n*A)+1)*c + (n-1)*c + n := by
    have g : (n-1)*c+c = n*c := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ n by unfold n; omega)]
    calc
      _ = n*(2*A*c+c+1) := rfl
      _ = n*(2*A*c)+((n-1)*c+c)+n := by rw [g]; ring
      _ = _ := by ring
  have : 0 < n := Nat.succ_pos _
  omega

end
end IU1077.Cap.Development.Radial
