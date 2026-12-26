import IU1077Normalizer

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup

abbrev F₂ := FreeGroup (Fin 2)

def rootPerm (n : ℕ) (a : F₂) : Equiv.Perm (ZMod n × F₂) where
  toFun p := (p.1 + 1, if p.1 + 1 = 0 then a * p.2 else p.2)
  invFun p := (p.1 - 1, if p.1 = 0 then a⁻¹ * p.2 else p.2)
  left_inv := by
    rintro ⟨i,x⟩
    by_cases h : i + 1 = 0 <;> simp [h]
    exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv := by
    rintro ⟨i,x⟩
    by_cases h : i = 0 <;> simp [h]

theorem root_iter (n : ℕ) (hn : 0 < n) (a x : F₂) :
    (rootPerm n a ^ n) (0,x) = (0,a*x) := by
  have prestep (k : ℕ) (hk : k < n) :
      (rootPerm n a ^ k) (0,x) = ((k : ZMod n),x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : (k : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
      rw [pow_succ',Equiv.Perm.mul_apply,ih (Nat.lt_of_succ_lt hk)]
      simp [rootPerm,h]
  have endstep : ((n-1 : ℕ) : ZMod n) + 1 = 0 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel hn, ZMod.natCast_eq_zero_iff]
  have hpow : rootPerm n a ^ n = rootPerm n a ^ ((n-1) + 1) :=
    congrArg (fun k : ℕ => rootPerm n a ^ k) (Nat.sub_add_cancel hn).symm
  rw [hpow,pow_succ', Equiv.Perm.mul_apply,prestep (n-1) (Nat.sub_lt hn Nat.one_pos)]
  simp [rootPerm,endstep]

def powers (n : ℕ) : F₂ →* F₂ := FreeGroup.lift (fun i => FreeGroup.of i ^ n)

/-- Simultaneous positive powers of the two free generators freely generate.
Track the action of permutation roots on the phase-zero copy of the free group. -/
theorem powers_injective (n : ℕ) (hn : 0 < n) : Injective (powers n) := by
  let φ : F₂ →* Equiv.Perm (ZMod n × F₂) :=
    FreeGroup.lift (fun i => rootPerm n (FreeGroup.of i))
  have h (w : F₂) (x : F₂) : φ (powers n w) (0,x) = (0,w*x) := by
    induction w using FreeGroup.induction_on generalizing x with
    | one => simp
    | of i =>
      unfold φ powers
      rw [FreeGroup.lift_apply_of,map_pow,FreeGroup.lift_apply_of]
      exact root_iter n hn _ _
    | inv_of i ih =>
      rw [map_inv,map_inv]
      apply (φ (powers n (FreeGroup.of i))).injective
      rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,ih,mul_inv_cancel_left]
    | mul a b ha hb => rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]
  intro x y he
  have hh := h x 1
  rw [he,h y,mul_one,mul_one] at hh
  exact (congrArg Prod.snd hh).symm

variable {J D : Type} [Group J] [Group D] [Infinite J] [IsSimpleGroup J]
  [Infinite D] [IsSimpleGroup D]

theorem qf_torsion (hj : QuasiFinite J) (j : J) : ∃ n : ℕ, 0 < n ∧ j ^ n = 1 := by
  have hp : zpowers j ≠ ⊤ := by
    intro h
    have hc (x : J) : ∃ k : ℤ, j ^ k = x := mem_zpowers_iff.mp
      (show x ∈ zpowers j by rw [h]; trivial)
    have he : center J = ⊤ := by
      apply (center J).eq_top_iff'.mpr
      intro x
      apply mem_center_iff.mpr
      intro y
      obtain ⟨a,rfl⟩ := hc x
      obtain ⟨b,rfl⟩ := hc y
      rw [← zpow_add,← zpow_add,add_comm]
    exact bot_ne_top ((simple_center J).symm.trans he)
  have := hj _ hp
  let := Fintype.ofFinite (zpowers j)
  refine ⟨Fintype.card (zpowers j),Fintype.card_pos,?_⟩
  exact congrArg (Subtype.val : zpowers j → J) (pow_card_eq_one (x := ⟨j,mem_zpowers j⟩))

theorem quotient_torsion (hj : QuasiFinite J) (hd : QuasiFinite D)
    {F : Subgroup (J × D)} (q : Q F) : ∃ n : ℕ, 0 < n ∧ q ^ n = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (F.subgroupOf (NQ F)) q
  obtain ⟨m,hm,he⟩ := qf_torsion hj x.val.1
  obtain ⟨n,hn,hf⟩ := qf_torsion hd x.val.2
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  have hx : x ^ (m*n) = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 ^ (m*n) = 1
      rw [pow_mul,he,one_pow]
    change x.val.2 ^ (m*n) = 1
    rw [Nat.mul_comm,pow_mul,hf,one_pow]
  rw [← map_pow,hx,map_one]

theorem free_in_kernel (hj : QuasiFinite J) (hd : QuasiFinite D)
    {F : Subgroup (J × D)} (ρ : Probe D →* Q F) :
    ∃ e : F₂ →* Probe D, Injective e ∧ (∀ w, (e w).1 = 1) ∧ ∀ w, e w ∈ ρ.ker := by
  let i := MonoidHom.inr D F₂
  obtain ⟨m,hm,he⟩ := quotient_torsion hj hd (ρ (i (FreeGroup.of 0)))
  obtain ⟨n,hn,hf⟩ := quotient_torsion hj hd (ρ (i (FreeGroup.of 1)))
  let e := i.comp (powers (m*n))
  have hz : ρ.comp e = 1 := by
    apply FreeGroup.ext_hom
    intro a
    change ρ (i (FreeGroup.lift (fun b : Fin 2 => FreeGroup.of b ^ (m*n)) (FreeGroup.of a))) = 1
    rw [FreeGroup.lift_apply_of,map_pow,map_pow]
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl|rfl
    · rw [pow_mul,he,one_pow]
    rw [Nat.mul_comm,pow_mul,hf,one_pow]
  exact ⟨e,fun _ _ h => powers_injective _ (Nat.mul_pos hm hn) (congrArg Prod.snd h),fun _ => rfl,
    fun w => MonoidHom.mem_ker.mpr (DFunLike.congr_fun hz w)⟩

end
end IU1077
