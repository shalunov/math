import IU1077ShortDisplacement
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

/-- Conjugate powers of the chosen periods cannot identify two
different labels in an integral relator basis. -/
theorem separated (hr : Injective (read P.relator))
    {k l : ℕ} {A B : Word} (ha : A ∈ periods (P.q k) (k+1))
    (hb : B ∈ periods (P.q l) (l+1)) (m : ℤ)
    (hc : IsConj (value P.limitMap A) (value P.limitMap B ^ m)) :
    A = B ∧ (P.p.val:ℤ) ∣ 1-m := by
  obtain ⟨w,hw⟩ := P.conjugate_coordinates ha hb m hc
  obtain ⟨he,hd⟩ := P.coordinate_constraint hr hw
  exact ⟨congrArg (fun j : P.Label => j.val.1) he,hd⟩

theorem survives (hr : Injective (read P.relator))
    {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1)) :
    value P.limitMap A ≠ 1 := by
  intro h
  have hd := (P.separated hr ha ha 0 (by rw [h,zpow_zero])).2
  rw [sub_zero] at hd
  exact P.p.property.not_dvd_one (Int.natCast_dvd.mp hd)

theorem infinite_of_independent (hd : 2 ≤ P.d) (hg : 0 < P.gaps)
    (hp : P.gaps < P.p.val) (hr : Injective (read P.relator)) :
    Infinite P.GroupAtInfinity := by
  rcases P.collapse_or_infinite hd hg hp with hs|hi
  · obtain ⟨A,ha,_⟩ := P.rank_one 0
    exact (P.survives hr ha (hs.elim _ _)).elim
  exact hi

theorem generator_independent (hr : Injective (read P.relator))
    {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1)) (hk : 0 < k) (i : Fin 2) :
    P.limitMap (FreeGroup.of i) ∉ zpowers (value P.limitMap A) := by
  intro h
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp h
  let j : Fin 2 := if i = 0 then 1 else 0
  have hj : i ≠ j := by unfold j; split <;> omega
  obtain ⟨B,hb,hz⟩ := P.rank_one j
  have hl := hb.1.1
  obtain ⟨⟨l,s⟩,rfl⟩ := List.length_eq_one_iff.mp hl
  have hli : l = i := by
    by_contra hn
    have hjl : l = j := by omega
    subst l
    have he : wt j [(j,s)] = 0 := by rw [wt,hz,toAdd_one]
    rw [wt_cons,wt_nil,ite_eq_left rfl] at he
    cases s <;> simp at he
  subst l
  have hs : ∃ n : ℤ, value P.limitMap [(i,s)] = value P.limitMap A ^ n := by
    cases s
    · refine ⟨-m,?_⟩
      rw [zpow_neg,hm,← map_inv]
      rfl
    exact ⟨m,hm.symm⟩
  obtain ⟨n,hn⟩ := hs
  have he := (P.separated hr hb ha n (by rw [hn])).1
  rw [he,ha.1.1] at hl
  omega

/-- If an earlier intersection does occur, its exponent must be a
multiple of p. Such a power is invisible in the direct limit. -/
theorem crossing_multiple (hd : 2 ≤ P.d) (hg : 0 < P.gaps)
    (hp : P.gaps < P.p.val) (hr : Injective (read P.relator))
    {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1))
    (i : Fin 2) (hc : P.crossing k A i) :
    ∃ m : ℤ, (P.p.val:ℤ) ∣ m ∧ value (P.q k) A ^ m ≠ 1 ∧
      (P.q k (FreeGroup.of i))⁻¹ * value (P.q k) A ^ m * P.q k (FreeGroup.of i) ∈
        zpowers (value (P.q k) A) := by
  have := P.infinite_of_independent hd hg hp hr
  have hk : 0 < k := by
    by_contra! hz
    have he : k = 0 := by omega
    subst k
    exact P.no_initial_cross ha.1.1 i hc
  obtain ⟨_,z,hz,hn,hx⟩ := hc
  obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hz
  refine ⟨m,?_,hn,hx⟩
  have he : value P.limitMap A ^ m = 1 := by
    by_contra he
    have hw : value P.limitMap [(i,false)] = (P.limitMap (FreeGroup.of i))⁻¹ :=
      map_inv P.limitMap (FreeGroup.of i)
    have hlen : [(i,false)].length ≤ P.d*A.length := by
      have := Nat.mul_le_mul_right A.length hd
      have h := ha.1.1
      simp only [List.length_cons,List.length_nil]
      omega
    have hnot : value P.limitMap [(i,false)] ∉ zpowers (value P.limitMap A) := by
      rw [hw,inv_mem_iff]
      exact P.generator_independent hr ha hk i
    apply P.short_displaces ha hlen hnot (zpow_mem (mem_zpowers _) m) he
    obtain ⟨n,hh⟩ := mem_zpowers_iff.mp hx
    have h := congrArg (P.send k) hh
    rw [map_zpow,map_mul,map_mul,map_inv,map_zpow,value_factor,factor] at h
    rw [hw,inv_inv]
    exact mem_zpowers_iff.mpr ⟨n,h⟩
  have horder := P.cyclic_size (P.survives hr ha)
  rw [Nat.card_zpowers] at horder
  rw [← horder]
  exact orderOf_dvd_iff_zpow_eq_one.mpr he

end
end IU1077.Graded.Parameters
