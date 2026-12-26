module
public import IUGroupBase

/-!
# The size of an SI group with abelian Sylow subgroups

Transfer shows that the monolith centralizer is abelian. A cyclic coordinate
of this centralizer detects a monolith element. Its translates by the cosets
of the centralizer jointly detect every element of the centralizer.
-/

@[expose] public section

open scoped IsMulCommutative
universe u

namespace IU.Root.Ch17.JointGroups.Boundary

theorem SylowAbelian.of_injective {G H : Type*} [Group G] [Group H]
    (ha : SylowAbelian G) (f : H →* G) (hf : Function.Injective f) :
    SylowAbelian H := by
  intro p hp P x y
  obtain ⟨Q, hQ⟩ := (P.isPGroup'.map f).exists_le_sylow
  have h (z : P) : f z ∈ Q := hQ ⟨z, z.property, rfl⟩
  apply Subtype.ext
  apply hf
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact congrArg Subtype.val (ha p Q ⟨f x, h x⟩ ⟨f y, h y⟩)

/-- Transfer to an abelian Sylow subgroup kills the derived subgroup, while
on a central element it acts by raising to the Sylow index. -/
theorem SylowAbelian.eq_one_of_mem_center_commutator {G : Type*} [Group G] [Finite G]
    (ha : SylowAbelian G) {x : G} (hz : x ∈ Subgroup.center G)
    (hd : x ∈ commutator G) : x = 1 := by
  by_contra hx
  let p := (orderOf x).minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime (mt orderOf_eq_one_iff.mp hx)⟩
  let P : Sylow p G := default
  have : IsMulCommutative P := IsMulCommutative.of_comm (ha p P)
  let f : P.toSubgroup →* P := MonoidHom.id P
  have hkill : MonoidHom.transfer f x = 1 :=
    Abelianization.commutator_subset_ker (MonoidHom.transfer f) hd
  have key (k : ℕ) (g : G) (_ : g⁻¹ * x ^ k * g ∈ P) : g⁻¹ * x ^ k * g = x ^ k := by
    rw [Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hz k) g⁻¹,
      inv_mul_cancel_right]
  rw [MonoidHom.transfer_eq_pow f x key] at hkill
  have hpow : x ^ P.index = 1 := congrArg Subtype.val hkill
  exact P.not_dvd_index ((orderOf x).minFac_dvd.trans (orderOf_dvd_of_pow_eq_one hpow))

/-- If the derived subgroup of the centralizer were nontrivial, it would
contain the monolith. This contradicts the transfer lemma in the centralizer. -/
theorem GroupSI.centralizer_monolith_abelian {G : Type*} [Group G] [Finite G]
    (hs : GroupSI G) (ha : SylowAbelian G) :
    IsMulCommutative (Subgroup.centralizer (↑(monolith G) : Set G)) := by
  let C := Subgroup.centralizer (↑(monolith G) : Set G)
  apply (commutator_eq_bot_iff C).mp
  suffices h : ⁅C, C⁆ = ⊥ by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_subtype_commutator, Subgroup.map_bot, h]
  by_contra hne
  have hle := monolith_le ⁅C, C⁆ inferInstance hne
  have hM := hs.monolith_ne_bot
  obtain ⟨m, hm, hmem⟩ := hs
  have hmM := hmem (monolith G) inferInstance hM
  have hmD := hle hmM
  rw [← Subgroup.map_subtype_commutator] at hmD
  obtain ⟨x, hx, rfl⟩ := hmD
  have hz : x ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp y.property _ hmM).symm
  have hC := ha.of_injective C.subtype C.subtype_injective
  exact hm (congrArg Subtype.val (hC.eq_one_of_mem_center_commutator hz hx))

/-- A cyclic quotient of order at most the common exponent detects any
specified nonidentity element of a finite abelian group. -/
private theorem small_coordinate {C : Type*} [CommGroup C] [Finite C]
    {e : ℕ} (he : 0 < e) (hexp : ∀ x : C, x ^ e = 1) {x : C} (hx : x ≠ 1) :
    ∃ (m : ℕ) (_ : NeZero m) (f : C →* Multiplicative (ZMod m)),
      f x ≠ 1 ∧ Nat.card (Multiplicative (ZMod m)) ≤ e := by
  obtain ⟨ι, _, n, hn, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite C
  have hnz : ∃ i, φ x i ≠ 1 := by
    by_contra! h
    apply hx
    apply φ.injective
    rw [map_one]
    exact funext h
  obtain ⟨i, hi⟩ := hnz
  let f := (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (n j))) i).comp φ.toMonoidHom
  have hsurj : Function.Surjective f :=
    (Function.surjective_eval i).comp φ.surjective
  refine ⟨n i, ⟨(lt_trans Nat.zero_lt_one (hn i)).ne'⟩, f, hi, ?_⟩
  apply Nat.le_of_dvd he
  rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro z
  obtain ⟨y, rfl⟩ := hsurj z
  rw [← map_pow, hexp, map_one]

/-- The conjugates of a coordinate detecting an SI witness have trivial
common kernel. Conjugation on the abelian subgroup factors through the
quotient, so at most one coordinate is needed per coset. -/
private theorem card_normal_abelian_le {G : Type*} [Group G] [Finite G]
    (hs : GroupSI G) (C : Subgroup G) [C.Normal] [IsMulCommutative C]
    {e : ℕ} (he : 0 < e) (hexp : ∀ x : G, x ^ e = 1) :
    Nat.card C ≤ e ^ C.index := by
  by_cases hC : C = ⊥
  · rw [hC, Subgroup.card_bot]
    exact Nat.one_le_pow _ _ he
  obtain ⟨m, hm, hmem⟩ := hs
  let z : C := ⟨m, hmem C inferInstance hC⟩
  have hz : z ≠ 1 := fun h => hm (congrArg Subtype.val h)
  have hc (x : C) : x ^ e = 1 := Subtype.ext (hexp x)
  obtain ⟨k, hk, f, hf, hcard⟩ := small_coordinate he hc hz
  let K := f.ker.map C.subtype
  have hcore : K.normalCore = ⊥ := by
    by_contra h
    obtain ⟨y, hy, heq⟩ := K.normalCore_le (hmem K.normalCore inferInstance h)
    have hyz : y = z := Subtype.ext heq
    exact hf (hyz ▸ MonoidHom.mem_ker.mp hy)
  have htriv : C ≤ (MulAut.conjNormal : G →* MulAut C).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro y
    rw [show MulAut.conjNormal x = MulAut.conj (⟨x, hx⟩ : C) from
          MulAut.conjNormal_val (h := (⟨x, hx⟩ : C)),
      MulAut.conj_apply, mul_comm _ y, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift C MulAut.conjNormal htriv
  let Φ (x : C) (q : G ⧸ C) := f (ρ q x)
  have hinj : Function.Injective Φ := by
    intro x y h
    have hmemK : (↑(x * y⁻¹) : G) ∈ K.normalCore := by
      intro g
      refine ⟨MulAut.conjNormal g (x * y⁻¹), MonoidHom.mem_ker.mpr ?_, rfl⟩
      rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one]
      exact congrFun h (g : G ⧸ C)
    rw [hcore, Subgroup.mem_bot] at hmemK
    exact eq_of_mul_inv_eq_one (Subtype.ext hmemK)
  calc
    Nat.card C ≤ Nat.card ((G ⧸ C) → Multiplicative (ZMod k)) :=
      Nat.card_le_card_of_injective Φ hinj
    _ ≤ e ^ C.index := by
      rw [Nat.card_fun, Subgroup.index_eq_card]
      exact Nat.pow_le_pow_left hcard _

/-- A bound for the size of a finite SI group in terms of a positive
common exponent and a bound on the index of the monolith centralizer. -/
theorem card_le_of_index {G : Type u} [Group G] [Finite G] (hs : GroupSI G)
    (ha : SylowAbelian G) {e n : ℕ} (he : 0 < e) (hexp : ∀ x : G, x ^ e = 1)
    (hi : (Subgroup.centralizer (↑(monolith G) : Set G)).index ≤ n) :
    Nat.card G ≤ n * e ^ n := by
  let C := Subgroup.centralizer (↑(monolith G) : Set G)
  have : IsMulCommutative C := hs.centralizer_monolith_abelian ha
  rw [← C.index_mul_card]
  exact Nat.mul_le_mul hi ((card_normal_abelian_le hs C he hexp).trans
    (Nat.pow_le_pow_right he hi))

end IU.Root.Ch17.JointGroups.Boundary
