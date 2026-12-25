module
public import IU156RingTests
public import JointGroupsEmbedSmallDivisibleExact
public import JointGroupsCircleTorsionExact

/-! Theorem 15.6.1, lines 869–872, 890–894 and 914–916. -/
@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral
noncomputable section

variable {A : Type u} [NonUnitalRing A] {E : Set (RingWord × RingWord)}
variable {c : Cardinal.{u}}

/-- Given an injection of the square layer in the divisible group, take its
values in D_Λ[m]. For m = 0 this imposes no restriction. -/
theorem embed_square (hA : RingModels E A) (h3 : ∀ x y z : A, x * y * z = 0)
    (hsize : Cardinal.mk A ≤ c) :
    ∃ s : squareLayer A →+ killedBy (SmallDivisible c) (modulus E), Function.Injective s := by
  obtain ⟨e,he⟩ := embeds_small_divisible (squareLayer A)
    ((Cardinal.mk_subtype_le _).trans hsize)
  have hk (x : squareLayer A) : e x ∈ killedBy (SmallDivisible c) (modulus E) := by
    rw [mem_killedBy, ← natCast_zsmul, ← map_zsmul, (modulus_layers hA h3).1, map_zero]
  exact ⟨e.codRestrict _ hk, fun _ _ h => he (congrArg Subtype.val h)⟩

abbrev V (A : Type u) [NonUnitalRing A] := A ⧸ squareLayer A
abbrev π (A : Type u) [NonUnitalRing A] := QuotientAddGroup.mk' (squareLayer A)

theorem π_surjective (A : Type u) [NonUnitalRing A] : Function.Surjective (π A) :=
  QuotientAddGroup.mk'_surjective _

theorem V_card (hsize : Cardinal.mk A ≤ c) : Cardinal.mk (V A) ≤ c :=
  (Cardinal.mk_le_of_surjective (π_surjective A)).trans hsize

/-- Factoring multiplication through V = A/C in both variables. -/
theorem quotient_pairing {D : Type u} [AddCommGroup D]
    (h3 : ∀ x y z : A, x * y * z = 0) (s : squareLayer A →+ D) :
    ∃ B : V A →+ V A →+ D, ∀ x y, B (π A x) (π A y) = s ⟨x * y, product_mem x y⟩ := by
  let g (x : A) := (AddMonoidHom.mulLeft x).codRestrict (squareLayer A) (product_mem x)
  have hk (x : A) : squareLayer A ≤ (s.comp (g x)).ker := by
    intro y hy
    have hz : g x y = 0 := Subtype.ext (annihilation h3 hy x).2
    exact AddMonoidHom.mem_ker.mpr (by rw [AddMonoidHom.comp_apply,hz,map_zero])
  let r (x : A) := QuotientAddGroup.lift (squareLayer A) (s.comp (g x)) (hk x)
  have hr (x y : A) : r x (π A y) = s ⟨x*y, product_mem x y⟩ := rfl
  let l : A →+ V A →+ D :=
    { toFun := r
      map_zero' := by
        apply AddMonoidHom.ext
        intro y
        obtain ⟨y,rfl⟩ := π_surjective A y
        rw [hr, AddMonoidHom.zero_apply, show (⟨0 * y, product_mem 0 y⟩ : squareLayer A) = 0
          from Subtype.ext (zero_mul y), map_zero]
      map_add' := by
        intro x x'
        apply AddMonoidHom.ext
        intro y
        obtain ⟨y,rfl⟩ := π_surjective A y
        rw [AddMonoidHom.add_apply, hr, hr, hr, ← map_add]
        exact congrArg s (Subtype.ext (add_mul x x' y)) }
  have hl : squareLayer A ≤ l.ker := by
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro y
    obtain ⟨y,rfl⟩ := π_surjective A y
    change r x (π A y) = 0
    rw [hr, show (⟨x * y, product_mem x y⟩ : squareLayer A) = 0
      from Subtype.ext (annihilation h3 hx y).1, map_zero]
  exact ⟨QuotientAddGroup.lift _ l hl,fun _ _ => rfl⟩

theorem unary_zero (hm : modulus E = 0) {p : ℤ × ℤ} (hp : p ∈ unary E) : p.1 = 0 := by
  have h := modulus_dvd hp
  rwa [hm, Nat.cast_zero, zero_dvd_iff] at h

/-- In the m = 0 case extend s by divisibility. Together with the quotient
map this is injective, and the transported products lie in the D coordinate. -/
theorem zero_normalization (hm : modulus E = 0) (hA : RingModels E A)
    (h3 : ∀ x y z : A, x * y * z = 0) (hsize : Cardinal.mk A ≤ c) :
    ∃ (g : A →+ SmallDivisible c) (B : V A →+ V A →+ SmallDivisible c),
      Function.Injective ((π A).prod g) ∧
      (∀ x y : A, π A (x * y) = 0 ∧ B (π A x) (π A y) = g (x * y)) ∧
      (∀ p ∈ pairs E, ∀ x y, p.1 • B x y + p.2 • B y x = 0) ∧
      (∀ p ∈ unary E, ∀ x, p.2 • B x x = 0) := by
  obtain ⟨s,hs⟩ := embeds_small_divisible (squareLayer A) ((Cardinal.mk_subtype_le _).trans hsize)
  obtain ⟨g,hg⟩ := divisible_extend_subgroup (squareLayer A) s
  obtain ⟨B,hB⟩ := quotient_pairing h3 s
  have ht (x y : A) : B (π A x) (π A y) = g (x * y) :=
    (hB x y).trans (hg ⟨x*y,product_mem x y⟩).symm
  obtain ⟨hu,hp⟩ := (integral_tests h3).mp hA
  refine ⟨g,B,?_,fun x y => ⟨(QuotientAddGroup.eq_zero_iff _).mpr (product_mem x y), ht x y⟩,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hz : π A x = 0 := congrArg Prod.fst hx
    have hx' : g x = 0 := congrArg Prod.snd hx
    let t : squareLayer A := ⟨x,(QuotientAddGroup.eq_zero_iff _).mp hz⟩
    have h : t = 0 := hs ((hg t).symm.trans (hx'.trans (map_zero s).symm))
    exact congrArg Subtype.val h
  · intro p h x y
    obtain ⟨x,rfl⟩ := π_surjective A x
    obtain ⟨y,rfl⟩ := π_surjective A y
    rw [ht,ht,← map_zsmul,← map_zsmul,← map_add,hp p h,map_zero]
  · intro p h x
    obtain ⟨x,rfl⟩ := π_surjective A x
    rw [ht,← map_zsmul,← hu p h,unary_zero hm h,zero_smul,map_zero]

#print axioms embed_square
#print axioms quotient_pairing
#print axioms zero_normalization
end
end IU.Root.Ch17.JointGroups.Boundary.Integral
