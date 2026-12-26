import IUActualGroundForcing

/-!
# Elementary operations in a transitive membership structure

The four clauses of `BaseFragment` give a finite list of formulas interpreted
over `(M, ∈)`. Every quantifier is explicitly relativized, and the only
nonlogical symbol of the formulas is membership. In particular Power Set
produces exactly the subsets that belong to the model.
-/

namespace IUActualGroundForcing

universe u

open ZFSet

namespace BaseFormula

def Unordered (M x y z : ZFSet.{u}) : Prop :=
  x ∈ z ∧ y ∈ z ∧ ∀ w ∈ M, w ∈ z → w = x ∨ w = y

def Ordered (M x y z : ZFSet.{u}) : Prop :=
  ∃ s ∈ M, ∃ t ∈ M, Unordered M x x s ∧ Unordered M x y t ∧ Unordered M s t z

def InProduct (M x y z : ZFSet.{u}) : Prop :=
  ∃ a ∈ M, a ∈ x ∧ ∃ b ∈ M, b ∈ y ∧ Ordered M a b z

end BaseFormula

open BaseFormula

structure BaseFragment (M : ZFSet.{u}) : Prop where
  pairing : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, Unordered M x y z
  unions : ∀ x ∈ M, ∃ y ∈ M, ∀ w ∈ M, w ∈ y ↔ ∃ t ∈ M, t ∈ x ∧ w ∈ t
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ w ∈ M, w ∈ y ↔ ∀ t ∈ M, t ∈ w → t ∈ x
  productSep : ∀ x ∈ M, ∀ y ∈ M, ∀ s ∈ M, ∃ t ∈ M, ∀ w ∈ M,
    w ∈ t ↔ w ∈ s ∧ InProduct M x y w

variable {M : ZFSet.{u}} (P : InternalForcing M)

namespace BaseFormula

include P

theorem unordered_iff {x y z : ZFSet.{u}} (hz : z ∈ M) :
    Unordered M x y z ↔ z = ({x, y} : ZFSet) := by
  constructor
  · rintro ⟨hx, hy, h⟩
    refine ZFSet.ext fun w => ⟨fun hw => mem_pair.mpr (h w (P.down hz hw) hw), ?_⟩
    intro hw
    rcases mem_pair.mp hw with rfl | rfl
    · exact hx
    · exact hy
  · rintro rfl
    exact ⟨mem_pair.mpr (.inl rfl), mem_pair.mpr (.inr rfl), fun _ _ => mem_pair.mp⟩

/-- Exact interpretation of the Kuratowski pair term. Its auxiliary
unordered pairs already lie in the model by transitivity of `M`. -/
theorem ordered_iff {x y z : ZFSet.{u}} (hz : z ∈ M) :
    Ordered M x y z ↔ z = pair x y := by
  constructor
  · rintro ⟨s, hs, t, ht, hxx, hxy, hst⟩
    rw [(unordered_iff P hz).mp hst, (unordered_iff P hs).mp hxx,
      (unordered_iff P ht).mp hxy, pair_eq_singleton]
    rfl
  · rintro rfl
    have hs : ({x} : ZFSet) ∈ M := P.down hz (mem_insert _ _)
    have ht : ({x, y} : ZFSet) ∈ M := P.down hz (mem_pair.mpr (.inr rfl))
    exact ⟨_, hs, _, ht, (unordered_iff P hs).mpr (pair_eq_singleton x).symm,
      (unordered_iff P ht).mpr rfl, (unordered_iff P hz).mpr rfl⟩

theorem inProduct_iff {x y z : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    InProduct M x y z ↔ z ∈ prod x y := by
  rw [mem_prod]
  constructor
  · rintro ⟨a, _, ha, b, _, hb, h⟩
    exact ⟨a, ha, b, hb, (ordered_iff P hz).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, P.down hx ha, ha, b, P.down hy hb, hb, (ordered_iff P hz).mpr h⟩

end BaseFormula

namespace BaseFragment

variable (B : BaseFragment M) {x y : ZFSet.{u}}

include P B

theorem upair_mem (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet) ∈ M := by
  obtain ⟨z, hz, h⟩ := B.pairing x hx y hy
  rwa [← (unordered_iff P hz).mp h]

theorem sUnion_mem (hx : x ∈ M) : sUnion x ∈ M := by
  obtain ⟨y, hy, spec⟩ := B.unions x hx
  suffices y = sUnion x by rwa [← this]
  refine ZFSet.ext fun w => ?_
  rw [mem_sUnion]
  constructor
  · intro hw
    obtain ⟨t, _, ht, hw'⟩ := (spec w (P.down hy hw)).mp hw
    exact ⟨t, ht, hw'⟩
  · rintro ⟨t, ht, hw⟩
    have htM := P.down hx ht
    exact (spec w (P.down htM hw)).mpr ⟨t, htM, ht, hw⟩

theorem internal_power (hx : x ∈ M) : ∃ y ∈ M, ∀ w ∈ M, w ∈ y ↔ w ⊆ x := by
  obtain ⟨y, hy, spec⟩ := B.power x hx
  refine ⟨y, hy, fun w hw => (spec w hw).trans ?_⟩
  exact ⟨fun h _ ht => h _ (P.down hw ht) ht, fun h _ _ ht => h ht⟩

/-- Build the Cartesian product by separating from the twice iterated
internal power set of the union. Only the two finite subsets needed for
each Kuratowski pair enter the proof of the bound. -/
theorem prod_mem (hx : x ∈ M) (hy : y ∈ M) : prod x y ∈ M := by
  have hu : x ∪ y ∈ M := B.sUnion_mem P (B.upair_mem P hx hy)
  obtain ⟨T, hT, t⟩ := B.internal_power P hu
  obtain ⟨S, hS, s⟩ := B.internal_power P hT
  have bound : prod x y ⊆ S := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp he
    have haM := P.down hx ha
    have hbM := P.down hy hb
    have hs : ({a} : ZFSet) ∈ M := by simpa using B.upair_mem P haM haM
    have ht := B.upair_mem P haM hbM
    refine (s _ (B.upair_mem P hs ht)).mpr ?_
    intro r hr
    rcases mem_pair.mp hr with rfl | rfl
    · refine (t _ hs).mpr ?_
      intro z hz
      rw [mem_singleton.mp hz]
      exact mem_union.mpr (.inl ha)
    · refine (t _ ht).mpr ?_
      intro z hz
      rcases mem_pair.mp hz with rfl | rfl
      · exact mem_union.mpr (.inl ha)
      · exact mem_union.mpr (.inr hb)
  obtain ⟨R, hR, spec⟩ := B.productSep x hx y hy S hS
  suffices R = prod x y by rwa [← this]
  refine ZFSet.ext fun w => ⟨?_, ?_⟩
  · intro hw
    have hwM := P.down hR hw
    exact (inProduct_iff P hx hy hwM).mp ((spec w hwM).mp hw).2
  · intro hw
    have hwM := P.down hS (bound hw)
    exact (spec w hwM).mpr ⟨bound hw, (inProduct_iff P hx hy hwM).mpr hw⟩

end BaseFragment

include P in
theorem groundBase (B : BaseFragment M) : GroundBase M where
  upair := fun _ _ hx hy => B.upair_mem P hx hy
  sUnion := fun _ hx => B.sUnion_mem P hx
  prod := fun _ _ hx hy => B.prod_mem P hx hy

end IUActualGroundForcing
