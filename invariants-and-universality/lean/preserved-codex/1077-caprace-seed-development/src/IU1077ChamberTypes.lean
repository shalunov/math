import IU1077TriangleSpace
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup

/-- The original finite image, without replacing it by an isomorphic product. -/
abbrev Q := product.range
def ρ : E →* Q := product.rangeRestrict

theorem onto_ρ : Surjective ρ := by
  rintro ⟨_,u,rfl⟩
  exact ⟨u,rfl⟩

theorem mem_seed (u : E) : u ∈ Seed ↔ ρ u = 1 :=
  ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem size_Q : Nat.card Q = 50078 := (index_ker product).symm.trans exact_index

inductive V where
  | a | b | c (i : Slot)
deriving DecidableEq

inductive Edge where
  | ab | ac (i : Slot) | bc (i : Slot)
deriving DecidableEq

def V.K : V → Subgroup E
  | .a => dihedral.range
  | .b => heisenberg.range
  | .c i => small i

theorem V.loc (v : V) : Local v.K := by
  cases v with
  | a => exact Or.inl rfl
  | b => exact Or.inr (Or.inl rfl)
  | c i => exact small_local i

def Edge.K : Edge → Subgroup E
  | .ab => ⊥
  | .ac i => A i
  | .bc i => B i

def Edge.src : Edge → V
  | .ab | .ac _ => .a
  | .bc _ => .b
def Edge.dst : Edge → V
  | .ab => .b
  | .ac i | .bc i => .c i

theorem a_fixed (i : Slot) : dihedral (a (refl i)) = a (refl i) := by
  simp [a,t,r,first]
theorem b_fixed (i : Slot) : heisenberg (b (vec i)) = b (vec i) := by
  simp [b,x,y,z,second]

theorem Edge.lo (e : Edge) : e.K ≤ e.src.K := by
  cases e with
  | ab => exact bot_le
  | ac i => exact zpowers_le.mpr ⟨_,a_fixed i⟩
  | bc i => exact zpowers_le.mpr ⟨_,b_fixed i⟩

theorem Edge.hi (e : Edge) : e.K ≤ e.dst.K := by
  cases e with
  | ab => exact bot_le
  | ac i => exact zpowers_le.mpr (subset_closure (Set.mem_insert_of_mem _ rfl))
  | bc i => exact zpowers_le.mpr (subset_closure (Set.mem_insert _ _))

def Edge.startInc (e : Edge) : e.K →* e.src.K := inclusion e.lo
def Edge.endInc (e : Edge) : e.K →* e.dst.K := inclusion e.hi

/-- Every local chart embeds into Q. The conjugator is arbitrary. -/
theorem seed_free {H : Subgroup E} {v : V} (h : H ≤ v.K) {u : E} (hu : u ∈ Seed)
    {c : E} (hs : u • (QuotientGroup.mk c : E ⧸ H) = QuotientGroup.mk c) : u = 1 := by
  apply no_local_kernel hu c⁻¹ v.loc
  rw [inv_inv,mul_assoc]
  exact h (QuotientGroup.eq.mp (show (QuotientGroup.mk c : E ⧸ H) =
    QuotientGroup.mk (u*c) from hs.symm))

theorem local_injective {v : V} {u w : E} (hu : u ∈ v.K) (hw : w ∈ v.K)
    (he : ρ u = ρ w) : u = w := by
  have hs : u⁻¹*w ∈ Seed := (mem_seed _).mpr (by rw [map_mul,map_inv,he,inv_mul_cancel])
  exact inv_mul_eq_one.mp (no_local_kernel hs 1 v.loc
    (by simpa using v.K.mul_mem (v.K.inv_mem hu) hw))

def localImage {v : V} {H : Subgroup E} (h : H ≤ v.K) : H ≃* H.map ρ :=
  MulEquiv.ofBijective (ρ.subgroupMap H)
    ⟨fun u w he => Subtype.ext (local_injective (h u.property) (h w.property)
       (congrArg Subtype.val he)),ρ.subgroupMap_surjective H⟩

end
end IU1077.Cap.Development
