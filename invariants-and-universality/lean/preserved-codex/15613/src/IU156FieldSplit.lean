module
public import IU156FieldTable
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
open scoped Cardinal Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.FieldSplit
noncomputable section
variable {c : Cardinal.{u}} {K A B D : Type u} [Field K]
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [AddCommGroup D] [Module K D]

/-- The separate annihilator of dimension Λ receives every possible C. -/
theorem embed_layer (hA : Cardinal.mk A ≤ c) :
    ∃ e : A →ₗ[K] (Slot c →₀ K), Function.Injective e := by
  let b := Module.Basis.ofVectorSpace K A
  let f := toOrdinalSlots hA ∘ b
  have hf := (toOrdinalSlots hA).injective.comp b.injective
  exact ⟨(Finsupp.lmapDomain K K f).comp b.repr.toLinearMap,
    (Finsupp.mapDomain_injective hf).comp b.repr.injective⟩

/-- The host multiplication sees only the free summand B and takes
    values in its separate annihilator D. -/
def product (F : B →ₗ[K] B →ₗ[K] D) : (B × D) →ₗ[K] (B × D) →ₗ[K] (B × D) :=
  (F.compl₁₂ (LinearMap.fst K B D) (LinearMap.fst K B D)).compr₂ (LinearMap.inr K B D)

theorem product_eq (F : B →ₗ[K] B →ₗ[K] D) (x y : B × D) :
    product F x y = (0,F x.1 y.1) := rfl

def Receives (c : Cardinal.{u}) (P : Set (K × K)) (Q : Set K)
    (F : B →ₗ[K] B →ₗ[K] D) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V], Cardinal.mk V ≤ c →
    ∀ G : V →ₗ[K] V →ₗ[K] D, (∀ p ∈ P, ∀ x y, p.1 • G x y + p.2 • G y x = 0) →
      (∀ b ∈ Q, ∀ x, b • G x x = 0) →
      ∃ e : V →ₗ[K] B, Function.Injective e ∧ ∀ x y, F (e x) (e y) = G x y

/-- Split off the span of products, represent the multiplication on a
    complement and put the two guest coordinates in the two host summands. -/
theorem receive {P : Set (K × K)} {Q : Set K} (F : B →ₗ[K] B →ₗ[K] (Slot c →₀ K))
    (hF : Receives c P Q F) (G : A →ₗ[K] A →ₗ[K] A)
    (hA : Cardinal.mk A ≤ c) (hl : ∀ x y z, G (G x y) z = 0) (hr : ∀ x y z, G x (G y z) = 0)
    (hp : ∀ p ∈ P, ∀ x y, p.1 • G x y + p.2 • G y x = 0)
    (hq : ∀ b ∈ Q, ∀ x, b • G x x = 0) :
    ∃ e : A →ₗ[K] (B × (Slot c →₀ K)), Function.Injective e ∧
      ∀ x y, product F (e x) (e y) = e (G x y) := by
  let C := Submodule.span K (Set.range (fun p : A × A => G p.1 p.2))
  have hmul (x y) : G x y ∈ C := Submodule.subset_span ⟨(x,y),rfl⟩
  have hleft (z) : C ≤ LinearMap.ker (G.flip z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hl x y z
  have hright (z) : C ≤ LinearMap.ker (G z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hr z x y
  obtain ⟨V,h⟩ := C.exists_isCompl
  let i := C.projectionOnto V h
  let j := V.projectionOnto C h.symm
  have split (x : A) : (i x : A) + (j x : A) = x := Submodule.projection_add_projection_eq_self h x
  have heq (x y : A) : G (j x) (j y) = G x y := by
    have hi : G (i x) y = 0 := hleft y (i x).property
    have hj : G (j x) (i y) = 0 := hright (j x) (i y).property
    calc
      _ = G (j x) ((i y : A) + j y) := by rw [map_add,hj,zero_add]
      _ = G ((i x : A) + j x) y := by rw [split,LinearMap.map_add₂,hi,zero_add]
      _ = G x y := by rw [split]
  obtain ⟨s,hs⟩ := embed_layer (K := K) (A := C) ((Cardinal.mk_set_le _).trans hA)
  let m := s.comp i
  let M := (G.compl₁₂ V.subtype V.subtype).compr₂ m
  have hP (p) (h : p ∈ P) (x y : V) : p.1 • M x y + p.2 • M y x = 0 := by
    change p.1 • m (G x y) + p.2 • m (G y x) = 0
    rw [← map_smul m,← map_smul m,← map_add m,hp p h,map_zero]
  have hQ (b) (h : b ∈ Q) (x : V) : b • M x x = 0 := by
    change b • m (G x x) = 0
    rw [← map_smul,hq b h,map_zero]
  obtain ⟨e,he,heM⟩ := hF V ((Cardinal.mk_set_le _).trans hA) M hP hQ
  refine ⟨(e.comp j).prod m,?_,?_⟩
  · intro x y hxy
    have hj : j x = j y := he (congrArg Prod.fst hxy)
    have hi : i x = i y := hs (congrArg Prod.snd hxy)
    exact (split x).symm.trans (by rw [hi,hj,split])
  · intro x y
    have hj : j (G x y) = 0 := (Submodule.projectionOnto_apply_eq_zero_iff h.symm).mpr (hmul x y)
    change (0,F (e (j x)) (e (j y))) = (e (j (G x y)),m (G x y))
    rw [hj,map_zero,heM]
    exact Prod.ext rfl (congrArg m (heq x y))

#print axioms receive
end
end IU.Root.Ch17.JointGroups.Boundary.FieldSplit
