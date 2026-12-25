module
public import IU156SemigroupPositive
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.SetTheory.Cardinal.Finsupp

/-! Theorem 15.6.1, pp. 297–298. Universal bilinear multiplication tables
over a field. Diagonal tests extend from the basis by polarization, including
in characteristic two. -/

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Packing
noncomputable section
namespace FieldTable

variable {K D J V : Type u} [Field K] [AddCommGroup D] [Module K D]
variable [AddCommGroup V] [Module K V]
variable (P : Set (K × K)) (Q : Set K) (r : J → J → D)

/-- Check one ordered pair, including the unary tests on the diagonal. -/
def passes (i j : J) : Prop :=
  (∀ p ∈ P, p.1 • r i j + p.2 • r j i = 0) ∧
  (i = j → ∀ b ∈ Q, b • r i i = 0)

/-- Replace both entries of any inadmissible unordered pair by zero. -/
def entry (i j : J) : D :=
  if passes P Q r i j ∧ passes P Q r j i then r i j else 0

theorem entry_pair (p : K × K) (hp : p ∈ P) (i j : J) :
    p.1 • entry P Q r i j + p.2 • entry P Q r j i = 0 := by
  by_cases h : passes P Q r i j ∧ passes P Q r j i
  · simpa only [entry, ite_eq_left h, ite_eq_left h.symm] using h.1.1 p hp
  · have h' : ¬(passes P Q r j i ∧ passes P Q r i j) := fun hs => h hs.symm
    simp only [entry, ite_eq_right h, ite_eq_right h', smul_zero, add_zero]

theorem entry_diag (b : K) (hb : b ∈ Q) (i : J) :
    b • entry P Q r i i = 0 := by
  unfold entry
  split
  · next h => exact h.1.2 rfl b hb
  · exact smul_zero _

theorem entry_exact (g : V ↪ J) (G : V →ₗ[K] V →ₗ[K] D)
    (hr : ∀ x y, r (g x) (g y) = G x y)
    (hp : ∀ p ∈ P, ∀ x y, p.1 • G x y + p.2 • G y x = 0)
    (hq : ∀ b ∈ Q, ∀ x, b • G x x = 0) (x y : V) :
    entry P Q r (g x) (g y) = G x y := by
  have h (a b : V) : passes P Q r (g a) (g b) := by
    constructor
    · intro p h
      rw [hr,hr,hp p h]
    · intro _ d hd
      rw [hr,hq d hd]
  unfold entry
  rw [ite_eq_left (And.intro (h x y) (h y x)),hr]

/-- Extend the repaired table bilinearly from its free basis. -/
def extend : (J →₀ K) →ₗ[K] (J →₀ K) →ₗ[K] D :=
  Finsupp.linearCombination K (fun i => Finsupp.linearCombination K (entry P Q r i))

theorem extend_single (i j : J) (a b : K) :
    extend P Q r (Finsupp.single i a) (Finsupp.single j b) = a • b • entry P Q r i j := by
  simp only [extend, Finsupp.linearCombination_single, LinearMap.smul_apply]

theorem extend_pair (p : K × K) (hp : p ∈ P) (x y : J →₀ K) :
    p.1 • extend P Q r x y + p.2 • extend P Q r y x = 0 := by
  let F := extend P Q r
  have h : p.1 • F + p.2 • F.flip = 0 := by
    apply LinearMap.ext_basis Finsupp.basisSingleOne Finsupp.basisSingleOne
    intro i j
    simpa only [F, Finsupp.coe_basisSingleOne, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, LinearMap.zero_apply, extend_single, one_smul] using entry_pair P Q r p hp i j
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- In the expansion at x+y the two cross terms cancel by the pair test
(b,b). No division by two is needed. -/
theorem extend_diag (hpolar : ∀ b ∈ Q, (b,b) ∈ P) (b : K) (hb : b ∈ Q) (x : J →₀ K) :
    b • extend P Q r x x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy, zero_add, add_zero]
    exact extend_pair P Q r (b,b) (hpolar b hb) y x
  | single i a =>
    rw [extend_single,smul_comm b a,smul_comm b a,entry_diag P Q r b hb i,smul_zero,smul_zero]

/-- Send a guest basis to the distinct unit vectors with its labels. -/
theorem receive (g : V ↪ J) (G : V →ₗ[K] V →ₗ[K] D)
    (hr : ∀ x y, r (g x) (g y) = G x y)
    (hp : ∀ p ∈ P, ∀ x y, p.1 • G x y + p.2 • G y x = 0)
    (hq : ∀ b ∈ Q, ∀ x, b • G x x = 0) :
    ∃ e : V →ₗ[K] (J →₀ K), Function.Injective e ∧ ∀ x y, extend P Q r (e x) (e y) = G x y := by
  let B := Module.Basis.ofVectorSpace K V
  let f := g ∘ B
  have hf : Function.Injective f := g.injective.comp B.injective
  let e := (Finsupp.lmapDomain K K f).comp B.repr.toLinearMap
  have he : Function.Injective e := (Finsupp.mapDomain_injective hf).comp B.repr.injective
  have h : (extend P Q r).compl₁₂ e e = G := by
    apply LinearMap.ext_basis B B
    intro i j
    simp only [LinearMap.compl₁₂_apply, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, extend_single,
      one_smul]
    exact entry_exact P Q r g G hr hp hq (B i) (B j)
  exact ⟨e,he,fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y⟩

end FieldTable

open SemigroupTests (Label square_labels)
open FieldTable

theorem field_table {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hU : ∃ H : IU.Root.Packing.Array 2 c (Slot c),
      ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H)
    {K D : Type u} [Field K] [AddCommGroup D] [Module K D]
    (hK : Cardinal.mk K ≤ c) (hD : Cardinal.mk D ≤ c)
    (P : Set (K × K)) (Q : Set K) (hpolar : ∀ b ∈ Q, (b,b) ∈ P) :
    ∃ (B : Type u) (add : AddCommGroup B), letI := add
      ∃ mod : Module K B, letI := mod
      ∃ F : B →ₗ[K] B →ₗ[K] D, Cardinal.mk B ≤ c ∧
        (∀ p ∈ P, ∀ x y, p.1 • F x y + p.2 • F y x = 0) ∧
        (∀ b ∈ Q, ∀ x, b • F x x = 0) ∧
        ∀ (V : Type u) [AddCommGroup V] [Module K V], Cardinal.mk V ≤ c →
          ∀ G : V →ₗ[K] V →ₗ[K] D,
          (∀ p ∈ P, ∀ x y, p.1 • G x y + p.2 • G y x = 0) →
          (∀ b ∈ Q, ∀ x, b • G x x = 0) →
          ∃ e : V →ₗ[K] B, Function.Injective e ∧ ∀ x y, F (e x) (e y) = G x y := by
  obtain ⟨U,h⟩ := square_labels hU
  let a := toOrdinalSlots hD
  let d := Function.invFun a
  have hd (x : D) : d (a x) = x := Function.leftInverse_invFun a.injective x
  let r (i j : Label c) := d (U i.2.1 j.2.2)
  refine ⟨Label c →₀ K,inferInstance,inferInstance,extend P Q r,?_,
    extend_pair P Q r,extend_diag P Q r hpolar,?_⟩
  · have : Infinite (Slot c) := Cardinal.infinite_iff.mpr (hc.trans_eq (Cardinal.mk_ord_toType _).symm)
    have hs : Cardinal.mk (Slot c) ≤ c := (Cardinal.mk_ord_toType _).le
    rw [Cardinal.mk_finsupp_of_infinite]
    exact max_le (slot_card_pair hc hs (slot_card_pair hc hs hs)) hK
  · intro V _ _ hV G hp hq
    let t := toOrdinalSlots hV
    let v := Function.invFun t
    have hv (x : V) : v (t x) = x := Function.leftInverse_invFun t.injective x
    obtain ⟨row,col,hu⟩ := h (fun i j => a (G (v i) (v j)))
    let g : V ↪ Label c := ⟨fun x => (t x,row (t x),col (t x)),
      fun _ _ he => t.injective (congrArg Prod.fst he)⟩
    refine receive P Q r g G ?_ hp hq
    intro x y
    change d (U (row (t x)) (col (t y))) = G x y
    rw [hu,hv,hv,hd]

#print axioms field_table
end
end IU.Root.Ch17.JointGroups.Boundary
