import IUCubicGraph

/-!
# Lie quotients of graph extensions

The joint coordinate projection gives a genuine Lie quotient. A basis of this
quotient has one vector for each vertex and one for each edge, including
when the two index sets are infinite. Conversely a surjective Lie morphism
to an algebra with this basis and central kernel gives the coordinate data.
-/

noncomputable section
universe u w r
namespace IUCubic

open Module
open Sum (inl inr)

/-- A graph presentation in an ordinary Lie algebra. The edge orientation
only chooses the signs of the corresponding basis vectors. -/
structure GraphBasis (K : Type u) [Field K] (Q : Type w) [LieRing Q] [LieAlgebra K Q]
    (I E : Type r) where
  s : E → I
  d : E → I
  loop : ∀ e, s e ≠ d e
  unique : ∀ e f, s e = s f → d e = d f → e = f
  oriented : ∀ e f, s e = d f → d e ≠ s f
  b : Basis (I ⊕ E) K Q
  vertex_lie : ∀ i (x y : Q), b.repr ⁅x, y⁆ (inl i) = 0
  edge_lie : ∀ e (x y : Q), b.repr ⁅x, y⁆ (inr e) =
    b.repr x (inl (s e)) * b.repr y (inl (d e)) -
    b.repr y (inl (s e)) * b.repr x (inl (d e))

/-- A surjective Lie homomorphism to a graph algebra with central kernel. -/
def OverGraph (K : Type u) [Field K] (H : Type w) [LieRing H] [LieAlgebra K H]
    (I E : Type r) : Prop :=
  ∃ (Q : Type w) (_ : LieRing Q) (_ : LieAlgebra K Q) (_ : GraphBasis K Q I E)
    (π : H →ₗ⁅K⁆ Q), Function.Surjective π ∧ ∀ x, π x = 0 → ∀ y : H, ⁅x, y⁆ = 0

variable {K : Type u} [Field K] {H : Type w} {Q : Type*} [LieRing H] [LieAlgebra K H]
  [LieRing Q] [LieAlgebra K Q] {I E : Type r}

namespace GraphBasis
variable (B : GraphBasis K Q I E)

private def det (b : Basis (I ⊕ E) K Q) (i j : I) : Q →ₗ[K] Q →ₗ[K] K :=
  let t := (b.coord (inl i)).smulRight (b.coord (inl j))
  t - t.flip

private theorem det_apply (b : Basis (I ⊕ E) K Q) (i j : I) (x y : Q) :
    det b i j x y = b.repr x (inl i) * b.repr y (inl j) -
    b.repr y (inl i) * b.repr x (inl j) := rfl

private theorem det_zero (b : Basis (I ⊕ E) K Q) (i j s d : I)
    (h : i = s → j ≠ d) (h' : j = s → i ≠ d) :
    det b s d (b (inl i)) (b (inl j)) = 0 := by
  classical
  rw [det_apply]
  simp only [Basis.repr_self_apply, inl.injEq]
  split_ifs <;> simp_all

private theorem det_edge (b : Basis (I ⊕ E) K Q) (s d : E → I)
    (loop : ∀ e, s e ≠ d e) (unique : ∀ e f, s e = s f → d e = d f → e = f)
    (oriented : ∀ e f, s e = d f → d e ≠ s f) (e f : E) :
    det b (s f) (d f) (b (inl (s e))) (b (inl (d e))) = b.repr (b (inr e)) (inr f) := by
  classical
  by_cases h : e = f
  · subst f
    simp [det_apply, loop e, (loop e).symm]
  · rw [det_zero _ _ _ _ _ (fun hs hd => h (unique e f hs hd)) (fun hd hs => oriented e f hs hd)]
    simp [h]

theorem bracket (e : E) : ⁅B.b (inl (B.s e)), B.b (inl (B.d e))⁆ = B.b (inr e) := by
  apply B.b.ext_elem
  rintro (i|f)
  · simp [B.vertex_lie]
  · rw [B.edge_lie]
    exact det_edge B.b B.s B.d B.loop B.unique B.oriented e f

theorem missing (i j : I) (h : ∀ e, i = B.s e → j ≠ B.d e)
    (h' : ∀ e, j = B.s e → i ≠ B.d e) : ⁅B.b (inl i), B.b (inl j)⁆ = 0 := by
  apply B.b.ext_elem
  rintro (v|e)
  · simp [B.vertex_lie]
  · rw [B.edge_lie, map_zero, Finsupp.zero_apply]
    exact det_zero B.b i j _ _ (h e) (h' e)

theorem central (e : E) (x : Q) : ⁅B.b (inr e), x⁆ = 0 := by
  apply B.b.ext_elem
  rintro (v|f)
  · simp [B.vertex_lie]
  · simp [B.edge_lie]

include B in
theorem twoStep (x y z : Q) : ⁅⁅x, y⁆, z⁆ = 0 := by
  apply B.b.ext_elem
  rintro (v|e)
  · simp [B.vertex_lie]
  · simp [B.edge_lie, B.vertex_lie]

/-- To check a coordinate formula for a bracket, use bilinearity and test
the one chosen orientation of each edge. -/
private theorem basisFormula (b : Basis (I ⊕ E) K Q) (s d : E → I)
    (br : ∀ e, ⁅b (inl (s e)), b (inl (d e))⁆ = b (inr e))
    (mi : ∀ i j : I, (∀ e, i = s e → j ≠ d e) → (∀ e, j = s e → i ≠ d e) →
      ⁅b (inl i), b (inl j)⁆ = 0)
    (ce : ∀ e (x : Q), ⁅b (inr e), x⁆ = 0)
    (l : I ⊕ E) (F : Q →ₗ[K] Q →ₗ[K] K)
    (sk : ∀ x y, F x y = -F y x)
    (fe : ∀ e, F (b (inl (s e))) (b (inl (d e))) = b.repr (b (inr e)) l)
    (fm : ∀ i j : I, (∀ e, i = s e → j ≠ d e) → (∀ e, j = s e → i ≠ d e) →
      F (b (inl i)) (b (inl j)) = 0)
    (fc : ∀ e (x : Q), F (b (inr e)) x = 0)
    (x y : Q) : b.repr ⁅x,y⁆ l = F x y := by
  let brMap := LinearMap.mk₂ K (fun x y : Q => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  suffices hg : brMap.compr₂ (b.coord l) = F from
    LinearMap.congr_fun (LinearMap.congr_fun hg x) y
  apply b.ext
  intro i
  apply b.ext
  intro j
  change b.repr ⁅b i, b j⁆ l = F (b i) (b j)
  rcases i with i|i
  · rcases j with j|j
    · by_cases h : ∃ e, i = s e ∧ j = d e
      · obtain ⟨e, rfl, rfl⟩ := h
        rw [br, fe]
      by_cases h' : ∃ e, j = s e ∧ i = d e
      · obtain ⟨e, rfl, rfl⟩ := h'
        rw [← lie_skew, br, map_neg, Finsupp.neg_apply, sk, fe]
      have h₁ : ∀ e, i = s e → j ≠ d e := fun e a b => h ⟨e, a, b⟩
      have h₂ : ∀ e, j = s e → i ≠ d e := fun e a b => h' ⟨e, a, b⟩
      rw [mi i j h₁ h₂, fm i j h₁ h₂, map_zero, Finsupp.zero_apply]
    · rw [← lie_skew, ce, sk, fc]
      simp
  · rw [ce, fc, map_zero, Finsupp.zero_apply]

/-- Build a graph presentation from just the printed bracket relations
on a basis, without prior coordinate formulas. -/
def ofBrackets (s d : E → I)
    (loop : ∀ e, s e ≠ d e) (unique : ∀ e f, s e = s f → d e = d f → e = f)
    (oriented : ∀ e f, s e = d f → d e ≠ s f) (b : Basis (I ⊕ E) K Q)
    (br : ∀ e, ⁅b (inl (s e)), b (inl (d e))⁆ = b (inr e))
    (mi : ∀ i j : I, (∀ e, i = s e → j ≠ d e) → (∀ e, j = s e → i ≠ d e) →
      ⁅b (inl i), b (inl j)⁆ = 0)
    (ce : ∀ e (x : Q), ⁅b (inr e), x⁆ = 0) :
    GraphBasis K Q I E where
  s := s
  d := d
  loop := loop
  unique := unique
  oriented := oriented
  b := b
  vertex_lie i x y := basisFormula b s d br mi ce (inl i) 0
    (by simp) (by simp) (by simp) (by simp) x y
  edge_lie f x y := basisFormula b s d br mi ce (inr f) (det b (s f) (d f))
    (by intro a c; rw [det_apply, det_apply, neg_sub])
    (fun e => det_edge b s d loop unique oriented e f)
    (fun i j h h' => det_zero b i j _ _ (h f) (h' f))
    (by simp [det_apply]) x y

end GraphBasis

private def pack (a : I → K) (b : E → K)
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite) : (I ⊕ E) →₀ K :=
  Finsupp.ofSupportFinite (Sum.elim a b) (by
    apply ((ha.image (inl : I → I ⊕ E)).union (hb.image inr)).subset
    rintro (i|e) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨e, h, rfl⟩)

private theorem finite_coords {A : Type r} (f : A → I ⊕ E) (hf : Function.Injective f)
    (v : (I ⊕ E) →₀ K) : (Function.support fun a => v (f a)).Finite := by
  apply (v.support.finite_toSet.preimage hf.injOn).subset
  intro i hi
  exact Finsupp.mem_support_iff.mpr hi

namespace GraphExtension
variable (G : GraphExtension K H I E)

/-- Joint projection to the direct sum of all vertex and edge lines. -/
def coordinates : H →ₗ[K] ((I ⊕ E) →₀ K) where
  toFun x := pack (fun i => G.vertex i x) (fun e => G.edge e x)
    (G.vertex_finite x) (G.edge_finite x)
  map_add' x y := by
    apply Finsupp.ext
    rintro (i|e)
    · exact map_add (G.vertex i) x y
    · exact map_add (G.edge e) x y
  map_smul' a x := by
    apply Finsupp.ext
    rintro (i|e)
    · exact map_smul (G.vertex i) a x
    · exact map_smul (G.edge e) a x

theorem coordinates_onto : Function.Surjective G.coordinates := by
  intro v
  obtain ⟨x, hx, hy⟩ := G.onto _ _ (finite_coords inl Sum.inl_injective v)
    (finite_coords inr Sum.inr_injective v)
  refine ⟨x, Finsupp.ext ?_⟩
  rintro (i|e)
  · exact hx i
  · exact hy e

theorem coordinates_central (x : H) (hx : G.coordinates x = 0) (y : H) : ⁅x, y⁆ = 0 :=
  G.central x (fun i => DFunLike.congr_fun hx (inl i))
    (fun e => DFunLike.congr_fun hx (inr e)) y

def kernel : LieIdeal K H where
  toSubmodule := LinearMap.ker G.coordinates
  lie_mem := by
    intro x m hm
    change G.coordinates m = 0 at hm
    rw [← lie_skew, G.coordinates_central m hm, neg_zero]
    exact (LinearMap.ker G.coordinates).zero_mem

def projection : H →ₗ⁅K⁆ H ⧸ G.kernel :=
  ⟨G.kernel.toSubmodule.mkQ, fun {_ _} => rfl⟩

theorem projection_surjective : Function.Surjective G.projection :=
  G.kernel.toSubmodule.mkQ_surjective

theorem projection_central (x : H) (hx : G.projection x = 0) (y : H) : ⁅x, y⁆ = 0 :=
  G.coordinates_central x ((Submodule.Quotient.mk_eq_zero G.kernel.toSubmodule).mp hx) y

def quotientBasis : Basis (I ⊕ E) K (H ⧸ G.kernel) :=
  Basis.ofRepr (G.coordinates.quotKerEquivOfSurjective G.coordinates_onto)

theorem quotientBasis_projection (x : H) :
    G.quotientBasis.repr (G.projection x) = G.coordinates x :=
  LinearMap.quotKerEquivOfSurjective_apply_mk G.coordinates G.coordinates_onto x

/-- The quotient by the joint kernel has exactly the indicated graph basis. -/
def quotientGraph : GraphBasis K (H ⧸ G.kernel) I E where
  s := G.s
  d := G.d
  loop := G.loop
  unique := G.unique
  oriented := G.oriented
  b := G.quotientBasis
  vertex_lie i x y := by
    obtain ⟨x, rfl⟩ := G.projection_surjective x
    obtain ⟨y, rfl⟩ := G.projection_surjective y
    rw [← LieHom.map_lie, G.quotientBasis_projection]
    exact G.vertex_lie i x y
  edge_lie e x y := by
    obtain ⟨x, rfl⟩ := G.projection_surjective x
    obtain ⟨y, rfl⟩ := G.projection_surjective y
    rw [← LieHom.map_lie, G.quotientBasis_projection, G.quotientBasis_projection,
      G.quotientBasis_projection]
    exact G.edge_lie e x y

include G in
theorem overGraph : OverGraph K H I E :=
  ⟨H ⧸ G.kernel, inferInstance, inferInstance, G.quotientGraph, G.projection,
    G.projection_surjective, G.projection_central⟩

end GraphExtension

/-- Read coordinates along the given surjective Lie homomorphism. -/
def GraphBasis.extension (B : GraphBasis K Q I E) (π : H →ₗ⁅K⁆ Q)
    (hπ : Function.Surjective π) (hc : ∀ x, π x = 0 → ∀ y : H, ⁅x, y⁆ = 0) :
    GraphExtension K H I E where
  s := B.s
  d := B.d
  loop := B.loop
  unique := B.unique
  oriented := B.oriented
  vertex i := (B.b.coord (inl i)).comp π.toLinearMap
  edge e := (B.b.coord (inr e)).comp π.toLinearMap
  vertex_finite x := finite_coords inl Sum.inl_injective (B.b.repr (π x))
  edge_finite x := finite_coords inr Sum.inr_injective (B.b.repr (π x))
  onto a b ha hb := by
    obtain ⟨x, hx⟩ := hπ (B.b.repr.symm (pack a b ha hb))
    have hx' : B.b.repr (π x) = pack a b ha hb := by
      rw [hx, LinearEquiv.apply_symm_apply]
    exact ⟨x, fun i => DFunLike.congr_fun hx' (inl i), fun e => DFunLike.congr_fun hx' (inr e)⟩
  vertex_lie i x y := by
    change B.b.repr (π ⁅x, y⁆) (inl i) = 0
    rw [LieHom.map_lie, B.vertex_lie]
  edge_lie e x y := by
    change B.b.repr (π ⁅x, y⁆) (inr e) = _
    rw [LieHom.map_lie]
    exact B.edge_lie e (π x) (π y)
  central x hv he := by
    apply hc
    apply B.b.ext_elem
    rw [map_zero]
    rintro (i|e)
    · exact hv i
    · exact he e

theorem overGraph_iff (K : Type u) [Field K] (H : Type w) [LieRing H] [LieAlgebra K H]
    (I E : Type r) :
    OverGraph K H I E ↔ Nonempty (GraphExtension K H I E) := by
  constructor
  · rintro ⟨Q, r, a, B, π, hπ, hc⟩
    exact ⟨B.extension π hπ hc⟩
  · rintro ⟨G⟩
    exact G.overGraph

end IUCubic
