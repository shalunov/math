module
public import IU156CubeForm
public import IU156Subalgebra
public import IU156Runs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finsupp

/-! Theorem 15.6.1, p. 301. Restrict the second coordinate to the
specified span of the contractions and the two extra functionals. -/
@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

variable (K : Type u) [Field K] {I : Type u} [LinearOrder I] (f : I → I → Bool)

def generators : Set (Dual K I) :=
  insert (pX K I) (insert (pY K I) (Set.range (fun t : V K I × V K I => form f t.1 t.2)))

def R : Submodule K (Dual K I) := Submodule.span K (generators K f)

abbrev Body := V K I × R K f × K

variable {K}

def contraction (u v : V K I) : R K f :=
  ⟨form f u v, Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ ⟨(u,v),rfl⟩))⟩

def primeX (t : E K I) : R K f :=
  ⟨markX t, (R K f).smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_insert _ _)))⟩

def primeY (t : E K I) : R K f :=
  ⟨markY t, (R K f).neg_mem ((R K f).smul_mem _ (Submodule.subset_span
    (Set.mem_insert _ _)))⟩

@[simp] theorem contraction_val (u v : V K I) : (contraction f u v).val = form f u v := rfl
@[simp] theorem primeX_val (t : E K I) : (primeX f t).val = markX t := rfl
@[simp] theorem primeY_val (t : E K I) : (primeY f t).val = markY t := rfl

theorem primeX_add (t s : E K I) : primeX f (t+s) = primeX f t + primeX f s := by
  apply Subtype.ext
  change markX (t+s) = markX t + markX s
  simp [markX,add_smul]

theorem primeY_add (t s : E K I) : primeY f (t+s) = primeY f t + primeY f s := by
  apply Subtype.ext
  change markY (t+s) = markY t + markY s
  simp only [markY,map_add,add_smul,neg_add]

theorem contraction_add_left (u v w : V K I) :
    contraction f (u+v) w = contraction f u w + contraction f v w :=
  Subtype.ext (form_add_left f u v w)

theorem contraction_add_right (u v w : V K I) :
    contraction f u (v+w) = contraction f u v + contraction f u w :=
  Subtype.ext (form_add_right f u v w)

theorem contraction_smul_right (u v : V K I) (a : K) :
    contraction f u (a • v) = a • contraction f u v :=
  Subtype.ext (form_smul_right f u v a)

@[simp] theorem contraction_same (u : V K I) : contraction f u u = 0 :=
  Subtype.ext (form_same f u)

@[simp] theorem contraction_zero_right (u : V K I) : contraction f u 0 = 0 :=
  Subtype.ext (form_zero_right f u)

@[simp] theorem contraction_zero_left (u : V K I) : contraction f 0 u = 0 :=
  Subtype.ext (form_zero_left f u)

variable {c : Cardinal.{u}}

private theorem product_bound {A B : Type u} (hc : ℵ₀ ≤ c)
    (ha : Cardinal.mk A ≤ c) (hb : Cardinal.mk B ≤ c) : Cardinal.mk (A × B) ≤ c := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' ha hb).trans_eq (Cardinal.mul_eq_self hc)

theorem vector_card (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c) :
    Cardinal.mk (V K (IntervalOrdinal c)) ≤ c := by
  let J := IntervalOrdinal c
  have hJ : Cardinal.mk J = c := Cardinal.mk_ord_toType c
  have : Infinite J := Cardinal.infinite_iff.mpr (hc.trans_eq hJ.symm)
  have : Infinite (Role J) := Infinite.of_injective (Role.A (I := J)) (fun _ _ h => Role.A.inj h)
  let e : Role J → J ⊕ J ⊕ J
    | .A i => .inl i
    | .C i => .inr (.inl i)
    | .W i => .inr (.inr i)
  have he : Function.Injective e := by
    intro x y
    cases x <;> cases y <;> simp [e]
  have hr : Cardinal.mk (Role J) ≤ c := by
    apply (Cardinal.mk_le_of_injective he).trans
    simp only [Cardinal.mk_sum,Cardinal.lift_id,hJ,Cardinal.add_eq_self hc,le_refl]
  have he' : Cardinal.mk (E K J) ≤ c := by
    rw [E,Cardinal.mk_finsupp_of_infinite]
    exact max_le hr hK
  refine product_bound hc ?_ (product_bound hc he' he')
  change Cardinal.mk (J →₀ K) ≤ c
  rw [Cardinal.mk_finsupp_of_infinite,hJ]
  exact max_le le_rfl hK

theorem body_card (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c)
    (f : IntervalOrdinal c → IntervalOrdinal c → Bool) : Cardinal.mk (Body K f) ≤ c := by
  have hV := vector_card hc hK
  have hi {A : Type u} (x : A) {S : Set A} (hs : Cardinal.mk S ≤ c) :
      Cardinal.mk (insert x S : Set A) ≤ c :=
    Cardinal.mk_insert_le.trans
      ((add_le_add hs (Cardinal.one_le_aleph0.trans hc)).trans_eq (Cardinal.add_eq_self hc))
  have hg : Cardinal.mk (generators K f) ≤ c :=
    hi _ (hi _ (Cardinal.mk_range_le.trans (product_bound hc hV hV)))
  obtain ⟨U,hU,_,hu⟩ := generated_submodule_card (K := K) (· + ·) hc hK hg
  have hsub : R K f ≤ U := Submodule.span_le.mpr hU
  have hR : Cardinal.mk (R K f) ≤ c :=
    (Cardinal.mk_le_of_injective (Submodule.inclusion_injective hsub)).trans hu
  exact product_bound hc hV (product_bound hc hR hK)

#print axioms body_card
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
