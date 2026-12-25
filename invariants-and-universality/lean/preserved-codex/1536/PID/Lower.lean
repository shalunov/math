import PID.Types
import PID.Cyclic

/-! The lower bound in §15.3.1. Extend each operation on names by
multilinearity on free modules, using R/(0) for each free generator. -/

open Cardinal
open scoped Classical
universe u
namespace PIDVariant
noncomputable section

variable {R : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

def Tensors.forget (A : Tensors R P a) : Sets P a :=
  ⟨A.X, A.size, fun _ => ⟨0⟩, fun f x => A.op f x⟩

abbrev FreeSort (R I : Type u) [CommRing R] := CSum (fun _ : I => (0 : R))

def freeUnit (R : Type u) [CommRing R] {I : Type u} : I → FreeSort R I :=
  gen (fun _ : I => (0 : R))

theorem freeUnit_injective (R : Type u) [CommRing R] [Nontrivial R] (I : Type u) :
    Function.Injective (freeUnit R (I := I)) :=
  gen_inj _ (fun _ => not_isUnit_zero)

theorem freeSort_card (R : Type u) [CommRing R] [Countable R] [Nontrivial R]
    {I : Type u} (ha : ℵ₀ ≤ a) (hI : #I ≤ a) : #(FreeSort R I) ≤ a := by
  have hi : Infinite a.ord.ToType := aleph0_le_mk_iff.mp (ha.trans_eq (mk_ord_toType a).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hI.trans_eq (mk_ord_toType a).symm)
  let d : FreeSort R I ≃ₗ[R] (I →₀ Cyc (0 : R)) := (finsuppLequivDFinsupp R).symm
  have hC : #(Cyc (0 : R)) ≤ a :=
    (mk_le_of_surjective (Ideal.span {(0 : R)}).mkQ_surjective).trans (mk_le_aleph0.trans ha)
  have hn : Nontrivial (Cyc (0 : R)) := by
    refine ⟨1, 0, fun hz => ?_⟩
    have hm : (1 : R) ∈ Ideal.span {(0 : R)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact hz)
    exact not_isUnit_zero (isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hm))
  apply (mk_le_of_injective ((Finsupp.embDomain_injective e).comp d.injective)).trans
  rw [mk_finsupp_of_infinite, mk_ord_toType]
  exact max_le le_rfl hC

theorem extend_free_operation (R : Type u) [CommRing R] (A : Sets P a) (f : P.Sym) :
    ∃ t : MultilinearMap R (fun i => FreeSort R (A.X (P.input f i)))
        (FreeSort R (A.X (P.output f))),
      ∀ x, t (fun i => freeUnit R (x i)) = freeUnit R (A.op f x) :=
  finite_multicyclic_extend (P.arity f) (fun i => A.X (P.input f i))
    (fun _ _ => (0 : R)) (fun x => freeUnit R (A.op f x)) (fun _ _ => zero_smul _ _)

def freeTensors (R : Type u) [CommRing R] [Countable R] [Nontrivial R] (ha : ℵ₀ ≤ a)
    (A : Sets P a) : Tensors R P a where
  X s := FreeSort R (A.X s)
  size s := freeSort_card R ha (A.size s)
  op f := (extend_free_operation R A f).choose

variable [Countable R] [Nontrivial R]

theorem free_decodes (ha : ℵ₀ ≤ a) {A : Sets P a} {H : Tensors R P b}
    (h : TensorReceives (freeTensors R ha A) H) : SetReceives A H.forget := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨fun s => ⟨fun x => e s (freeUnit R x),
    (he s).comp (freeUnit_injective R (A.X s))⟩, fun f x => ?_⟩
  have hx := hm f (fun i => freeUnit R (x i))
  exact hx.trans (congrArg (e (P.output f)) ((extend_free_operation R A f).choose_spec x))

theorem TensorCover.toSet (h : TensorCover R P a b q) (ha : ℵ₀ ≤ a) : SetCover P a b q := by
  obtain ⟨I, hi, host, hh⟩ := h
  refine ⟨I, hi, fun i => (host i).forget, fun A => ?_⟩
  obtain ⟨i, he⟩ := hh (freeTensors R ha A)
  exact ⟨i, free_decodes ha he⟩

theorem PureCover.toSet (h : PureCover R P a b q) (ha : ℵ₀ ≤ a) : SetCover P a b q :=
  h.toOrdinary.toSet ha

#print axioms TensorCover.toSet
#print axioms PureCover.toSet
end
end PIDVariant
