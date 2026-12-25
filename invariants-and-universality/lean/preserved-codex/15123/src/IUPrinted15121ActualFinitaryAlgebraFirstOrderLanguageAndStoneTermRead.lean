import IUPrinted15121ActualBooleanPowerFunctorialEmbeddingAndFiniteHostLift
import Mathlib.ModelTheory.ElementaryMaps

open Set
open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

/-- Exactly the original finitary operations, including all constants.
There are no auxiliary ordered, group, or Boolean relation symbols. -/
def Signature.actualFirstOrderLanguage (σ : Signature.{v}) : FirstOrder.Language.{v,0} where
  Functions n := {o : σ.Op // σ.arity o = n}
  Relations _ := Empty

instance actualFirstOrderStructure {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A] :
    σ.actualFirstOrderLanguage.Structure A where
  funMap o x := AlgebraOf.eval (σ := σ) o.1 (fun i => x (Fin.cast o.2 i))
  RelMap r := Empty.elim r

variable {σ : Signature.{v}} {A H : Type u} [AlgebraOf σ A] [AlgebraOf σ H]
variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C]

/-- The old ordinary homomorphism instance preserves exactly the new
first-order function symbols of the same language. -/
theorem actual_ordinary_hom_preserves_firstOrder_terms (h : Hom σ A H)
    {V : Type w} (t : σ.actualFirstOrderLanguage.Term V) (a : V → A) :
    h.toFun (t.realize a) = t.realize (h.toFun ∘ a) := by
  induction t with
  | var i => rfl
  | func o ts ih =>
    change h.toFun (AlgebraOf.eval o.1 (fun j => (ts (Fin.cast o.2 j)).realize a)) =
      AlgebraOf.eval o.1 (fun j => (ts (Fin.cast o.2 j)).realize (h.toFun ∘ a))
    exact (h.preserves o.1 (fun j => (ts (Fin.cast o.2 j)).realize a)).trans
      (congrArg (AlgebraOf.eval (σ := σ) (A := H) o.1)
        (funext (fun j => ih (Fin.cast o.2 j))))

theorem actualFirstOrderTerm_stone_read {V : Type w} (t : σ.actualFirstOrderLanguage.Term V)
    (a : V → BooleanPower B A) (p : StonePoint B) :
    t.realize a p = t.realize (fun i => a i p) :=
  actual_ordinary_hom_preserves_firstOrder_terms (BooleanPower.evalHom p) t a

/-- The occupied set is the literal finite-set range of pointwise
joint values, not the dimension, cardinality or isomorphism type of a
subalgebra. -/
def occupiedTuplePatterns {V : Type w} (a : V → BooleanPower B A) :
    Set (V → A) := Set.range (fun p : StonePoint B => fun i => a i p)

/-- Matching occupied patterns is precisely what the equality atoms
of the original language need, for two arbitrary Boolean bases. -/
theorem same_occupied_patterns_preserve_atomic_equalities {V : Type w}
    (a : V → BooleanPower B A) (b : V → BooleanPower C A)
    (h : occupiedTuplePatterns a = occupiedTuplePatterns b)
    (s t : σ.actualFirstOrderLanguage.Term V) :
    s.realize a = t.realize a ↔ s.realize b = t.realize b := by
  have oneWay {D E : Type u} [BooleanAlgebra D] [BooleanAlgebra E]
      (x : V → BooleanPower D A) (y : V → BooleanPower E A)
      (hxy : occupiedTuplePatterns y ⊆ occupiedTuplePatterns x)
      (he : s.realize x = t.realize x) : s.realize y = t.realize y := by
    apply LocallyConstant.ext
    intro p
    obtain ⟨q,hq⟩ := hxy (Set.mem_range_self p)
    calc
      s.realize y p = s.realize (fun i => y i p) := actualFirstOrderTerm_stone_read s y p
      _ = s.realize (fun i => x i q) := congrArg (fun k : V → A => s.realize k) hq.symm
      _ = s.realize x q := (actualFirstOrderTerm_stone_read s x q).symm
      _ = t.realize x q := congrArg (fun f : BooleanPower D A => f q) he
      _ = t.realize (fun i => x i q) := actualFirstOrderTerm_stone_read t x q
      _ = t.realize (fun i => y i p) := congrArg (fun k : V → A => t.realize k) hq
      _ = t.realize y p := (actualFirstOrderTerm_stone_read t y p).symm
  exact ⟨oneWay a b (fun _ hb => h.symm ▸ hb),oneWay b a (fun _ ha => h ▸ ha)⟩

/-- Ordinary functoriality along an actual Boolean embedding keeps
exactly the same occupied tuples, by surjectivity of the actual Stone
map proved for that embedding. -/
theorem occupiedTuplePatterns_pullback {V : Type w}
    (e : BoundedLatticeHom B C) (he : Function.Injective e) (a : V → BooleanPower B A) :
    occupiedTuplePatterns (fun i => (booleanPowerHomOfBooleanHom (σ := σ) e).toFun (a i)) =
      occupiedTuplePatterns a := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨pullbackStonePoint e p,rfl⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨q,h⟩ := pullbackStonePoint_surjective e he p
    exact ⟨q,congrArg (fun p : StonePoint B => fun i => a i p) h⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actualFirstOrderTerm_stone_read
#print axioms InvariantsUniversality.ResidualDetector.same_occupied_patterns_preserve_atomic_equalities
#print axioms InvariantsUniversality.ResidualDetector.occupiedTuplePatterns_pullback
