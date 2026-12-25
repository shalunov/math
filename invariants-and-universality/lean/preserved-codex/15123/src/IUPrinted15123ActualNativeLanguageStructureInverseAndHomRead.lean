import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead

namespace InvariantsUniversality.ResidualDetector

universe u v

variable {σ : Signature.{v}} {X Y : Type u}

/-- Read the interpretation of every original operation, including a named
constant when its arity is zero, from the actual native first-order structure. -/
def actualAlgebraOfFirstOrderStructure (s : σ.actualFirstOrderLanguage.Structure X) :
    AlgebraOf σ X where
  eval o a := s.funMap ⟨o, rfl⟩ a

theorem actualFirstOrderStructure_roundtrip_funMap
    (s : σ.actualFirstOrderLanguage.Structure X) {n : ℕ}
    (o : σ.actualFirstOrderLanguage.Functions n) (a : Fin n → X) :
    (@actualFirstOrderStructure σ X (actualAlgebraOfFirstOrderStructure s)).funMap o a =
      s.funMap o a := by
  obtain ⟨o, h⟩ := o
  cases h
  rfl

theorem actualFirstOrderStructure_roundtrip_relMap
    (s : σ.actualFirstOrderLanguage.Structure X) {n : ℕ}
    (r : σ.actualFirstOrderLanguage.Relations n) (a : Fin n → X) :
    (@actualFirstOrderStructure σ X (actualAlgebraOfFirstOrderStructure s)).RelMap r a =
      s.RelMap r a :=
  Empty.elim r

theorem actualFirstOrderStructure_roundtrip (s : σ.actualFirstOrderLanguage.Structure X) :
    @actualFirstOrderStructure σ X (actualAlgebraOfFirstOrderStructure s) = s := by
  apply FirstOrder.Language.Structure.ext
  · funext n o a
    exact actualFirstOrderStructure_roundtrip_funMap s o a
  · funext n r a
    exact actualFirstOrderStructure_roundtrip_relMap s r a

theorem actualAlgebraOfFirstOrderStructure_roundtrip (a : AlgebraOf σ X) :
    actualAlgebraOfFirstOrderStructure (@actualFirstOrderStructure σ X a) = a := by
  cases a
  rfl

/-- A first-order homomorphism preserves the actual original operations under
the identity of the relation-free language, not an auxiliary reduct. -/
def actualAlgebraHomOfFirstOrderHom
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.Hom σ.actualFirstOrderLanguage X Y s t) :
    @Hom σ X Y (actualAlgebraOfFirstOrderStructure s) (actualAlgebraOfFirstOrderStructure t) := by
  letI := s
  letI := t
  letI := actualAlgebraOfFirstOrderStructure s
  letI := actualAlgebraOfFirstOrderStructure t
  exact ⟨f.toFun,fun o a => f.map_fun' ⟨o, rfl⟩ a⟩

def actualAlgebraHomOfFirstOrderEmbedding
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.Embedding σ.actualFirstOrderLanguage X Y s t) :
    @Hom σ X Y (actualAlgebraOfFirstOrderStructure s) (actualAlgebraOfFirstOrderStructure t) := by
  letI := s
  letI := t
  letI := actualAlgebraOfFirstOrderStructure s
  letI := actualAlgebraOfFirstOrderStructure t
  exact ⟨f.toFun,fun o a => f.map_fun' ⟨o, rfl⟩ a⟩

theorem actualAlgebraHomOfFirstOrderEmbedding_injective
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.Embedding σ.actualFirstOrderLanguage X Y s t) :
    Function.Injective (@Hom.toFun σ X Y (actualAlgebraOfFirstOrderStructure s)
      (actualAlgebraOfFirstOrderStructure t) (actualAlgebraHomOfFirstOrderEmbedding s t f)) := by
  letI := s
  letI := t
  exact f.inj'

#print axioms actualFirstOrderStructure_roundtrip
#print axioms actualAlgebraOfFirstOrderStructure_roundtrip
#print axioms actualAlgebraHomOfFirstOrderEmbedding_injective

end InvariantsUniversality.ResidualDetector
