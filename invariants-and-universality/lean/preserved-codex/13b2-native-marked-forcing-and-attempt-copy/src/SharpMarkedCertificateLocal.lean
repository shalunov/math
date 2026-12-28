import SharpMarkedAtomic
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

def sharpNameStock (U : V.obj) : Prop :=
  ∀ p a x, V.mem x U → IU11121.Forcing.Entry O p a x → V.mem a U

theorem sharp_name_stock_of_transitive {U : V.obj} (tr : V.isTrans U) :
    sharpNameStock (O := O) U := by
  intro p a x xx en
  obtain ⟨t,_,e⟩ := en
  have ordIn := tr _ xx _ e
  have pairIn := tr _ ordIn _ ((V.laws.pair_spec (V.singleton a) (V.pair a t) _).mpr (.inr rfl))
  exact tr _ pairIn _ ((V.laws.pair_spec a t _).mpr (.inl rfl))

def sharpLocalRelation (U : V.obj) (R : V.obj → V.obj → V.obj → Prop) (p a b : V.obj) : Prop :=
  V.mem a U ∧ V.mem b U ∧ R p a b

def sharpPostfixed (R : V.obj → V.obj → V.obj → Prop) : Prop :=
  ∀ p a b, R p a b →
    IU11121.Forcing.Forward O R p a b ∧ IU11121.Forcing.Forward O R p b a

theorem sharp_certificate_localizes {U : V.obj} (stock : sharpNameStock (O := O) U)
    {R : V.obj → V.obj → V.obj → Prop} (ok : sharpPostfixed (O := O) R) :
    sharpPostfixed (O := O) (sharpLocalRelation U R) := by
  rintro p a b ⟨aa,bb,h⟩
  obtain ⟨ab,ba⟩ := ok _ _ _ h
  constructor
  · intro q u rq eu
    obtain ⟨r,v,rr,ev,row⟩ := ab q u rq eu
    exact ⟨r,v,rr,ev,stock _ _ _ aa eu,stock _ _ _ bb ev,row⟩
  · intro q u rq eu
    obtain ⟨r,v,rr,ev,row⟩ := ba q u rq eu
    exact ⟨r,v,rr,ev,stock _ _ _ bb eu,stock _ _ _ aa ev,row⟩

theorem sharp_postfixed_union {I : Type}
    {R : I → V.obj → V.obj → V.obj → Prop} (ok : ∀ i, sharpPostfixed (O := O) (R i)) :
    sharpPostfixed (O := O) (fun p a b => ∃ i, R i p a b) := by
  rintro p a b ⟨i,h⟩
  obtain ⟨ab,ba⟩ := ok i p a b h
  constructor
  · intro q u rq eu
    obtain ⟨r,v,rr,ev,row⟩ := ab q u rq eu
    exact ⟨r,v,rr,ev,i,row⟩
  · intro q u rq eu
    obtain ⟨r,v,rr,ev,row⟩ := ba q u rq eu
    exact ⟨r,v,rr,ev,i,row⟩

theorem sharp_actual_certificate_localizes {c U : V.obj} (hc : Certificate O c)
    (tr : V.isTrans U) : sharpPostfixed (O := O) (sharpLocalRelation U (Triples O c)) :=
  sharp_certificate_localizes (sharp_name_stock_of_transitive tr) hc

end IU13B2.Dyadic.InternalTree.Loom
