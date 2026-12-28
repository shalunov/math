import SharpMarkedGeneric
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_marked_atPair_fields {B x a t : V.obj}
    (xc : sharpLiteralConstructible V B x) (h : V.atPair x a t) :
    sharpLiteralConstructible V B a ∧ sharpLiteralConstructible V B t :=
  sharp_marked_ordered_fields (sharp_literal_constructible_transitive V B _ _ xc h)

theorem sharp_marked_entry_witness {B p a x : V.obj}
    (xc : sharpLiteralConstructible V B x) (h : IU11121.Forcing.Entry O p a x) :
    sharpLiteralConstructible V B a ∧ ∃ t, sharpLiteralConstructible V B t ∧
     IU11121.Forcing.Refines O p t ∧ V.atPair x a t := by
  obtain ⟨t,r,e⟩ := h
  exact ⟨(sharp_marked_atPair_fields xc e).1,t,(sharp_marked_atPair_fields xc e).2,r,e⟩

theorem sharp_marked_triplet_fields {B c p a b : V.obj}
    (cc : sharpLiteralConstructible V B c) (h : Triples O c p a b) :
    sharpLiteralConstructible V B p ∧ sharpLiteralConstructible V B a ∧
      sharpLiteralConstructible V B b := by
  obtain ⟨pc,ab⟩ := sharp_marked_atPair_fields cc h.2
  exact ⟨pc,sharp_marked_ordered_fields ab⟩

def sharpMarkedForward (B : V.obj) (R : V.obj → V.obj → V.obj → Prop)
    (p x y : V.obj) : Prop :=
  ∀ q a : V.obj, sharpLiteralConstructible V B q → sharpLiteralConstructible V B a →
    IU11121.Forcing.Refines O q p → IU11121.Forcing.Entry O q a x →
    ∃ r b, sharpLiteralConstructible V B r ∧ sharpLiteralConstructible V B b ∧
      IU11121.Forcing.Refines O r q ∧ IU11121.Forcing.Entry O r b y ∧ R r a b

theorem sharp_marked_forward_absolute (M : Presentation O) {B p x y : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y)
    (R : V.obj → V.obj → V.obj → Prop) :
    sharpMarkedForward (O := O) B R p x y ↔ IU11121.Forcing.Forward O R p x y := by
  have validIn (q : V.obj) (h : O.valid q) :=
    sharp_literal_constructible_transitive V B _ _ pc ((M.valid q).mpr h)
  refine ⟨?_,?_⟩
  · intro f q a qp e
    obtain ⟨r,b,_,_,rq,eb,rr⟩ := f q a (validIn q qp.1) (sharp_marked_entry_witness xc e).1 qp e
    exact ⟨r,b,rq,eb,rr⟩
  · intro f q a _ _ qp e
    obtain ⟨r,b,rq,eb,rr⟩ := f q a qp e
    exact ⟨r,b,validIn r rq.1,(sharp_marked_entry_witness yc eb).1,rq,eb,rr⟩

def sharpMarkedCertificate (B c : V.obj) : Prop :=
  ∀ p a b : V.obj, sharpLiteralConstructible V B p →
    sharpLiteralConstructible V B a → sharpLiteralConstructible V B b →
    Triples O c p a b →
      sharpMarkedForward (O := O) B (Triples O c) p a b ∧
      sharpMarkedForward (O := O) B (Triples O c) p b a

theorem sharp_marked_certificate_absolute (M : Presentation O) {B c : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (cc : sharpLiteralConstructible V B c) :
    sharpMarkedCertificate (O := O) B c ↔ Certificate O c := by
  constructor
  · intro h p a b t
    obtain ⟨p',a',b'⟩ := sharp_marked_triplet_fields cc t
    obtain ⟨ab,ba⟩ := h p a b p' a' b' t
    exact ⟨(sharp_marked_forward_absolute M pc a' b' _).mp ab,
      (sharp_marked_forward_absolute M pc b' a' _).mp ba⟩
  · intro h p a b _ a' b' t
    obtain ⟨ab,ba⟩ := h p a b t
    exact ⟨(sharp_marked_forward_absolute M pc a' b' _).mpr ab,
      (sharp_marked_forward_absolute M pc b' a' _).mpr ba⟩

end IU13B2.Dyadic.InternalTree.Loom
