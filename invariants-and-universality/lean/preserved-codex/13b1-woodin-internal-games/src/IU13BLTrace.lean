import IU13BWExtension

/-! Translation of names to a different set of condition labels. A
ground certificate may relate several names to the same source. It
records witnesses for both directions of every edge test. -/
namespace IU13B1.Large.Lift.Relabel
open IU16410 IU16410.ZFCModel IU16410.CohenRealization Emb.Eval
variable {M : ZFCModel.{0}} {C f F G a u : M.obj}

def Trace (M : ZFCModel.{0}) (C f F : M.obj) :=
  ∀ a u, M.atPair F a u →
    (∀ c p, M.mem p C → M.atPair a c p →
      ∃ v q, M.atPair F c v ∧ M.atPair f p q ∧ M.atPair u v q) ∧
    (∀ v q, M.atPair u v q →
      ∃ c p, M.mem p C ∧ M.atPair a c p ∧ M.atPair f p q ∧ M.atPair F c v)

theorem dTrace (M : ZFCModel.{0}) (c f t : Nat) :
    M.D (fun s => Trace M (s c) (s f) (s t)) := by
  unfold Trace
  int16410

def Has (M : ZFCModel.{0}) (C f a : M.obj) :=
  ∃ F, Trace M C f F ∧ ∃ u, M.atPair F a u

theorem dHas (M : ZFCModel.{0}) (c f a : Nat) :
    M.D (fun s => Has M (s c) (s f) (s a)) := by
  unfold Has
  apply D.some
  apply D.both (dTrace M (c+1) (f+1) 0)
  int16410

/-- One internal set of certificates covers all the names in D for
which a certificate exists. Union preserves every witness edge. -/
theorem collect (M : ZFCModel.{0}) (C f D : M.obj) :
    ∃ F, Trace M C f F ∧ ∀ a, M.mem a D → Has M C f a → ∃ u, M.atPair F a u := by
  let P : GroundRelation M := fun e a F =>
    Trace M (e 0) (e 1) F ∧ ∃ u, M.atPair F a u
  have d : InternallyCodedRelation M P := by
    intro ι i j
    unfold P
    apply ZFCModel.D.both (dTrace M (ι 0) (ι 1) j)
    int16410
  let e := push C (M.env f)
  obtain ⟨W,w⟩ := ground_internal_witness_bound (ground_transitive_cover M) d e D
  obtain ⟨A,k⟩ := M.cut W e _ (dTrace M 1 2 0)
  change ∀ V, M.mem V A ↔ M.mem V W ∧ Trace M C f V at k
  have up {B x y} (h : M.mem B A) (t : M.atPair B x y) : M.atPair (M.sUnion A) x y :=
    (M.laws.union_spec _ _).mpr ⟨B,h,t⟩
  refine ⟨M.sUnion A,?_,?_⟩
  · intro a u link
    obtain ⟨V,v,k'⟩ := (M.laws.union_spec _ _).mp link
    have p := ((k V).mp v).2 _ _ k'
    constructor
    · intro c r hr l
      obtain ⟨b,q,h,s,t⟩ := p.1 c r hr l
      exact ⟨b,q,up v h,s,t⟩
    · intro b q l
      obtain ⟨c,r,h,s,t,z⟩ := p.2 b q l
      exact ⟨c,r,h,s,t,up v z⟩
  · intro a ha h
    obtain ⟨V,v,t,u,p⟩ := w a ha h
    exact ⟨_,up ((k V).mpr ⟨v,t⟩) p⟩

end IU13B1.Large.Lift.Relabel
