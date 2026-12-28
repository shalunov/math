import SharpMarkedAtomicTruth
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

def sharpMarkedForces (O : IU11121.Forcing.Order V.toSets) (B : V.obj)
    (s : Nat → V.obj) : Formula → V.obj → Prop
  | .eq i j,p => Matches O p (s i) (s j)
  | .mem i j,p => InName O p (s i) (s j)
  | .bot,_ => False
  | .imp f h,p => ∀ q, IU11121.Forcing.Refines O q p → sharpMarkedForces O B s f q →
      ∃ r, IU11121.Forcing.Refines O r q ∧ sharpMarkedForces O B s h r
  | .all f,p => ∀ x, sharpLiteralConstructible V B x → ∀ q, IU11121.Forcing.Refines O q p →
      ∃ r, IU11121.Forcing.Refines O r q ∧ sharpMarkedForces O B (push x s) f r

def sharpMarkedBad (O : IU11121.Forcing.Order V.toSets) (B : V.obj)
    (s : Nat → V.obj) (f : Formula) (p : V.obj) : Prop :=
  ∃ x, sharpLiteralConstructible V B x ∧ Misses O (sharpMarkedForces O B (push x s) f) p

theorem sharpMarkedForces_mono {B p q : V.obj} {s : Nat → V.obj} {f : Formula}
    (h : sharpMarkedForces O B s f p) (qp : IU11121.Forcing.Refines O q p) :
    sharpMarkedForces O B s f q := by
  cases f with
  | eq => exact Matches.mono h qp
  | mem => exact InName.mono h qp
  | bot => exact h
  | imp f j => exact fun r rq x => h r (sharp_refines_trans rq qp) x
  | all f => exact fun x xc r rq => h x xc r (sharp_refines_trans rq qp)

theorem sharp_marked_force_decision_from_cut (M : Presentation O) (g : Generic O S)
    {B D : V.obj} (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (dc : sharpLiteralConstructible V B D) {F : V.obj → Prop}
    (d : ∀ p, V.mem p D ↔ V.mem p M.carrier ∧ DecidesAt O F p) :
    ∃ p, S p ∧ DecidesAt O F p := by
  have dense : DenseOn V M.carrier M.edges D := by
    refine ⟨fun p h => ((d p).mp h).1,?_⟩
    intro p h
    by_cases no : Misses O F p
    · have pOK := (M.valid p).mp h
      exact ⟨p,(d p).mpr ⟨h,.inr no⟩,(M.edge p p).mpr ⟨pOK,pOK,O.refl p pOK⟩⟩
    · obtain ⟨q,hq,fq⟩ : ∃ q, IU11121.Forcing.Refines O q p ∧ F q := by
        by_contra no'
        exact no (fun q rq fq => no' ⟨q,rq,fq⟩)
      exact ⟨q,(d q).mpr ⟨(M.valid q).mpr hq.1,.inl fq⟩,(M.edge q p).mpr hq⟩
  obtain ⟨p,pD,pG⟩ := sharp_original_generic_meets_marked_dense M g pc lc dc
    ((sharp_marked_dense_absolute pc lc dc).mpr dense)
  exact ⟨p,pG,((d p).mp pD).2⟩

theorem sharp_marked_force_meet_below (g : Generic O S) {p : V.obj}
    {F : V.obj → Prop} (pg : S p)
    (de : ∃ d, S d ∧ DecidesAt O F d)
    (deeper : ∀ q, IU11121.Forcing.Refines O q p → ∃ r, IU11121.Forcing.Refines O r q ∧ F r)
    :
    ∃ q, S q ∧ F q := by
  obtain ⟨d,dg,dR⟩ := de
  rcases dR with dR|no
  · exact ⟨d,dg,dR⟩
  obtain ⟨q,qg,qp,qd⟩ := g.directed p pg d dg
  obtain ⟨r,rq,fr⟩ := deeper q qp
  exact (no r (sharp_refines_trans rq qd) fr).elim

end IU13B2.Dyadic.InternalTree.Loom
