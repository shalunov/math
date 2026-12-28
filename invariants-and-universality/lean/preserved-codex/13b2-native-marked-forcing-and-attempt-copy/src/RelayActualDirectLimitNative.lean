import RelayDirectedEventCongruenceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def RawStagePoint (V : ZFCModel.{0}) (L p : V.obj) :=
  ∃ i x, V.mem i V.omega ∧ V.mem x (V.app L i) ∧ p = V.ordered i x

def RawLimitEvent (V : ZFCModel.{0}) (L J : V.obj) (b : Bool) (p q : V.obj) :=
  ∃ i k x y, p = V.ordered i x ∧ q = V.ordered k y ∧ LimitEvent V L J b i x k y

private theorem raw_limit_iff {L J i k x y : V.obj} {b : Bool} :
    RawLimitEvent V L J b (V.ordered i x) (V.ordered k y) ↔ LimitEvent V L J b i x k y := by
  refine ⟨?_,fun a => ⟨i,k,x,y,rfl,rfl,a⟩⟩
  rintro ⟨i',k',x',y',a,c,t⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) c
  exact t

private def VariableEvent (V : ZFCModel.{0}) (w J : V.obj) (b : Bool) (p q : V.obj) :=
  ∃ i k x y, p = V.ordered i x ∧ q = V.ordered k y ∧
    ∃ m, V.mem m w ∧ StageLE V i m ∧ StageLE V k m ∧
    ∃ f g u v, StageArrow V J i m f ∧ StageArrow V J k m g ∧
    V.atPair f x u ∧ V.atPair g y v ∧ LimitTest V b u v

private theorem actual_limit_relation {L J P : V.obj} (b : Bool) :
    ∃ R, V.Rel P P R (RawLimitEvent V L J b) := by
  obtain ⟨R,r⟩ := V.relate P P (push V.omega (V.env J))
    (fun q => VariableEvent V (q 2) (q 3) b (q 0) (q 1))
    (by
      unfold VariableEvent StageLE StageArrow LimitTest
      cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> sets16410)
  exact ⟨R,r⟩

/-- The actual in-model quotient direct limit of any genuine
coherently supplied original elementary diagram, with membership
read back at a common actual later stage and exact inherited
transitivity of equality. Well-foundedness is not asserted. -/
theorem actual_internal_direct_limit
    {L J A : V.obj} (d : ActualElementaryDiagram V L J)
    (levels : ∃ B, V.Map L V.omega B)
    (bound : ∀ i, V.mem i V.omega → V.sub (V.app L i) A) :
    ∃ P U f μ, (∀ p, V.mem p P ↔ RawStagePoint V L p) ∧
      V.Map f P U ∧ V.Onto f P U ∧
      (∀ i k x y, V.mem i V.omega → V.mem k V.omega →
        V.mem x (V.app L i) → V.mem y (V.app L k) →
        (V.app f (V.ordered i x) = V.app f (V.ordered k y) ↔ LimitEvent V L J true i x k y)) ∧
      (∀ i k x y, V.mem i V.omega → V.mem k V.omega →
        V.mem x (V.app L i) → V.mem y (V.app L k) →
        (V.atPair μ (V.app f (V.ordered i x)) (V.app f (V.ordered k y)) ↔ LimitEvent V L J false i x k y)) := by
  obtain ⟨B,lm⟩ := levels
  obtain ⟨Q,q⟩ := V.cartesian V.omega A
  obtain ⟨P,p⟩ := V.cut Q (push V.omega (V.env L))
    (fun s => ∃ i x X, V.mem i (s 1) ∧ V.atPair (s 2) i X ∧ V.mem x X ∧ s 0 = V.ordered i x)
    (by sets16410)
  change ∀ w, V.mem w P ↔ V.mem w Q ∧
    ∃ i x X, V.mem i V.omega ∧ V.atPair L i X ∧ V.mem x X ∧ w = V.ordered i x at p
  have raw w : V.mem w P ↔ RawStagePoint V L w := by
    constructor
    · intro h
      obtain ⟨_,i,x,X,iw,iX,xx,eq⟩ := (p _).mp h
      exact ⟨i,x,iw,(map_at lm iX).symm ▸ xx,eq⟩
    · rintro ⟨i,x,iw,xx,rfl⟩
      exact (p _).mpr ⟨(q _).mpr ⟨i,x,iw,bound _ iw _ xx,rfl⟩,i,x,_,iw,(lm.2 _ iw).2,xx,rfl⟩
  obtain ⟨R,r⟩ := actual_limit_relation (L := L) (J := J) (P := P) true
  obtain ⟨S,s⟩ := actual_limit_relation (L := L) (J := J) (P := P) false
  have eqv : InternalEquiv V P R := by
    refine ⟨?_,?_,?_⟩
    · intro p pp
      obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
      exact (r.2 _ _ pp pp).mpr (raw_limit_iff.mpr (limit_eq_refl d iw xi))
    · intro p q pp qp pq
      obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
      obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp qp
      exact (r.2 _ _ qp pp).mpr (raw_limit_iff.mpr
        (limit_eq_symm (raw_limit_iff.mp ((r.2 _ _ pp qp).mp pq))))
    · intro p q a pp qp ap pq qa
      obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
      obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp qp
      obtain ⟨l,z,lw,zl,rfl⟩ := (raw _).mp ap
      exact (r.2 _ _ pp ap).mpr (raw_limit_iff.mpr
        (limit_eq_trans d iw kw lw xi yk zl (raw_limit_iff.mp ((r.2 _ _ pp qp).mp pq))
          (raw_limit_iff.mp ((r.2 _ _ qp ap).mp qa))))
  have cong : ∀ p p' q q', V.mem p P → V.mem p' P → V.mem q P → V.mem q' P →
      V.atPair R p p' → V.atPair R q q' → (V.atPair S p q ↔ V.atPair S p' q') := by
    intro p p' q q' pp pp' qp qp' a b
    obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
    obtain ⟨i',x',iw',xi',rfl⟩ := (raw _).mp pp'
    obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp qp
    obtain ⟨k',y',kw',yk',rfl⟩ := (raw _).mp qp'
    exact ((s.2 _ _ pp qp).trans raw_limit_iff).trans
      ((limit_member_congr d iw iw' kw kw' xi xi' yk yk'
          (raw_limit_iff.mp ((r.2 _ _ pp pp').mp a))
          (raw_limit_iff.mp ((r.2 _ _ qp qp').mp b))).trans
        (((s.2 _ _ pp' qp').trans raw_limit_iff).symm))
  obtain ⟨U,f,μ,fm,onto,feq,fmem⟩ := relation_descends_to_internal_quotient eqv cong
  refine ⟨P,U,f,μ,raw,fm,onto,?_,?_⟩
  · intro i k x y iw kw xi yk
    have a := (raw _).mpr ⟨i,x,iw,xi,rfl⟩
    have b := (raw _).mpr ⟨k,y,kw,yk,rfl⟩
    exact (feq _ _ a b).trans ((r.2 _ _ a b).trans raw_limit_iff)
  · intro i k x y iw kw xi yk
    have a := (raw _).mpr ⟨i,x,iw,xi,rfl⟩
    have b := (raw _).mpr ⟨k,y,kw,yk,rfl⟩
    exact (fmem _ _ a b).trans ((s.2 _ _ a b).trans raw_limit_iff)

end IU13B2.Dyadic.InternalTree.Loom
