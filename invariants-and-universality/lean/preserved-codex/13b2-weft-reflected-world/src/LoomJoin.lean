import LoomSmall
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
/-- Union of the range of a sequence, and countable union of first
projections of binary relations, with a specified bound on the projections. -/
def UnionOps (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P f, V.mem P U → V.mem f U → V.Map f V.omega P →
    (∀ a, (∀ t, V.mem t a ↔ ∃ n, V.mem n V.omega ∧ V.mem t (V.app f n)) → V.mem a U) ∧
    (∀ X A, V.mem X U → V.sub A X →
      (∀ x, V.mem x A ↔ ∃ n, V.mem n V.omega ∧ Has V (V.app f n) x) →
      (∀ n, V.mem n V.omega → ∃ D, SmallIn V U D ∧ ∀ x, V.mem x D ↔ Has V (V.app f n) x) →
      SmallIn V U A)

theorem regular_union (h : Universe V k d H) (ω : V.mem V.omega H) : UnionOps V H := by
  intro P f p _ m
  constructor
  · intro a r
    apply h.subset (InternalTree.small_union h p)
    intro t i
    obtain ⟨n,j,x⟩ := (r _).mp i
    exact (V.laws.union_spec _ _).mpr ⟨_,(m.2 _ j).1,x⟩
  intro X A x l r g
  obtain ⟨R,w⟩ := V.relate V.omega A (V.env f)
    (fun s => ∃ p, V.atPair (s 2) (s 0) p ∧ Has V p (s 1)) (by unfold Has; int16410)
  change V.Rel V.omega A R (fun n y => ∃ p, V.atPair f n p ∧ Has V p y) at w
  apply bounded_count h ω (h.subset x l)
  apply cover_bound (r := R) (omegaInf V) (V.refl_bound _)
  · intro y a
    obtain ⟨n,b,i⟩ := (r y).mp a
    exact ⟨n,b,(w.2 _ _ b a).mpr ⟨_,(m.2 _ b).2,i⟩⟩
  intro n b D j
  obtain ⟨T,t,e⟩ := g n b
  refine ZFCModel.trans (sub_bound ?_) t.count
  intro y a
  obtain ⟨i,q⟩ := (j y).mp a
  obtain ⟨_,z,u⟩ := (w.2 _ _ b i).mp q
  rw [←map_at m z] at u
  exact (e _).mpr u

theorem little_union (o : UnionOps V U) (r : FirstTrace.Roster V U X P)
    (z : V.mem f U) (g : V.Map f V.omega P)
    (d : ∀ i, V.mem i V.omega → V.sub (V.app f i) (V.app f (V.succ i))) :
    ∃ a, V.mem a P ∧ ∀ i, V.mem i V.omega → V.sub (V.app f i) a := by
  have e : Desc V f := ⟨⟨g.1,fun _ i => ⟨r.sub _ (g.2 _ i).1,(g.2 _ i).2⟩⟩,d⟩
  obtain ⟨a,A,_,v,_,_,dom,row,t⟩ := countably_closed e
  have loc (i) (m : V.mem i V.omega) := (r.entries _).mp (g.2 i m).1
  have gr : ∀ u, V.mem u a → ∃ x y, V.mem x X ∧ V.mem y X ∧ u = V.ordered x y := by
    intro u m
    obtain ⟨i,b,l⟩ := (row _).mp m
    exact (loc i b).2.1 _ l
  have sub : V.sub A X := by
    intro x h
    obtain ⟨y,k⟩ := (dom _).mp h
    obtain ⟨i,j,l,_,p⟩ := gr _ k
    exact (ordered_inj (M := V) p).1.symm ▸ l
  obtain ⟨s,j⟩ := o _ _ r.order z g
  refine ⟨a,(r.entries _).mpr ⟨s _ row,gr,v.2.1,⟨A,j _ _ r.space sub ?_
    (fun _ i => (loc _ i).2.2.2.1),dom⟩,fun x b => v.2.2.2 x ((r.points _).mp b).2⟩,
      fun _ i => (t _ i).2.2⟩
  intro x
  rw [dom]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨i,b,l⟩ := (row _).mp h
    exact ⟨i,b,y,l⟩
  rintro ⟨i,b,y,l⟩
  exact ⟨y,(t _ b).2.2 _ l⟩

end IU13B2.Dyadic.InternalTree.Loom
